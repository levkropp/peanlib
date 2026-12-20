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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
s 19
+ 29 1
v n8
= 30 31
imp 32 5
all 33
imp 34 5
s 12
+ 36 1
* 29 3
s 38
= 37 39
imp 40 5
all 41
imp 42 5
* 1 39
+ 44 12
= 0 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 43 50
imp 51 5
* 12 1
v n10
= 53 54
imp 55 5
all 56
imp 57 5
= 53 3
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 36
+ 67 1
s 29
* 69 3
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 36
= 0 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 37 71
imp 87 5
all 88
imp 89 5
+ 76 12
= 0 91
imp 92 5
all 93
imp 94 5
imp 95 5
imp 90 96
imp 97 5
imp 86 98
imp 99 5
imp 85 100
imp 101 5
imp 52 102
imp 35 103
all 104
all 105
s 0
+ 107 1
v n6
s 109
* 110 12
s 111
= 108 112
imp 113 5
all 114
imp 115 5
* 1 112
+ 117 0
= 19 118
imp 119 5
all 120
imp 121 5
imp 122 5
imp 116 123
imp 124 5
imp 125 5
imp 106 126
imp 127 5
imp 128 5
imp 28 129
imp 130 5
imp 131 5
all 132
imp 133 5
imp 134 5
all 135
imp 136 5
v n7
= 30 138
imp 139 5
all 140
imp 141 5
imp 142 103
all 143
all 144
s 3
+ 146 1
v n5
s 148
* 149 12
s 150
= 147 151
imp 152 5
all 153
imp 154 5
* 1 151
+ 156 3
= 19 157
imp 158 5
all 159
imp 160 5
imp 161 5
imp 155 162
imp 163 5
imp 164 5
imp 145 165
imp 166 5
imp 167 5
imp 28 168
imp 169 5
imp 170 5
all 171
imp 172 5
imp 173 5
all 174
imp 175 5
+ 19 1
= 177 12
imp 178 5
all 179
imp 180 5
imp 176 181
imp 137 182
imp 8 183
all 184
all 185
all 186
all 187
all 188"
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
hyp
= 25 135
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 117 1205
+ 525 225
= 169 1207
imp 1208 89
all 1209
imp 1210 89
v n11
= 59 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 371
all 1217
imp 1218 391
imp 1218 89
imp 1220 405
imp 1221 89
imp 1219 1222
imp 1223 89
imp 292 1224
imp 1211 1225
all 1226
all 1227
+ 361 112
s 1229
* 1230 5
s 1231
= 224 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 356 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
+ 1139 470
= 169 1258
imp 1259 89
all 1260
imp 1261 89
v n12
= 59 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 371
all 1268
imp 1269 391
imp 1269 89
imp 1271 405
imp 1272 89
imp 1270 1273
imp 1274 89
imp 292 1275
imp 1262 1276
all 1277
all 1278
+ 476 127
s 1280
* 1281 5
s 1282
= 414 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1279 1297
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
= 8 133
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 906 1313
imp 1314 89
imp 1308 1315
+ 1212 470
= 169 1317
imp 1318 89
all 1319
imp 1320 89
v n13
= 59 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 371
all 1327
imp 1328 391
imp 1328 89
imp 1330 405
imp 1331 89
imp 1329 1332
imp 1333 89
imp 292 1334
imp 1321 1335
all 1336
all 1337
+ 525 127
s 1339
* 1340 5
s 1341
= 414 1342
imp 1343 89
all 1344
imp 1345 89
* 1 1342
+ 1347 112
= 17 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1346 1353
imp 1354 89
imp 1355 89
imp 1338 1356
imp 1357 89
imp 1358 89
imp 356 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
+ 225 1
= 1368 5
imp 1369 89
all 1370
imp 1371 89
+ 225 17
= 8 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1367 1380
all 1381
= 169 525
imp 1383 89
all 1384
imp 1385 89
imp 1386 1225
all 1387
all 1388
+ 226 1
* 1085 5
s 1391
= 1390 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 225
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1389 1406
imp 1407 89
imp 1408 89
imp 356 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 169 1139
imp 1418 89
all 1419
imp 1420 89
imp 1421 1276
all 1422
all 1423
s 476
* 1425 5
s 1426
= 414 1427
imp 1428 89
all 1429
imp 1430 89
* 1 1427
+ 1432 112
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1431 1438
imp 1439 89
imp 1440 89
imp 1424 1441
imp 1442 89
imp 1443 89
imp 356 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
+ 1263 470
= 169 1453
imp 1454 89
all 1455
imp 1456 89
v n14
= 59 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 371
all 1463
imp 1464 391
imp 1464 89
imp 1466 405
imp 1467 89
imp 1465 1468
imp 1469 89
imp 292 1470
imp 1457 1471
all 1472
all 1473
+ 1139 127
s 1475
* 1476 5
s 1477
= 414 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 112
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1474 1492
imp 1493 89
imp 1494 89
imp 356 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 1192
all 1504
all 1505
imp 1452 1506
imp 953 1335
all 1508
all 1509
imp 1510 1029
imp 1511 89
imp 1512 89
imp 356 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
v n15
= 59 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 371
all 1527
imp 1528 391
imp 1528 89
imp 1530 405
imp 1531 89
imp 1529 1532
imp 1533 89
imp 292 1534
imp 1138 1535
all 1536
all 1537
imp 1538 1173
imp 1539 89
imp 1540 89
imp 356 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 1192
all 1550
all 1551
imp 1521 1552
all 1553
spec 1198 225 1200
spec 1554 127 1555
spec 1507 17 1556
mp 1417 1557 1200
spec 1382 1 1558
spec 1316 5 1559
imp 858 1276
all 1561
all 1562
* 246 5
s 1564
= 1390 1565
imp 1566 89
all 1567
imp 1568 89
* 1 1565
+ 1570 225
= 17 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1569 1576
imp 1577 89
imp 1578 89
imp 1563 1579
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
= 1 826
refl 128
law 1592
subst 1591 128 112 1200 1593
subst 1590 112 128 1594 1200
mp 1257 1560 1595
mp 117 1200 1200
intro 1597
intro 1598
mp 1206 1596 1599
intro 1600
dne 1601
mp 117 1200 1602
intro 1603
gen 1604
mp 131 1200 1605
intro 1606
dne 1607
intro 1608
intro 1609
intro 1610
gen 1611
gen 1612
gen 1613
gen 1614
gen 1615
intro 1616
+ 476 471
= 169 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 1152
all 1623
all 1624
+ 470 223
s 1626
* 1627 5
s 1628
= 414 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 112
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 89
imp 1625 1643
imp 1644 89
imp 1645 89
imp 356 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
+ 112 168
= 8 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 121 1660
imp 1661 89
imp 1654 1662
all 1663
imp 1194 1664
all 1665
+ 361 0
= 169 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 538
all 1672
all 1673
+ 225 0
s 1675
* 1676 5
s 1677
= 414 1678
imp 1679 89
all 1680
imp 1681 89
* 1 1678
+ 1683 112
= 17 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1682 1689
imp 1690 89
imp 1691 89
imp 1674 1692
imp 1693 89
imp 1694 89
imp 356 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
+ 17 0
= 8 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 108 1709
imp 1710 89
imp 1703 1711
all 1712
ind 1194
= 17 1
imp 1715 121
spec 110 5 1200
spec 1716 1 1717
= 169 476
imp 1719 89
all 1720
imp 1721 89
imp 1722 1152
all 1723
all 1724
* 471 5
s 1726
= 1390 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 225
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 89
imp 1725 1741
imp 1742 89
imp 1743 89
imp 356 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
= 414 1727
imp 1753 89
all 1754
imp 1755 89
+ 1732 112
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 1764 89
imp 1725 1765
imp 1766 89
imp 1767 89
imp 356 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 1715
imp 1752 1777
= 224 1392
imp 1779 89
all 1780
imp 1781 89
+ 1397 127
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
imp 1790 89
imp 1389 1791
imp 1792 89
imp 1793 89
imp 356 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
= 414 1392
imp 1803 89
all 1804
imp 1805 89
+ 1397 112
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 1814 89
imp 1389 1815
imp 1816 89
imp 1817 89
imp 356 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 104
imp 1802 1827
all 1828
imp 524 1276
all 1830
all 1831
imp 1832 608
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
imp 1832 557
imp 1844 89
imp 1845 89
imp 356 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 104
imp 1843 1855
all 1856
all 1857
spec 624 112 1200
spec 1858 17 1859
spec 1829 5 1860
spec 1778 1 1861
mp 619 1862 1200
imp 858 1152
all 1864
all 1865
= 224 1565
imp 1867 89
all 1868
imp 1869 89
+ 1570 127
= 17 1871
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
imp 1878 89
imp 1866 1879
imp 1880 89
imp 1881 89
imp 356 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
add0 17
law 1891
subst 1890 1704 17 1892 1200
mp 568 1863 1893
mp 104 1718 1894
mp 108 1200 1895
+ 5 0
= 1 1897
spec 110 1 1200
spec 109 1897 1899
= 1 1704
add0 5
law 1902
refl 1897
law 1904
subst 1901 1897 5 1903 1905
= 1 17
refl 5
law 1908
subst 1907 5 1 1894 1909
subst 104 5 1897 1906 1910
mp 1898 1900 1911
mp 1708 1896 1912
intro 1913
intro 1914
gen 1915
mp 1713 1714 1916
+ 525 361
= 169 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 1225
all 1923
all 1924
+ 361 225
s 1926
* 1927 5
s 1928
= 414 1929
imp 1930 89
all 1931
imp 1932 89
* 1 1929
+ 1934 112
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1933 1940
imp 1941 89
imp 1942 89
imp 1925 1943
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
imp 953 1276
all 1957
all 1958
imp 1959 1029
imp 1960 89
imp 1961 89
imp 356 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
spec 1083 127 1200
spec 1973 135 1974
= 128 17
imp 1976 89
all 1977
imp 1978 89
+ 127 246
= 25 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
+ 127 112
= 8 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 906 1993
imp 1994 89
= 59 1156
imp 1996 89
all 1997
imp 1998 89
imp 1999 370
imp 365 2000
all 2001
imp 2002 89
+ 225 223
= 8 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 1372 2009
imp 2010 89
imp 2002 194
imp 2003 104
imp 2013 89
imp 2012 2014
s 1918
= 169 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 1225
all 2021
all 2022
s 1927
* 2024 5
s 2025
= 224 2026
imp 2027 89
all 2028
imp 2029 89
* 1 2026
+ 2031 127
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
imp 2039 89
imp 2023 2040
imp 2041 89
imp 2042 89
imp 356 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
+ 1139 476
= 169 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 1276
all 2057
all 2058
s 1134
* 2060 5
s 2061
= 224 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 127
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 2059 2076
imp 2077 89
imp 2078 89
imp 356 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
s 2052
= 169 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 1276
all 2093
all 2094
s 2060
* 2096 5
s 2097
= 414 2098
imp 2099 89
all 2100
imp 2101 89
* 1 2098
+ 2103 112
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2102 2109
imp 2110 89
imp 2111 89
imp 2095 2112
imp 2113 89
imp 2114 89
imp 356 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
= 59 1926
imp 2124 89
all 2125
imp 2126 89
imp 2127 370
imp 480 2128
all 2129
imp 2130 1121
imp 2130 89
imp 2132 1123
imp 2133 89
imp 2131 2134
imp 2135 89
imp 2123 2136
imp 2087 2137
+ 1212 525
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 1335
all 2144
all 2145
* 2016 5
s 2147
= 224 2148
imp 2149 89
all 2150
imp 2151 89
* 1 2148
+ 2153 127
= 17 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2152 2159
imp 2160 89
imp 2161 89
imp 2146 2162
imp 2163 89
imp 2164 89
imp 356 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
s 2139
= 169 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 1335
all 2179
all 2180
s 2016
* 2182 5
s 2183
= 414 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 112
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2181 2198
imp 2199 89
imp 2200 89
imp 356 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
= 59 1134
imp 2210 89
all 2211
imp 2212 89
imp 2213 370
imp 529 2214
all 2215
imp 2216 1121
imp 2216 89
imp 2218 1123
imp 2219 89
imp 2217 2220
imp 2221 89
imp 2209 2222
imp 2173 2223
all 2224
imp 524 1471
all 2226
all 2227
imp 2228 608
imp 2229 89
imp 2230 89
imp 356 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 1089 1471
all 2240
all 2241
imp 2242 1109
imp 2243 89
imp 2244 89
imp 356 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 1143 577
all 2254
imp 2255 1121
imp 2255 89
imp 2257 1123
imp 2258 89
imp 2256 2259
imp 2260 89
imp 2253 2261
imp 2239 2262
all 2263
all 2264
spec 1132 225 1200
spec 2265 133 2266
spec 2225 1 2267
spec 2138 5 2268
mp 1954 2269 1200
+ 127 168
s 133
+ 225 246
= 2273 1
+ 17 127
+ 51 2275
+ 225 112
s 2277
= 1 2278
= 2278 1
+ 2275 51
+ 112 225
+ 2282 51
= 2283 1
+ 51 127
+ 17 2285
+ 112 341
+ 51 113
= 2287 2288
+ 127 8
+ 5 128
= 2290 2291
all 2292
spec 34 17 1200
spec 2293 51 2294
spec 2289 127 2295
+ 127 51
+ 17 2297
+ 225 51
+ 112 2299
= 2300 113
+ 1 225
= 1368 2302
spec 15 127 1200
spec 2303 51 2304
refl 2298
law 2306
subst 2301 2297 2285 2305 2307
+ 2282 1
+ 112 1368
= 2309 2310
+ 127 5
+ 2312 1
= 2313 2290
all 2314
spec 23 17 1200
spec 2315 127 2316
spec 2311 51 2317
subst 2284 2298 2286 2308 2318
subst 2284 2286 2276 2296 2319
s 2275
= 1 2283
+ 2275 0
s 2323
+ 2282 0
s 2325
= 2326 193
add0 2275
law 2328
refl 2324
law 2330
subst 2327 2323 2275 2329 2331
addS 2275 0
law 2333
subst 2284 2324 2321 2332 2334
refl 2281
law 2336
subst 2322 2281 2321 2335 2337
= 2278 193
spec 2303 17 2304
refl 2272
law 2341
subst 2339 133 2275 2340 2342
subst 2280 2321 2281 2338 2343
subst 2280 2281 2276 2320 2344
subst 2279 2272 2276 2345 2342
+ 51 17
+ 127 2347
+ 51 112
+ 225 2349
= 2350 1
+ 51 133
+ 51 2277
= 2353 341
refl 2352
law 2355
subst 2354 133 2275 2340 2356
+ 225 341
+ 51 1368
= 2358 2359
+ 470 8
+ 470 1
+ 5 2362
= 2361 2363
all 2364
spec 34 127 1200
spec 2365 51 2366
spec 2360 17 2367
subst 2351 2352 2276 2357 2368
= 2273 1368
= 246 1
+ 17 51
+ 1 112
= 113 2373
spec 15 17 1200
spec 2374 51 2375
+ 112 51
= 1 2377
= 2377 1
s 1704
+ 112 0
s 2381
= 2382 193
refl 2380
law 2384
subst 2383 1704 17 1892 2385
addS 17 0
law 2387
subst 2379 2380 168 2386 2388
refl 2372
law 2390
subst 2378 2372 168 2389 2391
subst 2371 2372 2347 2376 2392
refl 2271
law 2394
subst 2370 168 2347 2393 2395
subst 2274 2348 2276 2369 2396
subst 2274 2276 2272 2346 2397
subst 1590 2271 2272 2398 1200
mp 2051 2270 2399
mp 2013 1200 1200
intro 2401
intro 2402
mp 2015 2400 2403
intro 2404
dne 2405
mp 2003 2406 1200
subst 1907 5 1 2407 1909
= 8 1980
imp 2409 89
all 2410
imp 2411 89
mp 906 1200 1200
+ 1988 1
= 2414 1980
imp 2415 89
all 2416
imp 2417 89
+ 225 127
= 25 2419
imp 2420 89
all 2421
imp 2422 89
+ 2419 1
= 2424 5
imp 2425 89
all 2426
imp 2427 89
imp 2428 108
imp 2423 2429
spec 125 1 1200
spec 124 1185 2431
spec 2430 1655 2432
mp 1992 2433 1200
= 113 246
imp 2435 89
all 2436
imp 2437 89
= 128 127
imp 2439 89
all 2440
imp 2441 89
= 1368 225
imp 2443 89
all 2444
imp 2445 89
= 2424 826
imp 2447 89
all 2448
imp 2449 89
imp 906 2450
imp 2446 2451
= 2362 470
imp 2453 89
all 2454
imp 2455 89
+ 470 17
+ 2457 1
+ 470 5
= 2458 2459
imp 2460 89
all 2461
imp 2462 89
imp 108 2463
imp 2456 2464
all 2465
+ 361 1
= 2467 112
imp 2468 89
all 2469
imp 2470 89
+ 361 17
+ 2472 1
= 2473 135
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 2471 2478
all 2479
all 2480
spec 144 112 1200
spec 2481 112 2482
spec 2466 17 2483
spec 2452 168 2484
spec 92 112 1200
mp 2442 2485 2486
spec 102 17 1200
mp 2438 2487 2488
mp 2418 2434 2489
mp 2412 2413 2490
intro 2491
subst 2011 1 5 2408 2492
mp 1987 1200 2493
intro 2494
mp 2012 1200 1200
intro 2496
intro 2497
mp 2015 2400 2498
intro 2499
dne 2500
mp 2002 2501 1200
subst 1907 5 193 2502 1909
= 7 1980
imp 2504 89
all 2505
imp 2506 89
= 128 6
imp 2508 89
all 2509
imp 2510 89
= 1368 17
imp 2512 89
all 2513
imp 2514 89
imp 108 1372
imp 2515 2516
= 2362 17
imp 2518 89
all 2519
imp 2520 89
= 2362 5
imp 2522 89
all 2523
imp 2524 89
imp 108 2525
imp 2521 2526
all 2527
spec 125 112 1200
spec 2528 1 2529
spec 2517 193 2530
mp 906 2531 1200
spec 102 1 1200
mp 102 2532 2533
mp 2511 1200 2534
= 7 6
imp 2536 89
all 2537
imp 2538 89
= 169 168
imp 2540 89
all 2541
imp 2542 89
imp 186 186
imp 2543 2544
= 414 17
imp 2546 89
all 2547
imp 2548 89
= 414 5
imp 2550 89
all 2551
imp 2552 89
imp 108 2553
imp 2549 2554
all 2555
spec 125 193 1200
spec 2556 193 2557
spec 2545 1655 2558
= 193 193
= 6 1
imp 2561 186
spec 110 193 1200
spec 2562 193 2563
refl 193
law 2565
mp 2560 2564 2566
mp 2539 2559 2567
s 1988
+ 2569 1
= 2570 1980
imp 2571 89
all 2572
imp 2573 89
= 7 2569
imp 2575 89
all 2576
imp 2577 89
s 2419
= 169 2579
imp 2580 89
all 2581
imp 2582 89
+ 2579 1
= 2584 5
imp 2585 89
all 2586
imp 2587 89
imp 2588 186
imp 2583 2589
s 1185
spec 2556 2591 2557
spec 2590 1655 2592
spec 175 1 1200
spec 174 1185 2594
mp 1992 2595 1200
mp 2578 2593 2596
= 2591 1655
= 2569 1
imp 2599 2588
spec 110 2591 1200
spec 2600 1655 2601
+ 17 112
+ 51 2603
= 1 1980
= 1980 1
+ 112 2347
+ 127 2349
= 2608 1
+ 51 1185
+ 51 1988
= 2611 341
+ 1 127
= 128 2613
spec 15 112 1200
spec 2614 17 2615
refl 2610
law 2617
subst 2612 1185 2603 2616 2618
+ 127 341
+ 51 128
= 2620 2621
+ 225 8
+ 5 1368
= 2623 2624
all 2625
spec 34 112 1200
spec 2626 51 2627
spec 2622 17 2628
subst 2609 2610 2604 2619 2629
= 1980 128
refl 1655
law 2632
subst 2631 168 2347 2393 2633
subst 2606 2607 2604 2630 2634
subst 2605 1655 2604 2635 2633
+ 2603 51
+ 112 127
+ 2638 51
= 2639 1
+ 17 2349
spec 2289 112 2295
+ 17 2377
+ 112 2297
= 2644 113
spec 2614 51 2615
refl 2643
law 2647
subst 2645 2377 2349 2646 2648
+ 2638 1
+ 112 128
= 2650 2651
spec 2315 112 2316
spec 2652 51 2653
subst 2640 2643 2641 2649 2654
subst 2640 2641 2604 2642 2655
s 2603
= 1 2639
+ 2603 0
s 2659
+ 2638 0
s 2661
= 2662 193
add0 2603
law 2664
refl 2660
law 2666
subst 2663 2659 2603 2665 2667
addS 2603 0
law 2669
subst 2640 2660 2657 2668 2670
refl 2637
law 2672
subst 2658 2637 2657 2671 2673
= 2569 193
refl 2591
law 2676
subst 2675 1185 2603 2616 2677
subst 2599 2657 2637 2674 2678
subst 2599 2637 2604 2656 2679
subst 2599 2604 1655 2636 2680
mp 2598 2602 2681
mp 2574 2597 2682
mp 2507 2568 2683
mp 2507 2535 2684
intro 2685
subst 2011 193 5 2503 2686
mp 1987 1200 2687
intro 2688
mp 2003 2495 2689
intro 2690
dne 2691
intro 2692
mp 1992 1200 1200
intro 2694
intro 2695
mp 1994 1200 2696
intro 2697
dne 2698
mp 1992 2693 2699
intro 2700
intro 2413
intro 2702
mp 1994 1200 2703
intro 2704
dne 2705
mp 906 2701 2706
intro 2707
= 414 2062
imp 2709 89
all 2710
imp 2711 89
+ 2067 112
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 2059 2721
imp 2722 89
imp 2723 89
imp 356 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
= 8 2419
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 1372 2737
imp 2738 89
imp 2732 2739
spec 2740 1 1200
mp 1954 2741 1200
mp 1995 2708 2742
mp 1987 1200 2743
intro 2744
gen 2745
mp 1956 1975 2746
intro 2747
dne 2748
intro 2749
gen 2750
intro 2751
gen 2752
mp 1666 1917 2753
intro 2754
gen 2755
gen 2756
gen 2757
mp 1199 1617 2758
intro 2759
+ 493 1
= 2761 1095
imp 2762 89
all 2763
imp 2764 89
+ 1100 223
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 1092 2774
imp 2775 89
imp 2776 89
imp 356 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
= 169 1425
imp 2786 89
all 2787
imp 2788 89
imp 2789 1152
all 2790
all 2791
s 471
* 2793 5
s 2794
= 224 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 127
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2808 89
imp 2792 2809
imp 2810 89
imp 2811 89
imp 356 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
= 414 2795
imp 2821 89
all 2822
imp 2823 89
+ 2800 112
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 2832 89
imp 2792 2833
imp 2834 89
imp 2835 89
imp 356 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 104
imp 2820 2845
s 525
= 169 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 1225
all 2852
all 2853
s 1085
* 2855 5
s 2856
= 224 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 127
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 89
imp 2854 2871
imp 2872 89
imp 2873 89
imp 356 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
= 414 2857
imp 2883 89
all 2884
imp 2885 89
+ 2862 112
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2886 2892
imp 2893 89
imp 2894 89
imp 2854 2895
imp 2896 89
imp 2897 89
imp 356 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 104
imp 2882 2907
all 2908
spec 1858 168 1859
spec 2909 1 2910
spec 2846 6 2911
mp 1120 2912 1200
imp 572 370
imp 629 2914
all 2915
= 1050 2795
imp 2917 89
all 2918
imp 2919 89
+ 2800 246
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 2928 89
imp 2792 2929
imp 2930 89
imp 2931 89
imp 356 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2916 2940
imp 1776 2941
imp 953 1225
all 2943
all 2944
imp 2945 1029
imp 2946 89
imp 2947 89
imp 356 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 475 1225
all 2957
all 2958
imp 2959 1063
imp 2960 89
imp 2961 89
imp 356 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 373 2970
imp 2956 2971
all 2972
spec 1078 112 1200
spec 2973 17 2974
spec 2942 5 2975
mp 619 2976 1200
mp 579 2977 1200
mp 2785 2913 2978
intro 2979
mp 1122 1200 2980
= 224 1095
imp 2982 89
all 2983
imp 2984 89
+ 1100 127
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2993 89
imp 1092 2994
imp 2995 89
imp 2996 89
imp 356 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
spec 2846 5 2911
mp 1120 3006 1200
imp 2916 89
imp 3008 2844
imp 1776 3009
imp 2959 509
imp 3011 89
imp 3012 89
imp 356 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 393 3021
imp 2956 3022
all 3023
spec 1047 112 1200
spec 3024 17 3025
spec 3010 5 3026
mp 619 3027 1200
mp 581 3028 1200
mp 3005 3007 3029
intro 3030
mp 1124 2981 3031
intro 3032
intro 3033
intro 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 1133 2760 3039
intro 3040
imp 520 89
all 3042
imp 3043 89
imp 1082 3044
all 3045
imp 438 89
all 3047
imp 3048 89
ind 1082
spec 3047 0 1200
spec 653 1 1200
mp 653 3051 3052
intro 3053
mp 3049 3050 3054
imp 1120 89
all 3056
imp 3057 89
spec 3056 1 1200
imp 581 1120
imp 568 3060
imp 953 1152
all 3062
all 3063
imp 3064 1029
imp 3065 89
imp 3066 89
imp 356 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 475 1152
all 3076
all 3077
imp 3078 509
imp 3079 89
imp 3080 89
imp 356 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 633 3089
imp 3075 3090
all 3091
spec 1047 17 1200
spec 3092 5 3093
spec 3061 1 3094
mp 1040 3095 1200
mp 1043 3096 1200
mp 520 3059 3097
intro 3098
mp 3058 1200 3099
intro 3100
spec 3056 193 1200
= 1050 1095
imp 3103 89
all 3104
imp 3105 89
+ 1100 246
= 17 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
imp 3114 89
imp 1092 3115
imp 3116 89
imp 3117 89
imp 356 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 579 3126
imp 568 3127
imp 3078 1063
imp 3129 89
imp 3130 89
imp 356 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 631 3139
imp 3075 3140
all 3141
spec 1078 17 1200
spec 3142 5 3143
spec 3128 1 3144
mp 1040 3145 1200
mp 1042 3146 1200
mp 1074 3102 3147
intro 3148
mp 3058 1200 3149
intro 3150
mp 1043 3101 3151
intro 3152
dne 3153
mp 3058 1200 3154
intro 3155
gen 3156
mp 1081 1200 3157
intro 3158
dne 3159
intro 3160
gen 3161
mp 3046 3055 3162
gen 3163
mp 1084 3041 3164
intro 3165
+ 1093 1
= 3167 2795
imp 3168 89
all 3169
imp 3170 89
+ 2800 226
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
imp 2792 3180
imp 3181 89
imp 3182 89
imp 356 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 7 751
imp 3192 89
all 3193
imp 3194 89
* 1 751
+ 3196 5
= 470 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 292
imp 2789 3205
all 3206
all 3207
imp 3208 89
imp 3179 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 873 292
imp 2851 3217
all 3218
all 3219
imp 3220 89
imp 2894 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
= 525 961
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 959 3234
imp 3235 89
imp 3236 292
imp 953 3237
all 3238
all 3239
imp 3240 89
imp 949 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
all 3249
all 3250
spec 984 5 1200
spec 3251 1 3252
spec 982 246 3253
spec 3229 168 3254
+ 2793 1
= 3256 2857
imp 3257 89
all 3258
imp 3259 89
+ 2862 471
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3260 3266
imp 3267 89
imp 3268 89
imp 2854 3269
imp 3270 89
imp 3271 89
imp 356 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
s 1139
= 169 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 1276
all 3286
all 3287
+ 2855 1
s 1425
* 3290 5
s 3291
= 3289 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 1085
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 89
imp 3288 3306
imp 3307 89
imp 3308 89
imp 356 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 365 370
imp 480 3318
all 3319
imp 3320 3179
imp 3320 89
= 1390 2795
imp 3323 89
all 3324
imp 3325 89
+ 2800 225
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3322 3334
imp 3335 89
imp 3321 3336
imp 3337 89
= 112 349
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 347 3343
imp 3344 89
= 225 285
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 283 3350
imp 3351 89
= 225 384
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 382 3357
imp 3358 89
imp 1218 3359
= 225 398
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 397 3365
imp 3366 89
imp 1220 3367
imp 3368 89
imp 3360 3369
imp 3370 89
imp 3352 3371
imp 2851 3372
all 3373
all 3374
= 112 3261
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3260 3380
imp 3381 89
imp 3382 89
imp 3375 3383
imp 3384 89
imp 3385 89
imp 3345 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
spec 3315 5 1200
spec 3389 1 1200
* 51 112
s 3394
= 341 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 0
= 127 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
= 341 471
imp 3409 89
all 3410
imp 3411 89
= 341 1085
imp 3413 89
all 3414
imp 3415 89
* 51 127
s 3417
= 7 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 5
= 225 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
* 51 17
s 3432
= 7 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 5
= 112 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3431 3446
imp 3416 3447
spec 3207 0 1200
spec 3448 0 3449
spec 445 225 1200
mp 3412 3450 3451
mp 3408 3452 1200
mp 356 1200 3453
= 5 361
imp 3455 89
* 376 225
s 3457
= 375 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 6
= 470 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
+ 376 1
= 3472 1425
imp 3473 89
all 3474
imp 3475 89
= 1050 2847
imp 3477 89
all 3478
imp 3479 89
* 1049 470
s 3481
= 7 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 5
= 361 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
* 1049 127
s 3496
= 7 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 5
= 225 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3495 3510
imp 3480 3511
imp 968 3204
imp 3285 3513
all 3514
spec 3515 6 1200
spec 3512 193 3516
= 1050 6
imp 3518 89
all 3519
imp 3520 89
imp 2553 3521
spec 175 6 1200
spec 3522 361 3523
mp 1722 3524 1200
mp 3476 3517 3525
imp 1145 3471
= 7 3458
imp 3528 89
all 3529
imp 3530 89
+ 3463 5
= 470 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
imp 1147 3539
imp 3540 89
imp 3527 3541
= 414 525
imp 3543 89
all 3544
imp 3545 89
* 246 470
s 3547
= 7 3548
imp 3549 89
all 3550
imp 3551 89
* 1 3548
+ 3553 5
= 361 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3552 3559
imp 3560 89
imp 1216 577
all 3562
= 375 3482
imp 3564 89
all 3565
imp 3566 89
+ 3487 6
= 361 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 3563 3575
imp 3563 89
imp 3577 3495
imp 3578 89
imp 3576 3579
imp 3580 89
imp 3561 3581
imp 3546 3582
* 376 361
s 3584
= 375 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 6
= 476 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
imp 1269 3598
= 7 3585
imp 3600 89
all 3601
imp 3602 89
+ 3590 5
= 476 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3603 3609
imp 3610 89
imp 1271 3611
imp 3612 89
imp 3599 3613
imp 3614 89
imp 968 3615
imp 1421 3616
all 3617
spec 3618 5 1200
spec 3583 1 3619
mp 1722 3620 1200
all 3515
s 1212
= 169 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 1001
all 3628
all 3629
= 414 2847
imp 3631 89
all 3632
imp 3633 89
imp 333 3561
imp 3634 3635
imp 3630 3636
s 1263
= 169 3638
imp 3639 89
all 3640
imp 3641 89
* 168 525
s 3643
= 7 3644
imp 3645 89
all 3646
imp 3647 89
* 1 3644
+ 3649 5
= 1139 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3648 3655
imp 3656 89
imp 3657 968
imp 3642 3658
all 3659
all 3660
imp 3204 968
imp 3285 3662
imp 3661 3663
all 3664
* 168 1139
s 3666
= 7 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 5
= 1212 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
imp 3680 1000
imp 858 3681
all 3682
all 3683
imp 873 1000
imp 1008 3685
imp 3684 3686
all 3687
all 3688
* 168 1212
s 3690
= 7 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 5
= 1263 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
= 1139 866
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 864 3709
imp 3710 89
imp 3704 3711
imp 858 3712
all 3713
all 3714
= 476 914
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 912 3720
imp 3721 89
imp 3722 3657
imp 1008 3723
imp 3715 3724
all 3725
all 3726
all 3727
* 168 1263
s 3729
= 7 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 5
= 1322 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
imp 3743 873
imp 858 3744
all 3745
all 3746
imp 1015 3680
imp 1008 3748
imp 3747 3749
all 3750
all 3751
all 3752
all 3753
= 1458 993
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 991 3759
imp 3760 89
imp 3761 873
imp 858 3762
all 3763
all 3764
= 1263 866
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 864 3770
imp 3771 89
imp 1015 3772
imp 1008 3773
imp 3765 3774
all 3775
all 3776
all 3777
all 3778
all 3779
spec 1024 225 1200
spec 3780 127 3781
spec 3754 112 3782
spec 3728 17 3783
spec 3689 1085 3784
spec 3665 5 3785
spec 3637 1 3786
mp 3622 3787 1200
mp 2789 3788 1200
mp 292 3789 1200
mp 3204 3621 3790
mp 3527 1200 1200
intro 3792
intro 3793
mp 3542 3791 3794
intro 3795
dne 3796
mp 1145 3797 1200
mp 3471 3526 3798
intro 3799
mp 1146 1200 3800
spec 3512 1 3516
mp 3476 3802 3525
mp 3540 1200 1200
intro 3804
intro 3805
mp 3542 3791 3806
intro 3807
dne 3808
mp 1147 3809 1200
mp 3539 3803 3810
intro 3811
mp 1148 3801 3812
intro 3813
intro 3814
= 25 476
imp 3816 89
all 3817
imp 3818 89
imp 1715 89
imp 3820 2553
imp 121 3821
spec 210 5 1200
spec 3822 361 3823
= 414 6
imp 3825 89
all 3826
imp 3827 89
imp 3828 121
spec 685 5 1200
spec 3829 361 3830
mp 2789 3831 1200
mp 3819 3824 3832
mp 3456 3833 1200
mp 1722 3815 3834
mp 1151 1200 3835
intro 3836
imp 701 370
imp 1216 3838
all 3839
* 374 127
s 3841
= 3472 3842
imp 3843 89
all 3844
imp 3845 89
* 1 3842
+ 3847 168
= 225 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3840 3855
imp 3840 89
= 169 3842
imp 3858 89
all 3859
imp 3860 89
+ 3847 17
= 225 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 3857 3869
imp 3870 89
imp 3856 3871
imp 3872 89
subst 1907 5 361 1200 1909
imp 1143 370
imp 1216 3875
all 3876
s 2847
* 3878 127
s 3879
= 375 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 6
= 225 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3877 3893
imp 3877 89
= 7 3880
imp 3896 89
all 3897
imp 3898 89
+ 3885 5
= 225 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3895 3907
imp 3908 89
imp 3894 3909
imp 3910 89
* 1425 112
s 3912
= 7 3913
imp 3914 89
all 3915
imp 3916 89
* 1 3913
+ 3918 5
= 127 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
+ 1085 1
= 3927 3913
imp 3928 89
all 3929
imp 3930 89
+ 3918 361
= 127 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
+ 1425 1
* 2847 127
s 3941
= 3940 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 476
= 225 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
= 7 3942
imp 3956 89
all 3957
imp 3958 89
+ 3947 5
= 225 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
= 361 1
imp 3967 3968
imp 3955 3969
* 3281 225
s 3971
= 169 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 17
= 470 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
= 7 3972
imp 3986 89
all 3987
imp 3988 89
+ 3977 5
= 470 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 104
imp 3985 3998
all 3999
= 169 3548
imp 4001 89
all 4002
imp 4003 89
+ 3553 17
= 361 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4004 4010
imp 4011 89
imp 3561 104
imp 4012 4013
all 4014
all 4015
= 476 314
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 312 4021
imp 4022 89
= 476 326
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 325 4028
imp 4029 89
imp 4030 104
imp 4023 4031
all 4032
all 4033
all 4034
spec 339 112 1200
spec 4035 17 4036
spec 4016 361 4037
spec 4000 470 4038
spec 3970 1 4039
* 1425 225
s 4041
= 3927 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 361
= 470 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
= 3940 1425
imp 4056 89
all 4057
imp 4058 89
+ 2847 1
= 4060 2847
imp 4061 89
all 4062
imp 4063 89
* 2847 470
s 4065
= 7 4066
imp 4067 89
all 4068
imp 4069 89
* 1 4066
+ 4071 5
= 361 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4070 4077
imp 4078 89
imp 4079 3967
imp 4064 4080
spec 3515 361 1200
spec 4081 470 4082
spec 92 1085 1200
mp 4059 4083 4084
mp 4055 4085 1200
mp 3939 4040 4086
= 169 791
imp 4088 89
all 4089
imp 4090 89
* 1 791
+ 4092 17
= 225 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
subst 4100 5 361 1200 1200
mp 3926 4087 4101
subst 3911 470 1 4102 1200
subst 3873 361 5 3874 4103
mp 1151 1200 4104
intro 4105
mp 3456 3837 4106
intro 4107
dne 4108
intro 4109
intro 4110
gen 4111
gen 4112
mp 2792 1200 4113
mp 3179 4114 1200
intro 4115
mp 3182 3454 4116
intro 4117
mp 3185 3393 4118
intro 4119
mp 3391 3392 4120
intro 4121
intro 4122
intro 1200
mp 3321 1200 4124
mp 3320 1200 1200
intro 4126
dne 4127
intro 4128
mp 3335 4125 4129
intro 4130
mp 3338 4123 4131
intro 4132
mp 3208 1200 1200
intro 4134
intro 4135
mp 3210 1200 4136
intro 4137
dne 4138
mp 3208 4133 4139
intro 4140
mp 3179 1200 1200
intro 4142
intro 4143
mp 3210 1200 4144
intro 4145
dne 4146
mp 3179 4141 4147
intro 4148
mp 3211 4149 1200
mp 3317 1200 4150
intro 4151
gen 4152
mp 3213 1200 4153
intro 4154
dne 4155
mp 3280 1200 4156
intro 4157
gen 4158
mp 3216 3255 4159
intro 4160
dne 4161
intro 4162
mp 949 1200 1200
intro 4164
intro 4165
mp 1030 1200 4166
intro 4167
dne 4168
mp 949 4163 4169
intro 4170
mp 1028 1200 1200
intro 4172
intro 4173
mp 1030 1200 4174
intro 4175
dne 4176
mp 1028 4171 4177
intro 4178
mp 1031 1200 1200
intro 4180
intro 4181
mp 1033 1200 4182
intro 4183
dne 4184
mp 1031 4179 4185
intro 4186
mp 356 1200 1200
intro 4188
intro 4189
mp 1033 1200 4190
intro 4191
dne 4192
mp 356 4187 4193
intro 4194
mp 1034 4195 1200
mp 3191 1200 4196
intro 4197
gen 4198
mp 1036 1200 4199
intro 4200
dne 4201
mp 2785 1200 4202
intro 4203
gen 4204
mp 1039 1200 4205
intro 4206
dne 4207
intro 4208
intro 4209
gen 4210
gen 4211
gen 4212
mp 1079 3166 4213
intro 4214
imp 3334 89
imp 2792 4216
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
imp 3334 3209
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
spec 3229 17 3254
+ 471 1
= 4236 2857
imp 4237 89
all 4238
imp 4239 89
+ 2862 470
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 89
imp 2854 4249
imp 4250 89
imp 4251 89
imp 356 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 3927 3292
imp 4261 89
all 4262
imp 4263 89
+ 3297 361
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 3288 4273
imp 4274 89
imp 4275 89
imp 356 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
= 112 4241
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4240 4289
imp 4290 89
imp 4291 89
imp 3375 4292
imp 4293 89
imp 4294 89
imp 3345 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
spec 4282 5 1200
spec 4298 1 1200
mp 3334 4114 1200
intro 4303
mp 4218 3454 4304
intro 4305
mp 4221 4302 4306
intro 4307
mp 4300 4301 4308
intro 4309
intro 4310
mp 3321 1200 4129
mp 3335 4312 4124
intro 4313
mp 3338 4311 4314
intro 4315
mp 4228 1200 4136
intro 4317
dne 4318
mp 3208 4316 4319
intro 4320
mp 3334 1200 1200
intro 4322
intro 4323
mp 4228 1200 4324
intro 4325
dne 4326
mp 3334 4321 4327
intro 4328
mp 4229 4329 1200
mp 4284 1200 4330
intro 4331
gen 4332
mp 4231 1200 4333
intro 4334
dne 4335
mp 4260 1200 4336
intro 4337
gen 4338
mp 4234 4235 4339
intro 4340
dne 4341
intro 4342
mp 949 4343 4169
intro 4344
mp 1028 4345 4177
intro 4346
mp 1031 4347 4185
intro 4348
mp 356 4349 4193
intro 4350
mp 1034 4351 1200
mp 4227 1200 4352
intro 4353
gen 4354
mp 1036 1200 4355
intro 4356
dne 4357
mp 3005 1200 4358
intro 4359
gen 4360
mp 1039 1200 4361
intro 4362
dne 4363
intro 4364
intro 4365
gen 4366
gen 4367
gen 4368
mp 1048 4215 4369
intro 4370
* 246 361
s 4372
= 7 4373
imp 4374 89
all 4375
imp 4376 89
* 1 4373
+ 4378 5
= 476 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4377 4384
imp 4385 89
imp 4386 89
all 4387
imp 1000 89
all 4389
imp 4390 89
= 1139 285
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 283 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
all 4401
spec 468 470 1200
spec 4402 225 4403
spec 4391 5 4404
= 169 4373
imp 4406 89
all 4407
imp 4408 89
+ 4378 17
= 476 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
* 223 476
s 4418
= 7 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 5
= 525 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
= 169 754
imp 4433 89
all 4434
imp 4435 89
* 1 754
+ 4437 17
= 470 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
= 7 754
imp 4446 89
all 4447
imp 4448 89
+ 4437 5
= 470 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4449 4455
imp 4456 89
* 223 470
s 4458
= 169 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 17
= 361 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
= 7 4459
imp 4473 89
all 4474
imp 4475 89
+ 4464 5
= 361 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4476 4482
imp 4483 89
imp 4484 104
imp 4472 4485
* 226 361
s 4487
= 169 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 17
= 476 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
= 7 4488
imp 4502 89
all 4503
imp 4504 89
+ 4493 5
= 476 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4505 4511
imp 4512 89
imp 4513 104
imp 4501 4514
all 4515
* 246 476
s 4517
= 169 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 17
= 525 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
= 7 4518
imp 4532 89
all 4533
imp 4534 89
+ 4523 5
= 525 4536
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 104
imp 4531 4544
all 4545
all 4546
= 1139 314
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 312 4552
imp 4553 89
= 1139 326
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 325 4559
imp 4560 89
imp 4561 104
imp 4554 4562
all 4563
all 4564
all 4565
spec 339 225 1200
spec 4566 127 4567
spec 4547 17 4568
spec 4516 1 4569
spec 4486 5 4570
= 414 127
imp 4572 89
all 4573
imp 4574 89
= 224 225
imp 4576 89
all 4577
imp 4578 89
imp 4432 4484
imp 4579 4580
imp 953 3658
all 4582
spec 4583 17 1200
spec 4581 1 4584
mp 4575 4585 1200
mp 4386 4586 1200
mp 4457 4571 4587
mp 4445 4588 1200
subst 4432 1 5 4589 1200
mp 4417 1200 4590
intro 4591
gen 4592
mp 4388 4405 4593
intro 4594
dne 4595
intro 4596
intro 4597
intro 4598
gen 4599
gen 4600
gen 4601
gen 4602
gen 4603
gen 4604
gen 4605
mp 1025 4371 4606
intro 4607
imp 742 701
imp 662 4609
all 4610
+ 1373 1
= 4612 5
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4611 4617
imp 4618 89
imp 4619 89
imp 662 4620
imp 4621 89
imp 4622 89
all 4623
+ 470 112
+ 4625 1
= 4626 5
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 704 4631
imp 4632 89
imp 4633 89
imp 662 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
spec 714 113 1200
spec 4639 5 4640
imp 1000 292
imp 524 4642
all 4643
all 4644
imp 4645 89
imp 607 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 968 921
imp 953 4655
all 4656
all 4657
imp 4658 89
all 4659
= 8 225
imp 4661 89
all 4662
imp 4663 89
imp 4664 701
imp 662 4665
all 4666
imp 1000 921
imp 524 4668
all 4669
all 4670
imp 4671 89
all 4672
imp 4673 89
imp 2525 4674
imp 4667 4675
imp 662 4676
= 2467 5
imp 4678 89
all 4679
imp 4680 89
imp 3657 921
imp 858 4682
all 4683
all 4684
imp 4685 89
all 4686
imp 4687 89
imp 4681 4688
imp 704 4689
imp 662 4690
all 4691
+ 476 1
= 4693 5
imp 4694 89
all 4695
imp 4696 89
= 1212 866
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 864 4702
imp 4703 89
imp 4704 921
imp 858 4705
all 4706
all 4707
imp 4708 89
all 4709
imp 4710 89
imp 4697 4711
imp 704 4712
imp 662 4713
all 4714
all 4715
spec 934 127 1200
spec 4716 112 4717
spec 4692 17 4718
spec 4677 1 4719
mp 662 4720 1200
mp 4611 4721 1200
= 1368 1373
imp 4723 89
all 4724
imp 4725 89
= 2362 4625
imp 4727 89
all 4728
imp 4729 89
imp 4630 2525
imp 4730 4731
= 2467 17
imp 4733 89
all 4734
imp 4735 89
imp 108 4681
imp 4736 4737
all 4738
spec 125 127 1200
spec 4739 2312 4740
spec 4732 1 4741
= 2312 2312
spec 4724 5 1200
refl 2312
law 4745
mp 4743 4744 4746
intro 4747
mp 4726 4742 4748
mp 4616 4749 1200
mp 1372 4722 4750
imp 3657 292
imp 1722 4752
all 4753
all 4754
imp 4755 89
imp 1740 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
* 226 112
s 4765
= 224 4766
imp 4767 89
all 4768
imp 4769 89
* 1 4766
+ 4771 127
= 5 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
= 127 3197
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 3195 4784
imp 4785 89
= 112 3197
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 3195 4791
imp 4792 89
imp 4786 4793
imp 524 4794
all 4795
all 4796
imp 4797 89
imp 4779 4798
imp 4799 89
imp 4800 89
all 4801
imp 4664 369
imp 662 4803
all 4804
= 8 470
imp 4806 89
all 4807
imp 4808 89
imp 4809 576
imp 662 4810
all 4811
* 471 127
s 4813
= 169 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 17
= 5 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
= 225 866
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 864 4832
imp 4833 89
imp 4834 880
imp 1722 4835
all 4836
all 4837
imp 4838 89
imp 4827 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 697 4844
imp 4812 4845
imp 844 4846
imp 697 572
imp 662 4848
all 4849
= 5 4438
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4436 4855
imp 4856 89
= 470 961
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 959 4862
imp 4863 89
= 112 961
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 959 4869
imp 4870 89
imp 4864 4871
imp 858 4872
all 4873
all 4874
imp 4875 89
imp 4857 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 742 4881
imp 4850 4882
imp 738 4883
all 4884
spec 896 1 1200
spec 895 5 4886
spec 4885 112 4887
spec 4847 17 4888
mp 658 4889 1200
mp 4805 4890 1200
= 4626 17
imp 4892 89
all 4893
imp 4894 89
= 113 4625
imp 4896 89
all 4897
imp 4898 89
+ 361 127
= 128 4900
imp 4901 89
all 4902
imp 4903 89
+ 4900 1
= 4905 5
imp 4906 89
all 4907
imp 4908 89
imp 4909 906
imp 4904 4910
all 2517
spec 125 17 1200
spec 4912 1373 4913
spec 4911 5 4914
+ 17 225
= 4916 1373
spec 4897 225 1200
spec 2374 225 2375
mp 4917 4918 4919
intro 4920
mp 4899 4915 4921
mp 4895 4922 1200
mp 117 4891 4923
= 4236 1392
imp 4925 89
all 4926
imp 4927 89
+ 1397 470
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 3680 292
imp 1386 4937
all 4938
all 4939
imp 4940 89
imp 4936 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
spec 4947 1 1200
imp 1000 4793
imp 524 4951
all 4952
all 4953
imp 4954 89
imp 4779 4955
imp 4956 89
spec 4759 17 1200
mp 4779 1200 1200
= 414 476
imp 4960 89
all 4961
imp 4962 89
= 225 3554
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 3552 4968
imp 4969 89
= 127 3554
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 3552 4975
imp 4976 89
imp 4970 4977
imp 4963 4978
= 225 961
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 959 4984
imp 4985 89
imp 4864 4986
imp 1386 4987
all 4988
spec 4989 5 1200
spec 4979 1 4990
mp 524 4991 1200
* 246 525
s 4993
= 7 4994
imp 4995 89
all 4996
imp 4997 89
* 1 4994
+ 4999 5
= 1139 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4998 5005
imp 5006 89
imp 5007 4970
imp 4963 5008
imp 3680 4864
imp 1386 5010
all 5011
spec 5012 5 1200
spec 5009 1 5013
mp 524 5014 1200
mp 1000 5015 1200
mp 4786 4992 5016
intro 5017
intro 5018
gen 5019
gen 5020
mp 4954 4959 5021
intro 5022
mp 4957 4958 5023
intro 5024
mp 4761 4950 5025
intro 5026
intro 5027
mp 4797 1200 1200
intro 5029
intro 5030
mp 4799 1200 5031
intro 5032
dne 5033
mp 4797 5028 5034
intro 5035
intro 4959
intro 5037
mp 4799 1200 5038
intro 5039
dne 5040
mp 4779 5036 5041
intro 5042
mp 4800 5043 1200
mp 4949 1200 5044
intro 5045
gen 5046
mp 4802 4924 5047
intro 5048
dne 5049
mp 4764 1200 5050
intro 5051
gen 5052
mp 4660 4751 5053
intro 5054
dne 5055
intro 5056
mp 4616 1200 1200
intro 5058
intro 5059
mp 4618 1200 5060
intro 5061
dne 5062
mp 4616 5057 5063
intro 5064
mp 4611 1200 1200
intro 5066
intro 5067
mp 4618 1200 5068
intro 5069
dne 5070
mp 4611 5065 5071
intro 5072
mp 4619 1200 1200
intro 5074
intro 5075
mp 4621 1200 5076
intro 5077
dne 5078
mp 4619 5073 5079
intro 5080
mp 662 1200 1200
intro 5082
intro 5083
mp 4621 1200 5084
intro 5085
dne 5086
mp 662 5081 5087
intro 5088
mp 4622 5089 1200
mp 4654 1200 5090
intro 5091
gen 5092
mp 4624 4641 5093
intro 5094
dne 5095
gen 5096
gen 5097
gen 5098
gen 5099
mp 985 4608 5100
intro 5101
= 169 127
imp 5103 89
all 5104
imp 5105 89
imp 968 4793
imp 5106 5107
all 5108
all 5109
imp 5110 89
all 5111
imp 5112 89
imp 697 5113
all 5114
= 25 17
imp 5116 89
all 5117
imp 5118 89
spec 5114 5 1200
spec 92 5 1200
mp 5119 5120 5121
intro 5122
= 169 223
imp 5124 89
all 5125
imp 5126 89
imp 5127 5107
all 5128
all 5129
imp 5130 89
all 5131
imp 5132 89
imp 789 5133
imp 5114 5134
all 5135
= 2 17
imp 5137 89
all 5138
imp 5139 89
imp 360 922
all 5141
all 5142
imp 5143 89
all 5144
imp 5145 89
imp 5140 5146
ind 5114
= 0 285
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 283 5153
imp 5154 89
imp 3204 5155
imp 360 5156
all 5157
all 5158
spec 5144 0 1200
= 169 17
imp 5161 89
all 5162
imp 5163 89
spec 181 5 1200
= 414 0
imp 5166 89
all 5167
imp 5168 89
imp 97 2553
imp 5169 5170
= 224 17
imp 5172 89
all 5173
imp 5174 89
= 224 5
imp 5176 89
all 5177
imp 5178 89
imp 108 5179
imp 5175 5180
all 5181
spec 125 6 1200
spec 5182 0 5183
spec 5171 5 5184
mp 360 5185 1200
spec 97 5 1200
mp 5140 5186 5187
mp 5164 5165 5188
intro 5189
dne 5190
intro 5191
intro 5192
gen 5193
gen 5194
mp 5159 5160 5195
intro 5196
intro 5197
mp 5147 5148 5198
mp 697 1200 1200
= 169 226
imp 5201 89
all 5202
imp 5203 89
imp 1000 880
imp 5204 5205
all 5206
all 5207
imp 5208 89
all 5209
imp 5210 89
imp 3561 89
all 5212
imp 968 89
all 5214
imp 5215 89
= 525 285
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 283 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
all 5226
spec 468 225 1200
spec 5227 127 5228
spec 5216 5 5229
imp 3657 4871
imp 475 5231
all 5232
all 5233
imp 5234 89
all 5235
imp 5236 89
* 223 225
s 5238
= 169 5239
imp 5240 89
all 5241
imp 5242 89
* 1 5239
+ 5244 17
= 5 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5243 5250
imp 5251 89
imp 4986 4871
imp 953 5253
all 5254
all 5255
imp 5256 89
imp 5252 5257
imp 5258 89
imp 5259 89
all 5260
= 341 225
imp 5262 89
all 5263
imp 5264 89
imp 4664 629
imp 662 5266
all 5267
* 226 470
s 5269
= 169 5270
imp 5271 89
all 5272
imp 5273 89
* 1 5270
+ 5275 17
= 5 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5274 5281
imp 5282 89
= 470 993
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 991 5288
imp 5289 89
= 112 993
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 991 5295
imp 5296 89
imp 5290 5297
imp 524 5298
all 5299
all 5300
imp 5301 89
imp 5283 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 4664 5307
imp 5268 5308
imp 5265 5309
= 341 470
imp 5311 89
all 5312
imp 5313 89
imp 697 365
imp 662 5315
all 5316
= 5 4410
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 4409 5322
imp 5323 89
= 361 3650
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 3648 5329
imp 5330 89
= 112 3650
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 3648 5336
imp 5337 89
imp 5331 5338
imp 858 5339
all 5340
all 5341
imp 5342 89
imp 5324 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 4809 5348
imp 5317 5349
imp 5314 5350
all 5351
= 476 866
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 864 5357
imp 5358 89
imp 5359 880
imp 858 5360
all 5361
all 5362
imp 5363 89
imp 854 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 697 5369
imp 847 5370
imp 844 5371
all 5372
all 5373
spec 896 5 1200
spec 5374 112 5375
spec 5352 17 5376
spec 5310 1 5377
mp 738 5378 1200
= 8 361
imp 5380 89
all 5381
imp 5382 89
imp 5383 629
imp 662 5384
spec 5385 1 1200
mp 662 5386 1200
= 128 470
imp 5388 89
all 5389
imp 5390 89
= 25 225
imp 5392 89
all 5393
imp 5394 89
imp 1372 108
imp 5395 5396
spec 124 112 2431
spec 5397 225 5398
mp 742 5399 1200
mp 5391 5400 1200
mp 4809 5387 5401
intro 5402
intro 5403
gen 5404
mp 745 5379 5405
= 2467 127
imp 5407 89
all 5408
imp 5409 89
imp 4697 108
imp 3819 5411
spec 124 470 2431
spec 5412 112 5413
* 223 361
s 5415
= 7 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 5
= 476 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
= 8 476
imp 5430 89
all 5431
imp 5432 89
imp 5429 5433
= 8 525
imp 5435 89
all 5436
imp 5437 89
imp 1000 5438
all 5439
= 8 1139
imp 5441 89
all 5442
imp 5443 89
imp 4398 5444
all 5445
all 5446
spec 901 470 1200
spec 5447 225 5448
spec 5440 17 5449
spec 5434 1 5450
mp 3561 5451 1200
mp 5383 5414 5452
mp 5410 5453 1200
mp 742 5406 5454
imp 3680 5297
imp 1089 5456
all 5457
all 5458
imp 5459 89
all 5460
imp 5461 89
spec 5460 1 1200
= 5 225
imp 5464 89
= 414 361
imp 5466 89
all 5467
imp 5468 89
= 470 4536
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 4535 5474
imp 5475 89
= 127 4536
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 4535 5481
imp 5482 89
imp 5476 5483
imp 5469 5484
= 225 3650
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 3648 5490
imp 5491 89
imp 5331 5492
imp 1722 5493
all 5494
spec 5495 5 1200
spec 5485 1 5496
mp 953 5497 1200
* 246 1139
s 5499
= 7 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 5
= 1212 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
imp 5513 5476
imp 5469 5514
imp 3704 5331
imp 1722 5516
all 5517
spec 5518 5 1200
spec 5515 1 5519
mp 953 5520 1200
mp 3657 5521 1200
mp 4986 5498 5522
intro 5523
= 25 470
imp 5525 89
all 5526
imp 5527 89
spec 3822 225 3823
spec 3829 225 3830
mp 475 5530 1200
mp 5528 5529 5531
mp 5465 5532 1200
mp 953 5524 5533
mp 4871 1200 5534
intro 5535
* 6 476
s 5537
= 169 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 17
= 127 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
subst 1907 5 225 1200 1909
* 471 525
s 5553
= 7 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 5
= 1139 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
* 1085 476
s 5568
= 7 5569
imp 5570 89
all 5571
imp 5572 89
* 1 5569
+ 5574 5
= 127 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5573 5580
imp 5581 89
= 224 5554
imp 5583 89
all 5584
imp 5585 89
+ 5559 127
= 1139 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5586 5592
imp 5593 89
* 1085 1139
s 5595
= 1390 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 225
= 1212 5602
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
= 1212 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
= 127 1
imp 5621 5622
imp 5609 5623
* 1425 1212
s 5625
= 169 5626
imp 5627 89
all 5628
imp 5629 89
* 1 5626
+ 5631 17
= 1263 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
imp 5630 5637
imp 5638 89
= 7 5626
imp 5640 89
all 5641
imp 5642 89
+ 5631 5
= 1263 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5643 5649
imp 5650 89
imp 5651 104
imp 5639 5652
all 5653
* 246 1263
s 5655
= 169 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 17
= 1322 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
= 7 5656
imp 5670 89
all 5671
imp 5672 89
+ 5661 5
= 1322 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 104
imp 5669 5682
all 5683
all 5684
= 1458 314
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 312 5690
imp 5691 89
= 1458 326
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 325 5697
imp 5698 89
imp 5699 104
imp 5692 5700
all 5701
all 5702
all 5703
spec 339 525 1200
spec 5704 476 5705
spec 5685 225 5706
spec 5654 112 5707
spec 5624 1 5708
mp 5594 5709 1200
mp 5567 5710 1200
subst 5582 112 1 5711 1200
intro 5712
* 6 1139
s 5714
= 169 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 17
= 1212 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
= 1 470
refl 225
law 5730
subst 5729 225 5 5552 5731
subst 5728 5 225 5732 1200
mp 5567 5713 5733
subst 5551 225 5 5552 5734
mp 4871 1200 5735
intro 5736
mp 5465 5536 5737
intro 5738
dne 5739
intro 5740
intro 5741
gen 5742
gen 5743
mp 5234 5463 5744
intro 5745
intro 5746
mp 5256 1200 1200
intro 5748
intro 5749
mp 5258 1200 5750
intro 5751
dne 5752
mp 5256 5747 5753
intro 5754
mp 5252 1200 1200
intro 5756
intro 5757
mp 5258 1200 5758
intro 5759
dne 5760
mp 5252 5755 5761
intro 5762
mp 5259 5763 1200
mp 5462 1200 5764
intro 5765
gen 5766
mp 5261 5455 5767
intro 5768
dne 5769
mp 5237 1200 5770
intro 5771
gen 5772
mp 5213 5230 5773
intro 5774
dne 5775
mp 5211 1200 5776
intro 5777
gen 5778
mp 5112 5200 5779
intro 5780
dne 5781
intro 5782
= 25 168
imp 5784 89
all 5785
imp 5786 89
imp 186 108
imp 5787 5788
spec 124 193 2431
spec 5789 17 5790
mp 102 5791 2533
mp 789 5792 1200
mp 697 5783 5793
intro 5794
intro 5795
gen 5796
mp 5136 5199 5797
mp 5115 5123 5798
intro 5799
intro 5800
intro 5801
gen 5802
gen 5803
gen 5804
gen 5805
mp 935 5102 5806
intro 5807
mp 289 1200 1200
intro 5809
intro 5810
mp 291 1200 5811
intro 5812
dne 5813
+ 5 284
= 5815 127
spec 5393 284 1200
* 5 308
+ 17 5818
= 5819 1
= 1 225
refl 127
law 5822
subst 5821 127 285 1200 5823
= 25 42
spec 15 5 1200
spec 5825 284 5826
subst 5820 285 127 5824 5827
mp 5816 5817 5828
intro 5829
mp 5395 1200 5830
intro 5831
gen 5832
mp 288 5814 5833
intro 5834
dne 5835
intro 5836
gen 5837
gen 5838
gen 5839
gen 5840
mp 902 5808 5841
intro 5842
= 7 127
imp 5844 89
all 5845
imp 5846 89
* 6 225
s 5848
* 5849 1
* 5239 17
s 5851
= 5850 5852
imp 5853 89
all 5854
imp 5855 89
imp 5847 5856
all 5857
imp 5858 89
all 5859
imp 204 572
imp 662 5861
all 5862
* 6 470
s 5864
* 5865 1
* 3548 17
s 5867
= 5866 5868
imp 5869 89
all 5870
imp 5871 89
imp 789 5872
all 5873
imp 5874 89
all 5875
imp 5876 89
imp 5863 5877
imp 738 5878
spec 806 17 1200
spec 5879 5 5880
mp 844 5881 1200
mp 847 5882 1200
= 414 5239
imp 5884 89
all 5885
imp 5886 89
+ 5244 112
= 5 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
imp 968 4871
imp 953 5896
all 5897
all 5898
imp 5899 89
imp 5895 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
* 308 5
s 5906
* 307 225
+ 5908 17
* 5907 5909
+ 225 5910
= 5911 314
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 312 5916
imp 5917 89
* 5270 112
s 5919
* 5269 361
+ 5921 127
* 5920 5922
+ 361 5923
= 5924 866
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 864 5929
imp 5930 89
imp 873 5931
imp 858 5932
all 5933
all 5934
imp 5935 89
imp 5918 5936
imp 5937 89
s 293
* 278 127
+ 5940 5
* 5939 5941
+ 127 5942
spec 5903 5943 1200
= 25 307
imp 5945 89
all 5946
imp 5947 89
imp 121 3828
spec 175 5 1200
spec 5949 278 5950
= 128 307
imp 5952 89
all 5953
imp 5954 89
= 25 127
imp 5956 89
all 5957
imp 5958 89
= 113 225
imp 5960 89
all 5961
imp 5962 89
imp 1372 121
imp 5963 5964
imp 108 906
imp 1979 5966
all 5967
spec 125 5 1200
spec 5968 112 5969
spec 5965 278 5970
mp 5959 5971 1200
+ 3417 1
= 5973 307
imp 5974 89
all 5975
imp 5976 89
= 128 3417
imp 5978 89
all 5979
imp 5980 89
* 51 225
= 1368 5982
imp 5983 89
all 5984
imp 5985 89
+ 5982 1
= 5987 5
imp 5988 89
all 5989
imp 5990 89
imp 5991 1372
imp 5986 5992
spec 2528 3394 2529
spec 5993 278 5994
= 112 3394
imp 5622 1372
spec 110 112 1200
spec 5997 3394 5998
= 1 3417
spec 56 112 1200
refl 3394
law 6002
subst 6000 3394 112 6001 6003
mp 5996 5999 6004
mp 5981 5995 6005
= 341 246
imp 6007 89
all 6008
imp 6009 89
= 341 223
imp 6011 89
all 6012
imp 6013 89
= 5987 231
imp 6015 89
all 6016
imp 6017 89
imp 1372 6018
imp 6014 6019
= 341 226
imp 6021 89
all 6022
imp 6023 89
+ 3432 1
= 6025 542
imp 6026 89
all 6027
imp 6028 89
imp 108 6029
imp 6024 6030
all 6031
= 6025 148
imp 6033 89
all 6034
imp 6035 89
imp 108 6036
imp 844 6037
all 6038
all 6039
spec 157 51 1200
spec 6040 168 6041
spec 6032 112 6042
spec 6020 112 6043
spec 445 17 1200
mp 6010 6044 6045
mp 2442 6046 2486
mp 5977 6006 6047
mp 5955 5972 6048
mp 5948 5951 6049
mp 312 1200 6050
* 1 5941
+ 6052 127
* 6053 279
+ 6054 5
= 5943 6055
spec 5913 6053 1200
s 821
* 6058 5909
+ 225 6059
* 1 5909
+ 6061 225
* 6062 308
+ 6063 17
= 6060 6064
* 5239 1
s 6066
* 5238 470
+ 6068 5
* 6067 6069
+ 470 6070
* 1 6069
+ 6072 470
* 6073 5239
+ 6074 5
= 6071 6075
all 6076
* 5270 1
s 6078
* 5269 17
+ 6080 5
* 6079 6081
+ 17 6082
* 1 6081
+ 6084 17
* 6085 5270
+ 6086 5
= 6083 6087
all 6088
all 6089
spec 819 278 1200
spec 6090 127 6091
spec 6077 5 6092
spec 6065 1 6093
mp 6056 6057 6094
intro 6095
mp 5915 6051 6096
intro 6097
mp 5918 1200 6098
* 860 1
= 6100 5923
imp 6101 89
all 6102
imp 6103 89
* 4373 1
= 6105 5
imp 6106 89
all 6107
imp 6108 89
+ 476 5
= 6110 4410
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 4409 6115
imp 6116 89
imp 6109 6117
imp 4417 6118
+ 6068 112
* 5852 6120
= 169 4419
imp 6122 89
all 6123
imp 6124 89
+ 4424 17
= 525 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6125 6131
imp 6132 89
* 4419 1
= 6134 5
imp 6135 89
all 6136
imp 6137 89
+ 525 5
= 6139 6126
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6125 6144
imp 6145 89
imp 6138 6146
imp 6133 6147
all 6148
= 169 4994
imp 6150 89
all 6151
imp 6152 89
+ 4999 17
= 1139 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
* 4994 1
= 6162 5
imp 6163 89
all 6164
imp 6165 89
+ 1139 5
= 6167 6154
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6153 6172
imp 6173 89
imp 6166 6174
imp 6161 6175
all 6176
all 6177
= 1212 314
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 312 6183
imp 6184 89
+ 1212 5
= 6186 314
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 312 6191
imp 6192 89
imp 825 6193
imp 6185 6194
all 6195
all 6196
all 6197
spec 839 470 1200
spec 6198 225 6199
spec 6178 5 6200
spec 6149 1 6201
spec 6119 6121 6202
mp 873 6203 1200
= 6100 5920
imp 6205 89
all 6206
imp 6207 89
* 471 361
s 6209
* 6210 127
s 6211
= 6105 6212
imp 6213 89
all 6214
imp 6215 89
* 6212 5
= 6105 6217
imp 6218 89
all 6219
imp 6220 89
imp 6216 6221
= 6134 17
imp 6223 89
all 6224
imp 6225 89
= 6134 69
imp 6227 89
all 6228
imp 6229 89
imp 6226 6230
all 6231
spec 682 5849 1200
spec 6232 5852 6233
spec 6222 6120 6234
= 7 470
imp 6236 89
all 6237
imp 6238 89
* 6 361
s 6240
* 6241 1
= 6242 6212
imp 6243 89
all 6244
imp 6245 89
imp 6239 6246
spec 6247 5 1200
mp 858 6248 1200
mp 6208 6235 6249
mp 6104 6204 6250
intro 6251
intro 6252
gen 6253
gen 6254
mp 5935 6099 6255
intro 6256
mp 5938 5944 6257
intro 6258
mp 5905 1200 6259
intro 6260
gen 6261
mp 5860 5883 6262
intro 6263
dne 6264
intro 6265
intro 6266
intro 6267
gen 6268
gen 6269
gen 6270
gen 6271
mp 897 5843 6272
intro 6273
mp 312 1200 1200
intro 6275
intro 6276
mp 320 1200 6277
intro 6278
dne 6279
mp 312 1200 6280
mp 318 1200 1200
intro 6282
intro 6283
mp 320 1200 6284
intro 6285
dne 6286
= 2457 5888
imp 6288 89
all 6289
imp 6290 89
= 6066 17
imp 6292 89
all 6293
+ 5275 127
= 1229 6295
imp 6296 89
all 6297
imp 6298 89
* 8 5239
+ 6300 112
= 2457 6301
spec 6297 8 1200
* 18 5270
+ 6304 127
= 2373 6305
* 5 5239
+ 6307 112
= 1 361
refl 470
law 6310
subst 6309 470 6308 1200 6311
* 17 5270
+ 6313 127
+ 6314 1
= 6315 6305
= 1 112
* 5270 5
= 1 6318
refl 6066
law 6320
subst 6319 6066 17 1200 6321
refl 17
law 6323
subst 6317 17 6066 6322 6324
+ 6314 6318
= 6326 1
* 127 225
* 1 6328
* 1 225
* 5 6328
* 5 225
+ 6332 112
+ 6331 6333
+ 5 6334
+ 6330 6335
+ 6329 6336
+ 1 6337
= 1 6305
= 6305 1
+ 6331 6332
+ 5 6341
+ 6330 6342
+ 6329 6343
+ 1 6344
+ 6345 112
* 225 470
* 5 6347
* 5 470
* 17 6347
* 17 470
+ 6350 6351
+ 17 6352
+ 6349 6353
+ 6348 6354
+ 5 6355
+ 6356 127
= 6357 1
+ 6344 112
+ 1 6359
+ 6355 127
+ 5 6361
= 6362 8
= 6361 1
+ 6343 112
+ 6329 6365
+ 6354 127
+ 6348 6367
+ 6348 1
= 6368 6369
= 6367 1
+ 6342 112
+ 6330 6372
+ 6353 127
+ 6349 6374
+ 6349 1
= 6375 6376
= 6374 1
+ 6341 112
+ 5 6379
+ 6352 127
+ 17 6381
= 6382 25
+ 6352 1
+ 6351 1
+ 6350 6385
= 6384 6386
* 470 361
* 112 6388
+ 6389 5
+ 6390 1
+ 6389 8
= 6391 6392
all 6393
spec 23 6331 1200
spec 6394 6332 6395
spec 6387 112 6396
refl 6380
law 6398
subst 6383 6379 6334 6397 6399
+ 6353 1
+ 17 6384
= 6401 6402
+ 112 8
= 159 6404
all 6405
spec 23 5 1200
spec 6406 6341 6407
spec 6403 112 6408
subst 6378 6380 6335 6400 6409
refl 6373
law 6411
subst 6377 6372 6335 6410 6412
+ 6354 1
+ 6349 6401
= 6414 6415
* 17 361
+ 6417 5
+ 6418 1
+ 6417 8
= 6419 6420
all 6421
spec 23 6330 1200
spec 6422 6342 6423
spec 6416 112 6424
subst 6371 6373 6336 6413 6425
refl 6366
law 6427
subst 6370 6365 6336 6426 6428
+ 6355 1
+ 6348 6414
= 6430 6431
* 17 6388
+ 6433 5
+ 6434 1
+ 6433 8
= 6435 6436
all 6437
spec 23 6329 1200
spec 6438 6343 6439
spec 6432 112 6440
subst 6364 6366 6337 6429 6441
refl 6360
law 6443
subst 6363 6359 6337 6442 6444
+ 6356 1
+ 5 6430
= 6446 6447
spec 23 1 1200
spec 22 6344 6449
spec 6448 112 6450
subst 6358 6360 6338 6445 6451
= 6305 2613
= 6304 1
+ 6328 225
+ 51 6455
* 13 6456
+ 5 17
+ 6347 470
+ 51 6459
* 6458 6460
= 6461 1
+ 6329 6330
+ 1 6463
+ 6464 6342
+ 6348 6349
+ 5 6466
+ 6467 6353
= 6468 1
+ 6463 6342
+ 1 6470
+ 6466 6353
+ 5 6472
= 6473 8
+ 6466 1
+ 6348 6376
= 6475 6476
spec 6438 6330 6439
spec 6477 6342 6478
refl 6471
law 6480
subst 6474 6470 6344 6479 6481
+ 6467 1
+ 5 6475
= 6483 6484
spec 22 6463 6449
spec 6485 6342 6486
subst 6469 6471 6345 6482 6487
* 1 6456
* 5 6456
+ 6489 6490
* 5 6460
* 17 6460
+ 6492 6493
= 6494 1
+ 6464 6490
+ 6467 6493
= 6497 6483
= 6493 1
* 5 51
* 5 6455
+ 6500 6501
* 17 51
* 17 6459
+ 6503 6504
= 6505 1
+ 5 6501
+ 17 6504
= 6508 25
+ 6347 1
* 17 6510
+ 6350 70
= 6511 6512
* 112 8
+ 148 671
= 6514 6515
all 6516
spec 74 5 1200
spec 6517 6328 6518
spec 6513 225 6519
refl 6507
law 6521
subst 6509 6501 6341 6520 6522
+ 1 6504
= 6505 6524
spec 53 5 1200
refl 6502
law 6527
subst 6525 6500 5 6526 6528
subst 6506 6507 6342 6523 6529
* 17 341
+ 6503 70
= 6531 6532
spec 6517 51 6518
spec 6533 6455 6534
subst 6499 6502 6342 6530 6535
refl 6496
law 6537
subst 6498 6490 6342 6536 6538
+ 1 6493
= 6494 6540
= 6492 1
* 1 6455
+ 52 6543
* 5 6459
+ 6500 6545
= 6546 1
+ 1 6543
+ 5 6545
= 6549 8
* 5 6510
+ 6348 59
= 6551 6552
spec 74 1 1200
spec 73 6328 6554
spec 6553 225 6555
refl 6548
law 6557
subst 6550 6543 6463 6556 6558
+ 1 6545
= 6546 6560
spec 53 1 1200
refl 6544
law 6563
subst 6561 52 1 6562 6564
subst 6547 6548 6464 6559 6565
* 5 341
+ 6500 59
= 6567 6568
spec 73 51 6554
spec 6569 6455 6570
subst 6542 6544 6464 6566 6571
refl 6491
law 6573
subst 6541 6489 6464 6572 6574
subst 6495 6496 6465 6539 6575
* 6458 1
+ 59 70
= 6577 6578
spec 80 1 1200
spec 79 5 6580
spec 6579 6456 6581
subst 6462 6491 6465 6576 6582
subst 6462 6465 6345 6488 6583
* 13 5239
* 6458 5270
= 6586 6577
= 5270 1
+ 6455 51
+ 6459 51
= 6590 1
+ 51 225
+ 6328 6592
+ 6347 341
+ 51 6510
= 6594 6595
+ 6388 8
+ 6388 1
+ 5 6598
= 6597 6599
all 6600
spec 34 6328 1200
spec 6601 51 6602
spec 6596 225 6603
+ 6328 2299
+ 470 51
+ 6347 6606
= 6607 6510
+ 1 470
= 2362 6609
spec 15 225 1200
spec 6610 51 6611
refl 6605
law 6613
subst 6608 2299 6592 6612 6614
+ 6459 1
+ 6347 2362
= 6616 6617
+ 6388 5
+ 6619 1
= 6620 6597
all 6621
spec 23 6328 1200
spec 6622 225 6623
spec 6618 51 6624
subst 6591 6605 6593 6615 6625
subst 6591 6593 6456 6604 6626
s 6455
= 1 6590
+ 6455 0
s 6630
+ 6459 0
s 6632
= 6633 193
add0 6455
law 6635
refl 6631
law 6637
subst 6634 6630 6455 6636 6638
addS 6455 0
law 6640
subst 6591 6631 6628 6639 6641
refl 6589
law 6643
subst 6629 6589 6628 6642 6644
= 5270 193
= 5269 1
* 2285 225
* 6592 470
= 6649 1
+ 225 6328
spec 6610 6328 6611
+ 5982 6328
* 51 470
+ 6654 6347
+ 1 6347
= 6655 6656
spec 56 225 1200
refl 6653
law 6659
subst 6657 5982 225 6658 6660
* 6592 1
* 225 1
+ 55 6663
= 6662 6664
+ 51 5
* 6666 1
+ 55 59
= 6667 6668
all 6669
spec 80 51 1200
spec 6670 127 6671
spec 6665 225 6672
subst 6650 6653 6651 6661 6673
subst 6650 6651 6455 6652 6674
* 1 470
= 5269 6676
= 226 1
= 1 2299
= 2299 1
+ 127 0
s 6681
= 1676 193
add0 127
law 6684
refl 6682
law 6686
subst 6683 6681 127 6685 6687
addS 127 0
law 6689
subst 6680 6682 223 6688 6690
refl 2297
law 6692
subst 6679 2297 223 6691 6693
subst 6678 2297 2285 2305 6694
refl 5238
law 6696
subst 6677 223 2285 6695 6697
subst 6647 6648 6455 6675 6698
refl 5239
law 6700
subst 6646 5238 6455 6699 6701
subst 6588 6628 6589 6645 6702
subst 6588 6589 6456 6627 6703
refl 6585
law 6705
subst 6587 5239 6456 6704 6706
= 6304 5275
spec 5825 1 5826
refl 6300
law 6710
subst 6708 8 13 6709 6711
subst 6454 6585 6457 6707 6712
subst 6454 6457 6345 6584 6713
refl 6301
law 6715
subst 6453 6300 6345 6714 6716
subst 6340 6346 6338 6452 6717
subst 6339 6301 6338 6718 6716
+ 6335 6464
+ 6351 127
+ 6350 6721
+ 17 6722
+ 6723 6467
= 6724 1
+ 6330 6334
+ 6329 6726
+ 1 6727
+ 5 6728
+ 6349 6722
+ 6348 6730
+ 5 6731
+ 17 6732
= 6733 1
+ 5 6727
+ 1 6735
+ 17 6731
+ 5 6737
= 6738 8
= 6737 1
+ 5 6726
+ 6329 6741
+ 17 6730
+ 6348 6743
= 6744 6369
+ 17 6376
+ 6349 25
= 6746 6747
+ 5 113
= 6404 6749
all 6750
spec 34 5 1200
spec 6751 6330 6752
spec 6748 6334 6753
refl 6742
law 6755
subst 6745 6741 6336 6754 6756
+ 17 6369
+ 6348 25
= 6758 6759
spec 6751 6329 6752
spec 6760 6726 6761
subst 6740 6742 6337 6757 6762
refl 6736
law 6764
subst 6739 6735 6337 6763 6765
spec 6751 1 6752
spec 32 6727 6767
subst 6734 6736 6338 6766 6768
+ 6334 6464
+ 5 6770
+ 6722 6467
+ 17 6772
= 6773 25
= 6772 1
+ 6330 6333
+ 6329 6776
+ 1 6777
+ 6331 6778
+ 6349 6721
+ 6348 6780
+ 5 6781
+ 6350 6782
= 6783 1
+ 6331 6777
+ 1 6785
+ 6350 6781
+ 5 6787
= 6788 8
= 6787 1
+ 6331 6776
+ 6329 6791
+ 6350 6780
+ 6348 6793
= 6794 6369
+ 6350 6376
+ 6350 1
+ 6349 6797
= 6796 6798
+ 6389 1
+ 5 6800
= 6392 6801
all 6802
spec 34 6331 1200
spec 6803 6330 6804
spec 6799 6333 6805
refl 6792
law 6807
subst 6795 6791 6726 6806 6808
+ 6350 6369
+ 6348 6797
= 6810 6811
spec 6803 6329 6804
spec 6812 6776 6813
subst 6790 6792 6727 6809 6814
refl 6786
law 6816
subst 6789 6785 6727 6815 6817
+ 6350 8
+ 5 6797
= 6819 6820
spec 6803 1 6804
spec 6821 6777 6822
subst 6784 6786 6728 6818 6823
+ 6333 6464
+ 6331 6825
+ 6721 6467
+ 6350 6827
= 6828 6797
= 6827 1
+ 6330 112
+ 6329 6831
+ 1 6832
+ 6332 6833
+ 6349 127
+ 6348 6835
+ 5 6836
+ 6351 6837
= 6838 1
+ 6332 6832
+ 1 6840
+ 6351 6836
+ 5 6842
= 6843 8
= 6842 1
+ 6332 6831
+ 6329 6846
+ 6351 6835
+ 6348 6848
= 6849 6369
+ 6351 6376
+ 6349 6385
= 6851 6852
* 112 361
+ 6854 8
+ 6854 1
+ 5 6856
= 6855 6857
all 6858
spec 34 6332 1200
spec 6859 6330 6860
spec 6853 112 6861
refl 6847
law 6863
subst 6850 6846 6776 6862 6864
+ 6351 6369
+ 6348 6385
= 6866 6867
spec 6859 6329 6860
spec 6868 6831 6869
subst 6845 6847 6777 6865 6870
refl 6841
law 6872
subst 6844 6840 6777 6871 6873
+ 6351 8
+ 5 6385
= 6875 6876
spec 6859 1 6860
spec 6877 6832 6878
subst 6839 6841 6778 6874 6879
+ 112 6464
+ 6332 6881
+ 127 6467
+ 6351 6883
= 6884 6385
= 6883 1
+ 112 6463
+ 1 6887
+ 127 6466
+ 5 6889
= 6890 8
= 6889 1
+ 112 6330
+ 6329 6893
+ 127 6349
+ 6348 6895
= 6896 6369
spec 2614 6330 2615
refl 6894
law 6899
subst 6897 6893 6831 6898 6900
+ 127 6369
+ 6348 128
= 6902 6903
spec 2626 6329 2627
spec 6904 6330 6905
subst 6892 6894 6832 6901 6906
refl 6888
law 6908
subst 6891 6887 6832 6907 6909
spec 2626 1 2627
spec 2292 6463 6911
subst 6886 6888 6833 6910 6912
refl 6882
law 6914
subst 6885 6881 6833 6913 6915
+ 6721 1
+ 6351 128
= 6917 6918
+ 6854 5
+ 6920 1
= 6921 6855
all 6922
spec 23 6332 1200
spec 6923 112 6924
spec 6919 6464 6925
subst 6830 6882 6834 6916 6926
subst 6830 6834 6778 6880 6927
refl 6826
law 6929
subst 6829 6825 6778 6928 6930
+ 6722 1
+ 6350 6917
= 6932 6933
spec 6394 6333 6395
spec 6934 6464 6935
subst 6775 6826 6779 6931 6936
subst 6775 6779 6728 6824 6937
refl 6771
law 6939
subst 6774 6770 6728 6938 6940
+ 6723 1
+ 17 6932
= 6942 6943
spec 6406 6334 6407
spec 6944 6464 6945
subst 6725 6771 6729 6941 6946
subst 6725 6729 6338 6769 6947
+ 6335 6066
+ 6723 6318
= 6950 6942
= 6318 1
* 6456 1
* 6460 5
= 6954 1
* 6455 1
+ 55 6956
* 6459 5
+ 342 6958
= 6959 1
+ 1 6956
+ 5 6958
= 6962 8
= 6958 1
* 6328 1
+ 6965 6663
* 6347 5
* 470 5
+ 6967 6968
= 6969 1
+ 6329 6663
+ 6348 6968
= 6972 6369
* 470 1
= 6974 6676
spec 66 225 1200
spec 6975 1 6976
refl 6971
law 6978
subst 6973 6663 6330 6977 6979
+ 1 6968
= 6969 6981
= 6967 1
* 127 6330
* 225 6349
= 6985 1
* 1 127
* 6987 225
* 6332 1
* 5 6663
= 6989 6990
spec 86 1 1200
spec 85 127 6992
spec 6991 225 6993
* 127 1
* 6995 225
* 225 5
* 6997 470
= 6998 6676
= 6663 6330
spec 66 127 1200
spec 7000 1 7001
refl 6996
law 7003
subst 6999 6995 6987 7002 7004
= 1 6998
* 6997 1
* 225 59
= 7007 7008
* 6968 1
* 470 59
= 7010 7011
all 7012
spec 86 127 1200
spec 7013 1 7014
spec 7009 225 7015
subst 7006 6996 6984 7016 7004
subst 6986 6996 6988 7005 7017
subst 6986 6988 6329 6994 7018
* 127 6663
* 225 6968
= 7021 6663
refl 7020
law 7023
subst 7022 6663 6330 6977 7024
* 6347 1
* 225 6974
= 7026 7027
spec 7013 225 7014
spec 7028 1 7029
subst 6983 7020 6984 7025 7030
subst 6983 6984 6329 7019 7031
refl 6966
law 7033
subst 6982 6965 6329 7032 7034
subst 6970 6971 6463 6980 7035
* 6459 1
+ 7026 6974
= 7037 7038
* 6619 1
* 6388 1
+ 7041 59
= 7040 7042
all 7043
spec 80 6328 1200
spec 7044 225 7045
spec 7039 1 7046
subst 6964 6966 6463 7036 7047
refl 6961
law 7049
subst 6963 6956 6463 7048 7050
+ 1 6958
= 6959 7052
spec 56 1 1200
refl 6957
law 7055
subst 7053 55 1 7054 7056
subst 6960 6961 6464 7051 7057
* 6460 1
+ 55 7037
= 7059 7060
spec 6670 6455 6671
spec 7061 1 7062
subst 6955 6957 6464 7058 7063
= 6318 64
subst 7065 5239 6456 6704 6321
subst 6952 6953 6464 7064 7066
refl 6949
law 7068
subst 6951 6066 6464 7067 7069
+ 1 6318
= 6326 7071
= 6314 1
= 6314 2613
= 6313 1
= 6313 70
refl 6307
law 7077
subst 7076 5239 6456 6704 7078
subst 7075 6490 6342 6536 7079
refl 6308
law 7081
subst 7074 6307 6342 7080 7082
subst 7073 6372 6335 6410 7083
+ 6308 6066
refl 7085
law 7086
subst 7072 6308 6335 7084 7087
subst 6327 6949 6720 7070 7088
subst 6327 6720 6338 6948 7089
subst 6327 6338 6301 6719 7090
subst 6316 6066 17 6325 7091
subst 6306 6308 470 6312 7092
mp 6302 6303 7093
intro 7094
mp 6299 1200 7095
intro 7096
gen 7097
mp 6294 1200 7098
intro 7099
dne 7100
mp 6291 1200 7101
intro 7102
gen 7103
mp 317 6287 7104
intro 7105
dne 7106
mp 830 6281 7107
intro 7108
intro 7109
intro 7110
gen 7111
gen 7112
gen 7113
gen 7114
gen 7115
mp 840 6274 7116
intro 7117
* 127 112
+ 7119 17
* 936 7120
+ 112 7121
= 7122 1
* 5 112
* 1 7124
* 17 112
* 1 7126
* 112 112
* 17 7128
* 1 7129
+ 17 7126
+ 5 7131
+ 7130 7132
+ 7127 7133
+ 7125 7134
+ 64 7135
* 5 7120
+ 7137 112
* 7138 223
+ 7139 17
= 1 7140
= 7140 1
+ 7130 7131
+ 7127 7143
+ 7125 7144
+ 64 7145
+ 7146 5
* 5 17
* 17 127
* 5 7149
* 112 127
* 5 7151
* 127 127
* 112 7153
* 5 7154
+ 112 7151
+ 7155 7156
+ 7152 7157
+ 7150 7158
+ 7148 7159
+ 7160 17
= 7161 1
+ 7145 5
+ 64 7163
+ 7159 17
+ 7148 7165
+ 7148 1
= 7166 7167
= 7165 1
+ 7144 5
+ 7125 7170
+ 7158 17
+ 7150 7172
+ 7150 1
= 7173 7174
= 7172 1
+ 7143 5
+ 7127 7177
+ 7157 17
+ 7152 7179
+ 7152 1
= 7180 7181
= 7179 1
+ 7131 5
+ 7130 7184
+ 7156 17
+ 7155 7186
+ 7155 1
= 7187 7188
= 7186 1
+ 5 7126
+ 17 7191
+ 112 25
+ 17 113
= 7193 7194
spec 2293 5 2294
spec 7195 7126 7196
+ 7126 5
+ 17 7198
+ 7151 17
+ 112 7200
= 7201 113
+ 7151 1
+ 1 7151
= 7203 7204
spec 15 7126 1200
spec 7205 5 7206
refl 7199
law 7208
subst 7202 7198 7191 7207 7209
+ 7156 1
+ 112 7203
= 7211 7212
spec 2315 7126 2316
spec 7213 5 7214
subst 7190 7199 7192 7210 7215
subst 7190 7192 7132 7197 7216
refl 7185
law 7218
subst 7189 7184 7132 7217 7219
+ 7157 1
+ 7155 7211
= 7221 7222
* 225 225
* 127 7224
* 17 7225
+ 7226 5
+ 7227 1
+ 7226 8
= 7228 7229
all 7230
spec 23 7130 1200
spec 7231 7131 7232
spec 7223 5 7233
subst 7183 7185 7133 7220 7234
refl 7178
law 7236
subst 7182 7177 7133 7235 7237
+ 7158 1
+ 7152 7221
= 7239 7240
* 17 6328
+ 7242 5
+ 7243 1
+ 7242 8
= 7244 7245
all 7246
spec 23 7127 1200
spec 7247 7143 7248
spec 7241 5 7249
subst 7176 7178 7134 7238 7250
refl 7171
law 7252
subst 7175 7170 7134 7251 7253
+ 7159 1
+ 7150 7239
= 7255 7256
* 112 225
* 17 7258
+ 7259 5
+ 7260 1
+ 7259 8
= 7261 7262
all 7263
spec 23 7125 1200
spec 7264 7144 7265
spec 7257 5 7266
subst 7169 7171 7135 7254 7267
refl 7164
law 7269
subst 7168 7163 7135 7268 7270
+ 7160 1
+ 7148 7255
= 7272 7273
+ 7198 1
+ 7126 8
= 7275 7276
all 7277
spec 23 64 1200
spec 7278 7145 7279
spec 7274 5 7280
subst 7162 7164 7136 7271 7281
= 7140 42
= 7139 1
+ 7127 17
+ 64 7285
* 7286 2349
+ 7152 112
+ 7148 7288
* 7289 2285
= 7290 1
+ 64 7125
+ 7292 7144
+ 7148 7150
+ 7294 1
+ 7148 7174
= 7295 7296
spec 7278 7125 7279
spec 7297 7144 7298
* 64 2349
* 7285 2349
+ 7300 7301
* 7148 2285
* 7288 2285
+ 7303 7304
= 7305 1
+ 7292 7301
+ 7294 7304
= 7308 7295
= 7304 1
+ 7127 7130
+ 7311 7131
+ 7152 7155
+ 7313 1
+ 7152 7188
= 7314 7315
spec 7247 7130 7248
spec 7316 7131 7317
* 7127 2349
* 17 2349
+ 7319 7320
* 7152 2285
* 112 2285
+ 7322 7323
= 7324 1
+ 7311 7320
+ 7313 7323
= 7327 7314
= 7323 1
+ 6503 7126
* 112 51
+ 7331 7151
= 7332 7204
spec 53 17 1200
refl 7330
law 7335
subst 7333 6503 17 7334 7336
* 112 341
+ 7331 671
= 7338 7339
* 127 8
* 127 5
+ 7342 6995
= 7341 7343
all 7344
spec 74 17 1200
spec 7345 51 7346
spec 7340 112 7347
subst 7329 7330 7131 7337 7348
refl 7326
law 7350
subst 7328 7320 7131 7349 7351
+ 1 7323
= 7324 7353
= 7322 1
* 7127 51
* 7127 112
+ 7356 7357
* 7152 51
* 7152 127
+ 7359 7360
= 7361 1
+ 7127 7357
+ 7152 7360
= 7364 7181
= 7360 1
* 7126 112
* 1 7367
* 7151 127
* 5 7369
= 7370 59
* 7151 1
* 112 6995
= 7372 7373
* 7342 1
* 127 59
= 7375 7376
all 7377
spec 86 17 1200
spec 7378 112 7379
spec 7374 112 7380
refl 7368
law 7382
subst 7371 7367 7129 7381 7383
* 7152 1
* 5 7372
= 7385 7386
spec 85 7126 6992
spec 7387 112 7388
subst 7366 7368 7130 7384 7389
refl 7363
law 7391
subst 7365 7357 7130 7390 7392
+ 1 7360
= 7361 7394
spec 53 7127 1200
refl 7358
law 7397
subst 7395 7356 7127 7396 7398
subst 7362 7363 7311 7393 7399
* 7152 341
+ 7359 7385
= 7401 7402
* 7242 8
* 7242 5
* 7242 1
+ 7405 7406
= 7404 7407
all 7408
spec 74 7127 1200
spec 7409 51 7410
spec 7403 112 7411
subst 7355 7358 7311 7400 7412
refl 7321
law 7414
subst 7354 7319 7311 7413 7415
subst 7325 7326 7312 7352 7416
* 7288 1
+ 7385 671
= 7418 7419
* 7243 1
+ 7406 59
= 7421 7422
all 7423
spec 80 7127 1200
spec 7424 17 7425
spec 7420 2349 7426
subst 7310 7321 7312 7417 7427
subst 7310 7312 7144 7318 7428
refl 7307
law 7430
subst 7309 7301 7144 7429 7431
+ 1 7304
= 7305 7433
= 7303 1
* 64 51
* 64 112
+ 7436 7437
* 7148 51
* 7148 127
+ 7439 7440
= 7441 1
+ 64 7437
+ 7148 7440
= 7444 7167
* 7148 1
* 5 70
= 7446 7447
spec 85 5 6992
spec 7448 112 7449
refl 7443
law 7451
subst 7445 7437 7125 7450 7452
+ 1 7440
= 7441 7454
spec 53 64 1200
refl 7438
law 7457
subst 7455 7436 64 7456 7458
subst 7442 7443 7292 7453 7459
* 7148 341
+ 7439 7446
= 7461 7462
* 7126 8
* 7126 5
* 7126 1
+ 7465 7466
= 7464 7467
all 7468
spec 74 64 1200
spec 7469 51 7470
spec 7463 112 7471
subst 7435 7438 7292 7460 7472
refl 7302
law 7474
subst 7434 7300 7292 7473 7475
subst 7306 7307 7293 7432 7476
* 7289 1
+ 7446 7418
= 7478 7479
* 7198 1
+ 7466 59
= 7481 7482
all 7483
spec 80 64 1200
spec 7484 7285 7485
spec 7480 2349 7486
subst 7291 7302 7293 7477 7487
subst 7291 7293 7146 7299 7488
* 7286 246
* 7289 223
= 7491 7478
= 223 1
= 1 2297
= 2297 1
= 6682 193
add0 112
law 7497
refl 2382
law 7499
subst 7496 2381 112 7498 7500
addS 112 0
law 7502
subst 7495 2382 246 7501 7503
refl 2377
law 7505
subst 7494 2377 246 7504 7506
subst 7493 2377 2349 2646 7507
refl 7490
law 7509
subst 7492 246 2349 7508 7510
* 1 223
= 7139 7512
= 7138 1
+ 64 7127
+ 7515 17
+ 7148 7152
+ 7517 1
+ 7148 7181
= 7518 7519
spec 7278 7127 7279
spec 7520 17 7521
= 7138 2373
= 7137 1
* 1 7191
* 5 25
+ 7148 59
= 7526 7527
spec 73 5 6554
spec 7528 7126 7529
= 7137 59
= 7120 1
= 7120 42
= 6995 6987
spec 66 112 1200
spec 7534 17 7535
refl 809
law 7537
subst 7533 727 7126 7536 7538
subst 7532 7198 7191 7207 7539
refl 812
law 7541
subst 7531 809 7191 7540 7542
subst 7524 7525 7515 7530 7543
refl 813
law 7545
subst 7523 812 7515 7544 7546
subst 7514 7516 7286 7522 7547
refl 814
law 7549
subst 7513 813 7286 7548 7550
subst 7284 7490 7287 7511 7551
subst 7284 7287 7146 7489 7552
refl 815
law 7554
subst 7283 814 7146 7553 7555
subst 7142 7147 7136 7282 7556
subst 7141 815 7136 7557 7555
+ 7130 7191
+ 7127 7559
+ 7125 7560
+ 64 7561
+ 17 7562
+ 17 7151
+ 7155 7564
+ 7152 7565
+ 7150 7566
+ 7148 7567
+ 112 7568
= 7569 1
+ 17 7561
+ 64 7571
+ 112 7567
+ 7148 7573
= 7574 7167
= 7573 1
+ 17 7560
+ 7125 7577
+ 112 7566
+ 7150 7579
= 7580 7174
= 7579 1
+ 17 7559
+ 7127 7583
+ 112 7565
+ 7152 7585
= 7586 7181
= 7585 1
+ 7130 7192
+ 112 7564
+ 7155 7590
= 7591 7188
refl 7589
law 7593
subst 7592 7192 7132 7197 7594
+ 112 7188
+ 7155 113
= 7596 7597
spec 2293 7130 2294
spec 7598 7191 7599
subst 7588 7589 7133 7595 7600
refl 7584
law 7602
subst 7587 7583 7133 7601 7603
+ 112 7181
+ 7152 113
= 7605 7606
spec 2293 7127 2294
spec 7607 7559 7608
subst 7582 7584 7134 7604 7609
refl 7578
law 7611
subst 7581 7577 7134 7610 7612
+ 112 7174
+ 7150 113
= 7614 7615
spec 2293 7125 2294
spec 7616 7560 7617
subst 7576 7578 7135 7613 7618
refl 7572
law 7620
subst 7575 7571 7135 7619 7621
+ 112 7167
+ 7148 113
= 7623 7624
spec 2293 64 2294
spec 7625 7561 7626
subst 7570 7572 7136 7622 7627
= 7122 113
= 7121 1
* 1 112
+ 1 7631
+ 51 7632
* 7633 7191
* 5 127
+ 5 7635
+ 51 7636
* 7637 7564
= 7638 1
+ 7125 7311
+ 64 7640
+ 7191 7641
+ 7150 7313
+ 7148 7643
+ 7564 7644
= 7645 1
+ 7130 7126
+ 7127 7647
+ 7125 7648
+ 64 7649
+ 5 7650
+ 7155 7151
+ 7152 7652
+ 7150 7653
+ 7148 7654
+ 17 7655
= 7656 1
+ 5 7649
+ 64 7658
+ 17 7654
+ 7148 7660
= 7661 7167
= 7660 1
+ 5 7648
+ 7125 7664
+ 17 7653
+ 7150 7666
= 7667 7174
= 7666 1
+ 5 7647
+ 7127 7670
+ 17 7652
+ 7152 7672
= 7673 7181
+ 17 7188
+ 7155 25
= 7675 7676
spec 6751 7130 6752
spec 7677 7126 7678
refl 7671
law 7680
subst 7674 7670 7559 7679 7681
+ 17 7181
+ 7152 25
= 7683 7684
spec 6751 7127 6752
spec 7685 7647 7686
subst 7669 7671 7560 7682 7687
refl 7665
law 7689
subst 7668 7664 7560 7688 7690
+ 17 7174
+ 7150 25
= 7692 7693
spec 6751 7125 6752
spec 7694 7648 7695
subst 7663 7665 7561 7691 7696
refl 7659
law 7698
subst 7662 7658 7561 7697 7699
+ 17 7167
+ 7148 25
= 7701 7702
spec 6751 64 6752
spec 7703 7649 7704
subst 7657 7659 7562 7700 7705
+ 7126 7641
+ 5 7707
+ 7151 7644
+ 17 7709
= 7710 25
= 7709 1
+ 7126 7640
+ 64 7713
+ 7151 7643
+ 7148 7715
= 7716 7167
= 7715 1
+ 7126 7311
+ 7125 7719
+ 7151 7313
+ 7150 7721
= 7722 7174
= 7721 1
+ 7126 7130
+ 7127 7725
+ 7151 7155
+ 7152 7727
= 7728 7181
spec 7205 7130 7206
refl 7726
law 7731
subst 7729 7725 7647 7730 7732
+ 7151 7181
+ 7152 7203
= 7734 7735
+ 6328 8
+ 6328 1
+ 5 7738
= 7737 7739
all 7740
spec 34 7126 1200
spec 7741 7127 7742
spec 7736 7130 7743
subst 7724 7726 7648 7733 7744
refl 7720
law 7746
subst 7723 7719 7648 7745 7747
+ 7151 7174
+ 7150 7203
= 7749 7750
spec 7741 7125 7742
spec 7751 7311 7752
subst 7718 7720 7649 7748 7753
refl 7714
law 7755
subst 7717 7713 7649 7754 7756
+ 7151 7167
+ 7148 7203
= 7758 7759
spec 7741 64 7742
spec 7760 7640 7761
subst 7712 7714 7650 7757 7762
refl 7708
law 7764
subst 7711 7707 7650 7763 7765
+ 7564 1
+ 17 7203
= 7767 7768
spec 6406 7126 6407
spec 7769 7641 7770
subst 7646 7708 7651 7766 7771
subst 7646 7651 7562 7706 7772
* 51 7191
* 7632 7191
+ 7774 7775
* 51 7564
* 7636 7564
+ 7777 7778
= 7779 1
+ 7191 7775
+ 7564 7778
= 7782 7767
= 7778 1
+ 7125 7130
+ 7515 7785
+ 7150 7155
+ 7517 7787
= 7788 1
+ 7127 7785
+ 64 7790
+ 7152 7787
+ 7148 7792
= 7793 7167
+ 7152 7174
+ 7150 7181
= 7795 7796
+ 7242 1
+ 5 7798
= 7245 7799
all 7800
spec 34 7127 1200
spec 7801 7125 7802
spec 7797 7130 7803
refl 7791
law 7805
subst 7794 7790 7640 7804 7806
spec 7520 7785 7521
subst 7789 7791 7641 7807 7808
* 7631 7191
+ 7525 7810
* 5 7564
* 7635 7564
+ 7812 7813
= 7814 1
+ 7515 7810
+ 7517 7813
= 7817 7518
= 7813 1
* 7631 5
* 7631 7126
+ 7820 7821
* 7635 17
* 7635 7151
+ 7823 7824
= 7825 1
+ 7125 7821
+ 7150 7824
= 7828 7174
= 7824 1
* 112 7126
* 1 7831
* 127 7151
* 5 7833
= 7834 59
= 7833 1
* 727 112
* 7119 127
= 7838 6987
refl 7837
law 7840
subst 7839 727 7126 7536 7841
= 1 7838
* 7119 1
* 127 671
= 7844 7845
all 7009
spec 86 112 1200
spec 7847 17 7848
spec 7846 112 7849
subst 7843 7837 7831 7850 7841
subst 7836 7837 7367 7842 7851
subst 7836 7367 7129 7381 7852
refl 7832
law 7854
subst 7835 7831 7129 7853 7855
* 7635 1
* 5 6995
= 7857 7858
spec 85 112 6992
spec 7859 7126 7860
subst 7830 7832 7130 7856 7861
refl 7827
law 7863
subst 7829 7821 7130 7862 7864
+ 1 7824
= 7825 7866
= 7823 1
* 1 148
* 5 146
= 7870 59
spec 7534 5 7535
refl 7869
law 7873
subst 7871 148 7124 7872 7874
spec 7859 5 7860
subst 7868 7869 7125 7875 7876
refl 7822
law 7878
subst 7867 7820 7125 7877 7879
subst 7826 7827 7785 7865 7880
* 7635 25
+ 7823 7857
= 7882 7883
* 17 225
* 7885 8
* 7885 5
* 7885 1
+ 7887 7888
= 7886 7889
all 7890
spec 74 7631 1200
spec 7891 5 7892
spec 7884 7126 7893
subst 7819 7822 7785 7881 7894
refl 7816
law 7896
subst 7818 7810 7785 7895 7897
+ 1 7813
= 7814 7899
refl 7811
law 7901
subst 7900 7525 7515 7530 7902
subst 7815 7816 7786 7898 7903
* 7636 1
+ 59 7857
= 7905 7906
spec 79 7631 6580
spec 7907 7191 7908
subst 7784 7811 7786 7904 7909
subst 7784 7786 7641 7809 7910
refl 7781
law 7912
subst 7783 7775 7641 7911 7913
+ 1 7778
= 7779 7915
= 7777 1
* 51 7126
+ 342 7918
* 51 7151
+ 3432 7920
= 7921 1
+ 5 7918
+ 17 7920
= 7924 25
spec 56 7126 1200
refl 7923
law 7927
subst 7925 7918 7126 7926 7928
+ 1 7920
= 7921 7930
spec 56 5 1200
refl 7919
law 7933
subst 7931 342 5 7932 7934
subst 7922 7923 7191 7929 7935
* 51 25
+ 3432 55
= 7937 7938
* 51 8
+ 342 55
= 7940 7941
all 7942
spec 74 51 1200
spec 7943 5 7944
spec 7939 7126 7945
subst 7917 7919 7191 7936 7946
refl 7776
law 7948
subst 7916 7774 7191 7947 7949
subst 7780 7781 7642 7914 7950
* 7637 1
+ 55 7905
= 7952 7953
spec 6670 7632 6671
spec 7954 7191 7955
subst 7639 7776 7642 7951 7956
subst 7639 7642 7562 7773 7957
* 7633 809
* 7637 7120
= 7960 7952
refl 7959
law 7962
subst 7961 809 7191 7540 7963
* 1 7120
= 7121 7965
= 936 1
+ 7632 51
+ 7636 51
= 7969 1
+ 51 7631
+ 1 7971
+ 5 341
+ 51 8
= 7973 7974
spec 34 1 1200
spec 33 51 7976
spec 7975 7631 7977
+ 7631 51
+ 1 7979
+ 7635 51
+ 5 7981
= 7982 8
+ 7635 1
+ 1 7635
= 7984 7985
spec 15 7631 1200
spec 7986 51 7987
refl 7980
law 7989
subst 7983 7979 7971 7988 7990
+ 7636 1
+ 5 7984
= 7992 7993
spec 22 7631 6449
spec 7994 51 7995
subst 7970 7980 7972 7991 7996
subst 7970 7972 7633 7978 7997
s 7632
= 1 7969
+ 7632 0
s 8001
+ 7636 0
s 8003
= 8004 193
add0 7632
law 8006
refl 8002
law 8008
subst 8005 8001 7632 8007 8009
addS 7632 0
law 8011
subst 7970 8002 7999 8010 8012
refl 7968
law 8014
subst 8000 7968 7999 8013 8015
= 936 193
= 231 1
* 2349 1
* 2285 5
= 8020 1
+ 55 671
+ 342 7342
= 8023 1
+ 1 671
+ 5 7342
= 8026 8
spec 7534 1 7535
refl 8025
law 8029
subst 8027 671 7631 8028 8030
+ 1 7342
= 8023 8032
refl 8022
law 8034
subst 8033 55 1 7054 8035
subst 8024 8025 7632 8031 8036
* 2285 1
+ 55 6995
= 8038 8039
spec 6670 112 6671
spec 8040 1 8041
subst 8021 8022 7632 8037 8042
= 231 64
refl 251
law 8045
subst 8044 246 2349 7508 8046
subst 8018 8019 7632 8043 8047
refl 808
law 8049
subst 8017 251 7632 8048 8050
subst 7967 7999 7968 8016 8051
subst 7967 7968 7633 7998 8052
refl 810
law 8054
subst 7966 808 7633 8053 8055
subst 7630 7959 7634 7964 8056
subst 7630 7634 7562 7958 8057
refl 811
law 8059
subst 7629 810 7562 8058 8060
subst 7123 7563 7136 7628 8061
subst 7123 7136 815 7558 8062
gen 8063
gen 8064
gen 8065
gen 8066
mp 820 7118 8067
intro 8068
imp 789 5856
all 8070
imp 8071 89
all 8072
imp 8073 89
imp 204 8074
all 8075
spec 8075 1 1200
spec 92 1 1200
mp 92 8077 8078
intro 8079
imp 263 5856
all 8081
imp 8082 89
all 8083
imp 8084 89
imp 219 8085
imp 8075 8086
all 8087
= 7 0
imp 8089 89
all 8090
imp 8091 89
imp 8092 798
all 8093
imp 8094 89
all 8095
imp 8096 89
imp 97 8097
ind 8075
* 6 112
s 8100
* 8101 1
* 279 0
s 8103
= 8102 8104
imp 8105 89
all 8106
imp 8107 89
imp 8092 8108
all 8109
spec 8095 0 1200
spec 181 1 1200
imp 97 186
imp 360 8113
spec 2556 0 2557
spec 8114 1 8115
mp 8092 8116 1200
spec 97 1 1200
mp 97 8117 8118
mp 180 8112 8119
intro 8120
dne 8121
intro 8122
gen 8123
mp 8110 8111 8124
intro 8125
intro 8126
mp 8098 8099 8127
spec 5789 5 5790
mp 102 8129 2533
mp 219 8130 1200
mp 204 1200 8131
= 7 223
imp 8133 89
all 8134
imp 8135 89
* 5270 17
s 8137
= 5866 8138
imp 8139 89
all 8140
imp 8141 89
imp 8136 8142
all 8143
imp 8144 89
all 8145
imp 8146 89
* 754 5
= 8148 6067
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
= 113 112
imp 8155 89
all 8156
imp 8157 89
* 860 5
= 8159 6079
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 5847 8166
imp 2442 8167
imp 5268 8168
imp 5265 8169
imp 4809 365
imp 662 8171
all 8172
* 955 5
s 6105
= 8174 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 219 8182
imp 5395 8183
imp 8173 8184
imp 5314 8185
all 8186
= 341 361
imp 8188 89
all 8189
imp 8190 89
imp 742 480
imp 662 8192
all 8193
* 987 5
* 4518 1
s 8196
= 8195 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 219 8204
imp 749 8205
imp 8194 8206
imp 8191 8207
all 8208
all 8209
spec 770 112 1200
spec 8210 17 8211
spec 8187 17 8212
spec 8170 5 8213
mp 738 8214 1200
mp 745 8215 1200
spec 92 17 1200
mp 8158 8216 8217
mp 1008 8218 1200
= 7 226
imp 8220 89
all 8221
imp 8222 89
* 6210 17
s 8224
= 6242 8225
imp 8226 89
all 8227
imp 8228 89
imp 8223 8229
all 8230
imp 8231 89
all 8232
imp 8233 89
= 7 471
imp 8235 89
all 8236
imp 8237 89
* 5538 1
* 5569 17
s 8240
= 8239 8241
imp 8242 89
all 8243
imp 8244 89
imp 8238 8245
all 8246
imp 8247 89
all 8248
imp 8249 89
* 127 8225
+ 8251 17
* 6210 8252
s 8253
= 6242 8254
imp 8255 89
all 8256
imp 8257 89
imp 8223 8258
all 8259
* 17 6067
+ 8261 1
spec 8248 8262 1200
* 987 1
= 8264 5
imp 8265 89
all 8266
imp 8267 89
s 6318
* 5920 8269
* 112 8269
+ 8271 5
* 5270 8272
s 8273
= 1 8254
* 6210 1
s 8276
* 127 8277
+ 8278 1
* 6210 8279
s 8280
* 6212 8277
= 8281 8282
* 5569 1
s 8284
* 5 8285
+ 8286 1
* 5569 8287
s 8288
* 5569 5
s 8290
* 8291 8285
= 8289 8292
all 8293
spec 781 5270 1200
spec 8294 112 8295
spec 8283 5 8296
refl 8274
law 8298
subst 8275 8274 8270 8297 8299
= 1 127
imp 8301 89
* 6212 8225
= 6242 8303
imp 8304 89
all 8305
imp 8306 89
* 5569 225
s 8308
= 8264 8309
imp 8310 89
all 8311
imp 8312 89
* 8309 5
= 8264 8314
imp 8315 89
all 8316
imp 8317 89
imp 8313 8318
= 6162 17
imp 8320 89
all 8321
imp 8322 89
= 6162 69
imp 8324 89
all 8325
imp 8326 89
imp 8323 8327
all 8328
* 193 470
s 8330
spec 682 8331 1200
spec 8329 5920 8332
spec 8319 8269 8333
= 7 225
imp 8335 89
all 8336
imp 8337 89
= 8239 8309
imp 8339 89
all 8340
imp 8341 89
imp 6239 8342
spec 8343 1 1200
spec 210 1 1200
spec 209 127 8345
spec 685 1 1200
spec 684 127 8347
mp 8223 8348 1200
mp 4664 8346 8349
mp 8302 8350 1200
mp 8338 8344 8351
mp 6246 8334 8352
mp 8307 1200 8353
intro 8354
* 5569 112
s 8356
* 8309 8357
= 8239 8358
imp 8359 89
all 8360
imp 8361 89
refl 1
law 8363
subst 1123 1 127 1200 8364
* 471 476
s 8366
* 8367 1
= 8368 5
imp 8369 89
all 8370
imp 8371 89
* 8269 5920
= 1 8303
* 6212 1
* 1 6212
= 8375 8376
spec 66 5920 1200
spec 8377 8269 8378
refl 8270
law 8380
subst 8374 8270 8373 8379 8381
* 4488 1
= 8383 8225
imp 8384 89
all 8385
imp 8386 89
= 8368 8357
imp 8388 89
all 8389
imp 8390 89
* 8357 5
= 8368 8392
imp 8393 89
all 8394
imp 8395 89
imp 8391 8396
* 1085 525
s 8398
* 8399 1
= 8400 17
imp 8401 89
all 8402
imp 8403 89
= 8400 69
imp 8405 89
all 8406
imp 8407 89
imp 8404 8408
all 8409
spec 682 4459 1200
spec 8410 8269 8411
spec 8397 5920 8412
* 4459 17
= 8414 8269
spec 8385 17 1200
mp 8415 8416 1200
intro 8417
mp 8387 8413 8418
subst 8372 8373 8270 8382 8419
subst 8362 127 1 8365 8420
mp 8307 1200 8421
intro 8422
mp 8302 8355 8423
intro 8424
dne 8425
subst 8268 8270 8274 8300 8426
intro 8427
gen 8428
mp 8260 8263 8429
intro 8430
mp 8250 1200 8431
intro 8432
gen 8433
mp 8151 1200 8434
intro 8435
dne 8436
mp 8234 1200 8437
intro 8438
gen 8439
mp 8154 8219 8440
intro 8441
dne 8442
mp 8147 1200 8443
intro 8444
gen 8445
mp 8073 8132 8446
intro 8447
dne 8448
intro 8449
intro 8450
gen 8451
mp 8088 8128 8452
mp 8076 8080 8453
intro 8454
intro 8455
gen 8456
gen 8457
mp 807 8069 8458
intro 8459
s 148
* 17 8461
+ 8462 5
* 112 8463
s 8464
= 8465 1
* 17 17
* 5 8467
* 1 8468
* 1 17
+ 8470 7148
+ 8469 8471
+ 51 8472
s 727
* 8474 8461
= 1 8475
= 8475 1
+ 51 7148
+ 51 8470
* 8478 8479
+ 51 7126
+ 51 7124
* 8481 8482
= 8483 1
+ 8469 7148
+ 8479 8485
* 5 7129
+ 8487 7126
+ 8482 8488
= 8489 1
+ 8470 8485
+ 51 8491
+ 7124 8488
+ 51 8493
= 8494 341
+ 8487 1
+ 7124 8496
+ 7124 1
+ 8487 8498
= 8497 8499
+ 7149 8
+ 7149 1
+ 5 8502
= 8501 8503
all 8504
spec 34 8470 1200
spec 8505 8469 8506
spec 8500 7148 8507
refl 8492
law 8509
subst 8495 8491 8472 8508 8510
+ 8482 1
+ 51 8498
= 8512 8513
+ 6666 1
= 8515 7974
all 8516
spec 23 51 1200
spec 8517 8470 8518
spec 8514 8485 8519
subst 8490 8492 8473 8511 8520
* 51 8479
* 7148 8479
+ 8522 8523
* 51 8482
* 7126 8482
+ 8525 8526
= 8527 1
+ 8479 8523
+ 8482 8526
= 8530 8512
= 8526 1
+ 7148 8469
+ 7126 1
+ 1 7126
= 8534 8535
spec 15 7148 1200
spec 8536 8469 8537
* 7148 8470
+ 7439 8539
* 7126 51
* 7126 7124
+ 8541 8542
= 8543 1
+ 7148 8539
+ 7126 8542
= 8546 8534
= 8542 1
* 1 8467
* 5 8549
* 5 7128
* 17 8551
= 8552 1
* 64 8467
spec 7448 8467 7449
* 59 8467
* 69 7128
* 1 7128
= 8557 8558
= 70 8470
spec 66 5 1200
spec 8560 1 8561
refl 8556
law 8563
subst 8559 59 64 8562 8564
= 1 8557
* 148 1
* 112 59
= 8567 8568
all 8569
spec 86 5 1200
spec 8570 1 8571
spec 84 8467 8572
subst 8566 8556 8550 8573 8564
subst 8553 8556 8554 8565 8574
subst 8553 8554 8469 8555 8575
* 17 8470
* 5 8577
* 112 7124
* 17 8579
= 8580 70
= 8579 1
* 8470 17
* 7124 1
* 5 671
= 8584 8585
spec 85 17 6992
spec 8586 17 8587
* 70 17
* 148 112
= 8590 7631
= 671 7631
spec 66 17 1200
spec 8592 1 8593
refl 8589
law 8595
subst 8591 70 8470 8594 8596
= 1 8590
spec 7378 1 7379
spec 8569 17 8599
subst 8598 8589 8577 8600 8596
subst 8582 8589 8583 8597 8601
subst 8582 8583 8549 8588 8602
refl 8578
law 8604
subst 8581 8577 8549 8603 8605
* 17 671
= 7466 8607
spec 8570 17 8571
spec 8608 8470 8609
subst 8548 8578 8550 8606 8610
subst 8548 8550 8469 8576 8611
refl 8545
law 8613
subst 8547 8539 8469 8612 8614
+ 1 8542
= 8543 8616
spec 53 7148 1200
refl 8540
law 8619
subst 8617 7439 7148 8618 8620
subst 8544 8545 8533 8615 8621
* 7126 341
+ 8541 7466
= 8623 8624
* 7151 8
* 7151 5
+ 8627 7372
= 8626 8628
all 8629
spec 74 7148 1200
spec 8630 51 8631
spec 8625 8470 8632
subst 8532 8540 8533 8622 8633
subst 8532 8533 8485 8538 8634
refl 8529
law 8636
subst 8531 8523 8485 8635 8637
+ 1 8526
= 8527 8639
= 8525 1
* 51 51
* 51 8470
+ 8642 8643
* 51 7124
+ 8642 8645
= 8646 1
+ 51 8643
+ 51 8645
= 8649 341
spec 56 8470 1200
refl 8648
law 8652
subst 8650 8643 8470 8651 8653
+ 1 8645
= 8646 8655
spec 56 51 1200
refl 8644
law 8658
subst 8656 8642 51 8657 8659
subst 8647 8648 8479 8654 8660
* 51 341
+ 8642 55
= 8662 8663
spec 7943 51 7944
spec 8664 8470 8665
subst 8641 8644 8479 8661 8666
refl 8524
law 8668
subst 8640 8522 8479 8667 8669
subst 8528 8529 8486 8638 8670
* 8481 1
+ 55 7466
= 8672 8673
spec 6670 7148 6671
spec 8674 8479 8675
subst 8484 8524 8486 8671 8676
subst 8484 8486 8473 8521 8677
* 8478 772
* 8481 8461
= 8680 8672
= 8461 1
+ 8470 51
+ 1 7124
= 8498 8684
spec 15 8470 1200
spec 8685 51 8686
s 8470
+ 7124 51
= 1 8689
= 8689 1
+ 8470 0
s 8692
+ 7124 0
s 8694
= 8695 193
add0 8470
law 8697
refl 8693
law 8699
subst 8696 8692 8470 8698 8700
addS 8470 0
law 8702
subst 8691 8693 8688 8701 8703
refl 8683
law 8705
subst 8690 8683 8688 8704 8706
= 8461 193
refl 772
law 8709
subst 8708 70 8470 8594 8710
subst 8682 8688 8683 8707 8711
subst 8682 8683 8479 8687 8712
refl 8679
law 8714
subst 8681 772 8479 8713 8715
* 1 8461
= 8475 8717
= 8474 1
+ 7148 51
spec 8536 51 8537
s 7148
+ 7126 51
= 1 8723
= 8723 1
+ 7148 0
s 8726
+ 7126 0
s 8728
= 8729 193
add0 7148
law 8731
refl 8727
law 8733
subst 8730 8726 7148 8732 8734
addS 7148 0
law 8736
subst 8725 8727 8722 8735 8737
refl 8720
law 8739
subst 8724 8720 8722 8738 8740
= 8474 193
spec 8592 5 8593
refl 777
law 8744
subst 8742 69 7148 8743 8745
subst 8719 8722 8720 8741 8746
subst 8719 8720 8478 8721 8747
refl 778
law 8749
subst 8718 777 8478 8748 8750
subst 8477 8679 8480 8716 8751
subst 8477 8480 8473 8678 8752
subst 8476 778 8473 8753 8750
+ 8472 51
+ 7124 7126
+ 8487 8756
+ 8757 51
= 8758 1
+ 51 8471
+ 8469 8760
+ 8487 341
+ 51 8496
= 8762 8763
* 17 7154
+ 8765 8
+ 8765 1
+ 5 8767
= 8766 8768
all 8769
spec 34 8469 1200
spec 8770 51 8771
spec 8764 8471 8772
+ 8471 51
+ 8469 8774
+ 8756 51
+ 8487 8776
= 8777 8496
= 8776 1
+ 8470 8478
+ 7124 341
= 8781 8513
spec 8505 51 8506
spec 8782 7148 8783
+ 8470 8720
+ 7124 8723
= 8786 8498
refl 8785
law 8788
subst 8787 8720 8478 8721 8789
+ 8756 1
+ 7124 8534
= 8791 8792
+ 7149 5
+ 8794 1
= 8795 8501
all 8796
spec 23 8470 1200
spec 8797 7148 8798
spec 8793 51 8799
subst 8779 8785 8780 8790 8800
subst 8779 8780 8760 8784 8801
refl 8775
law 8803
subst 8778 8774 8760 8802 8804
+ 8757 1
+ 8487 8791
= 8806 8807
+ 8765 5
+ 8809 1
= 8810 8766
all 8811
spec 23 8469 1200
spec 8812 8471 8813
spec 8808 51 8814
subst 8759 8775 8761 8805 8815
subst 8759 8761 8473 8773 8816
s 8472
= 1 8758
+ 8472 0
s 8820
+ 8757 0
s 8822
= 8823 193
add0 8472
law 8825
refl 8821
law 8827
subst 8824 8820 8472 8826 8828
addS 8472 0
law 8830
subst 8759 8821 8818 8829 8831
refl 8755
law 8833
subst 8819 8755 8818 8832 8834
= 8465 193
= 8464 1
* 1 7148
+ 8838 5
+ 1 8839
* 17 8840
* 5 7126
+ 8842 17
+ 5 8843
* 112 8844
= 8845 1
* 17 8839
+ 70 8847
* 112 8843
+ 148 8849
= 8850 1
+ 8470 8847
+ 7124 8849
= 8853 8498
= 8849 1
* 17 8838
+ 8856 69
* 112 8842
+ 8858 727
= 8859 1
+ 8469 69
+ 8487 727
= 8862 8496
refl 8861
law 8864
subst 8863 69 7148 8743 8865
+ 1 727
= 8859 8867
= 8858 1
* 17 7148
* 1 8870
* 5 7831
= 8872 59
= 7831 1
* 7148 17
spec 8608 17 8609
* 69 17
= 7837 7631
refl 8877
law 8879
subst 8878 69 7148 8743 8880
= 1 7837
* 727 1
* 112 70
= 8883 8884
spec 7378 5 7379
spec 8885 17 8886
subst 8882 8877 8870 8887 8880
subst 8874 8877 8875 8881 8888
subst 8874 8875 8468 8876 8889
refl 8871
law 8891
subst 8873 8870 8468 8890 8892
* 8470 7148
spec 8586 7148 8587
* 70 7148
* 148 7126
= 8897 7127
refl 8896
law 8899
subst 8898 70 8470 8594 8900
= 1 8897
spec 8569 7148 8599
subst 8902 8896 8856 8903 8900
subst 8869 8896 8894 8901 8904
subst 8869 8894 8871 8895 8905
subst 8869 8871 8469 8893 8906
refl 8857
law 8908
subst 8868 8856 8469 8907 8909
subst 8860 8861 8485 8866 8910
+ 8842 1
* 112 8912
+ 8858 671
= 8913 8914
spec 7345 8838 7346
spec 8915 5 8916
subst 8855 8857 8485 8911 8917
refl 8852
law 8919
subst 8854 8847 8485 8918 8920
+ 1 8849
= 8850 8922
refl 8848
law 8924
subst 8923 70 8470 8594 8925
subst 8851 8852 8491 8921 8926
spec 7345 1 7346
spec 6516 8839 8928
subst 8846 8848 8491 8927 8929
subst 8846 8491 8472 8508 8930
= 8464 671
= 8463 1
+ 8839 1
+ 8843 5
= 8935 1
+ 8838 13
+ 8842 8
+ 5 8912
= 8938 8939
* 17 7151
+ 8941 8
+ 8941 1
+ 5 8943
= 8942 8944
all 8945
spec 34 8838 1200
spec 8946 1 8947
spec 8940 5 8948
+ 8838 8
+ 8842 18
= 8951 8912
refl 8950
law 8953
subst 8952 8 13 6709 8954
+ 8843 1
+ 8842 25
= 8956 8957
+ 8941 5
+ 8959 1
= 8960 8942
all 8961
spec 23 8838 1200
spec 8962 5 8963
spec 8958 1 8964
subst 8936 8950 8937 8955 8965
subst 8936 8937 8840 8949 8966
= 8463 13
= 8462 1
* 5 8479
* 17 8482
= 8971 1
+ 5 8838
spec 5825 8838 5826
* 5 8470
+ 6500 8975
* 17 7124
+ 6503 8977
= 8978 1
+ 5 8975
+ 17 8977
= 8981 25
= 8977 1
* 64 17
spec 7448 17 7449
* 59 17
* 69 112
= 8987 7631
refl 8986
law 8989
subst 8988 59 64 8562 8990
= 1 8987
spec 84 17 8572
subst 8992 8986 8975 8993 8990
subst 8983 8986 8984 8991 8994
subst 8983 8984 8838 8985 8995
refl 8980
law 8997
subst 8982 8975 8838 8996 8998
+ 1 8977
= 8978 9000
refl 8976
law 9002
subst 9001 6500 5 6526 9003
subst 8979 8980 8973 8999 9004
spec 6533 8470 6534
subst 8972 8976 8973 9005 9006
subst 8972 8973 8839 8974 9007
= 8462 70
refl 773
law 9010
subst 9009 772 8479 8713 9011
subst 8969 8970 8839 9008 9012
refl 774
law 9014
subst 8968 773 8839 9013 9015
subst 8933 8934 8840 8967 9016
refl 775
law 9018
subst 8932 774 8840 9017 9019
subst 8837 8841 8472 8931 9020
refl 776
law 9022
subst 8836 775 8472 9021 9023
subst 8466 8818 8755 8835 9024
subst 8466 8755 8473 8817 9025
subst 8466 8473 778 8754 9026
gen 9027
gen 9028
gen 9029
mp 782 8460 9030
intro 9031
* 3548 5
* 4459 1
s 9034
= 9033 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
= 58 225
imp 9043 89
all 9044
spec 5267 193 1200
spec 445 1 1200
mp 445 9046 9047
= 113 127
imp 9049 89
all 9050
imp 9051 89
imp 906 186
imp 5106 9053
spec 2556 17 2557
spec 9054 112 9055
+ 193 5
= 9057 17
spec 787 5 1200
+ 6 17
= 9060 1
+ 51 13
+ 168 5
= 1 9063
= 9063 1
+ 2347 5
= 9066 1
+ 51 18
= 9068 341
refl 7974
law 9070
subst 9069 8 13 6709 9071
+ 2347 1
+ 51 25
= 9073 9074
spec 8517 5 8518
spec 9075 1 9076
subst 9067 7974 9062 9072 9077
= 9063 13
= 168 1
+ 5 51
spec 5825 51 5826
= 1 2372
= 2372 1
s 1897
= 2380 193
refl 9085
law 9087
subst 9086 1897 5 1903 9088
addS 5 0
law 9090
subst 9084 9085 6 9089 9091
refl 9081
law 9093
subst 9083 9081 6 9092 9094
subst 9080 9081 6666 9082 9095
refl 7
law 9097
subst 9079 6 6666 9096 9098
subst 9065 8515 9062 9078 9099
subst 9064 7 9062 9100 9098
+ 341 5
spec 8517 1 8518
spec 8516 5 9103
= 9060 42
+ 1 51
spec 15 1 1200
spec 14 51 9107
= 1 9081
= 9081 1
+ 1 0
s 9111
= 9085 193
add0 1
law 9114
refl 9112
law 9116
subst 9113 9111 1 9115 9117
addS 1 0
law 9119
subst 9110 9112 193 9118 9120
refl 9106
law 9122
subst 9109 9106 193 9121 9123
subst 2561 9106 341 9108 9124
refl 9057
law 9126
subst 9105 193 341 9125 9127
subst 9061 9102 9062 9104 9128
subst 9061 9062 7 9101 9129
subst 9061 7 17 1200 9130
mp 9058 9059 9131
intro 9132
mp 789 9056 9133
mp 9052 9134 1200
mp 5847 9048 9135
* 5416 5
s 8383
= 9137 9138
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
all 9143
imp 9144 89
* 3548 1
* 3547 3547
* 3547 9147
s 9148
= 9146 9149
imp 9150 89
all 9151
= 341 3547
imp 9153 89
all 9154
imp 9155 89
spec 725 750 1200
= 341 231
imp 9158 89
all 9159
imp 9160 89
imp 662 9161
imp 6014 9162
spec 669 168 1200
spec 9163 225 9164
mp 6010 9165 6045
mp 5314 9166 1200
mp 9156 9157 9167
* 226 476
s 9169
* 9170 5
s 8368
= 9171 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
* 223 17
* 223 5415
* 9180 9181
+ 9182 5
* 5416 9183
= 9184 9138
imp 9185 89
all 9186
imp 9187 89
* 246 3547
* 1564 9189
+ 9190 1
spec 9177 9191 1200
* 3548 9191
* 4459 9190
s 9194
= 9193 9195
spec 9186 9190 1200
= 9184 1
* 3548 9190
+ 9199 9146
* 5416 9182
+ 9201 9137
= 9202 1
+ 9199 9149
* 5415 5415
* 5415 9205
s 9206
+ 9201 9207
= 9208 1
* 859 9190
s 9210
+ 9199 9211
* 4372 9182
s 9213
+ 9201 9214
= 9215 1
+ 3548 859
* 9217 9190
s 9218
+ 5416 4372
* 9220 9182
s 9221
* 1 9182
s 9223
= 9222 9224
= 1 4488
= 4488 1
+ 246 168
* 9228 470
s 9229
+ 223 246
* 9231 361
s 9232
= 9233 1
+ 3547 859
s 9235
= 1 9220
+ 5416 1
+ 5415 1
s 9239
= 9238 9240
spec 11 3547 1200
spec 9241 859 9242
refl 9217
law 9244
subst 9237 9217 9236 9243 9245
= 9233 193
* 9231 1
+ 234 251
= 9248 9249
+ 226 5
* 9251 1
* 226 1
+ 9253 59
= 9252 9254
all 9255
spec 80 246 1200
spec 9256 168 9257
spec 9250 470 9258
refl 9230
law 9260
subst 9247 9229 9235 9259 9261
subst 9234 9236 9217 9246 9262
* 1 361
s 9264
= 4488 9265
+ 246 17
s 9267
= 1 9231
addS 246 17
law 9270
refl 9228
law 9272
subst 9269 9228 9268 9271 9273
= 226 193
+ 223 112
= 1 9276
refl 9267
law 9278
subst 9277 9267 127 1200 9279
refl 223
law 9281
subst 9275 127 9267 9280 9282
subst 6678 9268 9228 9274 9283
refl 4459
law 9285
subst 9266 223 9228 9284 9286
subst 9227 9230 9217 9263 9287
subst 9226 4459 9217 9288 9286
refl 9219
law 9290
subst 9225 9217 4459 9289 9291
+ 9199 9210
s 9293
+ 9201 9213
s 9295
= 9296 193
= 1 9221
* 9220 1
* 5416 1
* 4372 1
+ 9300 9301
= 9299 9302
+ 9170 5
* 9304 1
* 9170 1
+ 9306 59
= 9305 9307
all 9308
spec 80 3548 1200
spec 9309 859 9310
spec 9303 9190 9311
refl 9218
law 9313
subst 9298 9218 9293 9312 9314
refl 9294
law 9316
subst 9297 9293 9218 9315 9317
addS 9199 9210
law 9319
subst 9216 9294 9219 9318 9320
subst 9216 9219 9195 9292 9321
+ 9201 193
= 9208 9323
= 1 9213
= 9213 1
* 168 1564
* 470 9189
* 9327 9328
* 361 9181
* 1 9330
= 9331 9206
* 246 9180
= 1 9333
= 9333 1
* 168 5
* 246 9336
* 246 17
* 223 9338
= 9339 234
refl 9337
law 9341
subst 9340 9336 470 1200 9342
+ 8842 7124
+ 7148 9344
+ 5 9345
= 1 9339
= 9339 1
+ 5 7148
* 2349 9349
* 2285 7131
= 9351 1
+ 9349 9344
+ 7131 1
+ 17 8534
= 9354 9355
spec 6406 7148 6407
spec 9356 9344 9357
* 51 9349
* 112 9349
+ 9359 9360
* 51 7131
* 127 7131
+ 9362 9363
= 9364 1
+ 9349 9360
+ 7131 9363
= 9367 9354
= 9363 1
+ 7124 8842
+ 1 7149
= 8502 9371
spec 15 7124 1200
spec 9372 8842 9373
* 112 7148
+ 148 9375
* 127 7126
+ 146 9377
= 9378 1
+ 7124 9375
+ 7149 9377
= 9381 8502
= 9377 1
* 5 727
* 17 7119
= 9385 70
refl 9384
law 9387
subst 9386 727 7126 7536 9388
* 7124 17
* 7149 1
* 17 6995
= 9391 9392
spec 8570 112 8571
spec 9393 17 9394
* 148 17
* 146 112
= 9397 7631
refl 9396
law 9399
subst 9398 148 7124 7872 9400
= 1 9397
* 146 1
* 127 70
= 9403 9404
spec 7847 5 7848
spec 9405 17 9406
subst 9402 9396 9375 9407 9400
subst 9383 9396 9390 9401 9408
subst 9383 9390 9384 9395 9409
subst 9383 9384 8842 9389 9410
refl 9380
law 9412
subst 9382 9375 8842 9411 9413
+ 1 9377
= 9378 9415
refl 9376
law 9417
subst 9416 148 7124 7872 9418
subst 9379 9380 9370 9414 9419
* 127 25
+ 146 6995
= 9421 9422
* 225 8
+ 6997 6663
= 9424 9425
all 9426
spec 74 112 1200
spec 9427 5 9428
spec 9423 7148 9429
subst 9369 9376 9370 9420 9430
subst 9369 9370 9344 9374 9431
refl 9366
law 9433
subst 9368 9360 9344 9432 9434
+ 1 9363
= 9364 9436
= 9362 1
* 51 7148
+ 342 9439
+ 3432 7918
= 9441 1
+ 5 9439
+ 17 7918
= 9444 25
spec 56 7148 1200
refl 9443
law 9447
subst 9445 9439 7148 9446 9448
+ 1 7918
= 9441 9450
refl 9440
law 9452
subst 9451 342 5 7932 9453
subst 9442 9443 9349 9449 9454
spec 7939 7148 7945
subst 9438 9440 9349 9455 9456
refl 9361
law 9458
subst 9437 9359 9349 9457 9459
subst 9365 9366 9353 9435 9460
spec 8040 9349 8041
subst 9352 9361 9353 9461 9462
subst 9352 9353 9346 9358 9463
* 2349 9336
* 2285 9338
= 9466 8038
= 9338 1
* 2347 5
* 2349 17
= 9470 1
+ 342 69
+ 3432 727
= 9473 1
+ 5 69
+ 17 727
= 9476 25
refl 9475
law 9478
subst 9477 69 7148 8743 9479
= 9473 8867
refl 9472
law 9482
subst 9481 342 5 7932 9483
subst 9474 9475 9349 9480 9484
= 8019 8022
spec 6670 17 6671
spec 9486 5 9487
subst 9471 9472 9349 9485 9488
= 9338 8470
refl 9336
law 9491
subst 9490 168 2347 2393 9492
subst 9468 9469 9349 9489 9493
refl 9465
law 9495
subst 9467 9336 9349 9494 9496
* 1 9338
= 9339 9498
subst 9499 246 2349 7508 9342
subst 9348 9465 9350 9497 9500
subst 9348 9350 9346 9464 9501
subst 9347 9337 9346 9502 9342
+ 5 7124
* 2347 9504
+ 17 7149
* 2349 9506
= 9507 1
+ 7148 8842
+ 9504 9509
+ 7126 8941
+ 9506 9511
= 9512 1
+ 7124 9509
+ 5 9514
+ 7149 9511
+ 17 9516
= 9517 25
= 9516 1
+ 7148 9370
+ 7149 8941
+ 7126 9521
= 9522 8534
refl 9520
law 9524
subst 9523 9370 9344 9374 9525
+ 7149 8534
+ 7126 8502
= 9527 9528
+ 7258 8
+ 7258 1
+ 5 9531
= 9530 9532
all 9533
spec 34 7124 1200
spec 9534 7148 9535
spec 9529 8842 9536
subst 9519 9520 9345 9526 9537
refl 9515
law 9539
subst 9518 9514 9345 9538 9540
+ 9506 1
+ 17 8502
= 9542 9543
spec 6406 7124 6407
spec 9544 9509 9545
subst 9513 9515 9346 9541 9546
* 51 9504
* 17 9504
+ 9548 9549
* 51 9506
* 112 9506
+ 9551 9552
= 9553 1
+ 9504 9549
+ 9506 9552
= 9556 9542
= 9552 1
+ 69 8977
* 112 7149
+ 727 9560
= 9561 1
+ 7148 8977
+ 7126 9560
= 9564 8534
= 9560 1
* 7148 112
spec 8608 112 8609
* 727 127
= 9569 6987
refl 8987
law 9571
subst 9570 69 7148 8743 9572
= 1 9569
spec 8885 112 8886
subst 9574 8987 8977 9575 9572
subst 9566 8987 9567 9573 9576
subst 9566 9567 8842 9568 9577
refl 9563
law 9579
subst 9565 8977 8842 9578 9580
+ 1 9560
= 9561 9582
refl 9559
law 9584
subst 9583 69 7148 8743 9585
subst 9562 9563 9509 9581 9586
* 112 25
+ 727 671
= 9588 9589
spec 7345 5 7346
spec 9590 7124 9591
subst 9558 9559 9509 9587 9592
refl 9555
law 9594
subst 9557 9549 9509 9593 9595
+ 1 9552
= 9553 9597
= 9551 1
+ 342 8645
* 51 7149
+ 3432 9601
= 9602 1
+ 5 8645
+ 17 9601
= 9605 25
spec 56 7124 1200
refl 9604
law 9608
subst 9606 8645 7124 9607 9609
+ 1 9601
= 9602 9611
refl 9600
law 9613
subst 9612 342 5 7932 9614
subst 9603 9604 9504 9610 9615
spec 7939 7124 7945
subst 9599 9600 9504 9616 9617
refl 9550
law 9619
subst 9598 9548 9504 9618 9620
subst 9554 9555 9510 9596 9621
spec 9486 9504 9487
subst 9508 9550 9510 9622 9623
subst 9508 9510 9346 9547 9624
* 2347 1564
* 2349 9180
= 9627 8019
= 9180 1
* 2349 5
* 2285 17
= 9631 1
+ 342 148
+ 3432 146
= 9634 1
+ 5 148
+ 17 146
= 9637 25
refl 9636
law 9639
subst 9638 148 7124 7872 9640
+ 1 146
= 9634 9642
refl 9633
law 9644
subst 9643 342 5 7932 9645
subst 9635 9636 9504 9641 9646
spec 8040 5 8041
subst 9632 9633 9504 9647 9648
= 9180 8470
refl 1564
law 9651
subst 9650 246 2349 7508 9652
subst 9629 9630 9504 9649 9653
refl 9626
law 9655
subst 9628 1564 9504 9654 9656
* 1 9180
= 9333 9658
refl 9327
law 9660
subst 9659 168 2347 2393 9661
subst 9335 9626 9505 9657 9662
subst 9335 9505 9346 9625 9663
subst 9335 9346 9337 9503 9664
subst 9335 9337 3547 9343 9665
subst 9334 9327 3547 9666 9661
* 5415 1
= 9668 9206
= 1 9330
= 9330 1
* 470 246
* 9672 3547
* 361 223
* 9674 5415
* 1 5415
= 9675 9676
* 361 1
= 9678 9264
spec 66 470 1200
spec 9679 246 9680
refl 9673
law 9682
subst 9677 9672 3547 9681 9683
= 1 9675
* 9674 1
* 361 234
= 9686 9687
* 476 5
* 9689 1
* 476 59
= 9690 9691
all 9692
spec 86 470 1200
spec 9693 246 9694
spec 9688 3547 9695
subst 9685 9673 9328 9696 9683
subst 9671 9673 9147 9684 9697
refl 9328
law 9699
subst 9670 9328 9147 9698 9700
refl 9148
law 9702
subst 9669 9147 9328 9701 9703
subst 9332 3547 9327 9667 9704
* 9180 1
* 4372 9706
* 9333 9678
= 9707 9708
* 4418 59
* 476 1
* 231 9711
= 9710 9712
all 9713
* 226 17
* 9715 59
* 542 70
= 9716 9717
all 9718
all 9719
spec 733 168 1200
spec 9720 470 9721
spec 9714 1564 9722
spec 9709 9189 9723
subst 9326 9329 9148 9705 9724
refl 9210
law 9726
subst 9325 9210 9148 9725 9727
refl 9204
law 9729
subst 9324 9148 9210 9728 9730
subst 9209 9212 9195 9322 9731
+ 9201 1
= 9202 9733
refl 9200
law 9735
subst 9734 9146 9149 1200 9736
subst 9203 9204 9195 9732 9737
+ 9182 1
* 5416 9739
+ 9201 9300
= 9740 9741
* 9170 8
+ 9171 9306
= 9743 9744
all 9745
spec 74 3548 1200
spec 9746 9190 9747
spec 9742 1 9748
subst 9198 9200 9195 9738 9749
mp 9196 9197 9750
intro 9751
mp 9188 9192 9752
intro 9753
mp 9179 1200 9754
intro 9755
gen 9756
mp 9152 9168 9757
intro 9758
dne 9759
mp 9145 1200 9760
intro 9761
gen 9762
mp 9045 9136 9763
intro 9764
dne 9765
mp 9042 1200 9766
intro 9767
gen 9768
mp 218 1200 9769
intro 9770
dne 9771
intro 9772
intro 9773
intro 9774
intro 9775
gen 9776
gen 9777
gen 9778
gen 9779
mp 771 9032 9780
intro 9781
* 7119 69
= 9783 1
* 112 83
* 112 69
* 127 9786
= 9787 1
* 112 7447
* 146 148
= 1 9790
spec 9405 70 9406
refl 729
law 9793
subst 9791 729 9789 9792 9794
= 9787 6995
= 9786 1
* 17 148
= 1 9798
= 9798 1
= 9798 70
refl 7447
law 9802
subst 9801 70 8470 8594 9803
subst 9800 8975 8838 8996 9804
subst 9799 7447 8838 9805 9803
* 17 64
= 9375 1
* 1 69
= 9384 59
refl 9809
law 9811
subst 9810 69 7148 8743 9812
* 8470 5
spec 8586 5 8587
* 70 5
= 9396 8470
refl 9816
law 9818
subst 9817 70 8470 8594 9819
= 1 9396
spec 8569 5 8599
subst 9821 9816 9807 9822 9819
subst 9808 9816 9814 9820 9823
subst 9808 9814 9809 9815 9824
subst 9808 9809 8838 9813 9825
= 9786 671
refl 83
law 9828
subst 9827 59 64 8562 9829
subst 9797 9807 8838 9826 9830
subst 9797 8838 7447 9806 9831
refl 9785
law 9833
subst 9796 83 7447 9832 9834
subst 9788 9789 729 9795 9835
spec 7846 59 7849
subst 9784 9785 729 9836 9837
gen 9838
gen 9839
gen 9840
gen 9841
mp 734 9782 9842
intro 9843
spec 716 1 1200
mp 662 9845 1200
* 168 1
* 17 8467
s 9848
= 9847 9849
imp 9850 89
all 9851
imp 9852 89
s 59
* 6 9854
= 9855 720
spec 9851 9854 1200
s 64
* 193 9858
* 1 1
* 1 9860
s 9861
= 9859 9862
subst 1907 5 193 1200 1909
* 6 5
s 9865
* 374 9866
= 9867 1
+ 9860 9861
+ 9860 9869
+ 9860 9870
+ 1 9871
+ 1 9872
+ 1 9873
+ 51 9874
+ 51 9875
* 193 193
* 193 9877
s 9878
* 6 6
* 6 9880
s 9881
= 1 9882
= 9882 1
+ 9875 51
+ 718 719
+ 718 9886
+ 718 9887
+ 5 9888
+ 5 9889
+ 5 9890
+ 51 9891
+ 9892 51
= 9893 1
+ 9874 51
+ 51 9895
+ 9891 51
+ 51 9897
= 9898 341
= 9897 1
+ 51 9873
+ 1 9901
spec 7975 9873 7977
+ 9873 51
+ 1 9904
+ 9890 51
+ 5 9906
= 9907 8
= 9906 1
+ 51 9872
+ 1 9910
spec 7975 9872 7977
+ 9872 51
+ 1 9913
+ 9889 51
+ 5 9915
= 9916 8
= 9915 1
+ 51 9871
+ 1 9919
spec 7975 9871 7977
+ 9871 51
+ 1 9922
+ 9888 51
+ 5 9924
= 9925 8
= 9924 1
+ 51 9870
+ 9860 9928
+ 718 341
+ 718 1
+ 51 9931
= 9930 9932
+ 8467 8
+ 8467 1
+ 5 9935
= 9934 9936
all 9937
spec 34 9860 1200
spec 9938 51 9939
spec 9933 9870 9940
+ 9870 51
+ 9860 9942
+ 9887 51
+ 718 9944
= 9945 9931
= 9944 1
+ 51 9869
+ 9860 9948
spec 9933 9869 9940
+ 9869 51
+ 9860 9951
+ 9886 51
+ 718 9953
= 9954 9931
= 9953 1
+ 51 9861
+ 9860 9957
spec 9933 9861 9940
+ 9861 51
+ 9860 9960
+ 719 51
+ 718 9962
= 9963 9931
+ 719 1
+ 1 719
= 9965 9966
spec 15 9861 1200
spec 9967 51 9968
refl 9961
law 9970
subst 9964 9960 9957 9969 9971
+ 9886 1
+ 718 9965
= 9973 9974
+ 8467 5
+ 9976 1
= 9977 9934
all 9978
spec 23 9860 1200
spec 9979 9861 9980
spec 9975 51 9981
subst 9956 9961 9958 9972 9982
subst 9956 9958 9948 9959 9983
refl 9952
law 9985
subst 9955 9951 9948 9984 9986
+ 9887 1
+ 718 9973
= 9988 9989
spec 9979 9869 9980
spec 9990 51 9991
subst 9947 9952 9949 9987 9992
subst 9947 9949 9928 9950 9993
refl 9943
law 9995
subst 9946 9942 9928 9994 9996
+ 9888 1
+ 718 9988
= 9998 9999
spec 9979 9870 9980
spec 10000 51 10001
subst 9927 9943 9929 9997 10002
subst 9927 9929 9919 9941 10003
refl 9923
law 10005
subst 9926 9922 9919 10004 10006
+ 9889 1
+ 5 9998
= 10008 10009
spec 22 9871 6449
spec 10010 51 10011
subst 9918 9923 9920 10007 10012
subst 9918 9920 9910 9921 10013
refl 9914
law 10015
subst 9917 9913 9910 10014 10016
+ 9890 1
+ 5 10008
= 10018 10019
spec 22 9872 6449
spec 10020 51 10021
subst 9909 9914 9911 10017 10022
subst 9909 9911 9901 9912 10023
refl 9905
law 10025
subst 9908 9904 9901 10024 10026
+ 9891 1
+ 5 10018
= 10028 10029
spec 22 9873 6449
spec 10030 51 10031
subst 9900 9905 9902 10027 10032
subst 9900 9902 9875 9903 10033
refl 9896
law 10035
subst 9899 9895 9875 10034 10036
+ 9892 1
+ 51 10028
= 10038 10039
spec 8517 9874 8518
spec 10040 51 10041
subst 9894 9896 9876 10037 10042
s 9875
= 1 9893
+ 9875 0
s 10046
+ 9892 0
s 10048
= 10049 193
add0 9875
law 10051
refl 10047
law 10053
subst 10050 10046 9875 10052 10054
addS 9875 0
law 10056
subst 9894 10047 10044 10055 10057
refl 9885
law 10059
subst 10045 9885 10044 10058 10060
= 9882 193
= 9881 1
+ 1 9860
+ 1 10064
+ 51 10065
* 341 10066
+ 5 718
+ 5 10068
+ 51 10069
* 6666 10070
= 10071 1
+ 1 9870
+ 10066 10073
+ 5 9887
+ 10070 10075
= 10076 1
+ 10065 10073
+ 51 10078
+ 10069 10075
+ 51 10080
= 10081 341
= 10080 1
+ 10064 10073
+ 1 10084
+ 10068 10075
+ 5 10086
= 10087 8
= 10086 1
+ 9860 10073
+ 1 10090
+ 718 10075
+ 5 10092
= 10093 8
+ 718 8
+ 5 9931
= 10095 10096
spec 9938 1 9939
spec 10097 9870 10098
refl 10091
law 10100
subst 10094 10090 9872 10099 10101
+ 10068 1
= 10103 10096
spec 22 9860 6449
spec 10104 10073 10105
subst 10089 10091 9873 10102 10106
refl 10085
law 10108
subst 10088 10084 9873 10107 10109
+ 10069 1
+ 5 10103
= 10111 10112
spec 22 10064 6449
spec 10113 10073 10114
subst 10083 10085 9874 10110 10115
refl 10079
law 10117
subst 10082 10078 9874 10116 10118
+ 10070 1
+ 51 10111
= 10120 10121
spec 8517 10065 8518
spec 10122 10073 10123
subst 10077 10079 9875 10119 10124
* 51 10066
* 1 10066
+ 10126 10127
* 51 10070
* 5 10070
+ 10129 10130
= 10131 1
+ 10066 10127
+ 10070 10130
= 10134 10120
= 10130 1
* 1 10065
+ 52 10137
* 5 10069
+ 6500 10139
= 10140 1
+ 1 10137
+ 5 10139
= 10143 8
= 10139 1
* 1 10064
+ 9860 10146
* 5 10068
+ 718 10148
= 10149 9931
* 5 8
+ 718 59
= 10151 10152
spec 73 1 6554
spec 10153 9860 10154
refl 10147
law 10156
subst 10150 10146 9869 10155 10157
spec 10153 10064 10154
subst 10145 10147 9870 10158 10159
refl 10142
law 10161
subst 10144 10137 9870 10160 10162
+ 1 10139
= 10140 10164
refl 10138
law 10166
subst 10165 52 1 6562 10167
subst 10141 10142 10073 10163 10168
spec 6569 10065 6570
subst 10136 10138 10073 10169 10170
refl 10133
law 10172
subst 10135 10127 10073 10171 10173
+ 1 10130
= 10131 10175
= 10129 1
* 51 10065
+ 8642 10178
* 51 10069
+ 8642 10180
= 10181 1
+ 51 10178
+ 51 10180
= 10184 341
= 10180 1
* 51 10064
+ 55 10187
* 51 10068
+ 342 10189
= 10190 1
+ 1 10187
+ 5 10189
= 10193 8
= 10189 1
* 51 9860
+ 55 10196
* 51 718
+ 342 10198
= 10199 1
+ 1 10196
+ 5 10198
= 10202 8
spec 56 9860 1200
refl 10201
law 10205
subst 10203 10196 9860 10204 10206
+ 1 10198
= 10199 10208
refl 10197
law 10210
subst 10209 55 1 7054 10211
subst 10200 10201 10064 10207 10212
spec 7943 1 7944
spec 7942 9860 10214
subst 10195 10197 10064 10213 10215
refl 10192
law 10217
subst 10194 10187 10064 10216 10218
+ 1 10189
= 10190 10220
refl 10188
law 10222
subst 10221 55 1 7054 10223
subst 10191 10192 10065 10219 10224
spec 7942 10064 10214
subst 10186 10188 10065 10225 10226
refl 10183
law 10228
subst 10185 10178 10065 10227 10229
+ 1 10180
= 10181 10231
refl 10179
law 10233
subst 10232 8642 51 8657 10234
subst 10182 10183 10066 10230 10235
spec 8664 10065 8665
subst 10177 10179 10066 10236 10237
refl 10128
law 10239
subst 10176 10126 10066 10238 10240
subst 10132 10133 10074 10174 10241
spec 6670 1 6671
spec 6669 10066 10243
subst 10072 10128 10074 10242 10244
subst 10072 10074 9875 10125 10245
* 341 9877
* 6666 9880
= 10248 6667
= 9880 1
* 341 341
* 6666 6666
= 10252 1
+ 341 10064
spec 8516 10064 9103
* 1 341
+ 8662 10256
* 51 6666
* 5 6666
+ 10258 10259
= 10260 1
+ 341 10256
+ 6666 10259
= 10263 8515
= 10259 1
+ 52 9860
+ 6500 718
+ 1 718
= 10267 10268
refl 10266
law 10270
subst 10269 52 1 6562 10271
spec 6569 1 6570
subst 10265 10266 10064 10272 10273
refl 10262
law 10275
subst 10264 10256 10064 10274 10276
+ 1 10259
= 10260 10278
= 10258 1
+ 8642 342
= 10281 1
+ 51 55
+ 51 342
= 10284 341
refl 10283
law 10286
subst 10285 55 1 7054 10287
+ 1 342
= 10281 10289
refl 8663
law 10291
subst 10290 8642 51 8657 10292
subst 10282 10283 341 10288 10293
spec 8664 1 8665
subst 10280 8663 341 10294 10295
refl 10257
law 10297
subst 10279 8662 341 10296 10298
subst 10261 10262 10254 10277 10299
spec 6669 341 10243
subst 10253 10257 10254 10300 10301
subst 10253 10254 10066 10255 10302
* 341 193
* 6666 6
= 10305 6667
refl 10304
law 10307
subst 10306 193 341 9125 10308
* 1 6
= 9880 10310
refl 9877
law 10312
subst 10311 193 341 9125 10313
subst 10250 10304 10251 10309 10314
subst 10250 10251 10066 10303 10315
refl 10247
law 10317
subst 10249 9877 10066 10316 10318
* 1 9880
= 9881 10320
refl 9878
law 10322
subst 10321 193 341 9125 10323
subst 10063 10247 10067 10319 10324
subst 10063 10067 9875 10246 10325
refl 9879
law 10327
subst 10062 9878 9875 10326 10328
subst 9884 10044 9885 10061 10329
subst 9884 9885 9876 10043 10330
subst 9883 9879 9876 10331 10328
+ 51 341
+ 51 10064
* 10333 10334
+ 51 6666
+ 51 10068
* 10336 10337
= 10338 1
+ 1 10073
+ 51 10340
+ 10334 10341
+ 5 10075
+ 51 10343
+ 10337 10344
= 10345 1
+ 10064 10341
+ 51 10347
+ 10068 10344
+ 51 10349
= 10350 341
= 10349 1
+ 9860 10341
+ 1 10353
+ 718 10344
+ 5 10355
= 10356 8
= 10355 1
+ 9860 10340
+ 51 10359
+ 718 10343
+ 51 10361
= 10362 341
= 10361 1
spec 10097 10073 10098
subst 10364 10091 9873 10102 10365
refl 10360
law 10367
subst 10363 10359 9873 10366 10368
spec 9933 10340 9940
subst 10358 10360 9901 10369 10370
refl 10354
law 10372
subst 10357 10353 9901 10371 10373
spec 10104 10341 10105
subst 10352 10354 9902 10374 10375
subst 10352 9902 9875 9903 10376
refl 10348
law 10378
subst 10351 10347 9875 10377 10379
+ 10337 1
+ 51 10103
= 10381 10382
spec 8517 10064 8518
spec 10383 10341 10384
subst 10346 10348 9876 10380 10385
* 51 10334
* 341 10334
+ 10387 10388
* 51 10337
* 6666 10337
+ 10390 10391
= 10392 1
+ 10334 10388
+ 10337 10391
= 10395 10381
= 10391 1
+ 1 9869
+ 10334 10398
+ 5 9886
+ 10337 10400
= 10401 1
+ 10064 10398
+ 51 10403
+ 10068 10400
+ 51 10405
= 10406 341
= 10405 1
+ 9860 10398
+ 1 10409
+ 718 10400
+ 5 10411
= 10412 8
spec 10097 9869 10098
refl 10410
law 10415
subst 10413 10409 10073 10414 10416
spec 10104 10398 10105
subst 10408 10410 10340 10417 10418
refl 10404
law 10420
subst 10407 10403 10340 10419 10421
spec 10383 10398 10384
subst 10402 10404 10341 10422 10423
* 1 10334
+ 10387 10425
* 5 10337
+ 10390 10427
= 10428 1
+ 10334 10425
+ 10337 10427
= 10431 10381
= 10427 1
+ 52 10146
+ 6500 10148
= 10435 1
+ 1 10146
+ 5 10148
= 10438 8
refl 10437
law 10440
subst 10439 10146 9869 10155 10441
+ 1 10148
= 10435 10443
refl 10434
law 10445
subst 10444 52 1 6562 10446
subst 10436 10437 10398 10442 10447
spec 6569 10064 6570
subst 10433 10434 10398 10448 10449
refl 10430
law 10451
subst 10432 10425 10398 10450 10452
+ 1 10427
= 10428 10454
= 10390 1
+ 8642 10187
+ 8642 10189
= 10458 1
+ 51 10187
+ 51 10189
= 10461 341
refl 10460
law 10463
subst 10462 10187 10064 10216 10464
= 10458 10220
refl 10457
law 10467
subst 10466 8642 51 8657 10468
subst 10459 10460 10334 10465 10469
spec 8664 10064 8665
subst 10456 10457 10334 10470 10471
refl 10426
law 10473
subst 10455 10387 10334 10472 10474
subst 10429 10430 10399 10453 10475
spec 6669 10334 10243
subst 10397 10426 10399 10476 10477
subst 10397 10399 10341 10424 10478
refl 10394
law 10480
subst 10396 10388 10341 10479 10481
+ 1 10391
= 10392 10483
refl 10389
law 10485
subst 10484 10387 10334 10472 10486
subst 10393 10394 10342 10482 10487
* 10336 1
+ 55 6667
= 10489 10490
spec 6670 341 6671
spec 10491 10334 10492
subst 10339 10389 10342 10488 10493
subst 10339 10342 9876 10386 10494
* 193 1
s 10496
* 10333 10497
* 10336 9866
= 10499 10489
= 9866 1
+ 10064 51
+ 10068 51
= 10503 1
+ 51 9860
+ 1 10505
spec 7975 9860 7977
+ 9860 51
+ 1 10508
+ 718 51
+ 5 10510
= 10511 8
= 9931 10268
spec 15 9860 1200
spec 10513 51 10514
refl 10509
law 10516
subst 10512 10508 10505 10515 10517
spec 10104 51 10105
subst 10504 10509 10506 10518 10519
subst 10504 10506 10334 10507 10520
s 10064
= 1 10503
+ 10064 0
s 10524
+ 10068 0
s 10526
= 10527 193
add0 10064
law 10529
refl 10525
law 10531
subst 10528 10524 10064 10530 10532
addS 10064 0
law 10534
subst 10504 10525 10522 10533 10535
refl 10502
law 10537
subst 10523 10502 10522 10536 10538
= 9866 193
= 9865 1
* 341 1
* 6666 5
= 10543 1
+ 55 9860
+ 342 718
= 10546 10268
refl 10545
law 10548
subst 10547 55 1 7054 10549
spec 6669 1 10243
subst 10544 10545 10064 10550 10551
= 9865 64
refl 10496
law 10554
subst 10553 193 341 9125 10555
subst 10541 10542 10064 10552 10556
refl 10497
law 10558
subst 10540 10496 10064 10557 10559
subst 10501 10522 10502 10539 10560
subst 10501 10502 10334 10521 10561
refl 10498
law 10563
subst 10500 10497 10334 10562 10564
* 1 9866
= 9867 10566
s 193
= 374 1
+ 341 51
+ 6666 51
= 10571 1
+ 51 9106
+ 51 9081
= 10574 341
refl 10573
law 10576
subst 10575 9106 341 9108 10577
spec 8516 51 9103
subst 10572 10573 10333 10578 10579
s 341
= 1 10571
+ 341 0
s 10583
+ 6666 0
s 10585
= 10586 193
add0 341
law 10588
refl 10584
law 10590
subst 10587 10583 341 10589 10591
addS 341 0
law 10593
subst 10572 10584 10581 10592 10594
refl 10570
law 10596
subst 10582 10570 10581 10595 10597
= 374 193
refl 10568
law 10600
subst 10599 193 341 9125 10601
subst 10569 10581 10570 10598 10602
subst 10569 10570 10333 10580 10603
* 10568 10497
refl 10605
law 10606
subst 10567 10568 10333 10604 10607
subst 9868 10498 10335 10565 10608
subst 9868 10335 9876 10495 10609
subst 9868 9876 9879 10332 10610
subst 9863 193 5 9864 10611
mp 9856 9857 10612
intro 10613
mp 9853 1200 10614
intro 10615
gen 10616
mp 196 9846 10617
intro 10618
dne 10619
intro 10620
gen 10621
mp 726 9844 10622
intro 10623
spec 198 1 1200
= 0 1
imp 10626 89
imp 662 10627
spec 189 0 1200
spec 10628 1 10629
mp 662 10630 1200
subst 1123 1 0 1200 8364
mp 10626 10631 10632
intro 10633
mp 192 10625 10634
intro 10635
gen 10636
mp 717 10624 10637
intro 10638
= 8 246
imp 10640 89
all 10641
imp 10642 89
imp 10643 701
imp 662 10644
all 10645
imp 10646 705
imp 10647 89
imp 10648 89
imp 662 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 713 10654
all 10655
= 8 0
imp 10657 89
all 10658
imp 10659 89
imp 10660 701
imp 662 10661
all 10662
imp 10663 200
imp 10664 89
imp 10665 89
imp 662 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
ind 713
= 59 168
imp 10673 89
all 10674
imp 10675 89
imp 10660 10676
imp 662 10677
all 10678
imp 102 89
imp 10679 10680
imp 10681 89
imp 10682 89
imp 445 10683
imp 10684 89
spec 10669 193 1200
mp 445 1200 9047
= 341 0
imp 10688 89
all 10689
imp 10690 89
spec 181 0 1200
imp 108 662
imp 658 10693
all 10694
spec 125 51 1200
spec 10695 1 10696
spec 10694 0 10697
mp 662 10698 1200
mp 10660 10699 1200
mp 10691 10692 10700
intro 10701
dne 10702
intro 10703
intro 10704
gen 10705
mp 10679 1200 10706
mp 102 10707 2533
intro 10708
mp 10682 10687 10709
intro 10710
mp 10685 10686 10711
intro 10712
mp 10671 10672 10713
= 8 223
imp 10715 89
all 10716
imp 10717 89
imp 10718 701
imp 662 10719
all 10720
imp 906 89
imp 10721 10722
imp 10723 89
imp 10724 89
imp 662 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
* 5 168
= 341 10731
imp 10732 89
all 10733
imp 10734 89
* 17 246
= 59 10736
imp 10737 89
all 10738
imp 10739 89
imp 10643 10740
imp 662 10741
all 10742
= 113 10731
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10743 10748
imp 10749 89
imp 10750 89
imp 10735 10751
imp 10752 89
spec 10728 10310 1200
= 341 168
imp 10755 89
all 10756
imp 10757 89
spec 669 1 1200
spec 668 6 10759
mp 662 10760 1200
spec 445 5 1200
mp 10758 10761 10762
mp 10735 1200 10763
= 1 168
imp 10765 89
= 70 112
imp 10767 89
all 10768
imp 10769 89
= 70 148
imp 10771 89
all 10772
imp 10773 89
imp 10770 10774
spec 682 1 1200
spec 681 5 10776
spec 10775 168 10777
imp 742 369
imp 662 10779
spec 10780 1 1200
mp 662 10781 1200
spec 684 17 8347
spec 209 168 8345
mp 10643 10784 1200
mp 10766 10785 1200
mp 263 10783 10786
mp 697 10782 10787
mp 701 10778 10788
mp 10740 1200 10789
intro 10790
= 64 10731
spec 10738 5 1200
= 8470 10736
subst 1123 1 168 1200 8364
* 1 246
= 251 10796
spec 66 168 1200
spec 10797 5 10798
subst 10794 168 1 10795 10799
mp 10792 10793 10800
intro 10801
mp 10740 1200 10802
intro 10803
mp 10766 10791 10804
intro 10805
dne 10806
intro 10807
intro 10808
gen 10809
mp 10743 1200 10810
= 8 10731
imp 10812 89
all 10813
imp 10814 89
spec 4912 1 4913
spec 5967 10310 10816
mp 121 10817 1200
spec 692 1 1200
spec 691 6 10819
mp 10758 10820 10762
mp 10815 10818 10821
mp 10747 10811 10822
intro 10823
mp 10750 10764 10824
intro 10825
mp 10753 10754 10826
intro 10827
intro 10828
mp 121 1200 1200
intro 10830
intro 10831
mp 706 1200 10832
intro 10833
dne 10834
mp 121 10829 10835
intro 10836
mp 704 1200 1200
intro 10838
intro 10839
mp 706 1200 10840
intro 10841
dne 10842
mp 704 10837 10843
intro 10844
mp 707 1200 1200
intro 10846
intro 10847
mp 709 1200 10848
intro 10849
dne 10850
mp 707 10845 10851
intro 10852
mp 709 1200 5084
intro 10854
dne 10855
mp 662 10853 10856
intro 10857
mp 710 10858 1200
mp 10730 1200 10859
intro 10860
gen 10861
mp 712 1200 10862
intro 10863
dne 10864
intro 10865
gen 10866
mp 10656 10714 10867
gen 10868
mp 715 10639 10869
intro 10870
+ 6503 1
= 10872 69
imp 10873 89
all 10874
imp 10875 89
= 25 6503
imp 10877 89
all 10878
imp 10879 89
= 113 7331
imp 10881 89
all 10882
imp 10883 89
+ 7331 1
= 10885 5
imp 10886 89
all 10887
imp 10888 89
imp 10889 121
imp 10884 10890
spec 5968 6500 5969
spec 10891 59 10892
= 5 6500
spec 1716 6500 1717
= 1 6503
refl 6500
law 10897
subst 10896 6500 5 6526 10898
mp 10894 10895 10899
mp 10880 10893 10900
= 10885 148
imp 10902 89
all 10903
imp 10904 89
imp 662 10905
imp 8158 10906
= 147 7342
imp 10908 89
all 10909
imp 10910 89
imp 108 10911
imp 2442 10912
all 10913
= 1368 112
imp 10915 89
all 10916
imp 10917 89
* 225 17
+ 10919 1
= 10920 148
imp 10921 89
all 10922
imp 10923 89
imp 108 10924
imp 10918 10925
all 10926
all 10927
spec 157 5 1200
spec 10928 5 10929
spec 10914 51 10930
spec 10907 1 10931
mp 5119 10932 5121
mp 662 10933 1200
mp 10876 10901 10934
intro 10935
gen 10936
gen 10937
mp 693 10871 10938
intro 10939
+ 2372 1
= 10941 9081
imp 10942 89
all 10943
imp 10944 89
= 2313 18
imp 10946 89
all 10947
imp 10948 89
imp 10949 1979
all 10950
spec 166 5 1200
spec 10951 1 10952
spec 164 51 10953
= 169 9081
imp 10955 89
all 10956
imp 10957 89
= 10941 168
imp 10959 89
all 10960
imp 10961 89
+ 2377 1
= 10963 246
imp 10964 89
all 10965
imp 10966 89
= 10963 5
imp 10968 89
all 10969
imp 10970 89
imp 2553 10971
imp 10967 10972
+ 2297 1
= 10974 17
imp 10975 89
all 10976
imp 10977 89
= 10974 5
imp 10979 89
all 10980
imp 10981 89
imp 108 10982
imp 10978 10983
all 10984
spec 125 9081 1200
spec 10985 6 10986
spec 10973 9106 10987
= 9081 6
imp 9084 10971
spec 110 9081 1200
spec 10990 6 10991
refl 6
law 10993
subst 10765 6 6666 9096 10994
subst 9084 6666 6 10995 9082
mp 10989 10992 10996
mp 10962 10988 10997
= 7 9081
imp 10999 89
all 11000
imp 11001 89
= 414 168
imp 11003 89
all 11004
imp 11005 89
imp 186 2553
imp 11006 11007
spec 5182 193 5183
spec 11008 9106 11009
mp 173 11010 1200
= 193 9106
spec 2562 9106 2563
subst 9109 9106 341 9108 9123
subst 2561 341 9106 11014 9125
mp 11012 11013 11015
mp 11002 11011 11016
mp 10958 10998 11017
mp 10945 10954 11018
intro 11019
gen 11020
gen 11021
mp 686 10940 11022
intro 11023
= 6995 727
imp 11025 89
all 11026
imp 11027 89
* 112 64
= 11029 69
spec 11026 64 1200
* 127 7148
= 11032 1
* 671 5
* 7342 17
= 11035 8470
refl 11034
law 11037
subst 11036 671 17 1200 11038
= 1 11035
spec 7847 1 7848
spec 7377 5 11041
subst 11040 11034 11029 11042 11038
subst 11033 11034 69 11039 11043
mp 11030 11031 11044
intro 11045
mp 11028 1200 11046
intro 11047
gen 11048
mp 674 1200 11049
intro 11050
dne 11051
intro 11052
gen 11053
gen 11054
gen 11055
mp 683 11024 11056
intro 11057
+ 8642 1
= 11059 69
imp 11060 89
all 11061
imp 11062 89
= 341 8642
imp 11064 89
all 11065
imp 11066 89
= 11059 5
imp 11068 89
all 11069
imp 11070 89
imp 11071 662
imp 11067 11072
spec 10695 8642 10696
spec 11073 59 11074
= 51 8642
= 51 1
imp 11077 662
spec 110 51 1200
spec 11078 8642 11079
= 1 8642
refl 8642
law 11082
subst 11081 8642 51 8657 11083
mp 11076 11080 11084
mp 11067 11075 11085
= 11059 148
imp 11087 89
all 11088
imp 11089 89
imp 662 11090
imp 844 11091
= 6025 7342
imp 11093 89
all 11094
imp 11095 89
imp 108 11096
imp 738 11097
all 11098
spec 6040 5 6041
spec 11099 51 11100
spec 11092 1 11101
mp 658 11102 1200
mp 662 11103 1200
mp 11063 11086 11104
intro 11105
intro 11106
gen 11107
gen 11108
mp 670 11058 11109
intro 11110
= 0 349
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 347 11116
imp 11117 89
imp 572 371
all 11119
= 0 384
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 382 11125
imp 11126 89
imp 11120 11127
imp 11120 89
= 0 398
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 397 11134
imp 11135 89
imp 11129 11136
imp 11137 89
imp 11128 11138
imp 11139 89
imp 5155 11140
imp 360 11141
all 11142
all 11143
imp 11118 89
imp 11144 11145
imp 11146 89
imp 11147 89
imp 11118 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
spec 651 0 1200
* 51 0
s 11155
= 341 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 0
= 0 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
* 168 0
s 11170
= 7 11171
imp 11172 89
all 11173
imp 11174 89
* 1 11171
+ 11176 5
= 0 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11175 11182
imp 11183 89
* 376 0
s 11185
= 375 11186
imp 11187 89
all 11188
imp 11189 89
* 1 11186
+ 11191 6
= 0 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 11190 11197
imp 11198 89
imp 1042 11199
= 7 11186
imp 11201 89
all 11202
imp 11203 89
+ 11191 5
= 0 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
imp 1043 11212
imp 11213 89
imp 11200 11214
imp 11215 89
imp 11184 11216
imp 360 11217
all 11218
all 11219
imp 11169 89
imp 11220 11221
imp 11222 89
imp 11223 89
imp 11169 11224
imp 11225 89
spec 11151 0 1200
+ 51 0
= 11228 11156
spec 11158 0 1200
= 11228 1
= 1 11156
= 11156 193
mul0 51
law 11234
refl 11156
law 11236
subst 11233 11155 0 11235 11237
subst 11232 11156 51 11238 11237
add0 51
law 11240
subst 11231 51 11156 11239 11241
mp 11229 11230 11242
intro 11243
mp 11160 1200 11244
* 0 11156
+ 11246 0
= 0 11247
spec 11164 0 1200
= 1 11247
= 11247 1
+ 0 0
add0 0
law 11253
= 11247 9111
= 11246 1
* 0 51
spec 49 51 1200
= 11246 48
refl 11246
law 11260
subst 11259 11156 51 11238 11261
subst 11256 11257 0 11258 11262
refl 11247
law 11264
subst 11255 11246 0 11263 11265
subst 11251 11252 0 11254 11266
subst 11250 11247 0 11267 11265
mp 11248 11249 11268
intro 11269
mp 11166 11245 11270
intro 11271
mp 11169 1200 11272
mp 11220 1200 5195
mp 11169 11274 11272
intro 11275
mp 11223 11273 11276
intro 11277
mp 11226 11227 11278
intro 11279
mp 11153 11154 11280
intro 11281
gen 11282
mp 654 11111 11283
intro 11284
imp 1120 104
imp 3005 11286
all 11287
all 11288
imp 623 11289
all 11290
imp 360 489
all 11292
all 11293
= 224 343
imp 11295 89
all 11296
imp 11297 89
+ 348 127
= 17 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
imp 11306 89
imp 11294 11307
imp 11308 89
imp 11309 89
imp 356 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 11294 427
imp 11319 89
imp 11320 89
imp 356 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 104
imp 11318 11330
all 11331
all 11332
ind 623
imp 360 538
all 11335
all 11336
imp 11337 427
imp 11338 89
imp 11339 89
imp 356 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 191
spec 440 17 1200
spec 11349 1 11350
mp 11329 11351 1200
subst 1123 1 0 11352 8364
spec 11349 5 11350
mp 11318 11354 1200
subst 1715 0 1 11353 11355
intro 11356
intro 11357
gen 11358
gen 11359
mp 11333 11334 11360
= 17 193
imp 2916 11362
imp 3008 1715
imp 11364 89
imp 11363 11365
imp 11366 89
imp 11367 89
imp 1776 11368
imp 11369 89
imp 11370 89
all 11371
imp 629 370
imp 365 11373
all 11374
imp 11375 194
imp 11375 89
imp 11377 104
imp 11378 89
imp 11376 11379
imp 11380 89
imp 11381 89
imp 1826 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 2844 11387
imp 480 577
all 11389
imp 11390 194
imp 11390 89
imp 11392 104
imp 11393 89
imp 11391 11394
imp 11395 89
imp 11396 89
imp 1854 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 3021 11402
all 11403
spec 594 112 1200
spec 11404 17 11405
spec 11388 5 11406
mp 3005 11407 1200
imp 11375 11362
imp 11377 1715
imp 11410 89
imp 11409 11411
imp 11412 89
imp 11413 89
imp 1826 11414
imp 11415 89
imp 11416 89
all 11417
imp 3320 194
imp 3322 104
imp 11420 89
imp 11419 11421
imp 11422 89
imp 11423 89
imp 1452 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 2906 11429
imp 475 1276
all 11431
all 11432
imp 11433 509
imp 11434 89
imp 11435 89
imp 356 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 524 1335
all 11445
all 11446
imp 11447 557
imp 11448 89
imp 11449 89
imp 356 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 529 577
all 11459
imp 11460 194
imp 11460 89
imp 11462 104
imp 11463 89
imp 11461 11464
imp 11465 89
imp 11466 89
imp 11458 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11444 11472
all 11473
spec 594 127 1200
spec 11474 112 11475
spec 11430 5 11476
mp 2820 11477 1200
= 112 17
mp 11410 1200 1200
intro 11480
intro 11481
mp 11412 1200 11482
intro 11483
dne 11484
mp 11377 11485 1200
subst 6317 17 1 11486 6324
= 1390 1427
imp 11488 89
all 11489
imp 11490 89
+ 1432 225
= 17 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11491 11497
imp 11498 89
imp 11499 89
imp 1424 11500
imp 11501 89
imp 11502 89
imp 356 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 1452 1715
imp 11511 11512
= 169 1212
imp 11514 89
all 11515
imp 11516 89
imp 11517 1335
all 11518
all 11519
* 2847 5
s 11521
= 224 11522
imp 11523 89
all 11524
imp 11525 89
* 1 11522
+ 11527 127
= 17 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11526 11533
imp 11534 89
imp 11535 89
imp 11520 11536
imp 11537 89
imp 11538 89
imp 356 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
= 414 11522
imp 11548 89
all 11549
imp 11550 89
+ 11527 112
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 89
imp 11520 11560
imp 11561 89
imp 11562 89
imp 356 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 104
imp 11547 11572
all 11573
spec 11574 5 1200
spec 11513 1 11575
mp 1802 11576 1200
mp 1826 11577 1200
subst 1715 1 17 11487 11578
= 112 6
imp 11375 11580
= 112 5
imp 11377 11582
imp 11583 89
imp 11581 11584
mp 11583 1200 1200
intro 11586
intro 11587
mp 11585 1200 11588
intro 11589
dne 11590
mp 11377 11591 1200
subst 5622 5 17 11579 11592
mp 11479 1200 11593
intro 11594
mp 11409 1200 1200
intro 11596
intro 11597
mp 11412 1200 11598
intro 11599
dne 11600
mp 11375 11601 1200
subst 6317 17 193 11602 6324
= 168 193
subst 11604 5 1 11578 10994
subst 9080 193 17 11603 11605
mp 11581 1200 1200
intro 11607
intro 11608
mp 11585 1200 11609
intro 11610
dne 11611
mp 11375 11612 1200
subst 5622 6 17 11606 11613
mp 11479 1200 11614
intro 11615
mp 11377 11595 11616
intro 11617
dne 11618
intro 11619
mp 11413 1200 1200
intro 11621
intro 11622
mp 11415 1200 11623
intro 11624
dne 11625
mp 11413 11620 11626
intro 11627
mp 1826 1200 1200
intro 11629
intro 11630
mp 11415 1200 11631
intro 11632
dne 11633
mp 1826 11628 11634
intro 11635
mp 11416 11636 1200
mp 11479 1200 11637
intro 11638
gen 11639
mp 11418 11478 11640
intro 11641
dne 11642
intro 11643
mp 11367 1200 1200
intro 11645
intro 11646
mp 11369 1200 11647
intro 11648
dne 11649
mp 11367 11644 11650
intro 11651
mp 1776 1200 1200
intro 11653
intro 11654
mp 11369 1200 11655
intro 11656
dne 11657
mp 1776 11652 11658
intro 11659
mp 11370 11660 1200
mp 37 1200 11661
intro 11662
gen 11663
mp 11372 11408 11664
intro 11665
dne 11666
intro 11667
intro 11668
gen 11669
gen 11670
intro 11671
gen 11672
mp 11291 11361 11673
gen 11674
mp 625 11285 11675
intro 11676
imp 11372 89
= 112 193
imp 11375 11679
= 112 1
imp 11377 11681
imp 11682 89
imp 11680 11683
imp 11684 89
imp 11685 89
imp 1826 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
s 9715
= 7 11692
imp 11693 89
all 11694
imp 11695 89
* 1 11692
+ 11697 5
= 112 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 11696 11703
imp 11704 89
imp 11705 89
all 11706
imp 3352 89
all 11708
imp 11709 89
all 11710
spec 468 5 1200
spec 11711 1 11712
spec 466 112 11713
= 127 193
imp 3320 11715
imp 3322 5622
imp 11717 89
imp 11716 11718
imp 11719 89
imp 11720 89
imp 1452 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
spec 11724 1 1200
= 127 349
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 347 11732
imp 11733 89
= 470 285
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 283 11739
imp 11740 89
= 470 384
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 382 11746
imp 11747 89
imp 1145 11748
= 470 398
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 397 11754
imp 11755 89
imp 1147 11756
imp 11757 89
imp 11749 11758
imp 11759 89
imp 11741 11760
imp 1722 11761
all 11762
all 11763
= 169 1727
imp 11765 89
all 11766
imp 11767 89
+ 1732 17
= 127 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 11768 11774
imp 11775 89
imp 11776 89
imp 11764 11777
imp 11778 89
imp 11779 89
imp 11734 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
spec 1824 17 1200
= 341 3433
imp 11787 89
all 11788
imp 11789 89
+ 3438 0
= 112 11791
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11790 11796
imp 11797 89
* 376 127
s 11799
= 375 11800
imp 11801 89
all 11802
imp 11803 89
* 1 11800
+ 11805 6
= 225 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11804 11811
imp 11812 89
imp 531 11813
= 7 11800
imp 11815 89
all 11816
imp 11817 89
+ 11805 5
= 225 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11818 11824
imp 11825 89
imp 533 11826
imp 11827 89
imp 11814 11828
imp 11829 89
imp 1015 11830
imp 524 11831
all 11832
all 11833
imp 11834 11706
imp 11835 89
imp 11836 89
imp 11798 11837
imp 11838 89
spec 11783 5 1200
mp 11798 1200 1200
= 414 1425
imp 11842 89
all 11843
imp 11844 89
* 1049 225
s 11846
= 375 11847
imp 11848 89
all 11849
imp 11850 89
* 1 11847
+ 11852 6
= 470 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11851 11858
imp 11859 89
imp 2255 11860
= 7 11847
imp 11862 89
all 11863
imp 11864 89
+ 11852 5
= 470 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11865 11871
imp 11872 89
imp 2257 11873
imp 11874 89
imp 11861 11875
imp 11876 89
imp 4457 11877
imp 11845 11878
* 376 470
s 11880
= 375 11881
imp 11882 89
all 11883
imp 11884 89
* 1 11881
+ 11886 6
= 361 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11885 11892
imp 11893 89
imp 1218 11894
= 7 11881
imp 11896 89
all 11897
imp 11898 89
+ 11886 5
= 361 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 1220 11907
imp 11908 89
imp 11895 11909
imp 11910 89
imp 873 11911
imp 2851 11912
all 11913
spec 11914 5 1200
spec 11879 1 11915
= 2467 1085
imp 11917 89
all 11918
imp 11919 89
imp 4697 2553
imp 4963 11921
spec 5182 470 5183
spec 11922 471 11923
mp 524 11924 1200
spec 102 470 1200
mp 11920 11925 11926
mp 1089 11916 11927
mp 1015 11928 1200
intro 11929
intro 11930
gen 11931
gen 11932
mp 11834 1200 11933
mp 11705 11934 1200
intro 11935
mp 11836 11841 11936
intro 11937
mp 11839 11840 11938
intro 11939
mp 11785 11786 11940
intro 11941
mp 1826 1200 11942
* 1093 17
s 11944
= 375 11945
imp 11946 89
all 11947
imp 11948 89
* 1 11945
+ 11950 6
= 112 11951
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 11949 11956
imp 11957 89
= 224 11945
imp 11959 89
all 11960
imp 11961 89
+ 11950 127
= 112 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11962 11968
imp 11969 89
* 2793 112
s 11971
= 1390 11972
imp 11973 89
all 11974
imp 11975 89
* 1 11972
+ 11977 225
= 127 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 89
imp 11976 11983
imp 11984 89
= 7 11972
imp 11986 89
all 11987
imp 11988 89
+ 11977 5
= 127 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11989 11995
imp 11996 89
imp 11997 5622
imp 11985 11998
* 2855 127
s 12000
= 169 12001
imp 12002 89
all 12003
imp 12004 89
* 1 12001
+ 12006 17
= 225 12007
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12005 12012
imp 12013 89
= 7 12001
imp 12015 89
all 12016
imp 12017 89
+ 12006 5
= 225 12019
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12018 12024
imp 12025 89
imp 12026 104
imp 12014 12027
all 12028
imp 4457 104
imp 4445 12030
all 12031
all 12032
= 361 314
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 312 12038
imp 12039 89
= 361 326
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 325 12045
imp 12046 89
imp 12047 104
imp 12040 12048
all 12049
all 12050
all 12051
spec 339 17 1200
spec 12052 5 12053
spec 12033 223 12054
spec 12029 112 12055
spec 11999 193 12056
mp 11970 12057 1200
imp 11375 11958
= 7 11945
imp 12060 89
all 12061
imp 12062 89
+ 11950 5
= 112 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 12063 12069
imp 12070 89
imp 11377 12071
imp 12072 89
imp 12059 12073
= 1390 226
imp 12075 89
all 12076
imp 12077 89
= 4236 471
imp 12079 89
all 12080
imp 12081 89
* 471 112
s 12083
= 7 12084
imp 12085 89
all 12086
imp 12087 89
* 1 12084
+ 12089 5
= 127 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
= 375 11972
imp 12098 89
all 12099
imp 12100 89
+ 11977 6
= 127 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 12101 12107
imp 12108 89
imp 3320 12109
imp 3322 11997
imp 12111 89
imp 12110 12112
imp 12113 89
imp 12097 12114
imp 12082 12115
imp 1089 11831
all 12117
spec 12118 127 1200
spec 12116 1 12119
spec 92 223 1200
mp 12078 12120 12121
mp 11705 12122 1200
mp 12059 1200 1200
intro 12124
intro 12125
mp 12074 12123 12126
intro 12127
dne 12128
mp 11375 12129 1200
mp 11958 12058 12130
intro 12131
mp 11680 1200 12132
spec 11999 1 12056
mp 11970 12134 1200
mp 12072 1200 1200
intro 12136
intro 12137
mp 12074 12123 12138
intro 12139
dne 12140
mp 11377 12141 1200
mp 12071 12135 12142
intro 12143
mp 11682 12133 12144
intro 12145
mp 11685 11943 12146
intro 12147
mp 11688 11727 12148
intro 12149
mp 11726 1200 12150
intro 12151
gen 12152
mp 11707 11714 12153
intro 12154
dne 12155
intro 12156
mp 508 1200 1200
intro 12158
intro 12159
mp 510 1200 12160
intro 12161
dne 12162
mp 508 12157 12163
intro 12164
mp 492 1200 1200
intro 12166
intro 12167
mp 510 1200 12168
intro 12169
dne 12170
mp 492 12165 12171
intro 12172
mp 511 1200 1200
intro 12174
intro 12175
mp 513 1200 12176
intro 12177
dne 12178
mp 511 12173 12179
intro 12180
mp 513 1200 4190
intro 12182
dne 12183
mp 356 12181 12184
intro 12185
mp 514 12186 1200
mp 11691 1200 12187
intro 12188
gen 12189
mp 516 1200 12190
intro 12191
dne 12192
mp 11678 1200 12193
intro 12194
gen 12195
mp 519 1200 12196
intro 12197
dne 12198
intro 12199
gen 12200
gen 12201
gen 12202
mp 595 11677 12203
intro 12204
imp 301 89
all 12206
+ 821 5
= 12208 17
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 325 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
* 193 5
spec 457 12219 1200
spec 12218 17 12220
imp 333 89
all 12222
imp 12223 89
spec 12222 1 1200
= 12208 225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 325 12230
imp 12231 89
imp 12232 333
* 751 1
+ 12234 5
= 12235 470
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 3195 12240
imp 12241 89
imp 12242 3204
all 12243
= 294 361
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 283 12249
imp 12250 89
= 361 285
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 283 12256
imp 12257 89
imp 12251 12258
all 12259
all 12260
spec 462 112 1200
spec 12261 17 12262
spec 12244 5 12263
spec 12233 1 12264
mp 301 12265 1200
mp 292 12225 12266
intro 12267
mp 12224 1200 12268
intro 12269
gen 12270
mp 12207 12221 12271
intro 12272
dne 12273
gen 12274
gen 12275
gen 12276
mp 469 12205 12277
intro 12278
mp 283 1200 1200
intro 12280
intro 12281
mp 300 1200 12282
intro 12283
dne 12284
mp 283 1200 12285
mp 298 1200 1200
intro 12287
intro 12288
mp 300 1200 12289
intro 12290
dne 12291
spec 316 1 1200
= 225 1
+ 5906 17
= 12295 42
= 821 313
spec 66 279 1200
spec 12297 1 12298
refl 294
law 12300
subst 12296 293 284 12299 12301
= 1 12295
subst 12303 294 127 1200 12301
subst 12294 294 285 12302 12304
mp 286 12293 12305
intro 12306
mp 318 1200 12307
intro 12308
gen 12309
mp 297 12292 12310
intro 12311
dne 12312
mp 289 12286 12313
intro 12314
intro 12315
gen 12316
gen 12317
gen 12318
gen 12319
mp 463 12279 12320
intro 12321
= 264 168
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 263 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 456 12332
all 12333
= 7 168
imp 12335 89
all 12336
imp 12337 89
+ 9847 5
= 12339 0
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12338 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
ind 456
+ 58 0
= 12351 0
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
imp 445 12356
imp 12357 89
spec 12347 0 1200
* 193 0
+ 12360 0
= 12361 0
spec 12353 0 1200
* 6 0
+ 12364 0
= 12365 1
mul0 193
law 12367
add0 12360
law 12369
subst 12366 12360 0 12368 12370
mp 12362 12363 12371
intro 12372
mp 12355 10687 12373
intro 12374
mp 12358 12359 12375
intro 12376
mp 12349 12350 12377
+ 234 5
= 12379 246
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 8136 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
mp 450 1200 1200
intro 12390
intro 12391
mp 452 1200 12392
intro 12393
dne 12394
+ 9253 5
= 12396 223
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 8223 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
= 6 246
imp 12407 89
= 3472 223
imp 12409 89
all 12410
imp 12411 89
+ 234 168
= 12413 246
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12412 12418
imp 12419 89
spec 12404 6 1200
imp 9080 89
= 1050 5
imp 12423 89
all 12424
imp 12425 89
imp 12422 12426
imp 2553 12427
spec 210 6 1200
spec 12428 246 12429
mp 5127 12430 1200
mp 12408 12431 1200
mp 12412 1200 12432
+ 251 6
= 12434 168
spec 12415 1 1200
+ 231 168
= 12437 1
s 264
+ 231 17
s 12440
= 12441 193
refl 12439
law 12443
subst 12442 264 17 1200 12444
addS 251 5
law 12446
subst 12438 12439 168 12445 12447
mp 12435 12436 12448
intro 12449
mp 12417 12433 12450
intro 12451
mp 12420 12421 12452
intro 12453
mp 12406 1200 12454
intro 12455
+ 234 0
= 12457 246
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 6014 12462
imp 12463 89
spec 12404 0 1200
spec 445 112 1200
mp 6014 1200 12466
* 246 193
+ 12468 0
= 12469 168
spec 12459 193 1200
* 223 6
+ 12472 0
= 12473 1
+ 251 246
+ 231 223
= 12476 1
+ 64 1
+ 64 168
= 12478 12479
= 1 223
subst 10765 6 246 1200 10994
refl 246
law 12483
subst 12481 246 6 12482 12484
+ 58 6
refl 12486
law 12487
subst 12480 6 246 12485 12488
subst 12477 12434 168 12448 12489
mulS 246 1
law 12491
add0 12468
law 12493
subst 12474 12468 12475 12492 12494
subst 12474 12475 168 12490 12495
mp 12470 12471 12496
intro 12497
mp 12461 12467 12498
intro 12499
mp 12464 12465 12500
intro 12501
mp 12406 1200 12502
intro 12503
mp 12408 12456 12504
intro 12505
dne 12506
mp 12406 1200 12507
intro 12508
gen 12509
mp 449 12395 12510
intro 12511
dne 12512
intro 12513
mp 263 1200 1200
intro 12515
intro 12516
mp 452 1200 12517
intro 12518
dne 12519
mp 263 12514 12520
mp 12389 1200 12521
intro 12522
gen 12523
mp 455 1200 12524
intro 12525
dne 12526
intro 12527
gen 12528
mp 12334 12378 12529
gen 12530
mp 458 12322 12531
intro 12532
imp 97 445
spec 175 0 1200
spec 12534 1 12535
mp 97 12536 8118
gen 12537
mp 446 12533 12538
intro 12539
= 5 0
= 17 0
= 224 3433
imp 12543 89
all 12544
imp 12545 89
+ 3438 127
= 112 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 3446 11681
imp 12554 12555
= 169 3395
imp 12557 89
all 12558
imp 12559 89
+ 3400 17
= 127 12561
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
imp 12560 12566
imp 12567 89
= 7 3395
imp 12569 89
all 12570
imp 12571 89
+ 3400 5
= 127 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12572 12578
imp 12579 89
imp 12580 104
imp 12568 12581
all 12582
= 470 314
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 312 12588
imp 12589 89
= 470 326
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 325 12595
imp 12596 89
imp 12597 104
imp 12590 12598
all 12599
all 12600
all 12601
spec 339 5 1200
spec 12602 1 12603
spec 337 0 12604
spec 12583 17 12605
spec 12556 0 12606
mp 426 12607 1200
mp 356 12608 1200
intro 12609
mp 426 1200 1200
intro 12611
intro 12612
mp 428 1200 12613
intro 12614
dne 12615
mp 426 12610 12616
intro 12617
mp 413 1200 1200
intro 12619
intro 12620
mp 428 1200 12621
intro 12622
dne 12623
mp 413 12618 12624
intro 12625
mp 429 1200 1200
intro 12627
intro 12628
mp 431 1200 12629
intro 12630
dne 12631
mp 429 12626 12632
intro 12633
mp 431 1200 4190
intro 12635
dne 12636
mp 356 12634 12637
intro 12638
mp 432 12639 1200
mp 12542 1200 12640
intro 12641
gen 12642
mp 434 1200 12643
intro 12644
dne 12645
mp 12541 1200 12646
intro 12647
gen 12648
mp 437 1200 12649
intro 12650
dne 12651
intro 12652
gen 12653
gen 12654
mp 441 12540 12655
intro 12656
+ 821 17
= 12658 225
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 312 12663
imp 12664 89
+ 6066 112
= 12666 470
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 5887 12671
imp 12672 89
= 7 5239
imp 12674 89
all 12675
imp 12676 89
+ 6066 5
= 12678 470
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 1715
imp 12673 12686
+ 6078 17
= 12688 361
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 5274 12693
imp 12694 89
= 7 5270
imp 12696 89
all 12697
imp 12698 89
+ 6078 5
= 12700 361
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 12699 12705
imp 12706 89
imp 12707 104
imp 12695 12708
all 12709
= 252 476
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 250 12715
imp 12716 89
= 264 476
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 263 12722
imp 12723 89
imp 12724 104
imp 12717 12725
all 12726
all 12727
spec 276 127 1200
spec 12728 278 12729
spec 12710 5 12730
spec 12687 1 12731
+ 5244 5
= 470 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12677 12738
imp 12739 89
imp 12740 12685
+ 6100 5
= 12742 361
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 864 12747
imp 12748 89
imp 873 12749
all 12750
= 476 285
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 283 12756
imp 12757 89
= 294 476
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 283 12763
imp 12764 89
imp 12758 12765
all 12766
all 12767
spec 305 127 1200
spec 12768 112 12769
spec 12751 17 12770
spec 12741 5 12771
mp 321 12772 1200
mp 12665 12732 12773
spec 12741 1 12771
mp 333 12775 1200
mp 12232 12774 12776
intro 12777
intro 12778
gen 12779
gen 12780
gen 12781
gen 12782
gen 12783
mp 340 12657 12784
intro 12785
mp 291 1200 12282
intro 12787
dne 12788
mp 283 1200 12789
spec 12660 1 1200
= 12295 1
subst 12792 285 127 5824 12302
mp 295 12791 12793
intro 12794
mp 12662 1200 12795
intro 12796
gen 12797
mp 288 5814 12798
intro 12799
dne 12800
mp 298 12790 12801
intro 12802
intro 12803
gen 12804
gen 12805
gen 12806
gen 12807
mp 306 12786 12808
intro 12809
imp 236 89
all 12811
= 232 12440
= 2613 2373
= 127 112
imp 12814 12815
= 2302 13
= 225 5
imp 12817 12818
all 12819
spec 46 112 1200
spec 12820 17 12821
spec 12816 231 12822
+ 9715 127
= 12824 1
= 470 1
+ 9253 112
+ 9715 112
= 12827 12828
imp 697 1715
imp 121 12830
spec 214 5 1200
spec 12831 1 12832
= 414 226
imp 12834 89
all 12835
imp 12836 89
= 224 471
imp 12838 89
all 12839
imp 12840 89
+ 542 112
= 12842 470
+ 9253 127
= 12844 470
imp 12845 204
imp 12843 12846
imp 12841 12847
= 1390 1085
imp 12849 89
all 12850
imp 12851 89
+ 1726 127
= 12853 361
* 471 1
+ 12855 225
= 12856 361
imp 12857 204
imp 12854 12858
imp 12852 12859
all 12860
= 4236 1425
imp 12862 89
all 12863
imp 12864 89
+ 1391 225
= 12866 476
* 1085 1
+ 12868 17
= 12869 476
imp 12870 204
imp 12867 12871
imp 12865 12872
all 12873
all 12874
= 224 2847
imp 12876 89
all 12877
imp 12878 89
+ 1426 112
= 12880 525
* 1425 1
+ 12882 17
= 12883 525
imp 12884 204
imp 12881 12885
imp 12879 12886
all 12887
all 12888
all 12889
= 232 1139
= 235 1139
imp 12892 204
imp 12891 12893
imp 230 12894
all 12895
all 12896
all 12897
all 12898
spec 244 225 1200
spec 12899 127 12900
spec 12890 17 12901
spec 12875 112 12902
spec 12861 1 12903
spec 12848 5 12904
mp 12837 12905 1200
mp 236 12906 1200
mp 233 12907 1200
mp 108 12833 12908
= 1390 471
imp 12910 89
all 12911
imp 12912 89
= 12824 470
= 12827 470
imp 12915 697
imp 12914 12916
imp 12913 12917
= 4236 1085
imp 12919 89
all 12920
imp 12921 89
+ 1726 225
= 12923 361
+ 12855 127
= 12925 361
imp 12926 204
imp 12924 12927
imp 12922 12928
all 12929
= 3927 1425
imp 12931 89
all 12932
imp 12933 89
+ 1391 470
= 12935 476
imp 12936 12871
imp 12934 12937
all 12938
all 12939
spec 12890 112 12901
spec 12940 17 12941
spec 12930 5 12942
spec 12918 1 12943
mp 230 12944 1200
mp 233 12945 1200
mp 236 12946 1200
mp 204 12909 12947
subst 1907 5 1 12948 1909
subst 1123 1 5 12949 8364
refl 12440
law 12951
subst 12829 5 1 12950 12952
= 1 12842
refl 235
law 12955
subst 12954 235 225 1200 12956
subst 12826 235 12440 12953 12957
subst 12825 225 12440 12958 1200
mp 12813 12823 12959
mp 11479 1200 12960
intro 12961
gen 12962
mp 12812 1200 12963
intro 12964
dne 12965
mp 37 1200 12966
intro 12967
gen 12968
mp 255 1200 12969
intro 12970
dne 12971
intro 12972
mp 268 1200 1200
intro 12974
intro 12975
mp 270 1200 12976
intro 12977
dne 12978
mp 268 12973 12979
intro 12980
mp 270 1200 12517
intro 12982
dne 12983
mp 263 12981 12984
intro 12985
mp 271 12986 1200
intro 12987
mp 256 1200 1200
intro 12989
intro 12990
mp 258 1200 12991
intro 12992
dne 12993
mp 256 12988 12994
intro 12995
mp 250 1200 1200
intro 12997
intro 12998
mp 258 1200 12999
intro 13000
dne 13001
mp 250 12996 13002
intro 13003
mp 259 13004 1200
intro 13005
intro 13006
gen 13007
gen 13008
gen 13009
gen 13010
mp 277 12810 13011
intro 13012
s 12824
+ 13014 1
= 13015 12824
imp 13016 89
all 13017
imp 13018 89
spec 181 232 1200
+ 12842 1
= 13021 12824
imp 13022 89
all 13023
imp 13024 89
= 13015 12842
imp 13026 89
all 13027
imp 13028 89
+ 12083 225
s 13030
+ 13031 1
* 471 17
+ 13033 127
= 13032 13034
imp 13035 89
all 13036
imp 13037 89
+ 13034 1
= 13039 5
imp 13040 89
all 13041
imp 13042 89
= 13032 5
imp 13044 89
all 13045
imp 13046 89
imp 13043 13047
imp 13038 13048
* 1085 127
+ 13050 470
s 13051
+ 13052 1
= 13053 17
imp 13054 89
all 13055
imp 13056 89
= 13053 5
imp 13058 89
all 13059
imp 13060 89
imp 108 13061
imp 13057 13062
all 13063
s 232
spec 125 13065 1200
spec 13064 235 13066
spec 13049 232 13067
+ 9715 226
+ 13069 1
= 13070 12842
imp 13071 89
all 13072
imp 13073 89
= 13015 13069
imp 13075 89
all 13076
imp 13077 89
+ 12083 471
= 13032 13079
imp 13080 89
all 13081
imp 13082 89
+ 13079 1
= 13084 5
imp 13085 89
all 13086
imp 13087 89
imp 13088 13047
imp 13083 13089
spec 13064 12476 13066
spec 13090 235 13091
+ 9715 223
+ 13093 1
= 13094 13069
imp 13095 89
all 13096
imp 13097 89
= 13015 13093
imp 13099 89
all 13100
imp 13101 89
+ 12083 226
= 13032 13103
imp 13104 89
all 13105
imp 13106 89
+ 13103 1
= 13108 5
imp 13109 89
all 13110
imp 13111 89
imp 13112 13047
imp 13107 13113
+ 231 246
spec 13064 13115 13066
spec 13114 12476 13116
= 13065 13115
= 13014 1
imp 13119 13047
spec 110 13065 1200
spec 13120 13115 13121
= 1 13093
addS 231 112
law 13124
refl 13115
law 13126
subst 13123 13115 13065 13125 13127
mp 13118 13122 13128
mp 13102 13117 13129
+ 9715 1
= 13131 9715
imp 13132 89
all 13133
imp 13134 89
+ 12083 1
= 13136 12083
imp 13137 89
all 13138
imp 13139 89
= 1390 5
imp 13141 89
all 13142
imp 13143 89
+ 12083 5
= 13108 13145
imp 13146 89
all 13147
imp 13148 89
imp 13144 13149
imp 13140 13150
+ 13050 1
= 13152 13050
imp 13153 89
all 13154
imp 13155 89
+ 13050 17
+ 13157 1
+ 13050 5
= 13158 13159
imp 13160 89
all 13161
imp 13162 89
imp 108 13163
imp 13156 13164
all 13165
+ 4041 1
= 13167 112
imp 13168 89
all 13169
imp 13170 89
+ 4041 17
+ 13172 1
= 13173 135
imp 13174 89
all 13175
imp 13176 89
imp 108 13177
imp 13171 13178
all 13179
all 13180
spec 144 231 1200
spec 13181 231 13182
spec 13166 246 13183
spec 13151 223 13184
spec 92 231 1200
mp 13135 13185 13186
mp 230 13187 1200
mp 13098 13130 13188
mp 13078 13092 13189
+ 542 1
= 13191 12842
imp 13192 89
all 13193
imp 13194 89
= 13070 542
imp 13196 89
all 13197
imp 13198 89
= 13084 13033
imp 13200 89
all 13201
imp 13202 89
+ 13033 1
= 13204 5
imp 13205 89
all 13206
imp 13207 89
imp 13208 13088
imp 13203 13209
+ 13050 1085
+ 13211 1
= 13212 17
imp 13213 89
all 13214
imp 13215 89
= 13212 5
imp 13217 89
all 13218
imp 13219 89
imp 108 13220
imp 13216 13221
all 13222
spec 125 12476 1200
spec 13223 234 13224
spec 13210 235 13225
* 226 168
+ 13227 1
= 13228 542
imp 13229 89
all 13230
imp 13231 89
= 13070 13227
imp 13233 89
all 13234
imp 13235 89
* 471 246
= 13084 13237
imp 13238 89
all 13239
imp 13240 89
+ 13237 1
= 13242 5
imp 13243 89
all 13244
imp 13245 89
imp 13246 13088
imp 13241 13247
spec 13223 12472 13224
spec 13248 234 13249
= 12476 12472
= 13069 1
imp 13252 13088
spec 110 12476 1200
spec 13253 12472 13254
= 1 13227
mulS 223 5
law 13257
refl 12472
law 13259
subst 13256 12472 12476 13258 13260
mp 13251 13255 13261
mp 13236 13250 13262
= 13242 1726
imp 13264 89
all 13265
imp 13266 89
imp 2553 13267
imp 12082 13268
= 3927 1085
imp 13270 89
all 13271
imp 13272 89
* 1085 17
+ 13274 1
= 13275 1391
imp 13276 89
all 13277
imp 13278 89
imp 108 13279
imp 13273 13280
all 13281
= 3940 112
imp 13283 89
all 13284
imp 13285 89
* 1425 17
+ 13287 1
= 13288 148
imp 13289 89
all 13290
imp 13291 89
imp 108 13292
imp 13286 13293
all 13294
all 13295
spec 157 223 1200
spec 13296 223 13297
spec 13282 6 13298
spec 13269 1 13299
mp 12078 13300 12121
mp 186 13301 1200
mp 13232 13263 13302
mp 13199 13226 13303
= 235 235
spec 13193 17 1200
mp 13305 13306 12956
intro 13307
mp 13195 13304 13308
mp 13074 13190 13309
mp 13029 13068 13310
= 235 232
= 12842 1
imp 13313 13043
spec 110 235 1200
spec 13314 232 13315
= 1 12824
refl 232
law 13318
subst 13317 232 225 1200 13319
subst 13313 225 232 13320 1200
mp 13312 13316 13321
mp 13025 13311 13322
mp 13019 13020 13323
intro 13324
imp 204 89
spec 221 1 1200
spec 220 5 13327
mp 13326 13328 1200
mp 186 13325 13329
intro 13330
dne 13331
intro 13332
intro 13333
intro 13334
gen 13335
gen 13336
gen 13337
gen 13338
gen 13339
gen 13340
mp 245 13013 13341
intro 13342
imp 1123 89
spec 209 5 8345
imp 705 697
spec 206 5 1200
spec 13346 1 13347
mp 200 13348 1200
mp 204 13345 13349
subst 1123 1 5 1200 8364
mp 104 1718 13351
mp 108 1200 13352
intro 13353
mp 13344 13350 13354
intro 13355
gen 13356
gen 13357
mp 222 13343 13358
intro 13359
spec 5182 1 5183
spec 2555 5 13361
spec 3822 1 3823
mp 108 13363 1200
mp 187 13364 1200
mp 186 13362 13365
mp 204 13366 1200
mp 5164 5165 13367
intro 13368
dne 13369
intro 13370
intro 13371
gen 13372
gen 13373
mp 215 13360 13374
intro 13375
mp 192 10625 1200
= 224 112
imp 13378 89
all 13379
imp 13380 89
spec 13379 1 1200
+ 223 5
= 13383 1
= 1 133
refl 135
law 13386
subst 13385 135 17 1200 13387
subst 6317 17 135 13388 6324
= 13383 128
+ 51 2373
+ 112 193
+ 127 6
= 1 13393
= 13393 1
+ 127 6666
= 13396 1
+ 51 2312
= 13398 341
spec 2614 1 2615
refl 2288
law 13401
subst 13399 113 2373 13400 13402
spec 2622 1 2628
subst 13397 2288 13391 13403 13404
= 13393 128
refl 13392
law 13407
subst 13406 193 341 9125 13408
subst 13395 2287 13391 13405 13409
subst 13394 13392 13391 13410 13408
+ 2349 1
+ 2285 5
= 13413 1
+ 2285 1
= 13415 2621
spec 8517 112 8518
spec 13416 1 13417
subst 13414 2288 13391 13403 13418
= 13383 13
refl 414
law 13421
subst 13420 246 2349 7508 13422
subst 13384 13412 13391 13419 13423
subst 13384 13391 13392 13411 13424
subst 13390 193 5 9864 13425
subst 13384 135 17 13389 13426
mp 2546 13382 13427
intro 13428
mp 13381 1200 13429
intro 13430
gen 13431
mp 196 13377 13432
intro 13433
dne 13434
mp 2549 1200 13435
intro 13436
= 112 113
= 1 2381
refl 1704
law 13440
subst 13439 1704 17 1892 13441
subst 13438 0 1 10632 13442
subst 11681 25 5 1200 13443
mp 37 1200 13444
intro 13445
dne 13446
mp 2549 1200 13447
intro 13448
mp 192 13437 13449
intro 13450
dne 13451
mp 2549 1200 13452
intro 13453
gen 13454
mp 107 1200 13455
intro 13456
dne 13457
intro 13458
intro 13459
gen 13460
gen 13461
mp 211 13376 13462
intro 13463
imp 186 89
= 8 168
imp 13466 89
all 13467
imp 13468 89
imp 13465 13469
all 13470
imp 206 13471
all 13472
imp 97 89
imp 13474 10660
all 13475
ind 206
mp 97 1200 8118
intro 13478
dne 13479
intro 13480
gen 13481
mp 13476 13477 13482
= 25 246
imp 13484 89
all 13485
imp 13486 89
spec 174 17 2594
imp 10722 742
spec 13489 1 1200
= 224 6
imp 13491 89
all 13492
imp 13493 89
imp 906 13494
spec 175 17 1200
spec 13495 1 13496
mp 121 13497 1200
subst 5179 193 5 9864 13498
mp 2549 1200 13499
intro 13500
mp 705 13490 13501
mp 697 13488 13502
subst 10718 193 5 9864 13503
mp 13487 1200 13504
intro 13505
gen 13506
mp 196 13377 13507
intro 13508
dne 13509
mp 13469 1200 13510
intro 13511
spec 97 6 1200
subst 10643 0 1 10632 13513
mp 13469 1200 13514
intro 13515
mp 192 13512 13516
intro 13517
dne 13518
intro 13519
gen 13520
intro 13521
gen 13522
mp 13473 13483 13523
mp 207 13464 13524
intro 13525
= 193 0
imp 13527 89
= 6 193
imp 13529 89
all 13530
imp 13531 89
imp 13528 13532
imp 198 13533
all 13534
= 0 0
imp 13536 89
= 0 193
imp 13538 89
all 13539
imp 13540 89
imp 13537 13541
ind 198
refl 0
law 13544
mp 13536 1200 13545
intro 13546
dne 13547
intro 13548
mp 13542 13543 13549
spec 13530 1 1200
mp 2560 13551 2566
intro 13552
intro 13553
intro 13554
gen 13555
mp 13535 13550 13556
mp 199 13526 13557
intro 13558
mp 186 13362 1200
spec 109 5 1899
subst 1907 5 1 1200 1909
mp 1123 13561 13562
mp 204 13560 13563
mp 5164 5165 13564
intro 13565
intro 13566
gen 13567
gen 13568
mp 190 13559 13569
intro 13570
nz 1
law 13572
+ 5 193
= 13574 1897
+ 1 6
= 13576 9111
= 6 0
imp 13577 13578
+ 1 168
= 13580 13
= 168 5
imp 13581 13582
all 13583
spec 46 193 1200
spec 13584 0 13585
spec 13579 5 13586
+ 17 6
= 13588 1
subst 9065 5 1897 1906 1200
+ 17 6666
= 13591 1
+ 17 341
= 13593 9074
spec 6751 51 6752
spec 13594 1 13595
subst 13592 7974 9062 9072 13596
= 13588 25
refl 13574
law 13599
subst 13598 193 341 9125 13600
subst 13589 7973 9062 13597 13601
subst 13589 9062 7 9101 13602
subst 13589 7 1897 13590 13603
mp 13575 13587 13604
mp 13527 13573 13605
mp 89 1200 13606
intro 13607
gen 13608
mp 179 1200 13609
intro 13610
dne 13611
intro 13612
gen 13613
mp 182 13571 13614
intro 13615
spec 11004 1 1200
+ 246 5
= 13618 193
= 1 135
refl 25
law 13621
subst 13620 25 5 1200 13622
subst 1907 5 25 13623 1909
= 13618 1
+ 51 42
s 25
s 135
= 1 13628
= 13628 1
+ 42 51
+ 5 112
+ 13632 51
= 13633 1
+ 1 2347
spec 7975 17 7977
+ 1 2372
+ 5 2377
= 13638 8
refl 13637
law 13640
subst 13639 2372 2347 2376 13641
+ 13632 1
= 13643 6749
spec 22 17 6449
spec 13644 51 13645
subst 13634 13637 13635 13642 13646
subst 13634 13635 13626 13636 13647
s 42
= 1 13633
+ 42 0
s 13651
+ 13632 0
s 13653
= 13654 193
add0 42
law 13656
refl 13652
law 13658
subst 13655 13651 42 13657 13659
addS 42 0
law 13661
subst 13634 13652 13649 13660 13662
refl 13631
law 13664
subst 13650 13631 13649 13663 13665
= 13628 193
spec 2374 1 2375
refl 13627
law 13669
subst 13667 25 42 13668 13670
subst 13630 13649 13631 13666 13671
subst 13630 13631 13626 13648 13672
subst 13629 13627 13626 13673 13670
+ 2349 5
= 13675 1
+ 51 135
= 13677 341
refl 9074
law 13679
subst 13678 25 42 13668 13680
= 13412 2288
spec 8517 17 8518
spec 13682 1 13683
subst 13676 9074 13626 13681 13684
= 13618 13
refl 169
law 13687
subst 13686 168 2347 2393 13688
subst 13625 9073 13626 13685 13689
subst 13625 13626 13627 13674 13690
subst 13619 25 5 13624 13691
mp 170 13617 13692
intro 13693
mp 11006 1200 13694
intro 13695
gen 13696
mp 107 1200 13697
intro 13698
dne 13699
intro 13700
gen 13701
gen 13702
mp 176 13616 13703
intro 13704
spec 130 1 1200
+ 113 5
= 13707 18
= 2313 113
= 2312 112
imp 13709 13710
= 4612 8
= 1373 5
imp 13712 13713
all 13714
spec 40 113 1200
spec 13715 17 13716
spec 13711 5 13717
+ 2312 17
= 13719 1
+ 1 13632
+ 133 5
= 1 13722
= 13722 1
+ 2275 5
= 13725 1
+ 5 2373
spec 32 112 6767
+ 17 2312
= 13729 25
refl 6749
law 13731
subst 13730 113 2373 13400 13732
+ 2275 1
+ 17 128
= 13734 13735
spec 6406 112 6407
spec 13736 1 13737
subst 13726 6749 13727 13733 13738
subst 13726 13727 13721 13728 13739
= 13722 13
spec 2614 5 2615
refl 159
law 13743
subst 13741 135 13632 13742 13744
subst 13724 13643 13721 13740 13745
subst 13723 159 13721 13746 13744
+ 2373 5
+ 5 127
+ 13749 17
= 13750 1
+ 1 135
+ 5 133
= 13753 8
refl 13752
law 13755
subst 13754 135 13632 13742 13756
+ 13749 1
= 13758 2291
spec 22 112 6449
spec 13759 5 13760
subst 13751 13752 13721 13757 13761
= 13719 42
refl 13707
law 13764
subst 13763 113 2373 13400 13765
subst 13720 13748 13721 13762 13766
subst 13720 13721 159 13747 13767
subst 13720 159 18 1200 13768
mp 13708 13718 13769
mp 114 13706 13770
intro 13771
mp 132 1200 13772
intro 13773
gen 13774
mp 162 1200 13775
intro 13776
dne 13777
intro 13778
gen 13779
gen 13780
gen 13781
mp 167 13705 13782
intro 13783
* 225 112
+ 13785 1
= 13786 146
imp 13787 89
all 13788
imp 13789 89
* 470 127
+ 13791 1
= 13792 13785
imp 13793 89
all 13794
imp 13795 89
+ 7124 6995
+ 13785 13797
= 13798 146
spec 13794 13797 1200
+ 7149 64
+ 13791 13801
= 13802 7631
= 1 2457
refl 826
law 13805
subst 13804 826 127 1200 13806
subst 5821 127 826 13807 5823
* 2457 5
+ 7149 13809
+ 13791 13810
* 2457 1
= 13811 13812
= 1 2312
refl 113
law 13815
subst 13814 113 17 1200 13816
subst 6317 17 113 13817 6324
= 13811 1
+ 7124 7258
+ 6330 13820
+ 64 13821
* 826 113
* 2457 2312
= 1 13824
= 13824 1
+ 5 225
* 13827 2373
+ 17 470
* 13829 13749
= 13830 1
+ 64 7124
+ 6330 7258
+ 13832 13833
+ 7148 7149
* 127 470
+ 6349 13836
+ 13835 13837
= 13838 1
+ 7124 13833
+ 64 13840
+ 7149 13837
+ 7148 13842
= 13843 7167
+ 7149 6376
+ 6349 8502
= 13845 13846
spec 9534 6330 9535
spec 13847 7258 13848
refl 13841
law 13850
subst 13844 13840 13821 13849 13851
+ 13835 1
+ 7148 8502
= 13853 13854
spec 7278 7124 7279
spec 13855 13833 13856
subst 13839 13841 13822 13852 13857
* 5 2373
* 225 2373
+ 13859 13860
* 17 13749
* 470 13749
+ 13862 13863
= 13864 1
+ 13832 13860
+ 13835 13863
= 13867 13853
= 13863 1
+ 6663 13785
+ 6968 13791
= 13871 1
+ 6330 13785
+ 6349 13791
= 13874 6376
spec 6975 112 6976
refl 13873
law 13877
subst 13875 13785 7258 13876 13878
+ 1 13791
= 13871 13880
refl 13870
law 13882
subst 13881 6663 6330 6977 13883
subst 13872 13873 13833 13879 13884
* 470 8
+ 6968 6974
= 13886 13887
* 361 8
* 361 5
+ 13890 9678
= 13889 13891
all 13892
spec 74 225 1200
spec 13893 1 13894
spec 13888 112 13895
subst 13869 13870 13833 13885 13896
refl 13866
law 13898
subst 13868 13860 13833 13897 13899
+ 1 13863
= 13864 13901
= 13862 1
+ 59 7124
+ 69 7149
= 13905 9371
refl 13904
law 13907
subst 13906 59 64 8562 13908
spec 6517 1 6518
spec 72 112 13910
subst 13903 13904 13832 13909 13911
refl 13861
law 13913
subst 13902 13859 13832 13912 13914
subst 13865 13866 13834 13900 13915
* 13829 1
+ 70 6974
= 13917 13918
* 135 1
+ 671 59
= 13920 13921
all 13922
spec 80 5 1200
spec 13923 225 13924
spec 13919 2373 13925
subst 13831 13861 13834 13916 13926
subst 13831 13834 13822 13858 13927
* 13827 113
* 13829 2312
= 13930 13917
refl 13929
law 13932
subst 13931 113 2373 13400 13933
* 1 2312
= 13824 13935
spec 6610 5 6611
refl 13823
law 13938
subst 13936 826 13827 13937 13939
subst 13826 13929 13828 13934 13940
subst 13826 13828 13822 13928 13941
subst 13825 13823 13822 13942 13939
+ 6330 7124
+ 64 13944
+ 7258 13945
+ 6349 7149
+ 7148 13947
+ 13836 13948
= 13949 1
+ 7258 13944
+ 64 13951
+ 13836 13947
+ 7148 13953
= 13954 7167
= 13953 1
+ 7258 7124
+ 6330 13957
+ 13836 7149
+ 6349 13959
= 13960 6376
+ 13836 1
+ 1 13836
= 13962 13963
spec 15 7258 1200
spec 13964 7124 13965
refl 13958
law 13967
subst 13961 13957 13820 13966 13968
+ 13836 6376
+ 6349 13962
= 13970 13971
* 225 361
+ 13973 8
+ 13973 1
+ 5 13975
= 13974 13976
all 13977
spec 34 7258 1200
spec 13978 6330 13979
spec 13972 7124 13980
subst 13956 13958 13821 13969 13981
refl 13952
law 13983
subst 13955 13951 13821 13982 13984
+ 13836 7167
+ 7148 13962
= 13986 13987
spec 13978 64 13979
spec 13988 13944 13989
subst 13950 13952 13822 13985 13990
* 826 1
+ 7124 13992
+ 7258 13993
+ 13836 13810
= 13995 13962
= 13810 1
+ 64 6330
+ 7124 13998
+ 7148 6349
+ 7149 14000
= 14001 1
+ 7124 6330
+ 64 14003
+ 7149 6349
+ 7148 14005
= 14006 7167
spec 9372 6330 9373
refl 14004
law 14009
subst 14007 14003 13944 14008 14010
+ 7149 7167
= 14012 13854
spec 9534 64 9535
spec 14013 6330 14014
subst 14002 14004 13945 14011 14015
= 13810 8502
= 13809 1
* 13827 1
* 13829 5
= 14020 1
+ 59 6663
+ 69 6968
= 14023 1
+ 64 6663
+ 7148 6968
= 14026 7167
refl 14025
law 14028
subst 14027 6663 6330 6977 14029
= 14023 6981
refl 14022
law 14032
subst 14031 59 64 8562 14033
subst 14024 14025 13998 14030 14034
spec 13919 1 13925
subst 14021 14022 13998 14035 14036
= 13809 64
refl 13992
law 14039
subst 14038 826 13827 13937 14040
subst 14018 14019 13998 14037 14041
refl 13993
law 14043
subst 14017 13992 13998 14042 14044
subst 13997 13999 13945 14016 14045
refl 13994
law 14047
subst 13996 13993 13945 14046 14048
+ 1 13810
= 13811 14050
+ 13785 13993
refl 14052
law 14053
subst 14051 13785 7258 13876 14054
subst 13819 13994 13946 14049 14055
subst 13819 13946 13822 13991 14056
subst 13819 13822 13823 13943 14057
subst 13813 113 17 13818 14058
subst 13803 826 127 13808 14059
mp 13799 13800 14060
intro 14061
mp 13796 1200 14062
intro 14063
gen 14064
mp 116 1200 14065
intro 14066
dne 14067
mp 13790 1200 14068
intro 14069
gen 14070
mp 131 1200 14071
intro 14072
dne 14073
intro 14074
intro 14075
gen 14076
gen 14077
gen 14078
gen 14079
mp 158 13784 14080
intro 14081
+ 2277 1
= 14083 133
imp 14084 89
all 14085
imp 14086 89
+ 1156 1
= 14088 2277
imp 14089 89
all 14090
imp 14091 89
+ 2277 8
= 14093 133
spec 14090 8 1200
+ 1156 18
= 14096 2373
= 14096 2458
= 14096 1
+ 5 2282
+ 1 14100
+ 826 113
+ 2457 2312
= 1 14103
= 14103 1
+ 13827 2373
+ 13829 13749
= 14107 1
+ 1 2282
+ 5 14109
spec 32 2282 6767
+ 225 2373
+ 5 14112
+ 470 13749
+ 17 14114
= 14115 25
= 14114 1
+ 1 2277
+ 5 1156
= 14119 8
spec 6610 112 6611
refl 14118
law 14122
subst 14120 2277 2282 14121 14123
+ 361 8
+ 5 2467
= 14125 14126
all 14127
spec 34 225 1200
spec 14128 1 14129
spec 2364 112 14130
subst 14117 14118 14109 14124 14131
refl 14113
law 14133
subst 14116 14112 14109 14132 14134
+ 13829 1
+ 17 2362
= 14136 14137
spec 6406 225 6407
spec 14138 2373 14139
subst 14108 14113 14110 14135 14140
subst 14108 14110 14101 14111 14141
+ 13827 113
+ 13829 2312
= 14144 14136
refl 14143
law 14146
subst 14145 113 2373 13400 14147
+ 1 2312
= 14103 14149
refl 14102
law 14151
subst 14150 826 13827 13937 14152
subst 14105 14143 14106 14148 14153
subst 14105 14106 14101 14142 14154
subst 14104 14102 14101 14155 14152
+ 2282 13
+ 127 470
+ 14158 6458
= 14159 1
+ 1 13827
+ 112 14161
+ 5 13829
+ 127 14163
= 14164 1
+ 112 13827
+ 1 14166
+ 127 13829
+ 5 14168
= 14169 8
+ 127 25
= 14171 13735
spec 2626 5 2627
spec 14172 225 14173
refl 14167
law 14175
subst 14170 14166 14100 14174 14176
spec 2292 13827 6911
subst 14165 14167 14101 14177 14178
+ 225 13
+ 112 14180
+ 470 6458
+ 127 14182
= 14183 128
= 14182 1
+ 1 826
+ 5 2457
= 14187 8
refl 14186
law 14189
subst 14188 826 13827 13937 14190
spec 2364 5 14130
subst 14185 14186 14161 14191 14192
refl 14181
law 14194
subst 14184 14180 14161 14193 14195
+ 14158 1
+ 127 2362
= 14197 14198
+ 826 1
= 14200 2623
all 14201
spec 23 112 1200
spec 14202 225 14203
spec 14199 13 14204
subst 14160 14181 14162 14196 14205
subst 14160 14162 14101 14179 14206
+ 2282 8
+ 14158 18
= 14209 14197
refl 14208
law 14211
subst 14210 8 13 6709 14212
+ 1 18
= 14096 14214
refl 14093
law 14216
subst 14215 2277 2282 14121 14217
subst 14099 14208 14157 14213 14218
subst 14099 14157 14101 14207 14219
subst 14099 14101 14102 14156 14220
subst 14098 113 17 13818 14221
subst 14097 826 127 13808 14222
mp 14094 14095 14223
intro 14224
mp 14092 1200 14225
intro 14226
gen 14227
mp 116 1200 14228
intro 14229
dne 14230
mp 14087 1200 14231
intro 14232
gen 14233
mp 131 1200 14234
intro 14235
dne 14236
intro 14237
intro 14238
gen 14239
gen 14240
gen 14241
gen 14242
mp 145 14082 14243
intro 14244
= 2290 17
spec 10916 8 1200
+ 225 18
= 14248 1
= 14248 13
= 1 1373
subst 14251 2312 112 1200 4746
refl 112
law 14253
subst 8301 112 2312 14252 14254
+ 1 13749
+ 1373 5
= 1 14257
= 14257 1
+ 4916 5
= 14260 1
+ 5 2613
spec 32 127 6767
+ 17 826
= 14264 25
spec 2303 1 2304
refl 2291
law 14267
subst 14265 128 2613 14266 14268
+ 4916 1
+ 17 1368
= 14270 14271
spec 6406 127 6407
spec 14272 1 14273
subst 14261 2291 14262 14269 14274
subst 14261 14262 14256 14263 14275
= 14257 13
spec 2303 5 2304
refl 2313
law 14279
subst 14277 2312 13749 14278 14280
subst 14259 13758 14256 14276 14281
subst 14258 2313 14256 14282 14280
+ 127 13
+ 225 6458
= 14285 1
+ 5 1373
= 14287 8
refl 14149
law 14289
subst 14288 2312 13749 14278 14290
spec 2365 1 2366
spec 2625 5 14292
subst 14286 14149 14256 14291 14293
= 14248 1368
refl 2290
law 14296
subst 14295 8 13 6709 14297
subst 14249 14284 14256 14294 14298
subst 14249 14256 2313 14283 14299
subst 14250 2312 112 14255 14300
subst 14249 113 17 13818 14301
mp 14246 14247 14302
intro 14303
mp 10918 1200 14304
intro 14305
gen 14306
mp 116 1200 14307
intro 14308
dne 14309
mp 1979 1200 14310
intro 14311
gen 14312
mp 116 1200 14313
intro 14314
dne 14315
intro 14316
intro 14317
gen 14318
gen 14319
gen 14320
mp 126 14245 14321
intro 14322
= 1897 1
spec 106 0 1200
= 1704 1
subst 14326 5 1 1200 1903
mp 14324 14325 14327
intro 14328
intro 14329
gen 14330
gen 14331
mp 111 14323 14332
intro 14333
= 9106 193
spec 100 51 1200
subst 1121 193 341 9125 2566
subst 9110 341 193 14337 9108
mp 14335 14336 14338
intro 14339
gen 14340
mp 103 14334 14341
intro 14342
spec 95 1 1200
spec 3 1 1200
mp 3 14344 14345
intro 14346
gen 14347
mp 98 14343 14348
intro 14349
= 9111 1
spec 90 0 1200
mp 14351 14352 9115
intro 14353
gen 14354
mp 93 14350 14355
intro 14356
* 69 193
* 5 193
* 17 14359
= 14358 14360
imp 84 14361
all 14362
* 59 0
* 1 0
* 5 14365
= 14364 14366
ind 84
* 69 0
= 14369 1
* 5 0
* 17 0
= 14372 70
= 1 14371
mul0 1
law 14375
refl 14365
law 14377
subst 14374 14365 0 14376 14378
refl 14371
law 14380
subst 14373 0 14365 14379 14381
= 1 14372
mul0 5
law 14384
subst 14383 14371 0 14385 14381
subst 10626 14371 14366 14382 14386
mul0 59
law 14388
subst 14370 0 14366 14387 14389
mp 14367 14368 14390
* 727 6
= 14392 1
+ 82 69
* 727 5
+ 14395 727
= 14396 1
+ 83 69
+ 9786 727
= 14399 1
+ 59 5
* 17 14401
+ 69 17
* 112 14403
= 14404 671
* 17 6
= 1 14406
mulS 5 1
law 14408
refl 14359
law 14410
subst 14407 14359 14401 14409 14411
refl 14402
law 14413
subst 14405 14401 14359 14412 14414
= 1 14404
+ 69 1
* 112 14417
+ 9786 671
= 14418 14419
spec 7345 59 7346
spec 14420 5 14421
subst 14416 14402 14398 14422 14414
subst 14400 14402 14360 14415 14423
= 14396 8867
refl 14394
law 14426
subst 14425 82 83 1200 14427
subst 14397 14398 14360 14424 14428
mulS 69 1
law 14430
subst 14393 14394 14360 14429 14431
intro 14432
gen 14433
mp 14363 14391 14434
gen 14435
gen 14436
mp 87 14357 14437
intro 14438
* 1185 5
= 14440 1
* 1 18
* 5 1185
= 14443 1
+ 8470 64
+ 7124 7148
= 14446 1
+ 70 64
+ 148 7148
+ 148 1
= 14449 14450
spec 66 1 1200
spec 65 5 14452
refl 14448
law 14454
subst 14451 64 59 14453 14455
+ 1 7148
= 14446 14457
spec 65 17 14452
refl 14445
law 14460
subst 14458 8470 70 14459 14461
subst 14447 14448 77 14456 14462
* 5 113
+ 7124 59
= 14464 14465
spec 73 17 6554
spec 14466 5 14467
subst 14444 14445 77 14463 14468
* 1185 1
* 1 1185
= 14470 14471
spec 66 18 1200
spec 14472 1 14473
subst 14441 14442 77 14469 14474
gen 14475
gen 14476
gen 14477
mp 81 14439 14478
intro 14479
* 17 13574
* 17 193
+ 69 14482
= 14481 14483
imp 72 14484
all 14485
* 5 9111
+ 59 14371
= 14487 14488
ind 72
* 17 1897
= 14491 1
= 69 1
+ 59 0
+ 69 0
= 14495 14417
refl 14494
law 14497
subst 14496 0 14371 14386 14498
= 1 14495
add0 59
law 14501
subst 14500 14494 59 14502 14498
subst 14493 14494 14488 14499 14503
= 14491 70
refl 14487
law 14506
subst 14505 9111 1 9115 14507
subst 14492 59 14488 14504 14508
mp 14489 14490 14509
* 112 13588
= 14511 1
* 17 9
s 18
* 112 14514
= 14515 1
+ 68 17
* 112 18
+ 14518 112
= 14519 1
+ 71 17
+ 727 148
+ 14522 112
= 14523 1
+ 70 17
+ 69 14525
+ 148 112
+ 727 14527
+ 727 1
= 14528 14529
* 112 6
= 1 14531
mulS 17 1
law 14533
refl 14482
law 14535
subst 14532 14482 14525 14534 14536
refl 14526
law 14538
subst 14530 14525 14482 14537 14539
+ 14522 1
+ 727 14450
= 14541 14542
+ 7119 5
+ 14544 1
+ 7119 8
= 14545 14546
all 14547
spec 23 69 1200
spec 14548 70 14549
spec 14543 17 14550
subst 14524 14526 14483 14540 14551
= 14519 2373
refl 14517
law 14554
subst 14553 68 71 1200 14555
subst 14520 14521 14483 14552 14556
mulS 17 8
law 14558
subst 14516 14517 14483 14557 14559
= 14511 671
addS 5 1
law 14562
refl 14481
law 14564
subst 14561 13574 9 14563 14565
subst 14512 14513 14483 14560 14566
intro 14567
gen 14568
mp 14486 14510 14569
gen 14570
gen 14571
mp 75 14480 14572
intro 14573
= 14359 12219
imp 65 14575
all 14576
= 14365 48
ind 65
= 14371 1
* 0 5
= 1 14581
spec 49 1 1200
refl 48
law 14584
subst 14582 48 0 14583 14585
subst 14580 0 48 14586 14376
mp 14578 14579 14587
= 14406 1
= 14403 1
+ 64 5
* 6 17
= 1 14592
spec 62 1 1200
spec 61 5 14594
refl 12219
law 14596
subst 14593 12219 14591 14595 14597
= 14403 42
refl 14401
law 14600
subst 14599 59 64 1200 14601
subst 14590 14591 12219 14598 14602
subst 14589 14401 12219 14603 14409
intro 14604
gen 14605
mp 14577 14588 14606
gen 14607
mp 67 14574 14608
intro 14609
* 6 193
+ 14359 193
= 14611 14612
imp 61 14613
all 14614
+ 14365 0
= 12360 14616
ind 61
= 12364 1
+ 14371 0
= 1 14620
add0 14365
law 14622
refl 14616
law 14624
subst 14621 14616 14365 14623 14625
subst 10626 14365 14616 14626 14379
subst 14619 0 14616 14627 12368
mp 14617 14618 14628
* 168 6
= 14630 1
+ 9336 168
= 14632 1
+ 60 6
+ 69 5
+ 14635 168
= 14636 1
+ 60 5
s 14638
+ 14635 17
s 14640
= 14641 1
+ 14401 1
s 14643
+ 14403 5
s 14645
= 14646 1
+ 14401 193
+ 14403 6
= 14649 13576
refl 14648
law 14651
subst 14650 14401 14359 14412 14652
= 1 14649
addS 14401 1
law 14655
subst 14654 14648 14644 14656 14652
subst 14647 14648 14612 14653 14657
= 14641 193
+ 14635 1
+ 14417 5
= 14660 14661
+ 809 1
+ 14529 5
= 14663 14664
all 14665
spec 29 59 1200
spec 14666 1 14667
spec 14662 5 14668
refl 14639
law 14670
subst 14659 14638 14643 14669 14671
subst 14642 14644 14612 14658 14672
addS 60 5
law 14674
subst 14637 14639 14612 14673 14675
= 14632 13580
subst 14677 58 60 1200 12488
subst 14633 14634 14612 14676 14678
mulS 6 1
law 14680
subst 14631 12486 14612 14679 14681
intro 14682
gen 14683
mp 14615 14629 14684
gen 14685
mp 63 14610 14686
intro 14687
* 51 193
= 14689 193
imp 56 14690
all 14691
= 11155 0
ind 56
mp 14693 14694 11235
* 51 6
= 14696 1
+ 55 51
+ 342 51
= 14699 1
+ 55 0
s 14701
+ 342 0
s 14703
= 14704 1
s 55
= 343 193
refl 14706
law 14708
subst 14707 55 1 1200 14709
= 14704 193
add0 55
law 14712
refl 14702
law 14714
subst 14711 14701 55 14713 14715
subst 14705 14706 193 14710 14716
addS 55 0
law 14718
subst 14700 14702 193 14717 14719
mulS 51 1
law 14721
subst 14697 14698 193 14720 14722
intro 14723
gen 14724
mp 14692 14695 14725
mp 57 14688 14726
intro 14727
= 6500 1
+ 14365 1
+ 14371 5
= 14731 1
= 14731 13
refl 14730
law 14734
subst 14733 14365 0 14376 14735
subst 14732 2 1 14345 14736
mulS 1 0
law 14738
subst 14729 14730 1 14737 14739
gen 14740
mp 54 14728 14741
intro 14742
* 0 193
= 14744 0
imp 49 14745
all 14746
* 0 0
= 14748 0
ind 49
mul0 0
law 14751
mp 14749 14750 14752
* 0 6
= 14754 1
+ 48 0
+ 14581 0
= 14757 1
add0 48
law 14759
subst 14758 48 0 1200 14760
mulS 0 1
law 14762
subst 14755 14756 0 14761 14763
intro 14764
gen 14765
mp 14747 14753 14766
mp 50 14743 14767
intro 14768
= 113 25
imp 14770 11479
= 128 8
= 127 5
imp 14772 14773
all 14774
spec 40 17 1200
spec 14775 5 14776
spec 14771 1 14777
= 135 1
= 13632 1
spec 14 5 9107
subst 14780 13 8 14781 1200
subst 14779 42 8 14782 13668
mp 36 14778 14783
intro 14784
gen 14785
gen 14786
gen 14787
mp 47 14769 14788
intro 14789
+ 17 193
= 14791 13574
imp 14792 37
imp 38 14793
all 14794
= 1897 9111
imp 14796 104
ind 38
subst 14326 9111 1 9115 1200
subst 1715 1897 1 14799 1906
intro 14800
mp 14797 14798 14801
= 13627 9
inj 25 8
law 14804
+ 112 6
= 14806 1
subst 14807 13574 9 14563 1200
= 1 14806
addS 17 1
law 14810
refl 14791
law 14812
subst 14809 14791 13627 14811 14813
subst 13630 14791 9 14808 14814
mp 14803 14805 14815
mp 36 1200 14816
intro 14817
intro 14818
gen 14819
mp 14795 14802 14820
gen 14821
gen 14822
mp 41 14790 14823
intro 14824
+ 112 18
= 14826 1
+ 1185 5
= 14828 1
+ 6458 1
+ 2603 1
= 14831 7194
spec 6406 17 6407
spec 14832 1 14833
= 14828 13
spec 2374 5 2375
refl 19
law 14837
subst 14835 18 6458 14836 14838
subst 14829 14830 31 14834 14839
= 1 14828
+ 1185 1
= 14842 7193
spec 2315 5 2316
spec 14843 1 14844
subst 14841 19 20 14845 14838
subst 14827 19 31 14840 14846
gen 14847
gen 14848
gen 14849
mp 35 14825 14850
intro 14851
+ 17 13
+ 135 17
= 1 14854
spec 2315 1 2316
spec 6405 5 14856
refl 26
law 14858
subst 14855 26 14853 14857 14859
= 14826 113
refl 20
law 14862
subst 14861 8 13 6709 14863
subst 14827 14853 26 14860 14864
subst 14829 20 26 14865 14845
gen 14866
gen 14867
gen 14868
mp 30 14852 14869
intro 14870
+ 18 193
+ 17 13574
= 14872 14873
imp 21 14874
all 14875
+ 8 0
+ 5 9111
= 14877 14878
ind 21
+ 18 0
= 14881 1
= 18 25
refl 9111
law 14884
subst 1898 9111 1 9115 14885
refl 8
law 14887
subst 14883 1 9111 14886 14888
add0 8
law 14890
subst 14882 8 14878 14889 14891
mp 14879 14880 14892
+ 1185 6
= 14894 1
s 19
s 14828
= 14897 1
s 20
s 14826
= 14900 1
+ 17 9
+ 112 14514
= 14903 113
= 1 13588
subst 14905 13574 9 14563 13600
refl 14902
law 14907
subst 14904 9 13574 14906 14908
= 1 14903
addS 17 8
law 14911
subst 14910 14902 14899 14912 14908
subst 14901 14902 14873 14909 14913
= 14897 193
refl 14896
law 14916
subst 14915 19 20 1200 14917
subst 14898 14899 14873 14914 14918
addS 18 1
law 14920
subst 14895 14896 14873 14919 14921
intro 14922
gen 14923
mp 14876 14893 14924
gen 14925
gen 14926
mp 24 14871 14927
intro 14928
= 13574 9057
imp 14 14930
all 14931
= 9111 2
ind 14
+ 0 5
= 1 14935
refl 2
law 14937
subst 14936 2 1 14345 14938
subst 14324 1 2 14939 9115
mp 14933 14934 14940
= 14514 1
s 13
= 1 9060
spec 11 1 1200
spec 10 5 14945
subst 14944 9057 14943 14946 9127
= 14514 193
refl 9
law 14949
subst 14948 8 13 1200 14950
subst 14942 14943 9057 14947 14951
subst 13589 9 9057 14952 14563
intro 14953
gen 14954
mp 14932 14941 14955
gen 14956
mp 16 14929 14957
intro 14958
+ 6 193
s 13574
= 14960 14961
imp 10 14962
all 14963
+ 193 0
= 14965 9112
ind 10
+ 6 0
= 14968 1
subst 13529 1 9111 14886 2566
add0 193
law 14971
subst 14969 193 9112 14970 14972
mp 14966 14967 14973
+ 168 6
= 14975 1
s 7
s 9063
= 14978 1
s 9
s 14514
= 14981 193
refl 14980
law 14983
subst 14982 9 13574 14906 14984
= 14978 193
refl 14977
law 14987
subst 14986 7 9 1200 14988
subst 14979 14980 14961 14985 14989
addS 6 1
law 14991
subst 14976 14977 14961 14990 14992
intro 14993
gen 14994
mp 14964 14974 14995
gen 14996
mp 12 14959 14997
intro 14998
+ 0 193
= 15000 193
imp 3 15001
all 15002
= 11252 0
ind 3
mp 15004 15005 11254
+ 0 6
= 15007 1
s 2
s 14935
= 15010 193
refl 15009
law 15012
subst 15011 2 1 1200 15013
addS 0 1
law 15015
subst 15008 15009 193 15014 15016
intro 15017
gen 15018
mp 15003 15006 15019
mp 4 14999 15020"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
