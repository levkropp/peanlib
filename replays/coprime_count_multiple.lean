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
v n7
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
v n5
* 132 49
= 23 133
imp 134 8
all 135
imp 136 8
v n8
= 48 138
imp 139 8
all 140
imp 141 8
imp 142 59
all 143
imp 144 79
imp 144 8
imp 146 93
imp 147 8
imp 145 148
imp 149 8
imp 47 150
imp 137 151
all 152
all 153
* 31 38
s 155
+ 156 2
* 31 132
s 158
* 159 4
s 160
= 157 161
imp 162 8
all 163
imp 164 8
* 2 161
+ 166 155
= 12 167
imp 168 8
all 169
imp 170 8
imp 171 8
imp 165 172
imp 173 8
imp 174 8
imp 154 175
imp 176 8
imp 177 8
imp 21 178
imp 179 8
imp 180 8
all 181
imp 182 8
imp 183 8
all 184
imp 185 8
all 186
imp 131 187
all 188
all 189"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
* 51 5
s 222
= 221 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
= 174 0
imp 237 89
all 238
imp 239 89
* 173 117
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 5
= 132 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
v n6
= 59 256
imp 257 89
all 258
imp 259 89
= 59 117
imp 261 89
all 262
imp 263 89
= 1 51
imp 264 265
imp 260 266
all 267
s 6
+ 269 1
s 173
* 271 117
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 6
= 132 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 268 286
imp 268 89
= 7 273
imp 289 89
all 290
imp 291 89
+ 278 5
= 132 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
imp 288 300
imp 301 89
imp 287 302
imp 303 89
imp 255 304
imp 240 305
all 306
all 307
imp 236 89
imp 308 309
imp 310 89
imp 311 89
imp 236 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
= 7 17
imp 322 89
all 323
imp 324 89
imp 205 325
all 326
all 327
s 132
+ 329 1
v n5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 329 5
+ 337 117
= 338 331
* 329 1
+ 340 17
= 341 331
imp 342 209
imp 339 343
imp 336 344
all 345
all 346
all 347
all 348
all 349
all 350
s 117
= 174 352
imp 353 89
all 354
imp 355 89
* 352 1
+ 357 17
= 358 132
imp 359 89
all 360
imp 361 89
imp 362 89
imp 356 363
imp 364 89
= 7 352
imp 366 89
all 367
imp 368 89
+ 357 5
= 370 132
imp 371 89
all 372
imp 373 89
imp 374 89
imp 369 375
imp 376 89
imp 377 109
imp 365 378
all 379
all 380
all 381
all 382
* 242 1
+ 384 5
= 385 132
imp 386 89
all 387
imp 388 89
imp 389 89
imp 246 390
imp 391 89
imp 255 392
all 393
all 394
all 395
all 396
* 352 132
s 398
= 174 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 17
= 331 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
= 7 399
imp 413 89
all 414
imp 415 89
+ 404 5
= 331 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 416 422
imp 423 89
imp 424 109
imp 412 425
all 426
all 427
all 428
all 429
all 430
v n7
= 59 432
imp 433 89
all 434
imp 435 89
imp 436 266
all 437
imp 438 286
imp 438 89
imp 440 300
imp 441 89
imp 439 442
imp 443 89
imp 255 444
imp 240 445
all 446
all 447
+ 352 1
= 449 223
imp 450 89
all 451
imp 452 89
+ 228 117
= 17 454
imp 455 89
all 456
imp 457 89
imp 458 89
imp 453 459
imp 460 89
imp 461 89
imp 448 462
imp 463 89
imp 464 89
imp 236 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 470 89
all 471
imp 472 89
imp 473 196
all 474
all 475
= 221 6
imp 477 89
all 478
imp 479 89
all 480
= 370 17
imp 482 89
all 483
imp 484 89
imp 485 89
imp 369 486
imp 487 89
imp 488 89
all 489
imp 490 89
all 491
all 492
imp 392 255
all 494
all 495
all 496
all 497
imp 255 89
all 499
imp 500 89
all 501
all 502
all 503
s 256
= 174 505
imp 506 89
all 507
imp 508 89
v n8
= 59 510
imp 511 89
all 512
imp 513 89
imp 514 266
all 515
imp 516 286
imp 516 89
imp 518 300
imp 519 89
imp 517 520
imp 521 89
imp 255 522
imp 509 523
all 524
all 525
s 329
* 527 5
s 528
= 449 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 117
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 526 543
imp 544 89
imp 545 89
imp 236 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 551 89
all 552
imp 553 89
= 174 432
imp 555 89
all 556
imp 557 89
v n9
= 59 559
imp 560 89
all 561
imp 562 89
imp 563 266
all 564
imp 565 286
imp 565 89
imp 567 300
imp 568 89
imp 566 569
imp 570 89
imp 255 571
imp 558 572
all 573
all 574
* 332 5
s 576
= 449 577
imp 578 89
all 579
imp 580 89
* 1 577
+ 582 117
= 17 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 581 588
imp 589 89
imp 590 89
imp 575 591
imp 592 89
imp 593 89
imp 236 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
= 59 331
imp 603 89
all 604
imp 605 89
= 59 132
imp 607 89
all 608
imp 609 89
imp 610 265
imp 606 611
all 612
imp 613 199
imp 613 89
imp 615 109
imp 616 89
imp 614 617
imp 618 89
imp 619 89
imp 602 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 554 625
all 626
all 627
all 628
= 330 577
imp 630 89
all 631
imp 632 89
+ 582 132
= 17 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 633 639
imp 640 89
imp 641 89
imp 575 642
imp 643 89
imp 644 89
imp 236 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
imp 602 109
imp 653 654
all 655
all 656
all 657
all 658
= 221 17
imp 660 89
all 661
imp 662 89
= 221 5
imp 664 89
all 665
imp 666 89
= 221 69
imp 668 89
all 669
imp 670 89
imp 667 671
imp 663 672
all 673
all 674
* 117 1
= 676 17
imp 677 89
all 678
imp 679 89
= 676 69
imp 681 89
all 682
imp 683 89
imp 680 684
all 685
all 686
all 687
imp 178 113
all 689
all 690
= 25 69
imp 692 89
all 693
imp 694 89
imp 667 695
all 696
all 697
= 8 117
imp 699 89
all 700
imp 701 89
= 59 17
imp 703 89
all 704
imp 705 89
imp 702 706
imp 667 707
all 708
imp 126 89
imp 709 710
imp 711 89
imp 712 89
imp 667 713
imp 714 89
imp 715 89
all 716
imp 717 89
all 718
all 719
imp 667 202
all 721
* 5 5
* 5 723
s 724
= 58 725
imp 726 89
all 727
imp 728 89
imp 667 729
all 730
* 117 17
* 732 59
* 153 70
= 733 734
all 735
all 736
all 737
all 738
= 221 132
imp 740 89
all 741
imp 742 89
= 8 132
imp 744 89
all 745
imp 746 89
imp 747 606
imp 667 748
all 749
= 25 117
imp 751 89
all 752
imp 753 89
* 173 331
s 755
* 756 5
* 352 331
s 758
* 759 1
s 760
= 757 761
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 325 768
imp 754 769
imp 750 770
imp 743 771
all 772
all 773
all 774
all 775
s 70
* 5 777
+ 778 1
* 17 779
s 780
s 69
* 782 777
= 781 783
all 784
all 785
all 786
imp 209 264
imp 667 788
all 789
= 7 117
imp 791 89
all 792
imp 793 89
* 6 132
s 795
* 796 1
* 399 17
s 798
= 797 799
imp 800 89
all 801
imp 802 89
imp 794 803
all 804
imp 805 89
all 806
imp 807 89
imp 790 808
imp 663 809
all 810
all 811
s 357
+ 732 5
* 813 814
+ 17 815
* 1 814
+ 817 17
* 818 352
+ 819 5
= 816 820
all 821
all 822
all 823
all 824
* 399 1
= 826 5
imp 827 89
all 828
imp 829 89
+ 331 5
= 831 405
imp 832 89
all 833
imp 834 89
imp 835 89
imp 403 836
imp 837 89
imp 830 838
imp 412 839
all 840
all 841
all 842
all 843
all 844
= 221 117
imp 846 89
all 847
imp 848 89
imp 702 610
imp 667 850
all 851
= 5 405
imp 853 89
all 854
imp 855 89
imp 856 89
imp 403 857
imp 858 89
= 174 331
imp 860 89
all 861
imp 862 89
* 173 256
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 432 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
= 117 871
imp 879 89
all 880
imp 881 89
imp 882 89
imp 869 883
imp 884 89
imp 878 885
imp 863 886
all 887
all 888
imp 889 89
imp 859 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 702 895
imp 852 896
imp 849 897
all 898
all 899
all 900
all 901
imp 255 747
all 903
all 904
all 905
all 906
= 133 5
imp 908 89
all 909
imp 910 89
* 173 132
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 117 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 878 926
imp 863 927
all 928
all 929
imp 930 89
all 931
imp 932 89
imp 911 933
imp 709 934
imp 667 935
all 936
all 937
all 938
all 939
s 337
= 449 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 117
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
= 174 256
imp 955 89
all 956
imp 957 89
* 173 432
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 510 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 255
imp 958 974
all 975
all 976
imp 977 89
imp 954 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
all 986
all 987
all 988
all 989
* 173 510
s 991
= 7 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 5
= 559 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
imp 1005 878
imp 863 1006
all 1007
all 1008
= 174 117
imp 1010 89
all 1011
imp 1012 89
= 331 919
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 917 1018
imp 1019 89
imp 1020 878
imp 1013 1021
imp 1009 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 958 523
all 1031
all 1032
imp 954 89
imp 1033 1034
imp 1035 89
imp 1036 89
imp 236 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 610 266
all 1046
imp 1047 89
imp 1048 554
imp 1045 1049
all 1050
all 1051
all 1052
s 352
+ 1054 1
= 1055 529
imp 1056 89
all 1057
imp 1058 89
+ 534 352
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 526 1068
imp 1069 89
imp 1070 89
imp 236 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1047 1079
imp 1045 1080
all 1081
all 1082
all 1083
imp 1045 89
all 1085
imp 1086 89
all 1087
all 1088
s 432
= 174 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 572
all 1095
all 1096
s 332
* 1098 5
s 1099
= 449 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 117
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1097 1114
imp 1115 89
imp 1116 89
imp 236 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 1 6
imp 613 1126
= 1 5
imp 615 1128
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1125 1132
imp 653 1133
all 1134
all 1135
all 1136
all 1137
= 676 5
imp 1139 89
all 1140
imp 1141 89
= 676 18
imp 1143 89
all 1144
imp 1145 89
imp 1142 1146
imp 680 1147
all 1148
all 1149
all 1150
= 8 0
imp 1152 89
all 1153
imp 1154 89
imp 1155 196
all 1156
imp 1146 1142
imp 680 1158
all 1159
all 1160
all 1161
+ 117 17
= 59 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 265
imp 264 1168
all 1169
imp 706 265
imp 264 1171
all 1172
imp 1170 1173
imp 1173 1170
imp 1175 89
imp 1174 1176
imp 1177 89
all 1178
all 1179
imp 958 445
all 1181
all 1182
imp 1183 1034
imp 1184 89
imp 1185 89
imp 236 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 958 572
all 1195
all 1196
imp 1197 1034
imp 1198 89
imp 1199 89
imp 236 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
+ 510 256
= 174 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 572
all 1214
all 1215
+ 331 117
s 1217
+ 1218 1
+ 256 132
s 1220
* 1221 5
s 1222
= 1219 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 1217
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1216 1237
imp 1238 89
imp 1239 89
imp 236 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1208 1248
all 1249
all 1250
imp 1194 1251
all 1252
all 1253
* 331 432
= 174 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 523
all 1260
all 1261
* 117 132
s 1263
+ 1264 1
* 117 331
s 1266
* 1267 5
s 1268
= 1265 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 1263
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1262 1283
imp 1284 89
imp 1285 89
imp 236 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 332 432
= 174 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 523
all 1300
all 1301
+ 399 1
* 759 5
s 1304
= 1303 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 398
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1302 1319
imp 1320 89
imp 1321 89
imp 236 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1294 1330
all 1331
* 0 256
= 174 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 445
all 1338
all 1339
* 0 117
s 1341
+ 1342 1
* 0 132
s 1344
* 1345 5
s 1346
= 1343 1347
imp 1348 89
all 1349
imp 1350 89
* 1 1347
+ 1352 1341
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1351 1358
imp 1359 89
imp 1360 89
imp 1340 1361
imp 1362 89
imp 1363 89
imp 236 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
ind 1294
imp 863 523
all 1374
all 1375
+ 1345 1
* 352 5
s 1378
= 1377 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 1344
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
imp 1392 89
imp 1376 1393
imp 1394 89
imp 1395 89
imp 236 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
* 0 5
* 0 17
= 1 1406
hyp
spec 49 5 1408
refl 1405
law 1410
subst 1407 1405 0 1409 1411
imp 240 523
all 1413
all 1414
imp 1415 462
imp 1416 89
imp 1417 89
imp 236 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
= 1 1405
spec 49 1 1408
refl 48
law 1429
subst 1427 48 0 1428 1430
spec 320 5 1408
subst 1426 0 48 1431 1432
subst 1404 0 1405 1412 1433
mp 1372 1373 1434
imp 863 572
all 1436
all 1437
* 329 331
s 1439
+ 1440 1
= 1441 1379
imp 1442 89
all 1443
imp 1444 89
+ 1384 1439
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1445 1451
imp 1452 89
imp 1453 89
imp 1438 1454
imp 1455 89
imp 1456 89
imp 236 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
* 1 17
+ 17 1466
* 198 17
* 5 117
+ 117 1469
= 1470 1
+ 1466 17
* 6 117
= 1 1473
= 1473 1
* 221 17
+ 51 5
* 1477 117
= 1478 1
+ 1 117
= 118 1480
spec 15 17 1408
spec 1481 1466 1482
* 51 17
+ 1484 1466
* 51 117
+ 1486 1469
+ 1 1469
= 1487 1488
spec 56 17 1408
refl 1485
law 1491
subst 1489 1484 17 1490 1492
* 1477 1
+ 55 59
= 1494 1495
all 1496
spec 80 51 1408
spec 1497 1 1498
spec 1496 17 1499
subst 1479 1485 1467 1493 1500
subst 1479 1467 1472 1483 1501
* 1 117
= 1473 1503
= 6 1
+ 1 51
spec 15 1 1408
spec 14 51 1507
+ 5 51
= 1 1509
= 1509 1
+ 1 0
s 1512
+ 5 0
s 1514
= 1515 198
add0 1
law 1517
refl 1513
law 1519
subst 1516 1512 1 1518 1520
addS 1 0
law 1522
subst 1511 1513 198 1521 1523
refl 1506
law 1525
subst 1510 1506 198 1524 1526
subst 1505 1506 221 1508 1527
refl 1468
law 1529
subst 1504 198 221 1528 1530
subst 1475 1476 1472 1502 1531
subst 1474 1468 1472 1532 1530
subst 1471 1472 1468 1533 1483
* 256 510
+ 510 1535
= 174 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 572
all 1541
all 1542
* 132 256
+ 256 1544
s 1545
* 1546 5
s 1547
= 449 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 117
= 17 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
imp 1561 89
imp 1543 1562
imp 1563 89
imp 1564 89
imp 236 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
+ 5 64
* 198 5
* 5 17
+ 17 1576
= 1577 1
+ 64 5
* 6 17
= 1 1580
= 1580 1
* 221 5
* 1477 17
= 1584 1
= 25 42
spec 15 5 1408
spec 1586 64 1587
+ 222 64
+ 1484 1576
+ 1 1576
= 1590 1591
spec 56 5 1408
refl 1589
law 1594
subst 1592 222 5 1593 1595
spec 1496 5 1499
subst 1585 1589 1574 1596 1597
subst 1585 1574 1579 1588 1598
= 1580 1466
refl 1575
law 1601
subst 1600 198 221 1528 1602
subst 1582 1583 1579 1599 1603
subst 1581 1575 1579 1604 1602
subst 1578 1579 1575 1605 1588
= 174 1535
imp 1607 89
all 1608
imp 1609 89
imp 1610 572
all 1611
all 1612
s 1544
* 1614 5
s 1615
= 449 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 117
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
imp 1613 1630
imp 1631 89
imp 1632 89
imp 236 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
= 1219 1548
imp 1642 89
all 1643
imp 1644 89
+ 1553 1217
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1543 1654
imp 1655 89
imp 1656 89
imp 236 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1641 1665
v n10
= 59 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 266
all 1672
imp 1673 286
imp 1673 89
imp 1675 300
imp 1676 89
imp 1674 1677
imp 1678 89
imp 255 1679
imp 958 1680
all 1681
all 1682
imp 1683 1034
imp 1684 89
imp 1685 89
imp 236 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
+ 559 256
= 174 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 1680
all 1700
all 1701
+ 256 117
s 1703
+ 1704 1
+ 432 132
s 1706
* 1707 5
s 1708
= 1705 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 1703
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
imp 1722 89
imp 1702 1723
imp 1724 89
imp 1725 89
imp 236 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1694 1734
all 1735
imp 558 523
all 1737
all 1738
imp 1739 642
imp 1740 89
imp 1741 89
imp 236 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
= 174 510
imp 1751 89
all 1752
imp 1753 89
imp 1754 572
all 1755
all 1756
* 505 5
s 1758
= 449 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 117
= 17 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 89
imp 1757 1773
imp 1774 89
imp 1775 89
imp 236 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
v n11
= 59 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 266
all 1790
imp 1791 286
imp 1791 89
imp 1793 300
imp 1794 89
imp 1792 1795
imp 1796 89
imp 255 1797
imp 958 1798
all 1799
all 1800
imp 1801 1034
imp 1802 89
imp 1803 89
imp 236 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
+ 1667 256
= 174 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 1798
all 1818
all 1819
+ 510 132
s 1821
* 1822 5
s 1823
= 1219 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 1217
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1837 89
imp 1820 1838
imp 1839 89
imp 1840 89
imp 236 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1812 1849
all 1850
all 1851
imp 1784 1852
spec 1253 17 1408
spec 1853 5 1854
mp 1750 1855 1408
spec 1736 1466 1856
spec 1666 64 1857
mp 1294 1858 1408
subst 1573 1574 1575 1606 1859
subst 1465 1467 1468 1534 1860
intro 1861
gen 1862
mp 1332 1435 1863
intro 1864
gen 1865
gen 1866
intro 1867
imp 509 572
all 1869
all 1870
imp 1871 543
imp 1872 89
imp 1873 89
imp 236 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
+ 510 505
= 174 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 572
all 1888
all 1889
+ 256 329
s 1891
* 1892 5
s 1893
= 1219 1894
imp 1895 89
all 1896
imp 1897 89
* 1 1894
+ 1899 1217
= 17 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1898 1905
imp 1906 89
imp 1907 89
imp 1890 1908
imp 1909 89
imp 1910 89
imp 236 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1882 1919
all 1920
imp 1250 1921
all 1922
+ 432 0
= 174 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 523
all 1929
all 1930
+ 132 117
s 1932
+ 1933 1
+ 331 0
s 1935
* 1936 5
s 1937
= 1934 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 1932
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1931 1952
imp 1953 89
imp 1954 89
imp 236 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1426 1963
all 1964
ind 1250
+ 510 0
= 174 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 572
all 1972
all 1973
+ 256 0
s 1975
* 1976 5
s 1977
= 1219 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 1217
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
imp 1991 89
imp 1974 1992
imp 1993 89
imp 1994 89
imp 236 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 1415 309
imp 2004 89
imp 2005 89
imp 236 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 240 572
all 2015
all 2016
imp 2017 309
imp 2018 89
imp 2019 89
imp 236 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2017 462
imp 2029 89
imp 2030 89
imp 236 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
= 0 1
imp 2039 2040
imp 2028 2041
imp 240 1680
all 2043
all 2044
= 330 223
imp 2046 89
all 2047
imp 2048 89
+ 228 132
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 2045 2058
imp 2059 89
imp 2060 89
imp 236 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2045 462
imp 2070 89
imp 2071 89
imp 236 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 109
imp 2069 2081
all 2082
imp 558 1798
all 2084
all 2085
imp 2086 642
imp 2087 89
imp 2088 89
imp 236 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2086 591
imp 2098 89
imp 2099 89
imp 236 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 109
imp 2097 2109
all 2110
all 2111
spec 658 17 1408
spec 2112 0 2113
spec 2083 0 2114
spec 2042 1 2115
spec 320 17 1408
mp 2014 2116 2117
mp 1426 2118 1408
+ 1936 1
= 2120 1379
imp 2121 89
all 2122
imp 2123 89
+ 1384 1935
= 17 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2124 2130
imp 2131 89
imp 2132 89
imp 1438 2133
imp 2134 89
imp 2135 89
imp 236 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
+ 17 0
+ 117 0
= 1 2146
add0 17
law 2148
refl 2145
law 2150
subst 2147 2145 17 2149 2151
= 1 2145
add0 5
law 2154
refl 1514
law 2156
subst 2153 1514 5 2155 2157
subst 1784 5 1514 2158 1408
subst 2144 17 2145 2152 2159
subst 2003 0 1 2119 2160
intro 2161
gen 2162
mp 1965 1966 2163
imp 558 1680
all 2165
all 2166
imp 2167 591
imp 2168 89
imp 2169 89
imp 236 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 1812 89
all 2181
imp 2182 89
spec 1088 117 1408
spec 2183 5 2184
+ 559 1090
= 174 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 1680
all 2191
all 2192
+ 1221 1
+ 432 332
s 2195
* 2196 5
s 2197
= 2194 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 1220
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
imp 2211 89
imp 2193 2212
imp 2213 89
imp 2214 89
imp 236 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
+ 559 432
= 174 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 1680
all 2229
all 2230
+ 432 331
s 2232
* 2233 5
s 2234
= 1705 2235
imp 2236 89
all 2237
imp 2238 89
* 1 2235
+ 2240 1703
= 17 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2239 2246
imp 2247 89
imp 2248 89
imp 2231 2249
imp 2250 89
imp 2251 89
imp 236 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 260 611
all 2261
imp 2262 89
s 510
+ 1667 2264
= 174 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 1798
all 2270
all 2271
+ 432 117
s 2273
+ 2274 1
s 1883
* 2276 5
s 2277
= 2275 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 2273
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
imp 2291 89
imp 2272 2292
imp 2293 89
imp 2294 89
imp 236 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
= 1 17
imp 2262 199
imp 2263 109
imp 2306 89
imp 2305 2307
imp 1094 1680
all 2309
all 2310
= 330 1100
imp 2312 89
all 2313
imp 2314 89
+ 1105 132
= 17 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 2323 89
imp 2311 2324
imp 2325 89
imp 2326 89
imp 236 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 1754 1798
all 2336
all 2337
= 330 1759
imp 2339 89
all 2340
imp 2341 89
+ 1764 132
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 89
imp 2338 2351
imp 2352 89
imp 2353 89
imp 236 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
= 174 2264
imp 2363 89
all 2364
imp 2365 89
imp 2366 1798
all 2367
all 2368
s 505
* 2370 5
s 2371
= 449 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 117
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
imp 2385 89
imp 2369 2386
imp 2387 89
imp 2388 89
imp 236 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 606 265
imp 436 2398
all 2399
imp 2400 1126
imp 2400 89
imp 2402 1128
imp 2403 89
imp 2401 2404
imp 2405 89
imp 2397 2406
imp 2362 2407
= 174 559
imp 2409 89
all 2410
imp 2411 89
v n12
= 59 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 266
all 2418
imp 2419 286
imp 2419 89
imp 2421 300
imp 2422 89
imp 2420 2423
imp 2424 89
imp 255 2425
imp 2412 2426
all 2427
all 2428
* 1090 5
s 2430
= 330 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 132
= 17 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 89
imp 2429 2445
imp 2446 89
imp 2447 89
imp 236 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
s 559
= 174 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 2426
all 2462
all 2463
s 1090
* 2465 5
s 2466
= 449 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 117
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2464 2481
imp 2482 89
imp 2483 89
imp 236 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 260 265
imp 514 2493
all 2494
imp 2495 1126
imp 2495 89
imp 2497 1128
imp 2498 89
imp 2496 2499
imp 2500 89
imp 2492 2501
imp 2456 2502
all 2503
v n13
= 59 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 266
all 2510
imp 2511 286
imp 2511 89
imp 2513 300
imp 2514 89
imp 2512 2515
imp 2516 89
imp 255 2517
imp 558 2518
all 2519
all 2520
imp 2521 642
imp 2522 89
imp 2523 89
imp 236 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1094 2518
all 2533
all 2534
imp 2535 1114
imp 2536 89
imp 2537 89
imp 236 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 563 611
all 2547
imp 2548 1126
imp 2548 89
imp 2550 1128
imp 2551 89
imp 2549 2552
imp 2553 89
imp 2546 2554
imp 2532 2555
all 2556
all 2557
spec 1137 132 1408
spec 2558 17 2559
spec 2504 1 2560
spec 2408 5 2561
mp 2178 2562 1408
mp 2335 2563 1408
mp 2306 1408 1408
intro 2565
intro 2566
mp 2308 2564 2567
intro 2568
dne 2569
mp 2263 2570 1408
refl 5
law 2572
subst 2304 5 1 2571 2573
imp 863 1798
all 2575
all 2576
+ 1707 1
= 2578 1379
imp 2579 89
all 2580
imp 2581 89
+ 1384 1706
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
imp 2577 2591
imp 2592 89
imp 2593 89
imp 236 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
s 138
+ 132 173
= 1218 1
+ 17 132
+ 51 2606
+ 331 352
= 1 2608
= 2608 1
+ 51 17
+ 132 2611
+ 51 117
+ 331 2613
= 2614 1
+ 51 138
+ 51 1217
= 2617 221
+ 331 1
+ 1 331
= 2619 2620
spec 15 132 1408
spec 2621 17 2622
refl 2616
law 2624
subst 2618 138 2606 2623 2625
+ 331 221
+ 51 2619
= 2627 2628
+ 256 8
+ 256 1
+ 5 2631
= 2630 2632
all 2633
spec 34 132 1408
spec 2634 51 2635
spec 2629 17 2636
subst 2615 2616 2607 2626 2637
= 2608 2619
= 352 1
+ 17 51
spec 1481 51 1482
+ 117 51
= 1 2643
= 2643 1
s 2145
s 2146
= 2647 198
refl 2646
law 2649
subst 2648 2145 17 2149 2650
addS 17 0
law 2652
subst 2645 2646 173 2651 2653
refl 2641
law 2655
subst 2644 2641 173 2654 2656
subst 2640 2641 2611 2642 2657
refl 2604
law 2659
subst 2639 173 2611 2658 2660
subst 2610 2612 2607 2638 2661
subst 2609 2604 2607 2662 2660
+ 2606 51
+ 117 331
+ 2665 51
= 2666 1
+ 51 132
+ 17 2668
+ 117 221
+ 51 118
= 2670 2671
+ 132 8
+ 5 133
= 2673 2674
all 2675
spec 34 17 1408
spec 2676 51 2677
spec 2672 132 2678
+ 132 51
+ 17 2680
+ 331 51
+ 117 2682
= 2683 118
spec 2621 51 2622
refl 2681
law 2686
subst 2684 2680 2668 2685 2687
+ 2665 1
+ 117 2619
= 2689 2690
+ 132 5
+ 2692 1
= 2693 2673
all 2694
spec 23 17 1408
spec 2695 132 2696
spec 2691 51 2697
subst 2667 2681 2669 2688 2698
subst 2667 2669 2607 2679 2699
s 2606
= 1 2666
+ 2606 0
s 2703
+ 2665 0
s 2705
= 2706 198
add0 2606
law 2708
refl 2704
law 2710
subst 2707 2703 2606 2709 2711
addS 2606 0
law 2713
subst 2667 2704 2701 2712 2714
refl 2664
law 2716
subst 2702 2664 2701 2715 2717
= 1218 198
refl 2603
law 2720
subst 2719 138 2606 2623 2721
subst 2605 2701 2664 2718 2722
subst 2605 2664 2607 2700 2723
subst 2605 2607 2604 2663 2724
+ 1667 510
s 2726
= 174 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 1798
all 2732
all 2733
s 1209
s 2735
* 2736 5
s 2737
= 449 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 117
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2734 2752
imp 2753 89
imp 2754 89
imp 236 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
refl 118
law 2764
= 59 1220
imp 2766 89
all 2767
imp 2768 89
imp 2769 265
imp 260 2770
all 2771
imp 2772 89
= 174 2726
imp 2774 89
all 2775
imp 2776 89
imp 2777 1798
all 2778
all 2779
* 2735 5
s 2781
= 449 2782
imp 2783 89
all 2784
imp 2785 89
* 1 2782
+ 2787 117
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 2780 2796
imp 2797 89
imp 2798 89
imp 236 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 59 2232
imp 2808 89
all 2809
imp 2810 89
imp 2811 265
imp 436 2812
all 2813
imp 2814 89
imp 2815 2763
imp 2807 2816
imp 958 2426
all 2818
all 2819
imp 2820 1034
imp 2821 89
imp 2822 89
imp 236 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 509 2426
all 2832
all 2833
imp 2834 543
imp 2835 89
imp 2836 89
imp 236 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 518 2845
imp 2831 2846
all 2847
spec 1052 132 1408
spec 2848 138 2849
spec 2817 118 2850
mp 2260 2851 1408
imp 2772 2262
imp 2262 2772
imp 2854 89
imp 2853 2855
+ 432 17
= 59 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 265
imp 436 2862
all 2863
imp 436 1171
all 2865
imp 2864 2866
imp 2866 2864
imp 2868 89
imp 2867 2869
imp 2870 89
spec 1179 132 1408
spec 2871 17 2872
mp 2853 1408 1408
intro 2874
intro 2875
mp 2856 2873 2876
intro 2877
dne 2878
mp 2772 2879 1408
mp 2262 1408 2880
intro 2881
mp 2773 2852 2882
subst 2763 118 118 2765 2883
subst 2602 2603 2604 2725 2884
subst 2303 1 5 2574 2885
mp 2223 1408 2886
intro 2887
mp 2305 1408 1408
intro 2889
intro 2890
mp 2308 2564 2891
intro 2892
dne 2893
mp 2262 2894 1408
subst 2304 5 198 2895 2573
+ 432 329
s 2897
+ 2898 1
= 2899 1379
imp 2900 89
all 2901
imp 2902 89
+ 1384 2897
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 2577 2912
imp 2913 89
imp 2914 89
imp 236 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
s 118
+ 117 198
s 2692
= 2926 1
+ 51 1480
+ 132 6
= 1 2929
= 2929 1
+ 132 1477
= 2932 1
+ 51 2692
= 2934 221
+ 1 132
= 133 2936
spec 15 117 1408
spec 2937 1 2938
refl 2671
law 2940
subst 2935 118 1480 2939 2941
+ 132 221
+ 51 133
= 2943 2944
+ 331 8
+ 5 2619
= 2946 2947
all 2948
spec 34 117 1408
spec 2949 51 2950
spec 2945 1 2951
subst 2933 2671 2928 2942 2952
= 2929 133
refl 2925
law 2955
subst 2954 198 221 1528 2956
subst 2931 2670 2928 2953 2957
subst 2930 2925 2928 2958 2956
+ 1480 51
+ 5 132
+ 2961 51
= 2962 1
+ 1 2613
+ 5 221
+ 51 8
= 2965 2966
spec 34 1 1408
spec 33 51 2968
spec 2967 117 2969
+ 1 2643
+ 5 2680
= 2972 8
spec 2937 51 2938
refl 2971
law 2975
subst 2973 2643 2613 2974 2976
+ 2961 1
= 2978 2674
spec 23 1 1408
spec 22 117 2980
spec 2979 51 2981
subst 2963 2971 2964 2977 2982
subst 2963 2964 2928 2970 2983
s 1480
= 1 2962
+ 1480 0
s 2987
+ 2961 0
s 2989
= 2990 198
add0 1480
law 2992
refl 2988
law 2994
subst 2991 2987 1480 2993 2995
addS 1480 0
law 2997
subst 2963 2988 2985 2996 2998
refl 2960
law 3000
subst 2986 2960 2985 2999 3001
= 2926 198
refl 2924
law 3004
subst 3003 118 1480 2939 3005
subst 2927 2985 2960 3002 3006
subst 2927 2960 2928 2984 3007
subst 2927 2928 2925 2959 3008
= 1055 2738
imp 3010 89
all 3011
imp 3012 89
+ 2743 352
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 3021 89
imp 2734 3022
imp 3023 89
imp 3024 89
imp 236 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 2814 3033
imp 2807 3034
imp 2834 1068
imp 3036 89
imp 3037 89
imp 236 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 516 3046
imp 2831 3047
all 3048
spec 1083 132 1408
spec 3049 138 3050
spec 3035 118 3051
mp 2260 3052 1408
mp 2854 1408 1408
intro 3054
intro 3055
mp 2856 2873 3056
intro 3057
dne 3058
mp 2262 3059 1408
mp 2772 3053 3060
subst 2763 2924 2925 3009 3061
subst 2923 2603 2604 2725 3062
subst 2303 198 5 2896 3063
mp 2223 1408 3064
intro 3065
mp 2263 2888 3066
intro 3067
dne 3068
intro 3069
imp 2338 1773
imp 3071 89
imp 3072 89
imp 236 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
= 2275 2782
imp 3082 89
all 3083
imp 3084 89
+ 2787 2273
= 17 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 89
imp 2780 3094
imp 3095 89
imp 3096 89
imp 236 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3081 3105
spec 3106 1 1408
mp 2178 3107 1408
mp 2260 3070 3108
mp 2223 1408 3109
intro 3110
gen 3111
mp 2180 2185 3112
intro 3113
dne 3114
intro 3115
gen 3116
intro 3117
gen 3118
mp 1923 2164 3119
intro 3120
gen 3121
gen 3122
mp 1254 1868 3123
intro 3124
= 59 1932
imp 3126 89
all 3127
imp 3128 89
imp 3129 265
imp 610 3130
spec 3131 1 1408
mp 264 3132 1408
= 70 132
imp 3134 89
all 3135
imp 3136 89
= 70 5
imp 3138 89
all 3139
imp 3140 89
= 70 2692
imp 3142 89
all 3143
imp 3144 89
imp 3141 3145
imp 3137 3146
spec 1150 1 1408
spec 1149 17 3148
spec 3147 5 3149
mp 264 3150 1408
mp 706 3151 1408
mp 1167 3133 3152
intro 3153
intro 3154
gen 3155
intro 3156
mp 1174 1408 3157
spec 1046 1 1408
mp 264 3159 1408
imp 3145 3141
imp 3137 3161
spec 1161 1 1408
spec 1160 17 3163
spec 3162 5 3164
mp 264 3165 1408
mp 1167 3166 1408
mp 706 3160 3167
intro 3168
intro 3169
gen 3170
intro 3171
mp 1175 3158 3172
intro 3173
gen 3174
gen 3175
mp 1180 3125 3176
intro 3177
* 132 1
= 3179 17
imp 3180 89
all 3181
imp 3182 89
= 3179 1163
imp 3184 89
all 3185
* 331 1
= 3187 117
imp 3188 89
all 3189
imp 3190 89
+ 1932 1
= 3192 132
imp 3193 89
all 3194
imp 3195 89
= 17 0
* 256 1
= 3198 5
imp 3199 89
all 3200
imp 3201 89
= 1 117
refl 17
law 3204
subst 3203 17 0 1408 3205
spec 92 132 1408
subst 3202 0 17 3206 3207
intro 3208
= 118 0
imp 3210 89
all 3211
imp 3212 89
spec 1156 17 1408
+ 117 132
+ 3215 1
+ 0 132
= 3216 3217
imp 3218 89
all 3219
imp 3220 89
+ 0 5
= 2693 3222
imp 3223 89
all 3224
imp 3225 89
= 133 0
imp 3227 89
all 3228
imp 3229 89
imp 3226 3230
+ 831 1
= 3232 18
imp 3233 89
all 3234
imp 3235 89
= 2619 17
imp 3237 89
all 3238
imp 3239 89
imp 3236 3240
all 3241
spec 171 17 1408
spec 3242 0 3243
spec 3231 117 3244
= 3192 3217
imp 3246 89
all 3247
imp 3248 89
= 3216 1932
imp 3250 89
all 3251
imp 3252 89
+ 132 331
+ 3254 1
+ 331 132
= 3255 3256
imp 3257 89
all 3258
imp 3259 89
+ 3256 1
= 3261 5
imp 3262 89
all 3263
imp 3264 89
= 3255 5
imp 3266 89
all 3267
imp 3268 89
imp 3265 3269
imp 3260 3270
+ 0 117
+ 331 256
+ 3273 1
= 3274 17
imp 3275 89
all 3276
imp 3277 89
= 3274 5
imp 3279 89
all 3280
imp 3281 89
imp 113 3282
imp 3278 3283
all 3284
+ 17 117
spec 130 3286 1408
spec 3285 1163 3287
spec 3271 3272 3288
= 3286 1163
= 3215 1
imp 3291 3269
spec 115 3286 1408
spec 3292 1163 3293
= 1 1932
spec 2937 17 2938
refl 1163
law 3297
subst 3295 1163 3286 3296 3298
mp 3290 3294 3299
mp 3253 3289 3300
= 133 3217
imp 3302 89
all 3303
imp 3304 89
= 3261 331
imp 3306 89
all 3307
imp 3308 89
= 2619 5
imp 3310 89
all 3311
imp 3312 89
imp 3313 3265
imp 3309 3314
+ 256 331
+ 3316 1
= 3317 17
imp 3318 89
all 3319
imp 3320 89
= 3317 5
imp 3322 89
all 3323
imp 3324 89
imp 113 3325
imp 3321 3326
all 3327
spec 130 1163 1408
spec 3328 117 3329
spec 3315 3272 3330
mp 3196 3331 1408
= 117 3272
= 132 1
imp 3334 3313
spec 115 117 1408
spec 3335 3272 3336
= 1 3217
spec 3 117 1408
refl 3272
law 3340
subst 3338 3272 117 3339 3341
mp 3333 3337 3342
mp 3305 3332 3343
mp 3249 3301 3344
mp 3221 3245 3345
mp 3213 3214 3346
mp 3197 3209 3347
intro 3348
* 331 5
+ 3350 1
= 3351 132
imp 3352 89
all 3353
imp 3354 89
= 3192 3350
imp 3356 89
all 3357
imp 3358 89
* 256 17
= 3261 3360
imp 3361 89
all 3362
imp 3363 89
+ 3360 1
= 3365 5
imp 3366 89
all 3367
imp 3368 89
imp 3369 3265
imp 3364 3370
spec 3328 3179 3329
spec 3371 117 3372
= 1163 3179
= 1932 1
imp 3375 3265
spec 115 1163 1408
spec 3376 3179 3377
= 1 3350
refl 3179
law 3380
subst 3379 3179 1163 1408 3381
mp 3374 3378 3382
mp 3359 3373 3383
* 331 17
+ 3385 1
= 3386 132
imp 3387 89
all 3388
imp 3389 89
= 3351 3385
imp 3391 89
all 3392
imp 3393 89
* 256 117
= 3365 3395
imp 3396 89
all 3397
imp 3398 89
+ 3395 1
= 3400 5
imp 3401 89
all 3402
imp 3403 89
imp 3404 3369
imp 3399 3405
* 432 117
+ 3407 1
= 3408 17
imp 3409 89
all 3410
imp 3411 89
= 3408 5
imp 3413 89
all 3414
imp 3415 89
imp 113 3416
imp 3412 3417
all 3418
* 132 5
spec 130 3179 1408
spec 3419 3420 3421
spec 3406 117 3422
= 2619 331
imp 3424 89
all 3425
imp 3426 89
= 2631 256
imp 3428 89
all 3429
imp 3430 89
* 256 5
= 3365 3432
imp 3433 89
all 3434
imp 3435 89
imp 113 3436
imp 3431 3437
+ 432 1
= 3439 432
imp 3440 89
all 3441
imp 3442 89
* 432 17
+ 3444 1
* 432 5
= 3445 3446
imp 3447 89
all 3448
imp 3449 89
imp 113 3450
imp 3443 3451
all 3452
+ 510 1
= 3454 117
imp 3455 89
all 3456
imp 3457 89
* 510 17
+ 3459 1
= 3460 153
imp 3461 89
all 3462
imp 3463 89
imp 113 3464
imp 3458 3465
all 3466
all 3467
spec 162 132 1408
spec 3468 132 3469
spec 3453 1 3470
spec 3438 5 3471
spec 97 132 1408
mp 3427 3472 3473
imp 710 702
spec 211 5 1408
spec 3475 1 3476
mp 205 3477 1408
mp 209 3474 3478
mp 3394 3423 3479
= 3420 117
= 3385 1
imp 3482 3404
spec 115 3420 1408
spec 3483 117 3484
mp 3481 3485 1408
mp 3390 3480 3486
mp 3355 3384 3487
mp 3196 3349 3488
mp 3191 1408 3489
intro 3490
= 3198 132
imp 3492 89
all 3493
imp 3494 89
spec 3493 1 1408
+ 132 3187
= 3497 1932
+ 1 3432
= 3499 2936
= 3432 132
imp 3500 3501
+ 1 3444
= 3503 13
= 3444 5
imp 3504 3505
all 3506
spec 46 3187 1408
spec 3507 117 3508
spec 3502 132 3509
+ 331 3432
= 3511 1
+ 3385 3187
+ 3395 3432
= 3514 1
* 331 25
* 256 140
= 3517 1
= 3517 3198
refl 3516
law 3520
subst 3519 25 5 1408 3521
subst 3518 3350 1932 1408 3522
= 1 3517
* 256 118
+ 3395 3198
= 3525 3526
* 432 8
* 432 1
+ 3446 3529
= 3528 3530
all 3531
spec 74 331 1408
spec 3532 17 3533
spec 3527 1 3534
subst 3524 3516 3513 3535 3521
subst 3515 3516 1932 3523 3536
= 3511 3499
= 1 3395
refl 3385
law 3540
subst 3539 3385 132 1408 3541
refl 3497
law 3543
subst 3538 132 3385 3542 3544
subst 3512 3513 1932 3537 3545
mp 3498 3510 3546
mp 3188 3496 3547
intro 3548
mp 3495 1408 3549
intro 3550
gen 3551
mp 112 1408 3552
intro 3553
dne 3554
mp 3191 1408 3555
intro 3556
mp 205 3491 3557
intro 3558
dne 3559
mp 3191 1408 3560
intro 3561
gen 3562
mp 3186 1408 3563
intro 3564
dne 3565
mp 3183 1408 3566
intro 3567
gen 3568
mp 679 1408 3569
intro 3570
dne 3571
intro 3572
intro 3573
gen 3574
gen 3575
gen 3576
mp 1162 3178 3577
intro 3578
spec 219 1 1408
spec 218 0 3580
mp 1155 3581 1408
spec 102 1 1408
mp 102 3582 3583
intro 3584
gen 3585
mp 1157 3579 3586
intro 3587
imp 3186 89
= 3187 1932
imp 3590 89
all 3591
imp 3592 89
* 132 8
= 3594 1163
spec 3591 8 1408
* 331 18
= 3597 1
+ 3420 3179
+ 3385 3350
= 3600 1
+ 117 3179
+ 132 3350
= 3603 133
refl 3602
law 3605
subst 3604 3179 17 1408 3606
+ 1 3350
= 3600 3608
refl 3599
law 3610
subst 3609 3420 117 1408 3611
subst 3601 3602 1163 3607 3612
= 3516 3513
* 256 8
+ 3432 3198
= 3615 3616
all 3617
spec 74 132 1408
spec 3618 5 3619
spec 3614 1 3620
subst 3598 3599 1163 3613 3621
mp 3595 3596 3622
intro 3623
mp 3593 1408 3624
intro 3625
gen 3626
mp 3182 1408 3627
intro 3628
dne 3629
mp 3589 1408 3630
intro 3631
gen 3632
mp 679 1408 3633
intro 3634
dne 3635
intro 3636
intro 3637
gen 3638
gen 3639
gen 3640
mp 1151 3588 3641
intro 3642
+ 527 1
= 3644 1100
imp 3645 89
all 3646
imp 3647 89
+ 1105 329
= 17 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3648 3654
imp 3655 89
imp 3656 89
imp 1097 3657
imp 3658 89
imp 3659 89
imp 236 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 2366 1680
all 3669
all 3670
= 330 2372
imp 3672 89
all 3673
imp 3674 89
+ 2377 132
= 17 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3675 3681
imp 3682 89
imp 3683 89
imp 3671 3684
imp 3685 89
imp 3686 89
imp 236 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3671 2386
imp 3696 89
imp 3697 89
imp 236 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 109
imp 3695 3707
imp 2461 1798
all 3709
all 3710
= 330 2467
imp 3712 89
all 3713
imp 3714 89
+ 2472 132
= 17 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3715 3721
imp 3722 89
imp 3723 89
imp 3711 3724
imp 3725 89
imp 3726 89
imp 236 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3711 2481
imp 3736 89
imp 3737 89
imp 236 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 109
imp 3735 3747
all 3748
imp 558 2426
all 3750
all 3751
imp 3752 642
imp 3753 89
imp 3754 89
imp 236 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3752 591
imp 3764 89
imp 3765 89
imp 236 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 109
imp 3763 3775
all 3776
all 3777
spec 658 117 1408
spec 3778 173 3779
spec 3749 1 3780
spec 3708 6 3781
mp 1125 3782 1408
imp 1754 1680
all 3784
all 3785
imp 3786 1773
imp 3787 89
imp 3788 89
imp 236 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 260 2398
all 3798
= 1055 2372
imp 3800 89
all 3801
imp 3802 89
+ 2377 352
= 17 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
imp 3811 89
imp 3671 3812
imp 3813 89
imp 3814 89
imp 236 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3799 3823
imp 3797 3824
imp 509 1798
all 3826
all 3827
imp 3828 1068
imp 3829 89
imp 3830 89
imp 236 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 438 3839
imp 1812 3840
all 3841
spec 1083 117 1408
spec 3842 17 3843
spec 3825 5 3844
mp 653 3845 1408
mp 613 3846 1408
mp 3668 3783 3847
intro 3848
mp 1127 1408 3849
imp 1097 2324
imp 3851 89
imp 3852 89
imp 236 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
spec 3708 5 3781
mp 1125 3862 1408
imp 3799 89
imp 3864 3706
imp 3797 3865
imp 3828 543
imp 3867 89
imp 3868 89
imp 236 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 440 3877
imp 1812 3878
all 3879
spec 1052 117 1408
spec 3880 17 3881
spec 3866 5 3882
mp 653 3883 1408
mp 615 3884 1408
mp 3861 3863 3885
intro 3886
mp 1129 3850 3887
intro 3888
intro 3889
intro 3890
gen 3891
gen 3892
gen 3893
gen 3894
mp 1138 3643 3895
intro 3896
imp 554 89
all 3898
imp 3899 89
imp 1087 3900
all 3901
imp 473 89
all 3903
imp 3904 89
ind 1087
spec 3903 0 1408
spec 320 1 1408
mp 320 3907 3908
intro 3909
mp 3905 3906 3910
imp 1125 89
all 3912
imp 3913 89
spec 3912 1 1408
imp 615 1125
imp 602 3916
imp 509 1680
all 3918
all 3919
imp 3920 543
imp 3921 89
imp 3922 89
imp 236 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 288 3931
imp 1694 3932
all 3933
spec 1052 17 1408
spec 3934 5 3935
spec 3917 1 3936
mp 1045 3937 1408
mp 1048 3938 1408
mp 554 3915 3939
intro 3940
mp 3914 1408 3941
intro 3942
spec 3912 198 1408
= 1055 1100
imp 3945 89
all 3946
imp 3947 89
+ 1105 352
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3956 89
imp 1097 3957
imp 3958 89
imp 3959 89
imp 236 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 613 3968
imp 602 3969
imp 3920 1068
imp 3971 89
imp 3972 89
imp 236 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 268 3981
imp 1694 3982
all 3983
spec 1083 17 1408
spec 3984 5 3985
spec 3970 1 3986
mp 1045 3987 1408
mp 1047 3988 1408
mp 1079 3944 3989
intro 3990
mp 3914 1408 3991
intro 3992
mp 1048 3943 3993
intro 3994
dne 3995
mp 3914 1408 3996
intro 3997
gen 3998
mp 1086 1408 3999
intro 4000
dne 4001
intro 4002
gen 4003
mp 3902 3911 4004
gen 4005
mp 1089 3897 4006
intro 4007
+ 1098 1
= 4009 2372
imp 4010 89
all 4011
imp 4012 89
+ 2377 332
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
imp 3671 4022
imp 4023 89
imp 4024 89
imp 236 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
= 7 756
imp 4034 89
all 4035
imp 4036 89
* 1 756
+ 4038 5
= 256 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
imp 4046 255
imp 2366 4047
all 4048
all 4049
imp 4050 89
imp 4021 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 878 255
imp 2461 4059
all 4060
all 4061
imp 4062 89
imp 2480 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 559 966
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 964 4076
imp 4077 89
imp 4078 255
imp 958 4079
all 4080
all 4081
imp 4082 89
imp 954 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
all 4091
all 4092
spec 989 5 1408
spec 4093 1 4094
spec 987 352 4095
spec 4071 173 4096
+ 2370 1
= 4098 2467
imp 4099 89
all 4100
imp 4101 89
+ 2472 505
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 3711 4111
imp 4112 89
imp 4113 89
imp 236 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
s 1667
= 174 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 2426
all 4128
all 4129
+ 2465 1
s 2264
* 4132 5
s 4133
= 4131 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 1090
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
imp 4147 89
imp 4130 4148
imp 4149 89
imp 4150 89
imp 236 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 436 265
imp 514 4160
all 4161
imp 4162 4021
imp 4162 89
+ 332 1
= 4165 2372
imp 4166 89
all 4167
imp 4168 89
+ 2377 331
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4169 4175
imp 4176 89
imp 4164 4177
imp 4178 89
imp 4163 4179
imp 4180 89
= 117 229
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 227 4186
imp 4187 89
= 331 248
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 246 4193
imp 4194 89
= 331 279
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 277 4200
imp 4201 89
imp 1791 4202
= 331 293
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 292 4208
imp 4209 89
imp 1793 4210
imp 4211 89
imp 4203 4212
imp 4213 89
imp 4195 4214
imp 2461 4215
all 4216
all 4217
= 117 4103
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4102 4223
imp 4224 89
imp 4225 89
imp 4218 4226
imp 4227 89
imp 4228 89
imp 4188 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
spec 4157 5 1408
spec 4232 1 1408
s 1486
= 221 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 0
= 132 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
= 221 505
imp 4251 89
all 4252
imp 4253 89
= 221 1090
imp 4255 89
all 4256
imp 4257 89
* 51 132
s 4259
= 7 4260
imp 4261 89
all 4262
imp 4263 89
* 1 4260
+ 4265 5
= 331 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4264 4271
imp 4272 89
s 1484
= 7 4274
imp 4275 89
all 4276
imp 4277 89
* 1 4274
+ 4279 5
= 117 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4278 4285
imp 4286 89
imp 4273 4287
imp 4258 4288
spec 4049 0 1408
spec 4289 0 4290
spec 480 331 1408
mp 4254 4291 4292
mp 4250 4293 1408
mp 236 1408 4294
= 5 432
imp 4296 89
* 271 331
s 4298
= 270 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 6
= 256 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
+ 271 1
= 4313 2264
imp 4314 89
all 4315
imp 4316 89
= 1055 2457
imp 4318 89
all 4319
imp 4320 89
* 1054 256
s 4322
= 7 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 5
= 432 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
* 1054 132
s 4337
= 7 4338
imp 4339 89
all 4340
imp 4341 89
* 1 4338
+ 4343 5
= 331 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4342 4349
imp 4350 89
imp 4336 4351
imp 4321 4352
imp 973 4046
imp 4127 4354
all 4355
spec 4356 6 1408
spec 4353 198 4357
= 449 5
imp 4359 89
all 4360
imp 4361 89
= 1055 6
imp 4363 89
all 4364
imp 4365 89
imp 4362 4366
spec 180 6 1408
spec 4367 432 4368
mp 1754 4369 1408
mp 4317 4358 4370
imp 1673 4312
= 7 4299
imp 4373 89
all 4374
imp 4375 89
+ 4304 5
= 256 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 1675 4384
imp 4385 89
imp 4372 4386
= 449 559
imp 4388 89
all 4389
imp 4390 89
* 352 256
s 4392
= 7 4393
imp 4394 89
all 4395
imp 4396 89
* 1 4393
+ 4398 5
= 432 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4397 4404
imp 4405 89
imp 1789 611
all 4407
= 270 4323
imp 4409 89
all 4410
imp 4411 89
+ 4328 6
= 432 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4412 4418
imp 4419 89
imp 4408 4420
imp 4408 89
imp 4422 4336
imp 4423 89
imp 4421 4424
imp 4425 89
imp 4406 4426
imp 4391 4427
= 174 1667
imp 4429 89
all 4430
imp 4431 89
* 271 432
s 4433
= 270 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 6
= 510 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
imp 2419 4447
= 7 4434
imp 4449 89
all 4450
imp 4451 89
+ 4439 5
= 510 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 2421 4460
imp 4461 89
imp 4448 4462
imp 4463 89
imp 973 4464
imp 4432 4465
all 4466
spec 4467 5 1408
spec 4428 1 4468
mp 1754 4469 1408
all 4356
s 1785
= 174 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 1006
all 4477
all 4478
= 449 2457
imp 4480 89
all 4481
imp 4482 89
imp 424 4406
imp 4483 4484
imp 4479 4485
s 2413
= 174 4487
imp 4488 89
all 4489
imp 4490 89
* 173 559
s 4492
= 7 4493
imp 4494 89
all 4495
imp 4496 89
* 1 4493
+ 4498 5
= 1667 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4497 4504
imp 4505 89
imp 4506 973
imp 4491 4507
all 4508
all 4509
imp 4046 973
imp 4127 4511
imp 4510 4512
all 4513
* 173 1667
s 4515
= 7 4516
imp 4517 89
all 4518
imp 4519 89
* 1 4516
+ 4521 5
= 1785 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4520 4527
imp 4528 89
imp 4529 1005
imp 863 4530
all 4531
all 4532
imp 878 1005
imp 1013 4534
imp 4533 4535
all 4536
all 4537
* 173 1785
s 4539
= 7 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 5
= 2413 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
= 1667 871
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 869 4558
imp 4559 89
imp 4553 4560
imp 863 4561
all 4562
all 4563
= 510 919
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 917 4569
imp 4570 89
imp 4571 4506
imp 1013 4572
imp 4564 4573
all 4574
all 4575
all 4576
* 173 2413
s 4578
= 7 4579
imp 4580 89
all 4581
imp 4582 89
* 1 4579
+ 4584 5
= 2505 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4583 4590
imp 4591 89
imp 4592 878
imp 863 4593
all 4594
all 4595
imp 1020 4529
imp 1013 4597
imp 4596 4598
all 4599
all 4600
all 4601
all 4602
v n14
= 4604 998
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 996 4609
imp 4610 89
imp 4611 878
imp 863 4612
all 4613
all 4614
= 2413 871
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 869 4620
imp 4621 89
imp 1020 4622
imp 1013 4623
imp 4615 4624
all 4625
all 4626
all 4627
all 4628
all 4629
spec 1029 331 1408
spec 4630 132 4631
spec 4603 117 4632
spec 4577 17 4633
spec 4538 1090 4634
spec 4514 5 4635
spec 4486 1 4636
mp 4471 4637 1408
mp 2366 4638 1408
mp 255 4639 1408
mp 4046 4470 4640
mp 4372 1408 1408
intro 4642
intro 4643
mp 4387 4641 4644
intro 4645
dne 4646
mp 1673 4647 1408
mp 4312 4371 4648
intro 4649
mp 1674 1408 4650
spec 4353 1 4357
mp 4317 4652 4370
mp 4385 1408 1408
intro 4654
intro 4655
mp 4387 4641 4656
intro 4657
dne 4658
mp 1675 4659 1408
mp 4384 4653 4660
intro 4661
mp 1676 4651 4662
intro 4663
intro 4664
= 25 510
imp 4666 89
all 4667
imp 4668 89
= 17 1
imp 4670 89
imp 4671 4362
imp 126 4672
spec 215 5 1408
spec 4673 432 4674
= 449 6
imp 4676 89
all 4677
imp 4678 89
imp 4679 126
spec 690 5 1408
spec 4680 432 4681
mp 2366 4682 1408
mp 4669 4675 4683
mp 4297 4684 1408
mp 1754 4665 4685
mp 1679 1408 4686
intro 4687
imp 1789 1171
all 4689
* 269 132
s 4691
= 4313 4692
imp 4693 89
all 4694
imp 4695 89
* 1 4692
+ 4697 173
= 331 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4696 4703
imp 4704 89
imp 4690 4705
imp 4690 89
= 174 4692
imp 4708 89
all 4709
imp 4710 89
+ 4697 17
= 331 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4707 4719
imp 4720 89
imp 4706 4721
imp 4722 89
subst 2304 5 432 1408 2573
imp 1671 265
imp 1789 4725
all 4726
s 2457
* 4728 132
s 4729
= 270 4730
imp 4731 89
all 4732
imp 4733 89
* 1 4730
+ 4735 6
= 331 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4734 4741
imp 4742 89
imp 4727 4743
imp 4727 89
= 7 4730
imp 4746 89
all 4747
imp 4748 89
+ 4735 5
= 331 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4745 4757
imp 4758 89
imp 4744 4759
imp 4760 89
* 2264 117
s 4762
= 7 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 5
= 132 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
+ 1090 1
= 4777 4763
imp 4778 89
all 4779
imp 4780 89
+ 4768 432
= 132 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4781 4787
imp 4788 89
+ 2264 1
* 2457 132
s 4791
= 4790 4792
imp 4793 89
all 4794
imp 4795 89
* 1 4792
+ 4797 510
= 331 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4796 4803
imp 4804 89
= 7 4792
imp 4806 89
all 4807
imp 4808 89
+ 4797 5
= 331 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
= 432 1
imp 4817 4818
imp 4805 4819
* 4123 331
s 4821
= 174 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 17
= 256 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
= 7 4822
imp 4836 89
all 4837
imp 4838 89
+ 4827 5
= 256 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
imp 4847 109
imp 4835 4848
all 4849
= 174 4393
imp 4851 89
all 4852
imp 4853 89
+ 4398 17
= 432 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4854 4860
imp 4861 89
imp 4406 109
imp 4862 4863
all 4864
all 4865
= 510 405
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 403 4871
imp 4872 89
= 510 417
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 416 4878
imp 4879 89
imp 4880 109
imp 4873 4881
all 4882
all 4883
all 4884
spec 430 117 1408
spec 4885 17 4886
spec 4866 432 4887
spec 4850 256 4888
spec 4820 1 4889
* 2264 331
s 4891
= 4777 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 432
= 256 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
= 4790 2264
imp 4906 89
all 4907
imp 4908 89
+ 2457 1
= 4910 2457
imp 4911 89
all 4912
imp 4913 89
* 2457 256
s 4915
= 7 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 5
= 432 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4929 4817
imp 4914 4930
spec 4356 432 1408
spec 4931 256 4932
spec 97 1090 1408
mp 4909 4933 4934
mp 4905 4935 1408
mp 4789 4890 4936
= 174 796
imp 4938 89
all 4939
imp 4940 89
* 1 796
+ 4942 17
= 331 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
subst 4950 5 432 1408 1408
mp 4776 4937 4951
subst 4761 256 1 4952 1408
subst 4723 432 5 4724 4953
mp 1679 1408 4954
intro 4955
mp 4297 4688 4956
intro 4957
dne 4958
intro 4959
intro 4960
gen 4961
gen 4962
mp 3671 1408 4963
mp 4021 4964 1408
intro 4965
mp 4024 4295 4966
intro 4967
mp 4027 4236 4968
intro 4969
mp 4234 4235 4970
intro 4971
intro 4972
intro 1408
mp 4163 1408 4974
mp 4162 1408 1408
intro 4976
dne 4977
intro 4978
mp 4178 4975 4979
intro 4980
mp 4181 4973 4981
intro 4982
mp 4050 1408 1408
intro 4984
intro 4985
mp 4052 1408 4986
intro 4987
dne 4988
mp 4050 4983 4989
intro 4990
mp 4021 1408 1408
intro 4992
intro 4993
mp 4052 1408 4994
intro 4995
dne 4996
mp 4021 4991 4997
intro 4998
mp 4053 4999 1408
mp 4159 1408 5000
intro 5001
gen 5002
mp 4055 1408 5003
intro 5004
dne 5005
mp 4122 1408 5006
intro 5007
gen 5008
mp 4058 4097 5009
intro 5010
dne 5011
intro 5012
mp 954 1408 1408
intro 5014
intro 5015
mp 1035 1408 5016
intro 5017
dne 5018
mp 954 5013 5019
intro 5020
mp 1033 1408 1408
intro 5022
intro 5023
mp 1035 1408 5024
intro 5025
dne 5026
mp 1033 5021 5027
intro 5028
mp 1036 1408 1408
intro 5030
intro 5031
mp 1038 1408 5032
intro 5033
dne 5034
mp 1036 5029 5035
intro 5036
mp 236 1408 1408
intro 5038
intro 5039
mp 1038 1408 5040
intro 5041
dne 5042
mp 236 5037 5043
intro 5044
mp 1039 5045 1408
mp 4033 1408 5046
intro 5047
gen 5048
mp 1041 1408 5049
intro 5050
dne 5051
mp 3668 1408 5052
intro 5053
gen 5054
mp 1044 1408 5055
intro 5056
dne 5057
intro 5058
intro 5059
gen 5060
gen 5061
gen 5062
mp 1084 4008 5063
intro 5064
imp 4177 89
imp 3671 5066
imp 5067 89
imp 5068 89
imp 236 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 4177 4051
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
spec 4071 17 4096
+ 505 1
= 5086 2467
imp 5087 89
all 5088
imp 5089 89
+ 2472 256
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5090 5096
imp 5097 89
imp 5098 89
imp 3711 5099
imp 5100 89
imp 5101 89
imp 236 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
= 4777 4134
imp 5111 89
all 5112
imp 5113 89
+ 4139 432
= 17 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 4130 5123
imp 5124 89
imp 5125 89
imp 236 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
= 117 5091
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5090 5139
imp 5140 89
imp 5141 89
imp 4218 5142
imp 5143 89
imp 5144 89
imp 4188 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
spec 5132 5 1408
spec 5148 1 1408
mp 4177 4964 1408
intro 5153
mp 5068 4295 5154
intro 5155
mp 5071 5152 5156
intro 5157
mp 5150 5151 5158
intro 5159
intro 5160
mp 4163 1408 4979
mp 4178 5162 4974
intro 5163
mp 4181 5161 5164
intro 5165
mp 5078 1408 4986
intro 5167
dne 5168
mp 4050 5166 5169
intro 5170
mp 4177 1408 1408
intro 5172
intro 5173
mp 5078 1408 5174
intro 5175
dne 5176
mp 4177 5171 5177
intro 5178
mp 5079 5179 1408
mp 5134 1408 5180
intro 5181
gen 5182
mp 5081 1408 5183
intro 5184
dne 5185
mp 5110 1408 5186
intro 5187
gen 5188
mp 5084 5085 5189
intro 5190
dne 5191
intro 5192
mp 954 5193 5019
intro 5194
mp 1033 5195 5027
intro 5196
mp 1036 5197 5035
intro 5198
mp 236 5199 5043
intro 5200
mp 1039 5201 1408
mp 5077 1408 5202
intro 5203
gen 5204
mp 1041 1408 5205
intro 5206
dne 5207
mp 3861 1408 5208
intro 5209
gen 5210
mp 1044 1408 5211
intro 5212
dne 5213
intro 5214
intro 5215
gen 5216
gen 5217
gen 5218
mp 1053 5065 5219
intro 5220
* 352 432
s 5222
= 7 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 5
= 510 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
all 5237
imp 1005 89
all 5239
imp 5240 89
= 1667 248
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 246 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
all 5251
spec 503 256 1408
spec 5252 331 5253
spec 5241 5 5254
= 174 5223
imp 5256 89
all 5257
imp 5258 89
+ 5228 17
= 510 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
* 329 510
s 5268
= 7 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 5
= 559 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
= 174 759
imp 5283 89
all 5284
imp 5285 89
* 1 759
+ 5287 17
= 256 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
= 7 759
imp 5296 89
all 5297
imp 5298 89
+ 5287 5
= 256 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
* 329 256
s 5308
= 174 5309
imp 5310 89
all 5311
imp 5312 89
* 1 5309
+ 5314 17
= 432 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5313 5320
imp 5321 89
= 7 5309
imp 5323 89
all 5324
imp 5325 89
+ 5314 5
= 432 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 109
imp 5322 5335
s 1295
= 174 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 17
= 510 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
= 7 5337
imp 5351 89
all 5352
imp 5353 89
+ 5342 5
= 510 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5354 5360
imp 5361 89
imp 5362 109
imp 5350 5363
all 5364
* 352 510
s 5366
= 174 5367
imp 5368 89
all 5369
imp 5370 89
* 1 5367
+ 5372 17
= 559 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5371 5378
imp 5379 89
= 7 5367
imp 5381 89
all 5382
imp 5383 89
+ 5372 5
= 559 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 5392 109
imp 5380 5393
all 5394
all 5395
= 1667 405
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 403 5401
imp 5402 89
= 1667 417
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 416 5408
imp 5409 89
imp 5410 109
imp 5403 5411
all 5412
all 5413
all 5414
spec 430 331 1408
spec 5415 132 5416
spec 5396 17 5417
spec 5365 1 5418
spec 5336 5 5419
= 449 132
imp 5421 89
all 5422
imp 5423 89
= 330 331
imp 5425 89
all 5426
imp 5427 89
imp 5282 5334
imp 5428 5429
imp 958 4507
all 5431
spec 5432 17 1408
spec 5430 1 5433
mp 5424 5434 1408
mp 5236 5435 1408
mp 5307 5420 5436
mp 5295 5437 1408
subst 5282 1 5 5438 1408
mp 5267 1408 5439
intro 5440
gen 5441
mp 5238 5255 5442
intro 5443
dne 5444
intro 5445
intro 5446
intro 5447
gen 5448
gen 5449
gen 5450
gen 5451
gen 5452
gen 5453
gen 5454
mp 1030 5221 5455
intro 5456
imp 747 706
imp 667 5458
all 5459
+ 331 17
+ 5461 1
= 5462 5
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
imp 5469 89
imp 667 5470
imp 5471 89
imp 5472 89
all 5473
+ 1703 1
= 5475 5
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 709 5480
imp 5481 89
imp 5482 89
imp 667 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
spec 719 118 1408
spec 5488 5 5489
imp 1005 255
imp 558 5491
all 5492
all 5493
imp 5494 89
imp 641 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 973 926
imp 958 5504
all 5505
all 5506
imp 5507 89
all 5508
= 8 331
imp 5510 89
all 5511
imp 5512 89
imp 5513 706
imp 667 5514
all 5515
= 2631 5
imp 5517 89
all 5518
imp 5519 89
imp 1005 926
imp 558 5521
all 5522
all 5523
imp 5524 89
all 5525
imp 5526 89
imp 5520 5527
imp 5516 5528
imp 667 5529
= 3439 5
imp 5531 89
all 5532
imp 5533 89
imp 4506 926
imp 863 5535
all 5536
all 5537
imp 5538 89
all 5539
imp 5540 89
imp 5534 5541
imp 709 5542
imp 667 5543
all 5544
= 3454 5
imp 5546 89
all 5547
imp 5548 89
= 1785 871
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 869 5554
imp 5555 89
imp 5556 926
imp 863 5557
all 5558
all 5559
imp 5560 89
all 5561
imp 5562 89
imp 5549 5563
imp 709 5564
imp 667 5565
all 5566
all 5567
spec 939 132 1408
spec 5568 117 5569
spec 5545 17 5570
spec 5530 1 5571
mp 667 5572 1408
mp 5460 5573 1408
= 2619 5461
imp 5575 89
all 5576
imp 5577 89
= 2631 1703
imp 5579 89
all 5580
imp 5581 89
imp 5479 5520
imp 5582 5583
= 3439 17
imp 5585 89
all 5586
imp 5587 89
imp 113 5534
imp 5588 5589
all 5590
spec 130 132 1408
spec 5591 2692 5592
spec 5584 1 5593
= 2692 2692
spec 5576 5 1408
refl 2692
law 5597
mp 5595 5596 5598
intro 5599
mp 5578 5594 5600
mp 5466 5601 1408
mp 3313 5574 5602
= 4165 1759
imp 5604 89
all 5605
imp 5606 89
+ 1764 331
= 17 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
imp 4506 255
imp 1754 5616
all 5617
all 5618
imp 5619 89
imp 5615 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
* 332 117
s 5629
= 330 5630
imp 5631 89
all 5632
imp 5633 89
* 1 5630
+ 5635 132
= 5 5636
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
= 132 4039
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 4037 5648
imp 5649 89
= 117 4039
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 4037 5655
imp 5656 89
imp 5650 5657
imp 558 5658
all 5659
all 5660
imp 5661 89
imp 5643 5662
imp 5663 89
imp 5664 89
all 5665
imp 5513 264
imp 667 5667
all 5668
= 8 256
imp 5670 89
all 5671
imp 5672 89
imp 5673 610
imp 667 5674
all 5675
* 505 132
s 5677
= 174 5678
imp 5679 89
all 5680
imp 5681 89
* 1 5678
+ 5683 17
= 5 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5682 5689
imp 5690 89
= 331 871
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
imp 869 5696
imp 5697 89
imp 5698 885
imp 1754 5699
all 5700
all 5701
imp 5702 89
imp 5691 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 702 5708
imp 5676 5709
imp 849 5710
imp 702 606
imp 667 5712
all 5713
= 5 5288
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5286 5719
imp 5720 89
= 256 966
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 964 5726
imp 5727 89
= 117 966
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 964 5733
imp 5734 89
imp 5728 5735
imp 863 5736
all 5737
all 5738
imp 5739 89
imp 5721 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 747 5745
imp 5714 5746
imp 743 5747
all 5748
spec 901 1 1408
spec 900 5 5750
spec 5749 117 5751
spec 5711 17 5752
mp 663 5753 1408
mp 5669 5754 1408
= 5475 17
imp 5756 89
all 5757
imp 5758 89
= 118 1703
imp 5760 89
all 5761
imp 5762 89
= 133 1706
imp 5764 89
all 5765
imp 5766 89
+ 1706 1
= 5768 5
imp 5769 89
all 5770
imp 5771 89
imp 5772 911
imp 5767 5773
imp 113 3313
imp 3240 5775
all 5776
spec 130 17 1408
spec 5777 5461 5778
spec 5774 5 5779
+ 17 331
= 5781 5461
spec 5761 331 1408
spec 1481 331 1482
mp 5782 5783 5784
intro 5785
mp 5763 5780 5786
mp 5759 5787 1408
mp 122 5755 5788
= 5086 2431
imp 5790 89
all 5791
imp 5792 89
+ 2436 256
= 17 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
imp 4529 255
imp 2412 5802
all 5803
all 5804
imp 5805 89
imp 5801 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
spec 5812 1 1408
imp 1005 5657
imp 558 5816
all 5817
all 5818
imp 5819 89
imp 5643 5820
imp 5821 89
spec 5623 17 1408
mp 5643 1408 1408
= 449 510
imp 5825 89
all 5826
imp 5827 89
= 331 4399
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 4397 5833
imp 5834 89
= 132 4399
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 4397 5840
imp 5841 89
imp 5835 5842
imp 5828 5843
= 331 966
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 964 5849
imp 5850 89
imp 5728 5851
imp 2412 5852
all 5853
spec 5854 5 1408
spec 5844 1 5855
mp 558 5856 1408
* 352 559
s 5858
= 7 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 5
= 1667 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 5872 5835
imp 5828 5873
imp 4529 5728
imp 2412 5875
all 5876
spec 5877 5 1408
spec 5874 1 5878
mp 558 5879 1408
mp 1005 5880 1408
mp 5650 5857 5881
intro 5882
intro 5883
gen 5884
gen 5885
mp 5819 5824 5886
intro 5887
mp 5822 5823 5888
intro 5889
mp 5625 5815 5890
intro 5891
intro 5892
mp 5661 1408 1408
intro 5894
intro 5895
mp 5663 1408 5896
intro 5897
dne 5898
mp 5661 5893 5899
intro 5900
intro 5824
intro 5902
mp 5663 1408 5903
intro 5904
dne 5905
mp 5643 5901 5906
intro 5907
mp 5664 5908 1408
mp 5814 1408 5909
intro 5910
gen 5911
mp 5666 5789 5912
intro 5913
dne 5914
mp 5628 1408 5915
intro 5916
gen 5917
mp 5509 5603 5918
intro 5919
dne 5920
intro 5921
mp 5466 1408 1408
intro 5923
intro 5924
mp 5468 1408 5925
intro 5926
dne 5927
mp 5466 5922 5928
intro 5929
mp 5460 1408 1408
intro 5931
intro 5932
mp 5468 1408 5933
intro 5934
dne 5935
mp 5460 5930 5936
intro 5937
mp 5469 1408 1408
intro 5939
intro 5940
mp 5471 1408 5941
intro 5942
dne 5943
mp 5469 5938 5944
intro 5945
mp 667 1408 1408
intro 5947
intro 5948
mp 5471 1408 5949
intro 5950
dne 5951
mp 667 5946 5952
intro 5953
mp 5472 5954 1408
mp 5503 1408 5955
intro 5956
gen 5957
mp 5474 5490 5958
intro 5959
dne 5960
gen 5961
gen 5962
gen 5963
gen 5964
mp 990 5457 5965
intro 5966
= 174 132
imp 5968 89
all 5969
imp 5970 89
imp 973 5657
imp 5971 5972
all 5973
all 5974
imp 5975 89
all 5976
imp 5977 89
imp 702 5978
all 5979
= 25 17
imp 5981 89
all 5982
imp 5983 89
spec 5979 5 1408
spec 97 5 1408
mp 5984 5985 5986
intro 5987
= 174 329
imp 5989 89
all 5990
imp 5991 89
imp 5992 5972
all 5993
all 5994
imp 5995 89
all 5996
imp 5997 89
imp 794 5998
imp 5979 5999
all 6000
= 2 17
imp 6002 89
all 6003
imp 6004 89
imp 240 927
all 6006
all 6007
imp 6008 89
all 6009
imp 6010 89
imp 6005 6011
ind 5979
= 0 248
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 246 6018
imp 6019 89
imp 4046 6020
imp 240 6021
all 6022
all 6023
spec 6009 0 1408
= 174 17
imp 6026 89
all 6027
imp 6028 89
spec 186 5 1408
= 449 0
imp 6031 89
all 6032
imp 6033 89
imp 102 4362
imp 6034 6035
= 330 17
imp 6037 89
all 6038
imp 6039 89
= 330 5
imp 6041 89
all 6042
imp 6043 89
imp 113 6044
imp 6040 6045
all 6046
spec 130 6 1408
spec 6047 0 6048
spec 6036 5 6049
mp 240 6050 1408
spec 102 5 1408
mp 6005 6051 6052
mp 6029 6030 6053
intro 6054
dne 6055
intro 6056
intro 6057
gen 6058
gen 6059
mp 6024 6025 6060
intro 6061
intro 6062
mp 6012 6013 6063
mp 702 1408 1408
= 174 332
imp 6066 89
all 6067
imp 6068 89
imp 1005 885
imp 6069 6070
all 6071
all 6072
imp 6073 89
all 6074
imp 6075 89
imp 4406 89
all 6077
imp 973 89
all 6079
imp 6080 89
= 559 248
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 246 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
all 6091
spec 503 331 1408
spec 6092 132 6093
spec 6081 5 6094
imp 4506 5735
imp 509 6096
all 6097
all 6098
imp 6099 89
all 6100
imp 6101 89
= 174 1440
imp 6103 89
all 6104
imp 6105 89
* 1 1440
+ 6107 17
= 5 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
imp 5851 5735
imp 958 6116
all 6117
all 6118
imp 6119 89
imp 6115 6120
imp 6121 89
imp 6122 89
all 6123
= 221 331
imp 6125 89
all 6126
imp 6127 89
imp 5513 260
imp 667 6129
all 6130
* 332 256
s 6132
= 174 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 17
= 5 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
= 256 998
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 996 6151
imp 6152 89
= 117 998
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 996 6158
imp 6159 89
imp 6153 6160
imp 558 6161
all 6162
all 6163
imp 6164 89
imp 6146 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 5513 6170
imp 6131 6171
imp 6128 6172
= 221 256
imp 6174 89
all 6175
imp 6176 89
imp 702 436
imp 667 6178
all 6179
= 5 5260
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 5259 6185
imp 6186 89
= 432 4499
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 4497 6192
imp 6193 89
= 117 4499
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 4497 6199
imp 6200 89
imp 6194 6201
imp 863 6202
all 6203
all 6204
imp 6205 89
imp 6187 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 5673 6211
imp 6180 6212
imp 6177 6213
all 6214
= 510 871
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 869 6220
imp 6221 89
imp 6222 885
imp 863 6223
all 6224
all 6225
imp 6226 89
imp 859 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 702 6232
imp 852 6233
imp 849 6234
all 6235
all 6236
spec 901 5 1408
spec 6237 117 6238
spec 6215 17 6239
spec 6173 1 6240
mp 743 6241 1408
= 8 432
imp 6243 89
all 6244
imp 6245 89
imp 6246 260
imp 667 6247
spec 6248 1 1408
mp 667 6249 1408
= 133 256
imp 6251 89
all 6252
imp 6253 89
= 25 331
imp 6255 89
all 6256
imp 6257 89
imp 3313 113
imp 6258 6259
spec 130 1 1408
spec 129 117 6261
spec 6260 331 6262
mp 747 6263 1408
mp 6254 6264 1408
mp 5673 6250 6265
intro 6266
intro 6267
gen 6268
mp 750 6242 6269
= 3439 132
imp 6271 89
all 6272
imp 6273 89
imp 5549 113
imp 4669 6275
spec 129 256 6261
spec 6276 117 6277
* 329 432
s 6279
= 7 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 5
= 510 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
= 8 510
imp 6294 89
all 6295
imp 6296 89
imp 6293 6297
= 8 559
imp 6299 89
all 6300
imp 6301 89
imp 1005 6302
all 6303
= 8 1667
imp 6305 89
all 6306
imp 6307 89
imp 5248 6308
all 6309
all 6310
spec 906 256 1408
spec 6311 331 6312
spec 6304 17 6313
spec 6298 1 6314
mp 4406 6315 1408
mp 6246 6278 6316
mp 6274 6317 1408
mp 747 6270 6318
imp 4529 6160
imp 1094 6320
all 6321
all 6322
imp 6323 89
all 6324
imp 6325 89
spec 6324 1 1408
= 5 331
imp 6328 89
= 449 432
imp 6330 89
all 6331
imp 6332 89
= 256 5385
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 5384 6338
imp 6339 89
= 132 5385
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 5384 6345
imp 6346 89
imp 6340 6347
imp 6333 6348
= 331 4499
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 4497 6354
imp 6355 89
imp 6194 6356
imp 1754 6357
all 6358
spec 6359 5 1408
spec 6349 1 6360
mp 958 6361 1408
* 352 1667
s 6363
= 7 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 5
= 1785 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
imp 6377 6340
imp 6333 6378
imp 4553 6194
imp 1754 6380
all 6381
spec 6382 5 1408
spec 6379 1 6383
mp 958 6384 1408
mp 4506 6385 1408
mp 5851 6362 6386
intro 6387
= 25 256
imp 6389 89
all 6390
imp 6391 89
spec 4673 331 4674
spec 4680 331 4681
mp 509 6394 1408
mp 6392 6393 6395
mp 6329 6396 1408
mp 958 6388 6397
mp 5735 1408 6398
intro 6399
* 6 510
s 6401
= 174 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 17
= 132 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
subst 2304 5 331 1408 2573
* 505 559
s 6417
= 7 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 5
= 1667 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
* 1090 510
s 6432
= 7 6433
imp 6434 89
all 6435
imp 6436 89
* 1 6433
+ 6438 5
= 132 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
= 330 6418
imp 6447 89
all 6448
imp 6449 89
+ 6423 132
= 1667 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6450 6456
imp 6457 89
* 1090 1667
s 6459
= 4165 6460
imp 6461 89
all 6462
imp 6463 89
* 1 6460
+ 6465 331
= 1785 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6464 6471
imp 6472 89
= 7 6460
imp 6474 89
all 6475
imp 6476 89
+ 6465 5
= 1785 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 3334
imp 6473 6486
* 2264 1785
s 6488
= 174 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 17
= 2413 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
= 7 6489
imp 6503 89
all 6504
imp 6505 89
+ 6494 5
= 2413 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 6514 109
imp 6502 6515
all 6516
* 352 2413
s 6518
= 174 6519
imp 6520 89
all 6521
imp 6522 89
* 1 6519
+ 6524 17
= 2505 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6523 6530
imp 6531 89
= 7 6519
imp 6533 89
all 6534
imp 6535 89
+ 6524 5
= 2505 6537
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
imp 6536 6542
imp 6543 89
imp 6544 109
imp 6532 6545
all 6546
all 6547
= 4604 405
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 403 6553
imp 6554 89
= 4604 417
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 416 6560
imp 6561 89
imp 6562 109
imp 6555 6563
all 6564
all 6565
all 6566
spec 430 559 1408
spec 6567 510 6568
spec 6548 331 6569
spec 6517 117 6570
spec 6487 1 6571
mp 6458 6572 1408
mp 6431 6573 1408
subst 6446 117 1 6574 1408
intro 6575
* 6 1667
s 6577
= 174 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 17
= 1785 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
= 1 256
refl 331
law 6593
subst 6592 331 5 6416 6594
subst 6591 5 331 6595 1408
mp 6431 6576 6596
subst 6415 331 5 6416 6597
mp 5735 1408 6598
intro 6599
mp 6329 6400 6600
intro 6601
dne 6602
intro 6603
intro 6604
gen 6605
gen 6606
mp 6099 6327 6607
intro 6608
intro 6609
mp 6119 1408 1408
intro 6611
intro 6612
mp 6121 1408 6613
intro 6614
dne 6615
mp 6119 6610 6616
intro 6617
mp 6115 1408 1408
intro 6619
intro 6620
mp 6121 1408 6621
intro 6622
dne 6623
mp 6115 6618 6624
intro 6625
mp 6122 6626 1408
mp 6326 1408 6627
intro 6628
gen 6629
mp 6124 6319 6630
intro 6631
dne 6632
mp 6102 1408 6633
intro 6634
gen 6635
mp 6078 6095 6636
intro 6637
dne 6638
mp 6076 1408 6639
intro 6640
gen 6641
mp 5977 6065 6642
intro 6643
dne 6644
intro 6645
= 25 173
imp 6647 89
all 6648
imp 6649 89
imp 191 113
imp 6650 6651
spec 129 198 6261
spec 6652 17 6653
spec 107 1 1408
mp 107 6654 6655
mp 794 6656 1408
mp 702 6646 6657
intro 6658
intro 6659
gen 6660
mp 6001 6064 6661
mp 5980 5988 6662
intro 6663
intro 6664
intro 6665
gen 6666
gen 6667
gen 6668
gen 6669
mp 940 5967 6670
intro 6671
mp 252 1408 1408
intro 6673
intro 6674
mp 254 1408 6675
intro 6676
dne 6677
+ 5 247
= 6679 132
spec 6256 247 1408
* 5 399
+ 17 6682
= 6683 1
= 1 331
refl 132
law 6686
subst 6685 132 248 1408 6687
spec 1586 247 1587
subst 6684 248 132 6688 6689
mp 6680 6681 6690
intro 6691
mp 6258 1408 6692
intro 6693
gen 6694
mp 251 6678 6695
intro 6696
dne 6697
intro 6698
gen 6699
gen 6700
gen 6701
gen 6702
mp 907 6672 6703
intro 6704
= 7 132
imp 6706 89
all 6707
imp 6708 89
* 6 331
s 6710
* 6711 1
* 1440 17
s 6713
= 6712 6714
imp 6715 89
all 6716
imp 6717 89
imp 6709 6718
all 6719
imp 6720 89
all 6721
imp 209 606
imp 667 6723
all 6724
* 6 256
s 6726
* 6727 1
* 4393 17
s 6729
= 6728 6730
imp 6731 89
all 6732
imp 6733 89
imp 794 6734
all 6735
imp 6736 89
all 6737
imp 6738 89
imp 6725 6739
imp 743 6740
spec 811 17 1408
spec 6741 5 6742
mp 849 6743 1408
mp 852 6744 1408
= 449 1440
imp 6746 89
all 6747
imp 6748 89
+ 6107 117
= 5 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 973 5735
imp 958 6758
all 6759
all 6760
imp 6761 89
imp 6757 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
* 399 5
s 6768
* 398 331
+ 6770 17
* 6769 6771
+ 331 6772
= 6773 405
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 403 6778
imp 6779 89
* 6133 117
s 6781
* 6132 432
+ 6783 132
* 6782 6784
+ 432 6785
= 6786 871
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 869 6791
imp 6792 89
imp 878 6793
imp 863 6794
all 6795
all 6796
imp 6797 89
imp 6780 6798
imp 6799 89
s 384
* 241 132
+ 6802 5
* 6801 6803
+ 132 6804
spec 6765 6805 1408
= 25 398
imp 6807 89
all 6808
imp 6809 89
imp 126 4679
spec 180 5 1408
spec 6811 241 6812
= 133 398
imp 6814 89
all 6815
imp 6816 89
= 25 132
imp 6818 89
all 6819
imp 6820 89
= 118 331
imp 6822 89
all 6823
imp 6824 89
imp 3313 126
imp 6825 6826
= 133 17
imp 6828 89
all 6829
imp 6830 89
imp 113 911
imp 6831 6832
all 6833
spec 130 5 1408
spec 6834 117 6835
spec 6827 241 6836
mp 6821 6837 1408
+ 4259 1
= 6839 398
imp 6840 89
all 6841
imp 6842 89
= 133 4259
imp 6844 89
all 6845
imp 6846 89
* 51 331
= 2619 6848
imp 6849 89
all 6850
imp 6851 89
+ 6848 1
= 6853 5
imp 6854 89
all 6855
imp 6856 89
imp 6857 3313
imp 6852 6858
= 2631 17
imp 6860 89
all 6861
imp 6862 89
imp 113 5520
imp 6863 6864
all 6865
spec 130 117 1408
spec 6866 1486 6867
spec 6859 241 6868
= 117 1486
spec 3335 1486 3336
= 1 4259
spec 56 117 1408
refl 1486
law 6874
subst 6872 1486 117 6873 6875
mp 6870 6871 6876
mp 6847 6869 6877
= 133 132
imp 6879 89
all 6880
imp 6881 89
= 221 352
imp 6883 89
all 6884
imp 6885 89
= 221 329
imp 6887 89
all 6888
imp 6889 89
= 6853 337
imp 6891 89
all 6892
imp 6893 89
imp 3313 6894
imp 6890 6895
= 221 332
imp 6897 89
all 6898
imp 6899 89
+ 1484 1
= 6901 576
imp 6902 89
all 6903
imp 6904 89
imp 113 6905
imp 6900 6906
all 6907
= 6901 153
imp 6909 89
all 6910
imp 6911 89
imp 113 6912
imp 849 6913
all 6914
all 6915
spec 162 51 1408
spec 6916 173 6917
spec 6908 117 6918
spec 6896 117 6919
spec 480 17 1408
mp 6886 6920 6921
spec 97 117 1408
mp 6882 6922 6923
mp 6843 6878 6924
mp 6817 6838 6925
mp 6810 6813 6926
mp 403 1408 6927
* 1 6803
+ 6929 132
* 6930 242
+ 6931 5
= 6805 6932
spec 6775 6930 1408
s 826
* 6935 6771
+ 331 6936
* 1 6771
+ 6938 331
* 6939 399
+ 6940 17
= 6937 6941
* 1440 1
s 6943
* 1439 256
+ 6945 5
* 6944 6946
+ 256 6947
* 1 6946
+ 6949 256
* 6950 1440
+ 6951 5
= 6948 6952
all 6953
* 6133 1
s 6955
* 6132 17
+ 6957 5
* 6956 6958
+ 17 6959
* 1 6958
+ 6961 17
* 6962 6133
+ 6963 5
= 6960 6964
all 6965
all 6966
spec 824 241 1408
spec 6967 132 6968
spec 6954 5 6969
spec 6942 1 6970
mp 6933 6934 6971
intro 6972
mp 6777 6928 6973
intro 6974
mp 6780 1408 6975
* 865 1
= 6977 6785
imp 6978 89
all 6979
imp 6980 89
* 5223 1
= 6982 5
imp 6983 89
all 6984
imp 6985 89
+ 510 5
= 6987 5260
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 5259 6992
imp 6993 89
imp 6986 6994
imp 5267 6995
+ 6945 117
* 6714 6997
= 174 5269
imp 6999 89
all 7000
imp 7001 89
+ 5274 17
= 559 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7002 7008
imp 7009 89
* 5269 1
= 7011 5
imp 7012 89
all 7013
imp 7014 89
+ 559 5
= 7016 7003
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7002 7021
imp 7022 89
imp 7015 7023
imp 7010 7024
all 7025
= 174 5859
imp 7027 89
all 7028
imp 7029 89
+ 5864 17
= 1667 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7030 7036
imp 7037 89
* 5859 1
= 7039 5
imp 7040 89
all 7041
imp 7042 89
+ 1667 5
= 7044 7031
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7030 7049
imp 7050 89
imp 7043 7051
imp 7038 7052
all 7053
all 7054
= 1785 405
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 403 7060
imp 7061 89
+ 1785 5
= 7063 405
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 403 7068
imp 7069 89
imp 830 7070
imp 7062 7071
all 7072
all 7073
all 7074
spec 844 256 1408
spec 7075 331 7076
spec 7055 5 7077
spec 7026 1 7078
spec 6996 6998 7079
mp 878 7080 1408
= 6977 6782
imp 7082 89
all 7083
imp 7084 89
* 505 432
s 7086
* 7087 132
s 7088
= 6982 7089
imp 7090 89
all 7091
imp 7092 89
* 7089 5
= 6982 7094
imp 7095 89
all 7096
imp 7097 89
imp 7093 7098
= 7011 17
imp 7100 89
all 7101
imp 7102 89
= 7011 69
imp 7104 89
all 7105
imp 7106 89
imp 7103 7107
all 7108
spec 687 6711 1408
spec 7109 6714 7110
spec 7099 6997 7111
= 7 256
imp 7113 89
all 7114
imp 7115 89
* 6 432
s 7117
* 7118 1
= 7119 7089
imp 7120 89
all 7121
imp 7122 89
imp 7116 7123
spec 7124 5 1408
mp 863 7125 1408
mp 7085 7112 7126
mp 6981 7081 7127
intro 7128
intro 7129
gen 7130
gen 7131
mp 6797 6976 7132
intro 7133
mp 6800 6806 7134
intro 7135
mp 6767 1408 7136
intro 7137
gen 7138
mp 6722 6745 7139
intro 7140
dne 7141
intro 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
gen 7148
mp 902 6705 7149
intro 7150
mp 403 1408 1408
intro 7152
intro 7153
mp 411 1408 7154
intro 7155
dne 7156
mp 403 1408 7157
mp 409 1408 1408
intro 7159
intro 7160
mp 411 1408 7161
intro 7162
dne 7163
+ 256 17
= 7165 6750
imp 7166 89
all 7167
imp 7168 89
= 6943 17
imp 7170 89
all 7171
+ 6138 132
= 2273 7173
imp 7174 89
all 7175
imp 7176 89
* 8 1440
+ 7178 117
= 7165 7179
spec 7175 8 1408
* 18 6133
+ 7182 132
= 1480 7183
* 5 1440
+ 7185 117
= 1 432
refl 256
law 7188
subst 7187 256 7186 1408 7189
* 17 6133
+ 7191 132
+ 7192 1
= 7193 7183
* 6133 5
= 1 7195
refl 6943
law 7197
subst 7196 6943 17 1408 7198
subst 3203 17 6943 7199 3205
+ 7192 7195
= 7201 1
* 132 331
* 1 7203
* 1 331
* 5 7203
* 5 331
+ 7207 117
+ 7206 7208
+ 5 7209
+ 7205 7210
+ 7204 7211
+ 1 7212
= 1 7183
= 7183 1
+ 7206 7207
+ 5 7216
+ 7205 7217
+ 7204 7218
+ 1 7219
+ 7220 117
* 331 256
* 5 7222
* 5 256
* 17 7222
* 17 256
+ 7225 7226
+ 17 7227
+ 7224 7228
+ 7223 7229
+ 5 7230
+ 7231 132
= 7232 1
+ 7219 117
+ 1 7234
+ 7230 132
+ 5 7236
= 7237 8
= 7236 1
+ 7218 117
+ 7204 7240
+ 7229 132
+ 7223 7242
+ 7223 1
= 7243 7244
= 7242 1
+ 7217 117
+ 7205 7247
+ 7228 132
+ 7224 7249
+ 7224 1
= 7250 7251
= 7249 1
+ 7216 117
+ 5 7254
+ 7227 132
+ 17 7256
= 7257 25
+ 7227 1
+ 7226 1
+ 7225 7260
= 7259 7261
* 256 432
* 117 7263
+ 7264 5
+ 7265 1
+ 7264 8
= 7266 7267
all 7268
spec 23 7206 1408
spec 7269 7207 7270
spec 7262 117 7271
refl 7255
law 7273
subst 7258 7254 7209 7272 7274
+ 7228 1
+ 17 7259
= 7276 7277
+ 117 8
= 164 7279
all 7280
spec 23 5 1408
spec 7281 7216 7282
spec 7278 117 7283
subst 7253 7255 7210 7275 7284
refl 7248
law 7286
subst 7252 7247 7210 7285 7287
+ 7229 1
+ 7224 7276
= 7289 7290
* 17 432
+ 7292 5
+ 7293 1
+ 7292 8
= 7294 7295
all 7296
spec 23 7205 1408
spec 7297 7217 7298
spec 7291 117 7299
subst 7246 7248 7211 7288 7300
refl 7241
law 7302
subst 7245 7240 7211 7301 7303
+ 7230 1
+ 7223 7289
= 7305 7306
* 17 7263
+ 7308 5
+ 7309 1
+ 7308 8
= 7310 7311
all 7312
spec 23 7204 1408
spec 7313 7218 7314
spec 7307 117 7315
subst 7239 7241 7212 7304 7316
refl 7235
law 7318
subst 7238 7234 7212 7317 7319
+ 7231 1
+ 5 7305
= 7321 7322
spec 22 7219 2980
spec 7323 117 7324
subst 7233 7235 7213 7320 7325
= 7183 2936
= 7182 1
+ 7203 331
+ 51 7329
* 13 7330
+ 5 17
+ 7222 256
+ 51 7333
* 7332 7334
= 7335 1
+ 7204 7205
+ 1 7337
+ 7338 7217
+ 7223 7224
+ 5 7340
+ 7341 7228
= 7342 1
+ 7337 7217
+ 1 7344
+ 7340 7228
+ 5 7346
= 7347 8
+ 7340 1
+ 7223 7251
= 7349 7350
spec 7313 7205 7314
spec 7351 7217 7352
refl 7345
law 7354
subst 7348 7344 7219 7353 7355
+ 7341 1
+ 5 7349
= 7357 7358
spec 22 7337 2980
spec 7359 7217 7360
subst 7343 7345 7220 7356 7361
* 1 7330
* 5 7330
+ 7363 7364
* 5 7334
* 17 7334
+ 7366 7367
= 7368 1
+ 7338 7364
+ 7341 7367
= 7371 7357
= 7367 1
* 5 51
* 5 7329
+ 7374 7375
* 17 51
* 17 7333
+ 7377 7378
= 7379 1
+ 5 7375
+ 17 7378
= 7382 25
+ 7222 1
* 17 7384
+ 7225 70
= 7385 7386
* 117 8
+ 153 676
= 7388 7389
all 7390
spec 74 5 1408
spec 7391 7203 7392
spec 7387 331 7393
refl 7381
law 7395
subst 7383 7375 7216 7394 7396
+ 1 7378
= 7379 7398
spec 53 5 1408
refl 7376
law 7401
subst 7399 7374 5 7400 7402
subst 7380 7381 7217 7397 7403
* 17 221
+ 7377 70
= 7405 7406
spec 7391 51 7392
spec 7407 7329 7408
subst 7373 7376 7217 7404 7409
refl 7370
law 7411
subst 7372 7364 7217 7410 7412
+ 1 7367
= 7368 7414
= 7366 1
* 1 7329
+ 52 7417
* 5 7333
+ 7374 7419
= 7420 1
+ 1 7417
+ 5 7419
= 7423 8
* 5 7384
+ 7223 59
= 7425 7426
spec 74 1 1408
spec 73 7203 7428
spec 7427 331 7429
refl 7422
law 7431
subst 7424 7417 7337 7430 7432
+ 1 7419
= 7420 7434
spec 53 1 1408
refl 7418
law 7437
subst 7435 52 1 7436 7438
subst 7421 7422 7338 7433 7439
* 5 221
+ 7374 59
= 7441 7442
spec 73 51 7428
spec 7443 7329 7444
subst 7416 7418 7338 7440 7445
refl 7365
law 7447
subst 7415 7363 7338 7446 7448
subst 7369 7370 7339 7413 7449
* 7332 1
+ 59 70
= 7451 7452
spec 80 1 1408
spec 79 5 7454
spec 7453 7330 7455
subst 7336 7365 7339 7450 7456
subst 7336 7339 7220 7362 7457
* 13 1440
* 7332 6133
= 7460 7451
= 6133 1
+ 7329 51
+ 7333 51
= 7464 1
+ 51 331
+ 7203 7466
+ 7222 221
+ 51 7384
= 7468 7469
+ 7263 8
+ 7263 1
+ 5 7472
= 7471 7473
all 7474
spec 34 7203 1408
spec 7475 51 7476
spec 7470 331 7477
+ 7203 2682
+ 256 51
+ 7222 7480
= 7481 7384
+ 1 256
= 2631 7483
spec 15 331 1408
spec 7484 51 7485
refl 7479
law 7487
subst 7482 2682 7466 7486 7488
+ 7333 1
+ 7222 2631
= 7490 7491
+ 7263 5
+ 7493 1
= 7494 7471
all 7495
spec 23 7203 1408
spec 7496 331 7497
spec 7492 51 7498
subst 7465 7479 7467 7489 7499
subst 7465 7467 7330 7478 7500
s 7329
= 1 7464
+ 7329 0
s 7504
+ 7333 0
s 7506
= 7507 198
add0 7329
law 7509
refl 7505
law 7511
subst 7508 7504 7329 7510 7512
addS 7329 0
law 7514
subst 7465 7505 7502 7513 7515
refl 7463
law 7517
subst 7503 7463 7502 7516 7518
= 6133 198
= 6132 1
* 2668 331
* 7466 256
= 7523 1
+ 331 7203
spec 7484 7203 7485
+ 6848 7203
* 51 256
+ 7528 7222
+ 1 7222
= 7529 7530
spec 56 331 1408
refl 7527
law 7533
subst 7531 6848 331 7532 7534
* 7466 1
+ 55 3187
= 7536 7537
spec 1497 132 1498
spec 7538 331 7539
subst 7524 7527 7525 7535 7540
subst 7524 7525 7329 7526 7541
* 1 256
= 6132 7543
= 332 1
= 1 2682
= 2682 1
+ 132 0
s 7548
= 1936 198
add0 132
law 7551
refl 7549
law 7553
subst 7550 7548 132 7552 7554
addS 132 0
law 7556
subst 7547 7549 329 7555 7557
refl 2680
law 7559
subst 7546 2680 329 7558 7560
subst 7545 2680 2668 2685 7561
refl 1439
law 7563
subst 7544 329 2668 7562 7564
subst 7521 7522 7329 7542 7565
refl 1440
law 7567
subst 7520 1439 7329 7566 7568
subst 7462 7502 7463 7519 7569
subst 7462 7463 7330 7501 7570
refl 7459
law 7572
subst 7461 1440 7330 7571 7573
= 7182 6138
spec 1586 1 1587
refl 7178
law 7577
subst 7575 8 13 7576 7578
subst 7328 7459 7331 7574 7579
subst 7328 7331 7220 7458 7580
refl 7179
law 7582
subst 7327 7178 7220 7581 7583
subst 7215 7221 7213 7326 7584
subst 7214 7179 7213 7585 7583
+ 7210 7338
+ 7226 132
+ 7225 7588
+ 17 7589
+ 7590 7341
= 7591 1
+ 7205 7209
+ 7204 7593
+ 1 7594
+ 5 7595
+ 7224 7589
+ 7223 7597
+ 5 7598
+ 17 7599
= 7600 1
+ 5 7594
+ 1 7602
+ 17 7598
+ 5 7604
= 7605 8
= 7604 1
+ 5 7593
+ 7204 7608
+ 17 7597
+ 7223 7610
= 7611 7244
+ 17 7251
+ 7224 25
= 7613 7614
+ 5 118
= 7279 7616
all 7617
spec 34 5 1408
spec 7618 7205 7619
spec 7615 7209 7620
refl 7609
law 7622
subst 7612 7608 7211 7621 7623
+ 17 7244
+ 7223 25
= 7625 7626
spec 7618 7204 7619
spec 7627 7593 7628
subst 7607 7609 7212 7624 7629
refl 7603
law 7631
subst 7606 7602 7212 7630 7632
spec 7618 1 7619
spec 32 7594 7634
subst 7601 7603 7213 7633 7635
+ 7209 7338
+ 5 7637
+ 7589 7341
+ 17 7639
= 7640 25
= 7639 1
+ 7205 7208
+ 7204 7643
+ 1 7644
+ 7206 7645
+ 7224 7588
+ 7223 7647
+ 5 7648
+ 7225 7649
= 7650 1
+ 7206 7644
+ 1 7652
+ 7225 7648
+ 5 7654
= 7655 8
= 7654 1
+ 7206 7643
+ 7204 7658
+ 7225 7647
+ 7223 7660
= 7661 7244
+ 7225 7251
+ 7225 1
+ 7224 7664
= 7663 7665
+ 7264 1
+ 5 7667
= 7267 7668
all 7669
spec 34 7206 1408
spec 7670 7205 7671
spec 7666 7208 7672
refl 7659
law 7674
subst 7662 7658 7593 7673 7675
+ 7225 7244
+ 7223 7664
= 7677 7678
spec 7670 7204 7671
spec 7679 7643 7680
subst 7657 7659 7594 7676 7681
refl 7653
law 7683
subst 7656 7652 7594 7682 7684
+ 7225 8
+ 5 7664
= 7686 7687
spec 7670 1 7671
spec 7688 7644 7689
subst 7651 7653 7595 7685 7690
+ 7208 7338
+ 7206 7692
+ 7588 7341
+ 7225 7694
= 7695 7664
= 7694 1
+ 7205 117
+ 7204 7698
+ 1 7699
+ 7207 7700
+ 7224 132
+ 7223 7702
+ 5 7703
+ 7226 7704
= 7705 1
+ 7207 7699
+ 1 7707
+ 7226 7703
+ 5 7709
= 7710 8
= 7709 1
+ 7207 7698
+ 7204 7713
+ 7226 7702
+ 7223 7715
= 7716 7244
+ 7226 7251
+ 7224 7260
= 7718 7719
* 117 432
+ 7721 8
+ 7721 1
+ 5 7723
= 7722 7724
all 7725
spec 34 7207 1408
spec 7726 7205 7727
spec 7720 117 7728
refl 7714
law 7730
subst 7717 7713 7643 7729 7731
+ 7226 7244
+ 7223 7260
= 7733 7734
spec 7726 7204 7727
spec 7735 7698 7736
subst 7712 7714 7644 7732 7737
refl 7708
law 7739
subst 7711 7707 7644 7738 7740
+ 7226 8
+ 5 7260
= 7742 7743
spec 7726 1 7727
spec 7744 7699 7745
subst 7706 7708 7645 7741 7746
+ 117 7338
+ 7207 7748
+ 132 7341
+ 7226 7750
= 7751 7260
= 7750 1
+ 117 7337
+ 1 7754
+ 132 7340
+ 5 7756
= 7757 8
= 7756 1
+ 117 7205
+ 7204 7760
+ 132 7224
+ 7223 7762
= 7763 7244
spec 2937 7205 2938
refl 7761
law 7766
subst 7764 7760 7698 7765 7767
+ 132 7244
+ 7223 133
= 7769 7770
spec 2949 7204 2950
spec 7771 7205 7772
subst 7759 7761 7699 7768 7773
refl 7755
law 7775
subst 7758 7754 7699 7774 7776
spec 2949 1 2950
spec 2675 7337 7778
subst 7753 7755 7700 7777 7779
refl 7749
law 7781
subst 7752 7748 7700 7780 7782
+ 7588 1
+ 7226 133
= 7784 7785
+ 7721 5
+ 7787 1
= 7788 7722
all 7789
spec 23 7207 1408
spec 7790 117 7791
spec 7786 7338 7792
subst 7697 7749 7701 7783 7793
subst 7697 7701 7645 7747 7794
refl 7693
law 7796
subst 7696 7692 7645 7795 7797
+ 7589 1
+ 7225 7784
= 7799 7800
spec 7269 7208 7270
spec 7801 7338 7802
subst 7642 7693 7646 7798 7803
subst 7642 7646 7595 7691 7804
refl 7638
law 7806
subst 7641 7637 7595 7805 7807
+ 7590 1
+ 17 7799
= 7809 7810
spec 7281 7209 7282
spec 7811 7338 7812
subst 7592 7638 7596 7808 7813
subst 7592 7596 7213 7636 7814
+ 7210 6943
+ 7590 7195
= 7817 7809
= 7195 1
* 7330 1
* 7334 5
= 7821 1
* 7329 1
+ 55 7823
* 7333 5
+ 222 7825
= 7826 1
+ 1 7823
+ 5 7825
= 7829 8
= 7825 1
* 7203 1
+ 7832 3187
* 7222 5
+ 7834 3432
= 7835 1
+ 7204 3187
+ 7223 3432
= 7838 7244
= 3198 7543
spec 66 331 1408
spec 7840 1 7841
refl 7837
law 7843
subst 7839 3187 7205 7842 7844
= 7835 3499
= 7834 1
* 132 7205
* 331 7224
= 7849 1
* 1 132
* 7851 331
* 7207 1
* 5 3187
= 7853 7854
spec 86 1 1408
spec 85 132 7856
spec 7855 331 7857
* 3179 331
* 3350 256
= 7860 7543
= 3187 7205
spec 66 132 1408
spec 7862 1 7863
refl 7859
law 7865
subst 7861 3179 7851 7864 7866
= 1 7860
* 3350 1
* 331 59
= 7869 7870
* 3432 1
* 256 59
= 7872 7873
all 7874
spec 86 132 1408
spec 7875 1 7876
spec 7871 331 7877
subst 7868 7859 7848 7878 7866
subst 7850 7859 7852 7867 7879
subst 7850 7852 7204 7858 7880
* 132 3187
* 331 3432
= 7883 3187
refl 7882
law 7885
subst 7884 3187 7205 7842 7886
* 7222 1
* 331 3198
= 7888 7889
spec 7875 331 7876
spec 7890 1 7891
subst 7847 7882 7848 7887 7892
subst 7847 7848 7204 7881 7893
refl 7833
law 7895
subst 7846 7832 7204 7894 7896
subst 7836 7837 7337 7845 7897
* 7333 1
+ 7888 3198
= 7899 7900
* 7493 1
* 7263 1
+ 7903 59
= 7902 7904
all 7905
spec 80 7203 1408
spec 7906 331 7907
spec 7901 1 7908
subst 7831 7833 7337 7898 7909
refl 7828
law 7911
subst 7830 7823 7337 7910 7912
+ 1 7825
= 7826 7914
spec 56 1 1408
refl 7824
law 7917
subst 7915 55 1 7916 7918
subst 7827 7828 7338 7913 7919
* 7334 1
+ 55 7899
= 7921 7922
spec 1497 7329 1498
spec 7923 1 7924
subst 7822 7824 7338 7920 7925
= 7195 64
subst 7927 1440 7330 7571 7198
subst 7819 7820 7338 7926 7928
refl 7816
law 7930
subst 7818 6943 7338 7929 7931
+ 1 7195
= 7201 7933
= 7192 1
= 7192 2936
= 7191 1
= 7191 70
refl 7185
law 7939
subst 7938 1440 7330 7571 7940
subst 7937 7364 7217 7410 7941
refl 7186
law 7943
subst 7936 7185 7217 7942 7944
subst 7935 7247 7210 7285 7945
+ 7186 6943
refl 7947
law 7948
subst 7934 7186 7210 7946 7949
subst 7202 7816 7587 7932 7950
subst 7202 7587 7213 7815 7951
subst 7202 7213 7179 7586 7952
subst 7194 6943 17 7200 7953
subst 7184 7186 256 7190 7954
mp 7180 7181 7955
intro 7956
mp 7177 1408 7957
intro 7958
gen 7959
mp 7172 1408 7960
intro 7961
dne 7962
mp 7169 1408 7963
intro 7964
gen 7965
mp 408 7164 7966
intro 7967
dne 7968
mp 835 7158 7969
intro 7970
intro 7971
intro 7972
gen 7973
gen 7974
gen 7975
gen 7976
gen 7977
mp 845 7151 7978
intro 7979
* 132 117
+ 7981 17
* 941 7982
+ 117 7983
= 7984 1
* 1 1469
* 17 117
* 1 7987
* 117 117
* 17 7989
* 1 7990
+ 17 7987
+ 5 7992
+ 7991 7993
+ 7988 7994
+ 7986 7995
+ 64 7996
* 5 7982
+ 7998 117
* 7999 329
+ 8000 17
= 1 8001
= 8001 1
+ 7991 7992
+ 7988 8004
+ 7986 8005
+ 64 8006
+ 8007 5
* 17 132
* 5 8009
* 5 1263
* 132 132
* 117 8012
* 5 8013
+ 117 1263
+ 8014 8015
+ 8011 8016
+ 8010 8017
+ 1576 8018
+ 8019 17
= 8020 1
+ 8006 5
+ 64 8022
+ 8018 17
+ 1576 8024
+ 1576 1
= 8025 8026
= 8024 1
+ 8005 5
+ 7986 8029
+ 8017 17
+ 8010 8031
+ 8010 1
= 8032 8033
= 8031 1
+ 8004 5
+ 7988 8036
+ 8016 17
+ 8011 8038
+ 8011 1
= 8039 8040
= 8038 1
+ 7992 5
+ 7991 8043
+ 8015 17
+ 8014 8045
+ 8014 1
= 8046 8047
= 8045 1
+ 5 7987
+ 17 8050
+ 117 25
+ 17 118
= 8052 8053
spec 2676 5 2677
spec 8054 7987 8055
+ 7987 5
+ 17 8057
+ 1263 17
+ 117 8059
= 8060 118
+ 1263 1
+ 1 1263
= 8062 8063
spec 15 7987 1408
spec 8064 5 8065
refl 8058
law 8067
subst 8061 8057 8050 8066 8068
+ 8015 1
+ 117 8062
= 8070 8071
spec 2695 7987 2696
spec 8072 5 8073
subst 8049 8058 8051 8069 8074
subst 8049 8051 7993 8056 8075
refl 8044
law 8077
subst 8048 8043 7993 8076 8078
+ 8016 1
+ 8014 8070
= 8080 8081
* 331 331
* 132 8083
* 17 8084
+ 8085 5
+ 8086 1
+ 8085 8
= 8087 8088
all 8089
spec 23 7991 1408
spec 8090 7992 8091
spec 8082 5 8092
subst 8042 8044 7994 8079 8093
refl 8037
law 8095
subst 8041 8036 7994 8094 8096
+ 8017 1
+ 8011 8080
= 8098 8099
* 17 7203
+ 8101 5
+ 8102 1
+ 8101 8
= 8103 8104
all 8105
spec 23 7988 1408
spec 8106 8004 8107
spec 8100 5 8108
subst 8035 8037 7995 8097 8109
refl 8030
law 8111
subst 8034 8029 7995 8110 8112
+ 8018 1
+ 8010 8098
= 8114 8115
* 17 1266
+ 8117 5
+ 8118 1
+ 8117 8
= 8119 8120
all 8121
spec 23 7986 1408
spec 8122 8005 8123
spec 8116 5 8124
subst 8028 8030 7996 8113 8125
refl 8023
law 8127
subst 8027 8022 7996 8126 8128
+ 8019 1
+ 1576 8114
= 8130 8131
+ 8057 1
+ 7987 8
= 8133 8134
all 8135
spec 23 64 1408
spec 8136 8006 8137
spec 8132 5 8138
subst 8021 8023 7997 8129 8139
= 8001 42
= 8000 1
+ 7988 17
+ 64 8143
* 8144 2613
+ 8011 117
+ 1576 8146
* 8147 2668
= 8148 1
+ 64 7986
+ 8150 8005
+ 1576 8010
+ 8152 1
+ 1576 8033
= 8153 8154
spec 8136 7986 8137
spec 8155 8005 8156
* 64 2613
* 8143 2613
+ 8158 8159
* 1576 2668
* 8146 2668
+ 8161 8162
= 8163 1
+ 8150 8159
+ 8152 8162
= 8166 8153
= 8162 1
+ 7988 7991
+ 8169 7992
+ 8011 8014
+ 8171 1
+ 8011 8047
= 8172 8173
spec 8106 7991 8107
spec 8174 7992 8175
* 7988 2613
* 17 2613
+ 8177 8178
* 8011 2668
* 117 2668
+ 8180 8181
= 8182 1
+ 8169 8178
+ 8171 8181
= 8185 8172
= 8181 1
+ 7377 7987
* 117 51
+ 8189 1263
= 8190 8063
spec 53 17 1408
refl 8188
law 8193
subst 8191 7377 17 8192 8194
* 117 221
+ 8189 676
= 8196 8197
= 3594 3599
all 8199
spec 74 17 1408
spec 8200 51 8201
spec 8198 117 8202
subst 8187 8188 7992 8195 8203
refl 8184
law 8205
subst 8186 8178 7992 8204 8206
+ 1 8181
= 8182 8208
= 8180 1
* 7988 51
* 7988 117
+ 8211 8212
* 8011 51
* 8011 132
+ 8214 8215
= 8216 1
+ 7988 8212
+ 8011 8215
= 8219 8040
= 8215 1
* 7987 117
* 1 8222
* 1263 132
* 5 8224
= 8225 59
* 1263 1
* 117 3179
= 8227 8228
* 3420 1
* 132 59
= 8230 8231
all 8232
spec 86 17 1408
spec 8233 117 8234
spec 8229 117 8235
refl 8223
law 8237
subst 8226 8222 7990 8236 8238
* 8011 1
* 5 8227
= 8240 8241
spec 85 7987 7856
spec 8242 117 8243
subst 8221 8223 7991 8239 8244
refl 8218
law 8246
subst 8220 8212 7991 8245 8247
+ 1 8215
= 8216 8249
spec 53 7988 1408
refl 8213
law 8252
subst 8250 8211 7988 8251 8253
subst 8217 8218 8169 8248 8254
* 8011 221
+ 8214 8240
= 8256 8257
* 8101 8
* 8101 5
* 8101 1
+ 8260 8261
= 8259 8262
all 8263
spec 74 7988 1408
spec 8264 51 8265
spec 8258 117 8266
subst 8210 8213 8169 8255 8267
refl 8179
law 8269
subst 8209 8177 8169 8268 8270
subst 8183 8184 8170 8207 8271
* 8146 1
+ 8240 676
= 8273 8274
* 8102 1
+ 8261 59
= 8276 8277
all 8278
spec 80 7988 1408
spec 8279 17 8280
spec 8275 2613 8281
subst 8168 8179 8170 8272 8282
subst 8168 8170 8005 8176 8283
refl 8165
law 8285
subst 8167 8159 8005 8284 8286
+ 1 8162
= 8163 8288
= 8161 1
* 64 51
* 64 117
+ 8291 8292
* 1576 51
* 1576 132
+ 8294 8295
= 8296 1
+ 64 8292
+ 1576 8295
= 8299 8026
* 1576 1
* 5 70
= 8301 8302
spec 85 5 7856
spec 8303 117 8304
refl 8298
law 8306
subst 8300 8292 7986 8305 8307
+ 1 8295
= 8296 8309
spec 53 64 1408
refl 8293
law 8312
subst 8310 8291 64 8311 8313
subst 8297 8298 8150 8308 8314
* 1576 221
+ 8294 8301
= 8316 8317
* 7987 8
* 7987 5
* 7987 1
+ 8320 8321
= 8319 8322
all 8323
spec 74 64 1408
spec 8324 51 8325
spec 8318 117 8326
subst 8290 8293 8150 8315 8327
refl 8160
law 8329
subst 8289 8158 8150 8328 8330
subst 8164 8165 8151 8287 8331
* 8147 1
+ 8301 8273
= 8333 8334
* 8057 1
+ 8321 59
= 8336 8337
all 8338
spec 80 64 1408
spec 8339 8143 8340
spec 8335 2613 8341
subst 8149 8160 8151 8332 8342
subst 8149 8151 8007 8157 8343
* 8144 352
* 8147 329
= 8346 8333
= 329 1
= 1 2680
= 2680 1
= 7549 198
add0 117
law 8352
refl 2647
law 8354
subst 8351 2146 117 8353 8355
addS 117 0
law 8357
subst 8350 2647 352 8356 8358
refl 2643
law 8360
subst 8349 2643 352 8359 8361
subst 8348 2643 2613 2974 8362
refl 8345
law 8364
subst 8347 352 2613 8363 8365
* 1 329
= 8000 8367
= 7999 1
+ 64 7988
+ 8370 17
+ 1576 8011
+ 8372 1
+ 1576 8040
= 8373 8374
spec 8136 7988 8137
spec 8375 17 8376
= 7999 1480
= 7998 1
* 1 8050
* 5 25
+ 1576 59
= 8381 8382
spec 73 5 7428
spec 8383 7987 8384
= 7998 59
= 7982 1
= 7982 42
= 3179 7851
spec 66 117 1408
spec 8389 17 8390
refl 814
law 8392
subst 8388 732 7987 8391 8393
subst 8387 8057 8050 8066 8394
refl 817
law 8396
subst 8386 814 8050 8395 8397
subst 8379 8380 8370 8385 8398
refl 818
law 8400
subst 8378 817 8370 8399 8401
subst 8369 8371 8144 8377 8402
refl 819
law 8404
subst 8368 818 8144 8403 8405
subst 8142 8345 8145 8366 8406
subst 8142 8145 8007 8344 8407
refl 820
law 8409
subst 8141 819 8007 8408 8410
subst 8003 8008 7997 8140 8411
subst 8002 820 7997 8412 8410
+ 7991 8050
+ 7988 8414
+ 7986 8415
+ 64 8416
+ 17 8417
+ 17 1263
+ 8014 8419
+ 8011 8420
+ 8010 8421
+ 1576 8422
+ 117 8423
= 8424 1
+ 17 8416
+ 64 8426
+ 117 8422
+ 1576 8428
= 8429 8026
= 8428 1
+ 17 8415
+ 7986 8432
+ 117 8421
+ 8010 8434
= 8435 8033
= 8434 1
+ 17 8414
+ 7988 8438
+ 117 8420
+ 8011 8440
= 8441 8040
= 8440 1
+ 7991 8051
+ 117 8419
+ 8014 8445
= 8446 8047
refl 8444
law 8448
subst 8447 8051 7993 8056 8449
+ 117 8047
+ 8014 118
= 8451 8452
spec 2676 7991 2677
spec 8453 8050 8454
subst 8443 8444 7994 8450 8455
refl 8439
law 8457
subst 8442 8438 7994 8456 8458
+ 117 8040
+ 8011 118
= 8460 8461
spec 2676 7988 2677
spec 8462 8414 8463
subst 8437 8439 7995 8459 8464
refl 8433
law 8466
subst 8436 8432 7995 8465 8467
+ 117 8033
+ 8010 118
= 8469 8470
spec 2676 7986 2677
spec 8471 8415 8472
subst 8431 8433 7996 8468 8473
refl 8427
law 8475
subst 8430 8426 7996 8474 8476
+ 117 8026
+ 1576 118
= 8478 8479
spec 2676 64 2677
spec 8480 8416 8481
subst 8425 8427 7997 8477 8482
= 7984 118
= 7983 1
+ 1 1503
+ 51 8486
* 8487 8050
* 5 132
+ 5 8489
+ 51 8490
* 8491 8419
= 8492 1
+ 7986 8169
+ 64 8494
+ 8050 8495
+ 8010 8171
+ 1576 8497
+ 8419 8498
= 8499 1
+ 7991 7987
+ 7988 8501
+ 7986 8502
+ 64 8503
+ 5 8504
+ 8014 1263
+ 8011 8506
+ 8010 8507
+ 1576 8508
+ 17 8509
= 8510 1
+ 5 8503
+ 64 8512
+ 17 8508
+ 1576 8514
= 8515 8026
= 8514 1
+ 5 8502
+ 7986 8518
+ 17 8507
+ 8010 8520
= 8521 8033
= 8520 1
+ 5 8501
+ 7988 8524
+ 17 8506
+ 8011 8526
= 8527 8040
+ 17 8047
+ 8014 25
= 8529 8530
spec 7618 7991 7619
spec 8531 7987 8532
refl 8525
law 8534
subst 8528 8524 8414 8533 8535
+ 17 8040
+ 8011 25
= 8537 8538
spec 7618 7988 7619
spec 8539 8501 8540
subst 8523 8525 8415 8536 8541
refl 8519
law 8543
subst 8522 8518 8415 8542 8544
+ 17 8033
+ 8010 25
= 8546 8547
spec 7618 7986 7619
spec 8548 8502 8549
subst 8517 8519 8416 8545 8550
refl 8513
law 8552
subst 8516 8512 8416 8551 8553
+ 17 8026
+ 1576 25
= 8555 8556
spec 7618 64 7619
spec 8557 8503 8558
subst 8511 8513 8417 8554 8559
+ 7987 8495
+ 5 8561
+ 1263 8498
+ 17 8563
= 8564 25
= 8563 1
+ 7987 8494
+ 64 8567
+ 1263 8497
+ 1576 8569
= 8570 8026
= 8569 1
+ 7987 8169
+ 7986 8573
+ 1263 8171
+ 8010 8575
= 8576 8033
= 8575 1
+ 7987 7991
+ 7988 8579
+ 1263 8014
+ 8011 8581
= 8582 8040
spec 8064 7991 8065
refl 8580
law 8585
subst 8583 8579 8501 8584 8586
+ 1263 8040
+ 8011 8062
= 8588 8589
+ 7203 8
+ 7203 1
+ 5 8592
= 8591 8593
all 8594
spec 34 7987 1408
spec 8595 7988 8596
spec 8590 7991 8597
subst 8578 8580 8502 8587 8598
refl 8574
law 8600
subst 8577 8573 8502 8599 8601
+ 1263 8033
+ 8010 8062
= 8603 8604
spec 8595 7986 8596
spec 8605 8169 8606
subst 8572 8574 8503 8602 8607
refl 8568
law 8609
subst 8571 8567 8503 8608 8610
+ 1263 8026
+ 1576 8062
= 8612 8613
spec 8595 64 8596
spec 8614 8494 8615
subst 8566 8568 8504 8611 8616
refl 8562
law 8618
subst 8565 8561 8504 8617 8619
+ 8419 1
+ 17 8062
= 8621 8622
spec 7281 7987 7282
spec 8623 8495 8624
subst 8500 8562 8505 8620 8625
subst 8500 8505 8417 8560 8626
* 51 8050
* 8486 8050
+ 8628 8629
* 51 8419
* 8490 8419
+ 8631 8632
= 8633 1
+ 8050 8629
+ 8419 8632
= 8636 8621
= 8632 1
+ 7986 7991
+ 8370 8639
+ 8010 8014
+ 8372 8641
= 8642 1
+ 7988 8639
+ 64 8644
+ 8011 8641
+ 1576 8646
= 8647 8026
+ 8011 8033
+ 8010 8040
= 8649 8650
+ 8101 1
+ 5 8652
= 8104 8653
all 8654
spec 34 7988 1408
spec 8655 7986 8656
spec 8651 7991 8657
refl 8645
law 8659
subst 8648 8644 8494 8658 8660
spec 8375 8639 8376
subst 8643 8645 8495 8661 8662
* 1503 8050
+ 8380 8664
* 5 8419
* 8489 8419
+ 8666 8667
= 8668 1
+ 8370 8664
+ 8372 8667
= 8671 8373
= 8667 1
* 1503 5
* 1503 7987
+ 8674 8675
* 8489 17
* 8489 1263
+ 8677 8678
= 8679 1
+ 7986 8675
+ 8010 8678
= 8682 8033
= 8678 1
* 117 7987
* 1 8685
* 132 1263
* 5 8687
= 8688 59
= 8687 1
* 732 117
* 7981 132
= 8692 7851
refl 8691
law 8694
subst 8693 732 7987 8391 8695
= 1 8692
* 7981 1
* 132 676
= 8698 8699
all 7871
spec 86 117 1408
spec 8701 17 8702
spec 8700 117 8703
subst 8697 8691 8685 8704 8695
subst 8690 8691 8222 8696 8705
subst 8690 8222 7990 8236 8706
refl 8686
law 8708
subst 8689 8685 7990 8707 8709
* 8489 1
* 5 3179
= 8711 8712
spec 85 117 7856
spec 8713 7987 8714
subst 8684 8686 7991 8710 8715
refl 8681
law 8717
subst 8683 8675 7991 8716 8718
+ 1 8678
= 8679 8720
= 8677 1
* 1 153
* 5 151
= 8724 59
spec 8389 5 8390
refl 8723
law 8727
subst 8725 153 1469 8726 8728
spec 8713 5 8714
subst 8722 8723 7986 8729 8730
refl 8676
law 8732
subst 8721 8674 7986 8731 8733
subst 8680 8681 8639 8719 8734
* 8489 25
+ 8677 8711
= 8736 8737
* 17 331
* 8739 8
* 8739 5
* 8739 1
+ 8741 8742
= 8740 8743
all 8744
spec 74 1503 1408
spec 8745 5 8746
spec 8738 7987 8747
subst 8673 8676 8639 8735 8748
refl 8670
law 8750
subst 8672 8664 8639 8749 8751
+ 1 8667
= 8668 8753
refl 8665
law 8755
subst 8754 8380 8370 8385 8756
subst 8669 8670 8640 8752 8757
* 8490 1
+ 59 8711
= 8759 8760
spec 79 1503 7454
spec 8761 8050 8762
subst 8638 8665 8640 8758 8763
subst 8638 8640 8495 8663 8764
refl 8635
law 8766
subst 8637 8629 8495 8765 8767
+ 1 8632
= 8633 8769
= 8631 1
* 51 7987
+ 222 8772
* 51 1263
+ 1484 8774
= 8775 1
+ 5 8772
+ 17 8774
= 8778 25
spec 56 7987 1408
refl 8777
law 8781
subst 8779 8772 7987 8780 8782
+ 1 8774
= 8775 8784
refl 8773
law 8786
subst 8785 222 5 1593 8787
subst 8776 8777 8050 8783 8788
* 51 25
+ 1484 55
= 8790 8791
* 51 8
+ 222 55
= 8793 8794
all 8795
spec 74 51 1408
spec 8796 5 8797
spec 8792 7987 8798
subst 8771 8773 8050 8789 8799
refl 8630
law 8801
subst 8770 8628 8050 8800 8802
subst 8634 8635 8496 8768 8803
* 8491 1
+ 55 8759
= 8805 8806
spec 1497 8486 1498
spec 8807 8050 8808
subst 8493 8630 8496 8804 8809
subst 8493 8496 8417 8627 8810
* 8487 814
* 8491 7982
= 8813 8805
refl 8812
law 8815
subst 8814 814 8050 8395 8816
* 1 7982
= 7983 8818
= 941 1
+ 8486 51
+ 8490 51
= 8822 1
+ 51 1503
+ 1 8824
spec 2967 1503 2969
+ 1503 51
+ 1 8827
+ 8489 51
+ 5 8829
= 8830 8
+ 8489 1
+ 1 8489
= 8832 8833
spec 15 1503 1408
spec 8834 51 8835
refl 8828
law 8837
subst 8831 8827 8824 8836 8838
+ 8490 1
+ 5 8832
= 8840 8841
spec 22 1503 2980
spec 8842 51 8843
subst 8823 8828 8825 8839 8844
subst 8823 8825 8487 8826 8845
s 8486
= 1 8822
+ 8486 0
s 8849
+ 8490 0
s 8851
= 8852 198
add0 8486
law 8854
refl 8850
law 8856
subst 8853 8849 8486 8855 8857
addS 8486 0
law 8859
subst 8823 8850 8847 8858 8860
refl 8821
law 8862
subst 8848 8821 8847 8861 8863
= 941 198
= 337 1
* 2613 1
* 2668 5
= 8868 1
+ 55 676
+ 222 3420
= 8871 1
+ 1 676
+ 5 3420
= 8874 8
spec 8389 1 8390
refl 8873
law 8877
subst 8875 676 1503 8876 8878
+ 1 3420
= 8871 8880
refl 8870
law 8882
subst 8881 55 1 7916 8883
subst 8872 8873 8486 8879 8884
* 2668 1
+ 55 3179
= 8886 8887
spec 1497 117 1498
spec 8888 1 8889
subst 8869 8870 8486 8885 8890
= 337 64
refl 357
law 8893
subst 8892 352 2613 8363 8894
subst 8866 8867 8486 8891 8895
refl 813
law 8897
subst 8865 357 8486 8896 8898
subst 8820 8847 8821 8864 8899
subst 8820 8821 8487 8846 8900
refl 815
law 8902
subst 8819 813 8487 8901 8903
subst 8485 8812 8488 8817 8904
subst 8485 8488 8417 8811 8905
refl 816
law 8907
subst 8484 815 8417 8906 8908
subst 7985 8418 7997 8483 8909
subst 7985 7997 820 8413 8910
gen 8911
gen 8912
gen 8913
gen 8914
mp 825 7980 8915
intro 8916
imp 794 6718
all 8918
imp 8919 89
all 8920
imp 8921 89
imp 209 8922
all 8923
spec 8923 1 1408
spec 97 1 1408
mp 97 8925 8926
intro 8927
imp 369 6718
all 8929
imp 8930 89
all 8931
imp 8932 89
imp 325 8933
imp 8923 8934
all 8935
= 7 0
imp 8937 89
all 8938
imp 8939 89
imp 8940 803
all 8941
imp 8942 89
all 8943
imp 8944 89
imp 102 8945
ind 8923
s 1473
* 8948 1
* 242 0
s 8950
= 8949 8951
imp 8952 89
all 8953
imp 8954 89
imp 8940 8955
all 8956
spec 8943 0 1408
spec 186 1 1408
imp 102 191
imp 240 8960
= 449 17
imp 8962 89
all 8963
imp 8964 89
imp 113 4362
imp 8965 8966
all 8967
spec 130 198 1408
spec 8968 0 8969
spec 8961 1 8970
mp 8940 8971 1408
mp 102 8972 3583
mp 185 8959 8973
intro 8974
dne 8975
intro 8976
gen 8977
mp 8957 8958 8978
intro 8979
intro 8980
mp 8946 8947 8981
spec 6652 5 6653
mp 107 8983 6655
mp 325 8984 1408
mp 209 1408 8985
= 7 329
imp 8987 89
all 8988
imp 8989 89
* 6133 17
s 8991
= 6728 8992
imp 8993 89
all 8994
imp 8995 89
imp 8990 8996
all 8997
imp 8998 89
all 8999
imp 9000 89
= 1304 6944
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
= 118 117
imp 9008 89
all 9009
imp 9010 89
* 865 5
= 9012 6956
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 6709 9019
imp 6882 9020
imp 6131 9021
imp 6128 9022
imp 5673 436
imp 667 9024
all 9025
* 960 5
s 6982
= 9027 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 325 9035
imp 6258 9036
imp 9026 9037
imp 6177 9038
all 9039
= 221 432
imp 9041 89
all 9042
imp 9043 89
imp 747 514
imp 667 9045
all 9046
* 992 5
* 5367 1
s 9049
= 9048 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 325 9057
imp 754 9058
imp 9047 9059
imp 9044 9060
all 9061
all 9062
spec 775 117 1408
spec 9063 17 9064
spec 9040 17 9065
spec 9023 5 9066
mp 743 9067 1408
mp 750 9068 1408
spec 97 17 1408
mp 9011 9069 9070
mp 1013 9071 1408
= 7 332
imp 9073 89
all 9074
imp 9075 89
* 7087 17
s 9077
= 7119 9078
imp 9079 89
all 9080
imp 9081 89
imp 9076 9082
all 9083
imp 9084 89
all 9085
imp 9086 89
= 7 505
imp 9088 89
all 9089
imp 9090 89
* 6402 1
* 6433 17
s 9093
= 9092 9094
imp 9095 89
all 9096
imp 9097 89
imp 9091 9098
all 9099
imp 9100 89
all 9101
imp 9102 89
* 132 9078
+ 9104 17
* 7087 9105
s 9106
= 7119 9107
imp 9108 89
all 9109
imp 9110 89
imp 9076 9111
all 9112
* 17 6944
+ 9114 1
spec 9101 9115 1408
* 992 1
= 9117 5
imp 9118 89
all 9119
imp 9120 89
s 7195
* 6782 9122
* 117 9122
+ 9124 5
* 6133 9125
s 9126
= 1 9107
* 7087 1
s 9129
* 132 9130
+ 9131 1
* 7087 9132
s 9133
* 7089 9130
= 9134 9135
* 6433 1
s 9137
* 5 9138
+ 9139 1
* 6433 9140
s 9141
* 6433 5
s 9143
* 9144 9138
= 9142 9145
all 9146
spec 786 6133 1408
spec 9147 117 9148
spec 9136 5 9149
refl 9127
law 9151
subst 9128 9127 9123 9150 9152
= 1 132
imp 9154 89
* 7089 9078
= 7119 9156
imp 9157 89
all 9158
imp 9159 89
* 6433 331
s 9161
= 9117 9162
imp 9163 89
all 9164
imp 9165 89
* 9162 5
= 9117 9167
imp 9168 89
all 9169
imp 9170 89
imp 9166 9171
= 7039 17
imp 9173 89
all 9174
imp 9175 89
= 7039 69
imp 9177 89
all 9178
imp 9179 89
imp 9176 9180
all 9181
* 198 256
s 9183
spec 687 9184 1408
spec 9182 6782 9185
spec 9172 9122 9186
= 7 331
imp 9188 89
all 9189
imp 9190 89
= 9092 9162
imp 9192 89
all 9193
imp 9194 89
imp 7116 9195
spec 9196 1 1408
spec 215 1 1408
spec 214 132 9198
spec 690 1 1408
spec 689 132 9200
mp 9076 9201 1408
mp 5513 9199 9202
mp 9155 9203 1408
mp 9191 9197 9204
mp 7123 9187 9205
mp 9160 1408 9206
intro 9207
* 6433 117
s 9209
* 9162 9210
= 9092 9211
imp 9212 89
all 9213
imp 9214 89
refl 1
law 9216
subst 1128 1 132 1408 9217
* 505 510
s 9219
* 9220 1
= 9221 5
imp 9222 89
all 9223
imp 9224 89
* 9122 6782
= 1 9156
* 7089 1
* 1 7089
= 9228 9229
spec 66 6782 1408
spec 9230 9122 9231
refl 9123
law 9233
subst 9227 9123 9226 9232 9234
* 5337 1
= 9236 9078
imp 9237 89
all 9238
imp 9239 89
= 9221 9210
imp 9241 89
all 9242
imp 9243 89
* 9210 5
= 9221 9245
imp 9246 89
all 9247
imp 9248 89
imp 9244 9249
* 1090 559
s 9251
* 9252 1
= 9253 17
imp 9254 89
all 9255
imp 9256 89
= 9253 69
imp 9258 89
all 9259
imp 9260 89
imp 9257 9261
all 9262
spec 687 5309 1408
spec 9263 9122 9264
spec 9250 6782 9265
* 5309 17
= 9267 9122
spec 9238 17 1408
mp 9268 9269 1408
intro 9270
mp 9240 9266 9271
subst 9225 9226 9123 9235 9272
subst 9215 132 1 9218 9273
mp 9160 1408 9274
intro 9275
mp 9155 9208 9276
intro 9277
dne 9278
subst 9121 9123 9127 9153 9279
intro 9280
gen 9281
mp 9113 9116 9282
intro 9283
mp 9103 1408 9284
intro 9285
gen 9286
mp 9004 1408 9287
intro 9288
dne 9289
mp 9087 1408 9290
intro 9291
gen 9292
mp 9007 9072 9293
intro 9294
dne 9295
mp 9001 1408 9296
intro 9297
gen 9298
mp 8921 8986 9299
intro 9300
dne 9301
intro 9302
intro 9303
gen 9304
mp 8936 8982 9305
mp 8924 8928 9306
intro 9307
intro 9308
gen 9309
gen 9310
mp 812 8917 9311
intro 9312
s 153
* 17 9314
+ 9315 5
* 117 9316
s 9317
= 9318 1
* 17 17
* 5 9320
* 1 9321
+ 1466 1576
+ 9322 9323
+ 51 9324
s 732
* 9326 9314
= 1 9327
= 9327 1
+ 51 1576
+ 51 1466
* 9330 9331
+ 51 7987
+ 51 1469
* 9333 9334
= 9335 1
+ 9322 1576
+ 9331 9337
* 5 7990
+ 9339 7987
+ 9334 9340
= 9341 1
+ 1466 9337
+ 51 9343
+ 1469 9340
+ 51 9345
= 9346 221
+ 9339 1
+ 1469 9348
+ 1469 1
+ 9339 9350
= 9349 9351
+ 8009 8
+ 8009 1
+ 5 9354
= 9353 9355
all 9356
spec 34 1466 1408
spec 9357 9322 9358
spec 9352 1576 9359
refl 9344
law 9361
subst 9347 9343 9324 9360 9362
+ 9334 1
+ 51 9350
= 9364 9365
+ 1477 1
= 9367 2966
all 9368
spec 23 51 1408
spec 9369 1466 9370
spec 9366 9337 9371
subst 9342 9344 9325 9363 9372
* 51 9331
* 1576 9331
+ 9374 9375
* 51 9334
* 7987 9334
+ 9377 9378
= 9379 1
+ 9331 9375
+ 9334 9378
= 9382 9364
= 9378 1
+ 1576 9322
+ 7987 1
+ 1 7987
= 9386 9387
spec 15 1576 1408
spec 9388 9322 9389
* 1576 1466
+ 8294 9391
* 7987 51
* 7987 1469
+ 9393 9394
= 9395 1
+ 1576 9391
+ 7987 9394
= 9398 9386
= 9394 1
* 1 9320
* 5 9401
* 5 7989
* 17 9403
= 9404 1
* 64 9320
spec 8303 9320 8304
* 59 9320
* 69 7989
* 1 7989
= 9409 9410
= 70 1466
spec 66 5 1408
spec 9412 1 9413
refl 9408
law 9415
subst 9411 59 64 9414 9416
= 1 9409
* 153 1
* 117 59
= 9419 9420
all 9421
spec 86 5 1408
spec 9422 1 9423
spec 84 9320 9424
subst 9418 9408 9402 9425 9416
subst 9405 9408 9406 9417 9426
subst 9405 9406 9322 9407 9427
* 17 1466
* 5 9429
* 117 1469
* 17 9431
= 9432 70
= 9431 1
* 1466 17
* 1469 1
* 5 676
= 9436 9437
spec 85 17 7856
spec 9438 17 9439
* 70 17
* 153 117
= 9442 1503
= 676 1503
spec 66 17 1408
spec 9444 1 9445
refl 9441
law 9447
subst 9443 70 1466 9446 9448
= 1 9442
spec 8233 1 8234
spec 9421 17 9451
subst 9450 9441 9429 9452 9448
subst 9434 9441 9435 9449 9453
subst 9434 9435 9401 9440 9454
refl 9430
law 9456
subst 9433 9429 9401 9455 9457
* 17 676
= 8321 9459
spec 9422 17 9423
spec 9460 1466 9461
subst 9400 9430 9402 9458 9462
subst 9400 9402 9322 9428 9463
refl 9397
law 9465
subst 9399 9391 9322 9464 9466
+ 1 9394
= 9395 9468
spec 53 1576 1408
refl 9392
law 9471
subst 9469 8294 1576 9470 9472
subst 9396 9397 9385 9467 9473
* 7987 221
+ 9393 8321
= 9475 9476
* 1263 8
* 1263 5
+ 9479 8227
= 9478 9480
all 9481
spec 74 1576 1408
spec 9482 51 9483
spec 9477 1466 9484
subst 9384 9392 9385 9474 9485
subst 9384 9385 9337 9390 9486
refl 9381
law 9488
subst 9383 9375 9337 9487 9489
+ 1 9378
= 9379 9491
= 9377 1
* 51 51
* 51 1466
+ 9494 9495
* 51 1469
+ 9494 9497
= 9498 1
+ 51 9495
+ 51 9497
= 9501 221
spec 56 1466 1408
refl 9500
law 9504
subst 9502 9495 1466 9503 9505
+ 1 9497
= 9498 9507
spec 56 51 1408
refl 9496
law 9510
subst 9508 9494 51 9509 9511
subst 9499 9500 9331 9506 9512
* 51 221
+ 9494 55
= 9514 9515
spec 8796 51 8797
spec 9516 1466 9517
subst 9493 9496 9331 9513 9518
refl 9376
law 9520
subst 9492 9374 9331 9519 9521
subst 9380 9381 9338 9490 9522
* 9333 1
+ 55 8321
= 9524 9525
spec 1497 1576 1498
spec 9526 9331 9527
subst 9336 9376 9338 9523 9528
subst 9336 9338 9325 9373 9529
* 9330 777
* 9333 9314
= 9532 9524
= 9314 1
+ 1466 51
= 9350 1488
spec 15 1466 1408
spec 9536 51 9537
s 1466
+ 1469 51
= 1 9540
= 9540 1
+ 1466 0
s 9543
+ 1469 0
s 9545
= 9546 198
add0 1466
law 9548
refl 9544
law 9550
subst 9547 9543 1466 9549 9551
addS 1466 0
law 9553
subst 9542 9544 9539 9552 9554
refl 9535
law 9556
subst 9541 9535 9539 9555 9557
= 9314 198
refl 777
law 9560
subst 9559 70 1466 9446 9561
subst 9534 9539 9535 9558 9562
subst 9534 9535 9331 9538 9563
refl 9531
law 9565
subst 9533 777 9331 9564 9566
* 1 9314
= 9327 9568
= 9326 1
+ 1576 51
spec 9388 51 9389
s 1576
+ 7987 51
= 1 9574
= 9574 1
+ 1576 0
s 9577
+ 7987 0
s 9579
= 9580 198
add0 1576
law 9582
refl 9578
law 9584
subst 9581 9577 1576 9583 9585
addS 1576 0
law 9587
subst 9576 9578 9573 9586 9588
refl 9571
law 9590
subst 9575 9571 9573 9589 9591
= 9326 198
spec 9444 5 9445
refl 782
law 9595
subst 9593 69 1576 9594 9596
subst 9570 9573 9571 9592 9597
subst 9570 9571 9330 9572 9598
refl 783
law 9600
subst 9569 782 9330 9599 9601
subst 9329 9531 9332 9567 9602
subst 9329 9332 9325 9530 9603
subst 9328 783 9325 9604 9601
+ 9324 51
+ 1469 7987
+ 9339 9607
+ 9608 51
= 9609 1
+ 51 9323
+ 9322 9611
+ 9339 221
+ 51 9348
= 9613 9614
* 17 8013
+ 9616 8
+ 9616 1
+ 5 9618
= 9617 9619
all 9620
spec 34 9322 1408
spec 9621 51 9622
spec 9615 9323 9623
+ 9323 51
+ 9322 9625
+ 9607 51
+ 9339 9627
= 9628 9348
= 9627 1
+ 1466 9330
+ 1469 221
= 9632 9365
spec 9357 51 9358
spec 9633 1576 9634
+ 1466 9571
+ 1469 9574
= 9637 9350
refl 9636
law 9639
subst 9638 9571 9330 9572 9640
+ 9607 1
+ 1469 9386
= 9642 9643
+ 8009 5
+ 9645 1
= 9646 9353
all 9647
spec 23 1466 1408
spec 9648 1576 9649
spec 9644 51 9650
subst 9630 9636 9631 9641 9651
subst 9630 9631 9611 9635 9652
refl 9626
law 9654
subst 9629 9625 9611 9653 9655
+ 9608 1
+ 9339 9642
= 9657 9658
+ 9616 5
+ 9660 1
= 9661 9617
all 9662
spec 23 9322 1408
spec 9663 9323 9664
spec 9659 51 9665
subst 9610 9626 9612 9656 9666
subst 9610 9612 9325 9624 9667
s 9324
= 1 9609
+ 9324 0
s 9671
+ 9608 0
s 9673
= 9674 198
add0 9324
law 9676
refl 9672
law 9678
subst 9675 9671 9324 9677 9679
addS 9324 0
law 9681
subst 9610 9672 9669 9680 9682
refl 9606
law 9684
subst 9670 9606 9669 9683 9685
= 9318 198
= 9317 1
* 1 1576
+ 9689 5
+ 1 9690
* 17 9691
* 5 7987
+ 9693 17
+ 5 9694
* 117 9695
= 9696 1
* 17 9690
+ 70 9698
* 117 9694
+ 153 9700
= 9701 1
+ 1466 9698
+ 1469 9700
= 9704 9350
= 9700 1
* 17 9689
+ 9707 69
* 117 9693
+ 9709 732
= 9710 1
+ 9322 69
+ 9339 732
= 9713 9348
refl 9712
law 9715
subst 9714 69 1576 9594 9716
+ 1 732
= 9710 9718
= 9709 1
* 17 1576
* 1 9721
* 5 8685
= 9723 59
= 8685 1
* 1576 17
spec 9460 17 9461
* 69 17
= 8691 1503
refl 9728
law 9730
subst 9729 69 1576 9594 9731
= 1 8691
* 732 1
* 117 70
= 9734 9735
spec 8233 5 8234
spec 9736 17 9737
subst 9733 9728 9721 9738 9731
subst 9725 9728 9726 9732 9739
subst 9725 9726 9321 9727 9740
refl 9722
law 9742
subst 9724 9721 9321 9741 9743
* 1466 1576
spec 9438 1576 9439
* 70 1576
* 153 7987
= 9748 7988
refl 9747
law 9750
subst 9749 70 1466 9446 9751
= 1 9748
spec 9421 1576 9451
subst 9753 9747 9707 9754 9751
subst 9720 9747 9745 9752 9755
subst 9720 9745 9722 9746 9756
subst 9720 9722 9322 9744 9757
refl 9708
law 9759
subst 9719 9707 9322 9758 9760
subst 9711 9712 9337 9717 9761
+ 9693 1
* 117 9763
+ 9709 676
= 9764 9765
spec 8200 9689 8201
spec 9766 5 9767
subst 9706 9708 9337 9762 9768
refl 9703
law 9770
subst 9705 9698 9337 9769 9771
+ 1 9700
= 9701 9773
refl 9699
law 9775
subst 9774 70 1466 9446 9776
subst 9702 9703 9343 9772 9777
spec 8200 1 8201
spec 7390 9690 9779
subst 9697 9699 9343 9778 9780
subst 9697 9343 9324 9360 9781
= 9317 676
= 9316 1
+ 9690 1
+ 9694 5
= 9786 1
+ 9689 13
+ 9693 8
+ 5 9763
= 9789 9790
* 17 1263
+ 9792 8
+ 9792 1
+ 5 9794
= 9793 9795
all 9796
spec 34 9689 1408
spec 9797 1 9798
spec 9791 5 9799
+ 9689 8
+ 9693 18
= 9802 9763
refl 9801
law 9804
subst 9803 8 13 7576 9805
+ 9694 1
+ 9693 25
= 9807 9808
+ 9792 5
+ 9810 1
= 9811 9793
all 9812
spec 23 9689 1408
spec 9813 5 9814
spec 9809 1 9815
subst 9787 9801 9788 9806 9816
subst 9787 9788 9691 9800 9817
= 9316 13
= 9315 1
* 5 9331
* 17 9334
= 9822 1
+ 5 9689
spec 1586 9689 1587
* 5 1466
+ 7374 9826
* 17 1469
+ 7377 9828
= 9829 1
+ 5 9826
+ 17 9828
= 9832 25
= 9828 1
* 64 17
spec 8303 17 8304
* 59 17
* 69 117
= 9838 1503
refl 9837
law 9840
subst 9839 59 64 9414 9841
= 1 9838
spec 84 17 9424
subst 9843 9837 9826 9844 9841
subst 9834 9837 9835 9842 9845
subst 9834 9835 9689 9836 9846
refl 9831
law 9848
subst 9833 9826 9689 9847 9849
+ 1 9828
= 9829 9851
refl 9827
law 9853
subst 9852 7374 5 7400 9854
subst 9830 9831 9824 9850 9855
spec 7407 1466 7408
subst 9823 9827 9824 9856 9857
subst 9823 9824 9690 9825 9858
= 9315 70
refl 778
law 9861
subst 9860 777 9331 9564 9862
subst 9820 9821 9690 9859 9863
refl 779
law 9865
subst 9819 778 9690 9864 9866
subst 9784 9785 9691 9818 9867
refl 780
law 9869
subst 9783 779 9691 9868 9870
subst 9688 9692 9324 9782 9871
refl 781
law 9873
subst 9687 780 9324 9872 9874
subst 9319 9669 9606 9686 9875
subst 9319 9606 9325 9668 9876
subst 9319 9325 783 9605 9877
gen 9878
gen 9879
gen 9880
mp 787 9313 9881
intro 9882
* 4393 5
* 5309 1
s 9885
= 9884 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
= 58 331
imp 9894 89
all 9895
spec 6130 198 1408
spec 480 1 1408
mp 480 9897 9898
= 118 132
imp 9900 89
all 9901
imp 9902 89
imp 911 191
imp 5971 9904
spec 8968 17 8969
spec 9905 117 9906
+ 198 5
= 9908 17
spec 792 5 1408
+ 6 17
= 9911 1
+ 51 13
+ 173 5
= 1 9914
= 9914 1
+ 2611 5
= 9917 1
+ 51 18
= 9919 221
refl 2966
law 9921
subst 9920 8 13 7576 9922
+ 2611 1
+ 51 25
= 9924 9925
spec 9369 5 9370
spec 9926 1 9927
subst 9918 2966 9913 9923 9928
= 9914 13
= 173 1
spec 1586 51 1587
= 1 2641
= 2641 1
= 2646 198
refl 1515
law 9936
subst 9935 1514 5 2155 9937
addS 5 0
law 9939
subst 9934 1515 6 9938 9940
refl 1509
law 9942
subst 9933 1509 6 9941 9943
subst 9931 1509 1477 9932 9944
refl 7
law 9946
subst 9930 6 1477 9945 9947
subst 9916 9367 9913 9929 9948
subst 9915 7 9913 9949 9947
+ 221 5
spec 9369 1 9370
spec 9368 5 9952
= 9911 42
refl 9908
law 9955
subst 9954 198 221 1528 9956
subst 9912 9951 9913 9953 9957
subst 9912 9913 7 9950 9958
subst 9912 7 17 1408 9959
mp 9909 9910 9960
intro 9961
mp 794 9907 9962
mp 9903 9963 1408
mp 6709 9899 9964
* 6280 5
s 9236
= 9966 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
* 4393 1
* 4392 4392
* 4392 9976
s 9977
= 9975 9978
imp 9979 89
all 9980
= 221 4392
imp 9982 89
all 9983
imp 9984 89
spec 730 755 1408
= 221 337
imp 9987 89
all 9988
imp 9989 89
imp 667 9990
imp 6890 9991
spec 674 173 1408
spec 9992 331 9993
mp 6886 9994 6921
mp 6177 9995 1408
mp 9985 9986 9996
* 332 510
s 9998
* 9999 5
s 9221
= 10000 10001
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
* 329 17
* 329 6279
* 10009 10010
+ 10011 5
* 6280 10012
= 10013 9967
imp 10014 89
all 10015
imp 10016 89
* 352 4392
* 1378 10018
+ 10019 1
spec 10006 10020 1408
* 4393 10020
* 5309 10019
s 10023
= 10022 10024
spec 10015 10019 1408
= 10013 1
* 4393 10019
+ 10028 9975
* 6280 10011
+ 10030 9966
= 10031 1
+ 10028 9978
* 6279 6279
* 6279 10034
s 10035
+ 10030 10036
= 10037 1
* 864 10019
s 10039
+ 10028 10040
* 5222 10011
s 10042
+ 10030 10043
= 10044 1
+ 4393 864
* 10046 10019
s 10047
+ 6280 5222
* 10049 10011
s 10050
* 1 10011
s 10052
= 10051 10053
= 1 5337
= 5337 1
+ 352 173
* 10057 256
s 10058
+ 329 352
* 10060 432
s 10061
= 10062 1
+ 4392 864
s 10064
= 1 10049
+ 6280 1
+ 6279 1
s 10068
= 10067 10069
spec 11 4392 1408
spec 10070 864 10071
refl 10046
law 10073
subst 10066 10046 10065 10072 10074
= 10062 198
* 10060 1
+ 340 357
= 10077 10078
+ 332 5
* 10080 1
* 332 1
+ 10082 59
= 10081 10083
all 10084
spec 80 352 1408
spec 10085 173 10086
spec 10079 256 10087
refl 10059
law 10089
subst 10076 10058 10064 10088 10090
subst 10063 10065 10046 10075 10091
* 1 432
s 10093
= 5337 10094
+ 352 17
s 10096
= 1 10060
addS 352 17
law 10099
refl 10057
law 10101
subst 10098 10057 10097 10100 10102
= 332 198
+ 329 117
= 1 10105
refl 10096
law 10107
subst 10106 10096 132 1408 10108
refl 329
law 10110
subst 10104 132 10096 10109 10111
subst 7545 10097 10057 10103 10112
refl 5309
law 10114
subst 10095 329 10057 10113 10115
subst 10056 10059 10046 10092 10116
subst 10055 5309 10046 10117 10115
refl 10048
law 10119
subst 10054 10046 5309 10118 10120
+ 10028 10039
s 10122
+ 10030 10042
s 10124
= 10125 198
= 1 10050
* 10049 1
* 6280 1
* 5222 1
+ 10129 10130
= 10128 10131
+ 9999 5
* 10133 1
* 9999 1
+ 10135 59
= 10134 10136
all 10137
spec 80 4393 1408
spec 10138 864 10139
spec 10132 10019 10140
refl 10047
law 10142
subst 10127 10047 10122 10141 10143
refl 10123
law 10145
subst 10126 10122 10047 10144 10146
addS 10028 10039
law 10148
subst 10045 10123 10048 10147 10149
subst 10045 10048 10024 10121 10150
+ 10030 198
= 10037 10152
= 1 10042
= 10042 1
* 173 1378
* 256 10018
* 10156 10157
* 432 10010
* 1 10159
= 10160 10035
* 352 10009
= 1 10162
= 10162 1
* 173 5
* 352 10165
* 352 17
* 329 10167
= 10168 340
refl 10166
law 10170
subst 10169 10165 256 1408 10171
+ 9693 1469
+ 1576 10173
+ 5 10174
= 1 10168
= 10168 1
+ 5 1576
* 2613 10178
* 2668 7992
= 10180 1
+ 10178 10173
+ 7992 1
+ 17 9386
= 10183 10184
spec 7281 1576 7282
spec 10185 10173 10186
* 51 10178
* 117 10178
+ 10188 10189
* 51 7992
* 132 7992
+ 10191 10192
= 10193 1
+ 10178 10189
+ 7992 10192
= 10196 10183
= 10192 1
+ 1469 9693
+ 1 8009
= 9354 10200
spec 15 1469 1408
spec 10201 9693 10202
* 117 1576
+ 153 10204
* 132 7987
+ 151 10206
= 10207 1
+ 1469 10204
+ 8009 10206
= 10210 9354
= 10206 1
* 5 732
* 17 7981
= 10214 70
refl 10213
law 10216
subst 10215 732 7987 8391 10217
* 1469 17
* 8009 1
* 17 3179
= 10220 10221
spec 9422 117 9423
spec 10222 17 10223
* 153 17
* 151 117
= 10226 1503
refl 10225
law 10228
subst 10227 153 1469 8726 10229
= 1 10226
* 151 1
* 132 70
= 10232 10233
spec 8701 5 8702
spec 10234 17 10235
subst 10231 10225 10204 10236 10229
subst 10212 10225 10219 10230 10237
subst 10212 10219 10213 10224 10238
subst 10212 10213 9693 10218 10239
refl 10209
law 10241
subst 10211 10204 9693 10240 10242
+ 1 10206
= 10207 10244
refl 10205
law 10246
subst 10245 153 1469 8726 10247
subst 10208 10209 10199 10243 10248
* 132 25
+ 151 3179
= 10250 10251
* 331 8
+ 3350 3187
= 10253 10254
all 10255
spec 74 117 1408
spec 10256 5 10257
spec 10252 1576 10258
subst 10198 10205 10199 10249 10259
subst 10198 10199 10173 10203 10260
refl 10195
law 10262
subst 10197 10189 10173 10261 10263
+ 1 10192
= 10193 10265
= 10191 1
* 51 1576
+ 222 10268
+ 1484 8772
= 10270 1
+ 5 10268
+ 17 8772
= 10273 25
spec 56 1576 1408
refl 10272
law 10276
subst 10274 10268 1576 10275 10277
+ 1 8772
= 10270 10279
refl 10269
law 10281
subst 10280 222 5 1593 10282
subst 10271 10272 10178 10278 10283
spec 8792 1576 8798
subst 10267 10269 10178 10284 10285
refl 10190
law 10287
subst 10266 10188 10178 10286 10288
subst 10194 10195 10182 10264 10289
spec 8888 10178 8889
subst 10181 10190 10182 10290 10291
subst 10181 10182 10175 10187 10292
* 2613 10165
* 2668 10167
= 10295 8886
= 10167 1
* 2611 5
* 2613 17
= 10299 1
+ 222 69
+ 1484 732
= 10302 1
+ 5 69
+ 17 732
= 10305 25
refl 10304
law 10307
subst 10306 69 1576 9594 10308
= 10302 9718
refl 10301
law 10311
subst 10310 222 5 1593 10312
subst 10303 10304 10178 10309 10313
= 8867 8870
spec 1497 17 1498
spec 10315 5 10316
subst 10300 10301 10178 10314 10317
= 10167 1466
refl 10165
law 10320
subst 10319 173 2611 2658 10321
subst 10297 10298 10178 10318 10322
refl 10294
law 10324
subst 10296 10165 10178 10323 10325
* 1 10167
= 10168 10327
subst 10328 352 2613 8363 10171
subst 10177 10294 10179 10326 10329
subst 10177 10179 10175 10293 10330
subst 10176 10166 10175 10331 10171
+ 5 1469
* 2611 10333
+ 17 8009
* 2613 10335
= 10336 1
+ 1576 9693
+ 10333 10338
+ 7987 9792
+ 10335 10340
= 10341 1
+ 1469 10338
+ 5 10343
+ 8009 10340
+ 17 10345
= 10346 25
= 10345 1
+ 1576 10199
+ 8009 9792
+ 7987 10350
= 10351 9386
refl 10349
law 10353
subst 10352 10199 10173 10203 10354
+ 8009 9386
+ 7987 9354
= 10356 10357
+ 1266 8
+ 1266 1
+ 5 10360
= 10359 10361
all 10362
spec 34 1469 1408
spec 10363 1576 10364
spec 10358 9693 10365
subst 10348 10349 10174 10355 10366
refl 10344
law 10368
subst 10347 10343 10174 10367 10369
+ 10335 1
+ 17 9354
= 10371 10372
spec 7281 1469 7282
spec 10373 10338 10374
subst 10342 10344 10175 10370 10375
* 51 10333
* 17 10333
+ 10377 10378
* 51 10335
* 117 10335
+ 10380 10381
= 10382 1
+ 10333 10378
+ 10335 10381
= 10385 10371
= 10381 1
+ 69 9828
* 117 8009
+ 732 10389
= 10390 1
+ 1576 9828
+ 7987 10389
= 10393 9386
= 10389 1
* 1576 117
spec 9460 117 9461
* 732 132
= 10398 7851
refl 9838
law 10400
subst 10399 69 1576 9594 10401
= 1 10398
spec 9736 117 9737
subst 10403 9838 9828 10404 10401
subst 10395 9838 10396 10402 10405
subst 10395 10396 9693 10397 10406
refl 10392
law 10408
subst 10394 9828 9693 10407 10409
+ 1 10389
= 10390 10411
refl 10388
law 10413
subst 10412 69 1576 9594 10414
subst 10391 10392 10338 10410 10415
* 117 25
+ 732 676
= 10417 10418
spec 8200 5 8201
spec 10419 1469 10420
subst 10387 10388 10338 10416 10421
refl 10384
law 10423
subst 10386 10378 10338 10422 10424
+ 1 10381
= 10382 10426
= 10380 1
+ 222 9497
* 51 8009
+ 1484 10430
= 10431 1
+ 5 9497
+ 17 10430
= 10434 25
spec 56 1469 1408
refl 10433
law 10437
subst 10435 9497 1469 10436 10438
+ 1 10430
= 10431 10440
refl 10429
law 10442
subst 10441 222 5 1593 10443
subst 10432 10433 10333 10439 10444
spec 8792 1469 8798
subst 10428 10429 10333 10445 10446
refl 10379
law 10448
subst 10427 10377 10333 10447 10449
subst 10383 10384 10339 10425 10450
spec 10315 10333 10316
subst 10337 10379 10339 10451 10452
subst 10337 10339 10175 10376 10453
* 2611 1378
* 2613 10009
= 10456 8867
= 10009 1
* 2613 5
* 2668 17
= 10460 1
+ 222 153
+ 1484 151
= 10463 1
+ 5 153
+ 17 151
= 10466 25
refl 10465
law 10468
subst 10467 153 1469 8726 10469
+ 1 151
= 10463 10471
refl 10462
law 10473
subst 10472 222 5 1593 10474
subst 10464 10465 10333 10470 10475
spec 8888 5 8889
subst 10461 10462 10333 10476 10477
= 10009 1466
refl 1378
law 10480
subst 10479 352 2613 8363 10481
subst 10458 10459 10333 10478 10482
refl 10455
law 10484
subst 10457 1378 10333 10483 10485
* 1 10009
= 10162 10487
refl 10156
law 10489
subst 10488 173 2611 2658 10490
subst 10164 10455 10334 10486 10491
subst 10164 10334 10175 10454 10492
subst 10164 10175 10166 10332 10493
subst 10164 10166 4392 10172 10494
subst 10163 10156 4392 10495 10490
* 6279 1
= 10497 10035
= 1 10159
= 10159 1
* 256 352
* 10501 4392
* 432 329
* 10503 6279
* 1 6279
= 10504 10505
= 3529 10093
spec 66 256 1408
spec 10507 352 10508
refl 10502
law 10510
subst 10506 10501 4392 10509 10511
= 1 10504
* 10503 1
* 432 340
= 10514 10515
* 510 5
* 10517 1
* 510 59
= 10518 10519
all 10520
spec 86 256 1408
spec 10521 352 10522
spec 10516 4392 10523
subst 10513 10502 10157 10524 10511
subst 10500 10502 9976 10512 10525
refl 10157
law 10527
subst 10499 10157 9976 10526 10528
refl 9977
law 10530
subst 10498 9976 10157 10529 10531
subst 10161 4392 10156 10496 10532
* 10009 1
* 5222 10534
* 10162 3529
= 10535 10536
* 5268 59
* 510 1
* 337 10539
= 10538 10540
all 10541
* 332 17
* 10543 59
* 576 70
= 10544 10545
all 10546
all 10547
spec 738 173 1408
spec 10548 256 10549
spec 10542 1378 10550
spec 10537 10018 10551
subst 10155 10158 9977 10533 10552
refl 10039
law 10554
subst 10154 10039 9977 10553 10555
refl 10033
law 10557
subst 10153 9977 10039 10556 10558
subst 10038 10041 10024 10151 10559
+ 10030 1
= 10031 10561
refl 10029
law 10563
subst 10562 9975 9978 1408 10564
subst 10032 10033 10024 10560 10565
+ 10011 1
* 6280 10567
+ 10030 10129
= 10568 10569
* 9999 8
+ 10000 10135
= 10571 10572
all 10573
spec 74 4393 1408
spec 10574 10019 10575
spec 10570 1 10576
subst 10027 10029 10024 10566 10577
mp 10025 10026 10578
intro 10579
mp 10017 10021 10580
intro 10581
mp 10008 1408 10582
intro 10583
gen 10584
mp 9981 9997 10585
intro 10586
dne 10587
mp 9974 1408 10588
intro 10589
gen 10590
mp 9896 9965 10591
intro 10592
dne 10593
mp 9893 1408 10594
intro 10595
gen 10596
mp 324 1408 10597
intro 10598
dne 10599
intro 10600
intro 10601
intro 10602
intro 10603
gen 10604
gen 10605
gen 10606
gen 10607
mp 776 9883 10608
intro 10609
* 7981 69
= 10611 1
* 117 83
* 117 69
* 132 10614
= 10615 1
* 117 8302
* 151 153
= 1 10618
spec 10234 70 10235
refl 734
law 10621
subst 10619 734 10617 10620 10622
= 10615 3179
= 10614 1
* 17 153
= 1 10626
= 10626 1
= 10626 70
refl 8302
law 10630
subst 10629 70 1466 9446 10631
subst 10628 9826 9689 9847 10632
subst 10627 8302 9689 10633 10631
* 17 64
= 10204 1
* 1 69
= 10213 59
refl 10637
law 10639
subst 10638 69 1576 9594 10640
* 1466 5
spec 9438 5 9439
* 70 5
= 10225 1466
refl 10644
law 10646
subst 10645 70 1466 9446 10647
= 1 10225
spec 9421 5 9451
subst 10649 10644 10635 10650 10647
subst 10636 10644 10642 10648 10651
subst 10636 10642 10637 10643 10652
subst 10636 10637 9689 10641 10653
= 10614 676
refl 83
law 10656
subst 10655 59 64 9414 10657
subst 10625 10635 9689 10654 10658
subst 10625 9689 8302 10634 10659
refl 10613
law 10661
subst 10624 83 8302 10660 10662
subst 10616 10617 734 10623 10663
spec 8700 59 8703
subst 10612 10613 734 10664 10665
gen 10666
gen 10667
gen 10668
gen 10669
mp 739 10610 10670
intro 10671
spec 721 1 1408
mp 667 10673 1408
* 173 1
* 17 9320
s 10676
= 10675 10677
imp 10678 89
all 10679
imp 10680 89
s 59
* 6 10682
= 10683 725
spec 10679 10682 1408
s 64
* 198 10686
* 1 1
* 1 10688
s 10689
= 10687 10690
subst 2304 5 198 1408 2573
* 6 5
s 10693
* 269 10694
= 10695 1
+ 10688 10689
+ 10688 10697
+ 10688 10698
+ 1 10699
+ 1 10700
+ 1 10701
+ 51 10702
+ 51 10703
* 198 198
* 198 10705
s 10706
* 6 6
* 6 10708
s 10709
= 1 10710
= 10710 1
+ 10703 51
+ 723 724
+ 723 10714
+ 723 10715
+ 5 10716
+ 5 10717
+ 5 10718
+ 51 10719
+ 10720 51
= 10721 1
+ 10702 51
+ 51 10723
+ 10719 51
+ 51 10725
= 10726 221
= 10725 1
+ 51 10701
+ 1 10729
spec 2967 10701 2969
+ 10701 51
+ 1 10732
+ 10718 51
+ 5 10734
= 10735 8
= 10734 1
+ 51 10700
+ 1 10738
spec 2967 10700 2969
+ 10700 51
+ 1 10741
+ 10717 51
+ 5 10743
= 10744 8
= 10743 1
+ 51 10699
+ 1 10747
spec 2967 10699 2969
+ 10699 51
+ 1 10750
+ 10716 51
+ 5 10752
= 10753 8
= 10752 1
+ 51 10698
+ 10688 10756
+ 723 221
+ 723 1
+ 51 10759
= 10758 10760
+ 9320 8
+ 9320 1
+ 5 10763
= 10762 10764
all 10765
spec 34 10688 1408
spec 10766 51 10767
spec 10761 10698 10768
+ 10698 51
+ 10688 10770
+ 10715 51
+ 723 10772
= 10773 10759
= 10772 1
+ 51 10697
+ 10688 10776
spec 10761 10697 10768
+ 10697 51
+ 10688 10779
+ 10714 51
+ 723 10781
= 10782 10759
= 10781 1
+ 51 10689
+ 10688 10785
spec 10761 10689 10768
+ 10689 51
+ 10688 10788
+ 724 51
+ 723 10790
= 10791 10759
+ 724 1
+ 1 724
= 10793 10794
spec 15 10689 1408
spec 10795 51 10796
refl 10789
law 10798
subst 10792 10788 10785 10797 10799
+ 10714 1
+ 723 10793
= 10801 10802
+ 9320 5
+ 10804 1
= 10805 10762
all 10806
spec 23 10688 1408
spec 10807 10689 10808
spec 10803 51 10809
subst 10784 10789 10786 10800 10810
subst 10784 10786 10776 10787 10811
refl 10780
law 10813
subst 10783 10779 10776 10812 10814
+ 10715 1
+ 723 10801
= 10816 10817
spec 10807 10697 10808
spec 10818 51 10819
subst 10775 10780 10777 10815 10820
subst 10775 10777 10756 10778 10821
refl 10771
law 10823
subst 10774 10770 10756 10822 10824
+ 10716 1
+ 723 10816
= 10826 10827
spec 10807 10698 10808
spec 10828 51 10829
subst 10755 10771 10757 10825 10830
subst 10755 10757 10747 10769 10831
refl 10751
law 10833
subst 10754 10750 10747 10832 10834
+ 10717 1
+ 5 10826
= 10836 10837
spec 22 10699 2980
spec 10838 51 10839
subst 10746 10751 10748 10835 10840
subst 10746 10748 10738 10749 10841
refl 10742
law 10843
subst 10745 10741 10738 10842 10844
+ 10718 1
+ 5 10836
= 10846 10847
spec 22 10700 2980
spec 10848 51 10849
subst 10737 10742 10739 10845 10850
subst 10737 10739 10729 10740 10851
refl 10733
law 10853
subst 10736 10732 10729 10852 10854
+ 10719 1
+ 5 10846
= 10856 10857
spec 22 10701 2980
spec 10858 51 10859
subst 10728 10733 10730 10855 10860
subst 10728 10730 10703 10731 10861
refl 10724
law 10863
subst 10727 10723 10703 10862 10864
+ 10720 1
+ 51 10856
= 10866 10867
spec 9369 10702 9370
spec 10868 51 10869
subst 10722 10724 10704 10865 10870
s 10703
= 1 10721
+ 10703 0
s 10874
+ 10720 0
s 10876
= 10877 198
add0 10703
law 10879
refl 10875
law 10881
subst 10878 10874 10703 10880 10882
addS 10703 0
law 10884
subst 10722 10875 10872 10883 10885
refl 10713
law 10887
subst 10873 10713 10872 10886 10888
= 10710 198
= 10709 1
+ 1 10688
+ 1 10892
+ 51 10893
* 221 10894
+ 5 723
+ 5 10896
+ 51 10897
* 1477 10898
= 10899 1
+ 1 10698
+ 10894 10901
+ 5 10715
+ 10898 10903
= 10904 1
+ 10893 10901
+ 51 10906
+ 10897 10903
+ 51 10908
= 10909 221
= 10908 1
+ 10892 10901
+ 1 10912
+ 10896 10903
+ 5 10914
= 10915 8
= 10914 1
+ 10688 10901
+ 1 10918
+ 723 10903
+ 5 10920
= 10921 8
+ 723 8
+ 5 10759
= 10923 10924
spec 10766 1 10767
spec 10925 10698 10926
refl 10919
law 10928
subst 10922 10918 10700 10927 10929
+ 10896 1
= 10931 10924
spec 22 10688 2980
spec 10932 10901 10933
subst 10917 10919 10701 10930 10934
refl 10913
law 10936
subst 10916 10912 10701 10935 10937
+ 10897 1
+ 5 10931
= 10939 10940
spec 22 10892 2980
spec 10941 10901 10942
subst 10911 10913 10702 10938 10943
refl 10907
law 10945
subst 10910 10906 10702 10944 10946
+ 10898 1
+ 51 10939
= 10948 10949
spec 9369 10893 9370
spec 10950 10901 10951
subst 10905 10907 10703 10947 10952
* 51 10894
* 1 10894
+ 10954 10955
* 51 10898
* 5 10898
+ 10957 10958
= 10959 1
+ 10894 10955
+ 10898 10958
= 10962 10948
= 10958 1
* 1 10893
+ 52 10965
* 5 10897
+ 7374 10967
= 10968 1
+ 1 10965
+ 5 10967
= 10971 8
= 10967 1
* 1 10892
+ 10688 10974
* 5 10896
+ 723 10976
= 10977 10759
* 5 8
+ 723 59
= 10979 10980
spec 73 1 7428
spec 10981 10688 10982
refl 10975
law 10984
subst 10978 10974 10697 10983 10985
spec 10981 10892 10982
subst 10973 10975 10698 10986 10987
refl 10970
law 10989
subst 10972 10965 10698 10988 10990
+ 1 10967
= 10968 10992
refl 10966
law 10994
subst 10993 52 1 7436 10995
subst 10969 10970 10901 10991 10996
spec 7443 10893 7444
subst 10964 10966 10901 10997 10998
refl 10961
law 11000
subst 10963 10955 10901 10999 11001
+ 1 10958
= 10959 11003
= 10957 1
* 51 10893
+ 9494 11006
* 51 10897
+ 9494 11008
= 11009 1
+ 51 11006
+ 51 11008
= 11012 221
= 11008 1
* 51 10892
+ 55 11015
* 51 10896
+ 222 11017
= 11018 1
+ 1 11015
+ 5 11017
= 11021 8
= 11017 1
* 51 10688
+ 55 11024
* 51 723
+ 222 11026
= 11027 1
+ 1 11024
+ 5 11026
= 11030 8
spec 56 10688 1408
refl 11029
law 11033
subst 11031 11024 10688 11032 11034
+ 1 11026
= 11027 11036
refl 11025
law 11038
subst 11037 55 1 7916 11039
subst 11028 11029 10892 11035 11040
spec 8796 1 8797
spec 8795 10688 11042
subst 11023 11025 10892 11041 11043
refl 11020
law 11045
subst 11022 11015 10892 11044 11046
+ 1 11017
= 11018 11048
refl 11016
law 11050
subst 11049 55 1 7916 11051
subst 11019 11020 10893 11047 11052
spec 8795 10892 11042
subst 11014 11016 10893 11053 11054
refl 11011
law 11056
subst 11013 11006 10893 11055 11057
+ 1 11008
= 11009 11059
refl 11007
law 11061
subst 11060 9494 51 9509 11062
subst 11010 11011 10894 11058 11063
spec 9516 10893 9517
subst 11005 11007 10894 11064 11065
refl 10956
law 11067
subst 11004 10954 10894 11066 11068
subst 10960 10961 10902 11002 11069
spec 1496 10894 1499
subst 10900 10956 10902 11070 11071
subst 10900 10902 10703 10953 11072
* 221 10705
* 1477 10708
= 11075 1494
= 10708 1
* 221 221
* 1477 1477
= 11079 1
+ 221 10892
spec 9368 10892 9952
* 1 221
+ 9514 11083
* 51 1477
* 5 1477
+ 11085 11086
= 11087 1
+ 221 11083
+ 1477 11086
= 11090 9367
= 11086 1
+ 52 10688
+ 7374 723
+ 1 723
= 11094 11095
refl 11093
law 11097
subst 11096 52 1 7436 11098
spec 7443 1 7444
subst 11092 11093 10892 11099 11100
refl 11089
law 11102
subst 11091 11083 10892 11101 11103
+ 1 11086
= 11087 11105
= 11085 1
+ 9494 222
= 11108 1
+ 51 55
+ 51 222
= 11111 221
refl 11110
law 11113
subst 11112 55 1 7916 11114
+ 1 222
= 11108 11116
refl 9515
law 11118
subst 11117 9494 51 9509 11119
subst 11109 11110 221 11115 11120
spec 9516 1 9517
subst 11107 9515 221 11121 11122
refl 11084
law 11124
subst 11106 9514 221 11123 11125
subst 11088 11089 11081 11104 11126
spec 1496 221 1499
subst 11080 11084 11081 11127 11128
subst 11080 11081 10894 11082 11129
* 221 198
* 1477 6
= 11132 1494
refl 11131
law 11134
subst 11133 198 221 1528 11135
* 1 6
= 10708 11137
refl 10705
law 11139
subst 11138 198 221 1528 11140
subst 11077 11131 11078 11136 11141
subst 11077 11078 10894 11130 11142
refl 11074
law 11144
subst 11076 10705 10894 11143 11145
* 1 10708
= 10709 11147
refl 10706
law 11149
subst 11148 198 221 1528 11150
subst 10891 11074 10895 11146 11151
subst 10891 10895 10703 11073 11152
refl 10707
law 11154
subst 10890 10706 10703 11153 11155
subst 10712 10872 10713 10889 11156
subst 10712 10713 10704 10871 11157
subst 10711 10707 10704 11158 11155
+ 51 221
+ 51 10892
* 11160 11161
+ 51 1477
+ 51 10896
* 11163 11164
= 11165 1
+ 1 10901
+ 51 11167
+ 11161 11168
+ 5 10903
+ 51 11170
+ 11164 11171
= 11172 1
+ 10892 11168
+ 51 11174
+ 10896 11171
+ 51 11176
= 11177 221
= 11176 1
+ 10688 11168
+ 1 11180
+ 723 11171
+ 5 11182
= 11183 8
= 11182 1
+ 10688 11167
+ 51 11186
+ 723 11170
+ 51 11188
= 11189 221
= 11188 1
spec 10925 10901 10926
subst 11191 10919 10701 10930 11192
refl 11187
law 11194
subst 11190 11186 10701 11193 11195
spec 10761 11167 10768
subst 11185 11187 10729 11196 11197
refl 11181
law 11199
subst 11184 11180 10729 11198 11200
spec 10932 11168 10933
subst 11179 11181 10730 11201 11202
subst 11179 10730 10703 10731 11203
refl 11175
law 11205
subst 11178 11174 10703 11204 11206
+ 11164 1
+ 51 10931
= 11208 11209
spec 9369 10892 9370
spec 11210 11168 11211
subst 11173 11175 10704 11207 11212
* 51 11161
* 221 11161
+ 11214 11215
* 51 11164
* 1477 11164
+ 11217 11218
= 11219 1
+ 11161 11215
+ 11164 11218
= 11222 11208
= 11218 1
+ 1 10697
+ 11161 11225
+ 5 10714
+ 11164 11227
= 11228 1
+ 10892 11225
+ 51 11230
+ 10896 11227
+ 51 11232
= 11233 221
= 11232 1
+ 10688 11225
+ 1 11236
+ 723 11227
+ 5 11238
= 11239 8
spec 10925 10697 10926
refl 11237
law 11242
subst 11240 11236 10901 11241 11243
spec 10932 11225 10933
subst 11235 11237 11167 11244 11245
refl 11231
law 11247
subst 11234 11230 11167 11246 11248
spec 11210 11225 11211
subst 11229 11231 11168 11249 11250
* 1 11161
+ 11214 11252
* 5 11164
+ 11217 11254
= 11255 1
+ 11161 11252
+ 11164 11254
= 11258 11208
= 11254 1
+ 52 10974
+ 7374 10976
= 11262 1
+ 1 10974
+ 5 10976
= 11265 8
refl 11264
law 11267
subst 11266 10974 10697 10983 11268
+ 1 10976
= 11262 11270
refl 11261
law 11272
subst 11271 52 1 7436 11273
subst 11263 11264 11225 11269 11274
spec 7443 10892 7444
subst 11260 11261 11225 11275 11276
refl 11257
law 11278
subst 11259 11252 11225 11277 11279
+ 1 11254
= 11255 11281
= 11217 1
+ 9494 11015
+ 9494 11017
= 11285 1
+ 51 11015
+ 51 11017
= 11288 221
refl 11287
law 11290
subst 11289 11015 10892 11044 11291
= 11285 11048
refl 11284
law 11294
subst 11293 9494 51 9509 11295
subst 11286 11287 11161 11292 11296
spec 9516 10892 9517
subst 11283 11284 11161 11297 11298
refl 11253
law 11300
subst 11282 11214 11161 11299 11301
subst 11256 11257 11226 11280 11302
spec 1496 11161 1499
subst 11224 11253 11226 11303 11304
subst 11224 11226 11168 11251 11305
refl 11221
law 11307
subst 11223 11215 11168 11306 11308
+ 1 11218
= 11219 11310
refl 11216
law 11312
subst 11311 11214 11161 11299 11313
subst 11220 11221 11169 11309 11314
* 11163 1
+ 55 1494
= 11316 11317
spec 1497 221 1498
spec 11318 11161 11319
subst 11166 11216 11169 11315 11320
subst 11166 11169 10704 11213 11321
* 198 1
s 11323
* 11160 11324
* 11163 10694
= 11326 11316
= 10694 1
+ 10892 51
+ 10896 51
= 11330 1
+ 51 10688
+ 1 11332
spec 2967 10688 2969
+ 10688 51
+ 1 11335
+ 723 51
+ 5 11337
= 11338 8
= 10759 11095
spec 15 10688 1408
spec 11340 51 11341
refl 11336
law 11343
subst 11339 11335 11332 11342 11344
spec 10932 51 10933
subst 11331 11336 11333 11345 11346
subst 11331 11333 11161 11334 11347
s 10892
= 1 11330
+ 10892 0
s 11351
+ 10896 0
s 11353
= 11354 198
add0 10892
law 11356
refl 11352
law 11358
subst 11355 11351 10892 11357 11359
addS 10892 0
law 11361
subst 11331 11352 11349 11360 11362
refl 11329
law 11364
subst 11350 11329 11349 11363 11365
= 10694 198
= 10693 1
* 221 1
* 1477 5
= 11370 1
+ 55 10688
+ 222 723
= 11373 11095
refl 11372
law 11375
subst 11374 55 1 7916 11376
spec 1496 1 1499
subst 11371 11372 10892 11377 11378
= 10693 64
refl 11323
law 11381
subst 11380 198 221 1528 11382
subst 11368 11369 10892 11379 11383
refl 11324
law 11385
subst 11367 11323 10892 11384 11386
subst 11328 11349 11329 11366 11387
subst 11328 11329 11161 11348 11388
refl 11325
law 11390
subst 11327 11324 11161 11389 11391
* 1 10694
= 10695 11393
s 198
= 269 1
+ 221 51
+ 1477 51
= 11398 1
+ 51 1506
+ 51 1509
= 11401 221
refl 11400
law 11403
subst 11402 1506 221 1508 11404
spec 9368 51 9952
subst 11399 11400 11160 11405 11406
s 221
= 1 11398
+ 221 0
s 11410
+ 1477 0
s 11412
= 11413 198
add0 221
law 11415
refl 11411
law 11417
subst 11414 11410 221 11416 11418
addS 221 0
law 11420
subst 11399 11411 11408 11419 11421
refl 11397
law 11423
subst 11409 11397 11408 11422 11424
= 269 198
refl 11395
law 11427
subst 11426 198 221 1528 11428
subst 11396 11408 11397 11425 11429
subst 11396 11397 11160 11407 11430
* 11395 11324
refl 11432
law 11433
subst 11394 11395 11160 11431 11434
subst 10696 11325 11162 11392 11435
subst 10696 11162 10704 11322 11436
subst 10696 10704 10707 11159 11437
subst 10691 198 5 10692 11438
mp 10684 10685 11439
intro 11440
mp 10681 1408 11441
intro 11442
gen 11443
mp 201 10674 11444
intro 11445
dne 11446
intro 11447
gen 11448
mp 731 10672 11449
intro 11450
spec 203 1 1408
imp 2040 89
imp 667 11453
spec 194 0 1408
spec 11454 1 11455
mp 667 11456 1408
subst 1128 1 0 1408 9217
mp 2040 11457 11458
intro 11459
mp 197 11452 11460
intro 11461
gen 11462
mp 722 11451 11463
intro 11464
= 8 352
imp 11466 89
all 11467
imp 11468 89
imp 11469 706
imp 667 11470
all 11471
imp 11472 710
imp 11473 89
imp 11474 89
imp 667 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 718 11480
all 11481
imp 1155 706
imp 667 11483
all 11484
imp 11485 205
imp 11486 89
imp 11487 89
imp 667 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
ind 718
= 59 173
imp 11495 89
all 11496
imp 11497 89
imp 1155 11498
imp 667 11499
all 11500
imp 107 89
imp 11501 11502
imp 11503 89
imp 11504 89
imp 480 11505
imp 11506 89
spec 11491 198 1408
mp 480 1408 9898
= 221 0
imp 11510 89
all 11511
imp 11512 89
spec 186 0 1408
imp 113 667
imp 663 11515
all 11516
spec 130 51 1408
spec 11517 1 11518
spec 11516 0 11519
mp 667 11520 1408
mp 1155 11521 1408
mp 11513 11514 11522
intro 11523
dne 11524
intro 11525
intro 11526
gen 11527
mp 11501 1408 11528
mp 107 11529 6655
intro 11530
mp 11504 11509 11531
intro 11532
mp 11507 11508 11533
intro 11534
mp 11493 11494 11535
= 8 329
imp 11537 89
all 11538
imp 11539 89
imp 11540 706
imp 667 11541
all 11542
imp 911 89
imp 11543 11544
imp 11545 89
imp 11546 89
imp 667 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
* 5 173
= 221 11553
imp 11554 89
all 11555
imp 11556 89
* 17 352
= 59 11558
imp 11559 89
all 11560
imp 11561 89
imp 11469 11562
imp 667 11563
all 11564
= 118 11553
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11565 11570
imp 11571 89
imp 11572 89
imp 11557 11573
imp 11574 89
spec 11550 11137 1408
= 221 173
imp 11577 89
all 11578
imp 11579 89
spec 674 1 1408
spec 673 6 11581
mp 667 11582 1408
spec 480 5 1408
mp 11580 11583 11584
mp 11557 1408 11585
= 1 173
imp 11587 89
= 70 117
imp 11589 89
all 11590
imp 11591 89
= 70 153
imp 11593 89
all 11594
imp 11595 89
imp 11592 11596
spec 687 1 1408
spec 686 5 11598
spec 11597 173 11599
imp 747 264
imp 667 11601
spec 11602 1 1408
mp 667 11603 1408
spec 689 17 9200
spec 214 173 9198
mp 11469 11606 1408
mp 11588 11607 1408
mp 369 11605 11608
mp 702 11604 11609
mp 706 11600 11610
mp 11562 1408 11611
intro 11612
= 64 11553
spec 11560 5 1408
= 1466 11558
subst 1128 1 173 1408 9217
* 1 352
= 357 11618
spec 66 173 1408
spec 11619 5 11620
subst 11616 173 1 11617 11621
mp 11614 11615 11622
intro 11623
mp 11562 1408 11624
intro 11625
mp 11588 11613 11626
intro 11627
dne 11628
intro 11629
intro 11630
gen 11631
mp 11565 1408 11632
= 8 11553
imp 11634 89
all 11635
imp 11636 89
spec 5777 1 5778
spec 6833 11137 11638
mp 126 11639 1408
spec 697 1 1408
spec 696 6 11641
mp 11580 11642 11584
mp 11637 11640 11643
mp 11569 11633 11644
intro 11645
mp 11572 11586 11646
intro 11647
mp 11575 11576 11648
intro 11649
intro 11650
mp 126 1408 1408
intro 11652
intro 11653
mp 711 1408 11654
intro 11655
dne 11656
mp 126 11651 11657
intro 11658
mp 709 1408 1408
intro 11660
intro 11661
mp 711 1408 11662
intro 11663
dne 11664
mp 709 11659 11665
intro 11666
mp 712 1408 1408
intro 11668
intro 11669
mp 714 1408 11670
intro 11671
dne 11672
mp 712 11667 11673
intro 11674
mp 714 1408 5949
intro 11676
dne 11677
mp 667 11675 11678
intro 11679
mp 715 11680 1408
mp 11552 1408 11681
intro 11682
gen 11683
mp 717 1408 11684
intro 11685
dne 11686
intro 11687
gen 11688
mp 11482 11536 11689
gen 11690
mp 720 11465 11691
intro 11692
+ 7377 1
= 11694 69
imp 11695 89
all 11696
imp 11697 89
= 25 7377
imp 11699 89
all 11700
imp 11701 89
= 118 8189
imp 11703 89
all 11704
imp 11705 89
+ 8189 1
= 11707 5
imp 11708 89
all 11709
imp 11710 89
imp 11711 126
imp 11706 11712
spec 6834 7374 6835
spec 11713 59 11714
= 5 7374
imp 4670 126
spec 115 5 1408
spec 11717 7374 11718
= 1 7377
refl 7374
law 11721
subst 11720 7374 5 7400 11722
mp 11716 11719 11723
mp 11702 11715 11724
= 11707 153
imp 11726 89
all 11727
imp 11728 89
imp 667 11729
imp 9011 11730
= 152 3420
imp 11732 89
all 11733
imp 11734 89
imp 113 11735
imp 6882 11736
all 11737
= 2619 117
imp 11739 89
all 11740
imp 11741 89
= 3386 153
imp 11743 89
all 11744
imp 11745 89
imp 113 11746
imp 11742 11747
all 11748
all 11749
spec 162 5 1408
spec 11750 5 11751
spec 11738 51 11752
spec 11731 1 11753
mp 5984 11754 5986
mp 667 11755 1408
mp 11698 11725 11756
intro 11757
gen 11758
gen 11759
mp 698 11693 11760
intro 11761
+ 2641 1
= 11763 1509
imp 11764 89
all 11765
imp 11766 89
= 2693 18
imp 11768 89
all 11769
imp 11770 89
imp 11771 6831
all 11772
spec 171 5 1408
spec 11773 1 11774
spec 169 51 11775
= 174 1509
imp 11777 89
all 11778
imp 11779 89
= 11763 173
imp 11781 89
all 11782
imp 11783 89
+ 2643 1
= 11785 352
imp 11786 89
all 11787
imp 11788 89
= 11785 5
imp 11790 89
all 11791
imp 11792 89
imp 4362 11793
imp 11789 11794
+ 2680 1
= 11796 17
imp 11797 89
all 11798
imp 11799 89
= 11796 5
imp 11801 89
all 11802
imp 11803 89
imp 113 11804
imp 11800 11805
all 11806
spec 130 1509 1408
spec 11807 6 11808
spec 11795 1506 11809
= 1509 6
imp 9934 11793
spec 115 1509 1408
spec 11812 6 11813
refl 6
law 11815
subst 11587 6 1477 9945 11816
subst 9934 1477 6 11817 9932
mp 11811 11814 11818
mp 11784 11810 11819
= 7 1509
imp 11821 89
all 11822
imp 11823 89
= 449 173
imp 11825 89
all 11826
imp 11827 89
imp 191 4362
imp 11828 11829
spec 6047 198 6048
spec 11830 1506 11831
mp 178 11832 1408
= 198 1506
imp 1505 191
spec 115 198 1408
spec 11835 1506 11836
subst 1510 1506 221 1508 1526
subst 1505 221 1506 11838 1528
mp 11834 11837 11839
mp 11824 11833 11840
mp 11780 11820 11841
mp 11767 11776 11842
intro 11843
gen 11844
gen 11845
mp 691 11762 11846
intro 11847
= 3179 732
imp 11849 89
all 11850
imp 11851 89
* 117 64
= 11853 69
spec 11850 64 1408
* 132 1576
= 11856 1
* 676 5
* 3420 17
= 11859 1466
refl 11858
law 11861
subst 11860 676 17 1408 11862
= 1 11859
spec 8701 1 8702
spec 8232 5 11865
subst 11864 11858 11853 11866 11862
subst 11857 11858 69 11863 11867
mp 11854 11855 11868
intro 11869
mp 11852 1408 11870
intro 11871
gen 11872
mp 679 1408 11873
intro 11874
dne 11875
intro 11876
gen 11877
gen 11878
gen 11879
mp 688 11848 11880
intro 11881
+ 9494 1
= 11883 69
imp 11884 89
all 11885
imp 11886 89
= 221 9494
imp 11888 89
all 11889
imp 11890 89
= 11883 5
imp 11892 89
all 11893
imp 11894 89
imp 11895 667
imp 11891 11896
spec 11517 9494 11518
spec 11897 59 11898
= 51 9494
= 51 1
imp 11901 667
spec 115 51 1408
spec 11902 9494 11903
= 1 9494
refl 9494
law 11906
subst 11905 9494 51 9509 11907
mp 11900 11904 11908
mp 11891 11899 11909
= 11883 153
imp 11911 89
all 11912
imp 11913 89
imp 667 11914
imp 849 11915
= 6901 3420
imp 11917 89
all 11918
imp 11919 89
imp 113 11920
imp 743 11921
all 11922
spec 6916 5 6917
spec 11923 51 11924
spec 11916 1 11925
mp 663 11926 1408
mp 667 11927 1408
mp 11887 11910 11928
intro 11929
intro 11930
gen 11931
gen 11932
mp 675 11882 11933
intro 11934
imp 1125 109
imp 3861 11936
all 11937
all 11938
imp 657 11939
all 11940
imp 1415 2058
imp 11942 89
imp 11943 89
imp 236 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 1426 109
imp 11952 11953
all 11954
all 11955
ind 657
imp 2039 196
spec 475 17 1408
spec 11958 1 11959
mp 1426 11960 1408
subst 1128 1 0 11961 9217
spec 11958 5 11959
mp 11952 11963 1408
subst 4670 0 1 11962 11964
intro 11965
intro 11966
gen 11967
gen 11968
mp 11956 11957 11969
= 17 198
imp 3799 11971
imp 3864 4670
imp 11973 89
imp 11972 11974
imp 11975 89
imp 11976 89
imp 3797 11977
imp 11978 89
imp 11979 89
all 11980
imp 2412 1798
all 11982
all 11983
= 449 2431
imp 11985 89
all 11986
imp 11987 89
+ 2436 117
= 17 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11988 11994
imp 11995 89
imp 11996 89
imp 11984 11997
imp 11998 89
imp 11999 89
imp 236 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 436 2493
all 12009
imp 12010 199
imp 12010 89
imp 12012 109
imp 12013 89
imp 12011 12014
imp 12015 89
imp 12016 89
imp 12008 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 3706 12022
imp 514 611
all 12024
imp 12025 199
imp 12025 89
imp 12027 109
imp 12028 89
imp 12026 12029
imp 12030 89
imp 12031 89
imp 3774 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 3877 12037
all 12038
spec 628 117 1408
spec 12039 17 12040
spec 12023 5 12041
mp 3861 12042 1408
imp 12010 11971
imp 12012 4670
imp 12045 89
imp 12044 12046
imp 12047 89
imp 12048 89
imp 12008 12049
imp 12050 89
imp 12051 89
all 12052
imp 4432 2426
all 12054
all 12055
* 2264 5
s 12057
= 449 12058
imp 12059 89
all 12060
imp 12061 89
* 1 12058
+ 12063 117
= 17 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 12062 12069
imp 12070 89
imp 12071 89
imp 12056 12072
imp 12073 89
imp 12074 89
imp 236 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 4162 199
imp 4164 109
imp 12085 89
imp 12084 12086
imp 12087 89
imp 12088 89
imp 12083 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 3746 12094
imp 2521 591
imp 12096 89
imp 12097 89
imp 236 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 2548 199
imp 2550 109
imp 12108 89
imp 12107 12109
imp 12110 89
imp 12111 89
imp 12106 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 2845 12117
all 12118
spec 628 132 1408
spec 12119 117 12120
spec 12095 5 12121
mp 3695 12122 1408
= 117 17
mp 12045 1408 1408
intro 12125
intro 12126
mp 12047 1408 12127
intro 12128
dne 12129
mp 12012 12130 1408
subst 3203 17 1 12131 3205
imp 11984 2445
imp 12133 89
imp 12134 89
imp 236 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
= 4165 12058
imp 12144 89
all 12145
imp 12146 89
+ 12063 331
= 17 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12147 12153
imp 12154 89
imp 12155 89
imp 12056 12156
imp 12157 89
imp 12158 89
imp 236 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12083 4670
imp 12167 12168
= 174 1785
imp 12170 89
all 12171
imp 12172 89
imp 12173 2518
all 12174
all 12175
* 2457 5
s 12177
= 330 12178
imp 12179 89
all 12180
imp 12181 89
* 1 12178
+ 12183 132
= 17 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 12182 12189
imp 12190 89
imp 12191 89
imp 12176 12192
imp 12193 89
imp 12194 89
imp 236 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
= 449 12178
imp 12204 89
all 12205
imp 12206 89
+ 12183 117
= 17 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12207 12213
imp 12214 89
imp 12215 89
imp 12176 12216
imp 12217 89
imp 12218 89
imp 236 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 109
imp 12203 12228
all 12229
spec 12230 5 1408
spec 12169 1 12231
mp 12143 12232 1408
mp 12008 12233 1408
subst 4670 1 17 12132 12234
= 117 6
imp 12010 12236
= 117 5
imp 12012 12238
imp 12239 89
imp 12237 12240
mp 12239 1408 1408
intro 12242
intro 12243
mp 12241 1408 12244
intro 12245
dne 12246
mp 12012 12247 1408
subst 3334 5 17 12235 12248
mp 12124 1408 12249
intro 12250
mp 12044 1408 1408
intro 12252
intro 12253
mp 12047 1408 12254
intro 12255
dne 12256
mp 12010 12257 1408
subst 3203 17 198 12258 3205
= 173 198
subst 12260 5 1 12234 11816
subst 9931 198 17 12259 12261
mp 12237 1408 1408
intro 12263
intro 12264
mp 12241 1408 12265
intro 12266
dne 12267
mp 12010 12268 1408
subst 3334 6 17 12262 12269
mp 12124 1408 12270
intro 12271
mp 12012 12251 12272
intro 12273
dne 12274
intro 12275
mp 12048 1408 1408
intro 12277
intro 12278
mp 12050 1408 12279
intro 12280
dne 12281
mp 12048 12276 12282
intro 12283
mp 12008 1408 1408
intro 12285
intro 12286
mp 12050 1408 12287
intro 12288
dne 12289
mp 12008 12284 12290
intro 12291
mp 12051 12292 1408
mp 12124 1408 12293
intro 12294
gen 12295
mp 12053 12123 12296
intro 12297
dne 12298
intro 12299
mp 11976 1408 1408
intro 12301
intro 12302
mp 11978 1408 12303
intro 12304
dne 12305
mp 11976 12300 12306
intro 12307
mp 3797 1408 1408
intro 12309
intro 12310
mp 11978 1408 12311
intro 12312
dne 12313
mp 3797 12308 12314
intro 12315
mp 11979 12316 1408
mp 37 1408 12317
intro 12318
gen 12319
mp 11981 12043 12320
intro 12321
dne 12322
intro 12323
intro 12324
gen 12325
gen 12326
intro 12327
gen 12328
mp 11941 11970 12329
gen 12330
mp 659 11935 12331
intro 12332
imp 11981 89
= 117 198
imp 12010 12335
= 117 1
imp 12012 12337
imp 12338 89
imp 12336 12339
imp 12340 89
imp 12341 89
imp 12008 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
s 10543
= 7 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 5
= 117 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
imp 12361 89
all 12362
imp 4195 89
all 12364
imp 12365 89
all 12366
spec 503 5 1408
spec 12367 1 12368
spec 501 117 12369
= 132 198
imp 4162 12371
imp 4164 3334
imp 12373 89
imp 12372 12374
imp 12375 89
imp 12376 89
imp 12083 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
spec 12380 1 1408
= 132 229
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
imp 227 12388
imp 12389 89
= 256 248
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 246 12395
imp 12396 89
= 256 279
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 277 12402
imp 12403 89
imp 1673 12404
= 256 293
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 292 12410
imp 12411 89
imp 1675 12412
imp 12413 89
imp 12405 12414
imp 12415 89
imp 12397 12416
imp 1754 12417
all 12418
all 12419
= 174 1759
imp 12421 89
all 12422
imp 12423 89
+ 1764 17
= 132 12425
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 12424 12430
imp 12431 89
imp 12432 89
imp 12420 12433
imp 12434 89
imp 12435 89
imp 12390 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
spec 12006 17 1408
= 221 4274
imp 12443 89
all 12444
imp 12445 89
+ 4279 0
= 117 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 12446 12452
imp 12453 89
* 271 132
s 12455
= 270 12456
imp 12457 89
all 12458
imp 12459 89
* 1 12456
+ 12461 6
= 331 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 12460 12467
imp 12468 89
imp 565 12469
= 7 12456
imp 12471 89
all 12472
imp 12473 89
+ 12461 5
= 331 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12474 12480
imp 12481 89
imp 567 12482
imp 12483 89
imp 12470 12484
imp 12485 89
imp 1020 12486
imp 558 12487
all 12488
all 12489
imp 12490 12362
imp 12491 89
imp 12492 89
imp 12454 12493
imp 12494 89
spec 12439 5 1408
mp 12454 1408 1408
= 449 2264
imp 12498 89
all 12499
imp 12500 89
imp 1671 611
all 12502
* 1054 331
s 12504
= 270 12505
imp 12506 89
all 12507
imp 12508 89
* 1 12505
+ 12510 6
= 256 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12509 12516
imp 12517 89
imp 12503 12518
imp 12503 89
= 7 12505
imp 12521 89
all 12522
imp 12523 89
+ 12510 5
= 256 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12524 12530
imp 12531 89
imp 12520 12532
imp 12533 89
imp 12519 12534
imp 12535 89
imp 5307 12536
imp 12501 12537
* 271 256
s 12539
= 270 12540
imp 12541 89
all 12542
imp 12543 89
* 1 12540
+ 12545 6
= 432 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12544 12551
imp 12552 89
imp 1791 12553
= 7 12540
imp 12555 89
all 12556
imp 12557 89
+ 12545 5
= 432 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 12558 12564
imp 12565 89
imp 1793 12566
imp 12567 89
imp 12554 12568
imp 12569 89
imp 878 12570
imp 2461 12571
all 12572
spec 12573 5 1408
spec 12538 1 12574
= 3439 1090
imp 12576 89
all 12577
imp 12578 89
imp 5549 4362
imp 5828 12580
spec 6047 256 6048
spec 12581 505 12582
mp 558 12583 1408
spec 107 256 1408
mp 12579 12584 12585
mp 1094 12575 12586
mp 1020 12587 1408
intro 12588
intro 12589
gen 12590
gen 12591
mp 12490 1408 12592
mp 12361 12593 1408
intro 12594
mp 12492 12497 12595
intro 12596
mp 12495 12496 12597
intro 12598
mp 12441 12442 12599
intro 12600
mp 12008 1408 12601
* 1098 17
s 12603
= 270 12604
imp 12605 89
all 12606
imp 12607 89
* 1 12604
+ 12609 6
= 117 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12608 12615
imp 12616 89
= 330 12604
imp 12618 89
all 12619
imp 12620 89
+ 12609 132
= 117 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
* 2370 117
s 12630
= 4165 12631
imp 12632 89
all 12633
imp 12634 89
* 1 12631
+ 12636 331
= 132 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12635 12642
imp 12643 89
= 7 12631
imp 12645 89
all 12646
imp 12647 89
+ 12636 5
= 132 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12648 12654
imp 12655 89
imp 12656 3334
imp 12644 12657
* 2465 132
s 12659
= 174 12660
imp 12661 89
all 12662
imp 12663 89
* 1 12660
+ 12665 17
= 331 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12664 12671
imp 12672 89
= 7 12660
imp 12674 89
all 12675
imp 12676 89
+ 12665 5
= 331 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 109
imp 12673 12686
all 12687
imp 5307 109
imp 5295 12689
all 12690
all 12691
= 432 405
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 403 12697
imp 12698 89
= 432 417
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 416 12704
imp 12705 89
imp 12706 109
imp 12699 12707
all 12708
all 12709
all 12710
spec 430 17 1408
spec 12711 5 12712
spec 12692 329 12713
spec 12688 117 12714
spec 12658 198 12715
mp 12629 12716 1408
imp 12010 12617
= 7 12604
imp 12719 89
all 12720
imp 12721 89
+ 12609 5
= 117 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12722 12728
imp 12729 89
imp 12012 12730
imp 12731 89
imp 12718 12732
= 4165 332
imp 12734 89
all 12735
imp 12736 89
= 5086 505
imp 12738 89
all 12739
imp 12740 89
* 505 117
s 12742
= 7 12743
imp 12744 89
all 12745
imp 12746 89
* 1 12743
+ 12748 5
= 132 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12747 12754
imp 12755 89
= 270 12631
imp 12757 89
all 12758
imp 12759 89
+ 12636 6
= 132 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12760 12766
imp 12767 89
imp 4162 12768
imp 4164 12656
imp 12770 89
imp 12769 12771
imp 12772 89
imp 12756 12773
imp 12741 12774
imp 1094 12487
all 12776
spec 12777 132 1408
spec 12775 1 12778
spec 97 329 1408
mp 12737 12779 12780
mp 12361 12781 1408
mp 12718 1408 1408
intro 12783
intro 12784
mp 12733 12782 12785
intro 12786
dne 12787
mp 12010 12788 1408
mp 12617 12717 12789
intro 12790
mp 12336 1408 12791
spec 12658 1 12715
mp 12629 12793 1408
mp 12731 1408 1408
intro 12795
intro 12796
mp 12733 12782 12797
intro 12798
dne 12799
mp 12012 12800 1408
mp 12730 12794 12801
intro 12802
mp 12338 12792 12803
intro 12804
mp 12341 12602 12805
intro 12806
mp 12344 12383 12807
intro 12808
mp 12382 1408 12809
intro 12810
gen 12811
mp 12363 12370 12812
intro 12813
dne 12814
intro 12815
mp 542 1408 1408
intro 12817
intro 12818
mp 544 1408 12819
intro 12820
dne 12821
mp 542 12816 12822
intro 12823
mp 526 1408 1408
intro 12825
intro 12826
mp 544 1408 12827
intro 12828
dne 12829
mp 526 12824 12830
intro 12831
mp 545 1408 1408
intro 12833
intro 12834
mp 547 1408 12835
intro 12836
dne 12837
mp 545 12832 12838
intro 12839
mp 547 1408 5040
intro 12841
dne 12842
mp 236 12840 12843
intro 12844
mp 548 12845 1408
mp 12347 1408 12846
intro 12847
gen 12848
mp 550 1408 12849
intro 12850
dne 12851
mp 12334 1408 12852
intro 12853
gen 12854
mp 553 1408 12855
intro 12856
dne 12857
intro 12858
gen 12859
gen 12860
gen 12861
mp 629 12333 12862
intro 12863
imp 392 89
all 12865
+ 826 5
= 12867 17
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 416 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
spec 492 1575 1408
spec 12877 17 12878
imp 424 89
all 12880
imp 12881 89
spec 12880 1 1408
= 12867 331
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 416 12888
imp 12889 89
imp 12890 424
* 756 1
+ 12892 5
= 12893 256
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 4037 12898
imp 12899 89
imp 12900 4046
all 12901
= 385 432
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 246 12907
imp 12908 89
= 432 248
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 246 12914
imp 12915 89
imp 12909 12916
all 12917
all 12918
spec 497 117 1408
spec 12919 17 12920
spec 12902 5 12921
spec 12891 1 12922
mp 392 12923 1408
mp 255 12883 12924
intro 12925
mp 12882 1408 12926
intro 12927
gen 12928
mp 12866 12879 12929
intro 12930
dne 12931
gen 12932
gen 12933
gen 12934
mp 504 12864 12935
intro 12936
mp 246 1408 1408
intro 12938
intro 12939
mp 391 1408 12940
intro 12941
dne 12942
mp 246 1408 12943
mp 389 1408 1408
intro 12945
intro 12946
mp 391 1408 12947
intro 12948
dne 12949
spec 407 1 1408
= 331 1
+ 6768 17
= 12953 42
= 826 404
spec 66 242 1408
spec 12955 1 12956
refl 385
law 12958
subst 12954 384 247 12957 12959
= 1 12953
subst 12961 385 132 1408 12959
subst 12952 385 248 12960 12962
mp 249 12951 12963
intro 12964
mp 409 1408 12965
intro 12966
gen 12967
mp 388 12950 12968
intro 12969
dne 12970
mp 252 12944 12971
intro 12972
intro 12973
gen 12974
gen 12975
gen 12976
gen 12977
mp 498 12937 12978
intro 12979
= 370 173
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 369 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 491 12990
all 12991
= 7 173
imp 12993 89
all 12994
imp 12995 89
+ 10675 5
= 12997 0
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 12996 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
ind 491
+ 58 0
= 13009 0
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 480 13014
imp 13015 89
spec 13005 0 1408
* 198 0
+ 13018 0
= 13019 0
spec 13011 0 1408
* 6 0
+ 13022 0
= 13023 1
mul0 198
law 13025
add0 13018
law 13027
subst 13024 13018 0 13026 13028
mp 13020 13021 13029
intro 13030
mp 13013 11509 13031
intro 13032
mp 13016 13017 13033
intro 13034
mp 13007 13008 13035
+ 340 5
= 13037 352
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 8990 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
mp 485 1408 1408
intro 13048
intro 13049
mp 487 1408 13050
intro 13051
dne 13052
+ 10082 5
= 13054 329
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 9076 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
= 6 352
imp 13065 89
= 4313 329
imp 13067 89
all 13068
imp 13069 89
+ 340 173
= 13071 352
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13070 13076
imp 13077 89
spec 13062 6 1408
imp 9931 89
= 1055 5
imp 13081 89
all 13082
imp 13083 89
imp 13080 13084
imp 4362 13085
spec 215 6 1408
spec 13086 352 13087
mp 5992 13088 1408
mp 13066 13089 1408
mp 13070 1408 13090
+ 357 6
= 13092 173
spec 13073 1 1408
+ 337 173
= 13095 1
s 370
+ 337 17
s 13098
= 13099 198
refl 13097
law 13101
subst 13100 370 17 1408 13102
addS 357 5
law 13104
subst 13096 13097 173 13103 13105
mp 13093 13094 13106
intro 13107
mp 13075 13091 13108
intro 13109
mp 13078 13079 13110
intro 13111
mp 13064 1408 13112
intro 13113
+ 340 0
= 13115 352
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
imp 6890 13120
imp 13121 89
spec 13062 0 1408
spec 480 117 1408
mp 6890 1408 13124
* 352 198
+ 13126 0
= 13127 173
spec 13117 198 1408
* 329 6
+ 13130 0
= 13131 1
+ 357 352
+ 337 329
= 13134 1
+ 64 1
+ 64 173
= 13136 13137
= 1 329
subst 11587 6 352 1408 11816
refl 352
law 13141
subst 13139 352 6 13140 13142
+ 58 6
refl 13144
law 13145
subst 13138 6 352 13143 13146
subst 13135 13092 173 13106 13147
mulS 352 1
law 13149
add0 13126
law 13151
subst 13132 13126 13133 13150 13152
subst 13132 13133 173 13148 13153
mp 13128 13129 13154
intro 13155
mp 13119 13125 13156
intro 13157
mp 13122 13123 13158
intro 13159
mp 13064 1408 13160
intro 13161
mp 13066 13114 13162
intro 13163
dne 13164
mp 13064 1408 13165
intro 13166
gen 13167
mp 484 13053 13168
intro 13169
dne 13170
intro 13171
mp 369 1408 1408
intro 13173
intro 13174
mp 487 1408 13175
intro 13176
dne 13177
mp 369 13172 13178
mp 13047 1408 13179
intro 13180
gen 13181
mp 490 1408 13182
intro 13183
dne 13184
intro 13185
gen 13186
mp 12992 13036 13187
gen 13188
mp 493 12980 13189
intro 13190
imp 102 480
spec 180 0 1408
spec 13192 1 13193
mp 102 13194 3583
gen 13195
mp 481 13191 13196
intro 13197
= 5 0
= 330 4274
imp 13200 89
all 13201
imp 13202 89
+ 4279 132
= 117 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 13203 13209
imp 13210 89
imp 4287 12337
imp 13211 13212
= 174 4237
imp 13214 89
all 13215
imp 13216 89
+ 4242 17
= 132 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13217 13223
imp 13224 89
= 7 4237
imp 13226 89
all 13227
imp 13228 89
+ 4242 5
= 132 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13229 13235
imp 13236 89
imp 13237 109
imp 13225 13238
all 13239
= 256 405
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 403 13245
imp 13246 89
= 256 417
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 416 13252
imp 13253 89
imp 13254 109
imp 13247 13255
all 13256
all 13257
all 13258
spec 430 5 1408
spec 13259 1 13260
spec 428 0 13261
spec 13240 17 13262
spec 13213 0 13263
mp 461 13264 1408
mp 236 13265 1408
intro 13266
mp 461 1408 1408
intro 13268
intro 13269
mp 463 1408 13270
intro 13271
dne 13272
mp 461 13267 13273
intro 13274
mp 448 1408 1408
intro 13276
intro 13277
mp 463 1408 13278
intro 13279
dne 13280
mp 448 13275 13281
intro 13282
mp 464 1408 1408
intro 13284
intro 13285
mp 466 1408 13286
intro 13287
dne 13288
mp 464 13283 13289
intro 13290
mp 466 1408 5040
intro 13292
dne 13293
mp 236 13291 13294
intro 13295
mp 467 13296 1408
mp 3197 1408 13297
intro 13298
gen 13299
mp 469 1408 13300
intro 13301
dne 13302
mp 13199 1408 13303
intro 13304
gen 13305
mp 472 1408 13306
intro 13307
dne 13308
intro 13309
gen 13310
gen 13311
mp 476 13198 13312
intro 13313
+ 826 17
= 13315 331
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 403 13320
imp 13321 89
+ 6943 117
= 13323 256
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 6749 13328
imp 13329 89
= 7 1440
imp 13331 89
all 13332
imp 13333 89
+ 6943 5
= 13335 256
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13334 13340
imp 13341 89
imp 13342 4670
imp 13330 13343
+ 6955 17
= 13345 432
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 6137 13350
imp 13351 89
= 7 6133
imp 13353 89
all 13354
imp 13355 89
+ 6955 5
= 13357 432
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13356 13362
imp 13363 89
imp 13364 109
imp 13352 13365
all 13366
= 358 510
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 356 13372
imp 13373 89
= 370 510
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 369 13379
imp 13380 89
imp 13381 109
imp 13374 13382
all 13383
all 13384
spec 382 132 1408
spec 13385 241 13386
spec 13367 5 13387
spec 13344 1 13388
+ 6107 5
= 256 13390
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13334 13395
imp 13396 89
imp 13397 13342
+ 6977 5
= 13399 432
imp 13400 89
all 13401
imp 13402 89
imp 13403 89
imp 869 13404
imp 13405 89
imp 878 13406
all 13407
= 510 248
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 246 13413
imp 13414 89
= 385 510
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 246 13420
imp 13421 89
imp 13415 13422
all 13423
all 13424
spec 396 132 1408
spec 13425 117 13426
spec 13408 17 13427
spec 13398 5 13428
mp 412 13429 1408
mp 13322 13389 13430
spec 13398 1 13428
mp 424 13432 1408
mp 12890 13431 13433
intro 13434
intro 13435
gen 13436
gen 13437
gen 13438
gen 13439
gen 13440
mp 431 13314 13441
intro 13442
mp 254 1408 12940
intro 13444
dne 13445
mp 246 1408 13446
spec 13317 1 1408
= 12953 1
subst 13449 248 132 6688 12960
mp 386 13448 13450
intro 13451
mp 13319 1408 13452
intro 13453
gen 13454
mp 251 6678 13455
intro 13456
dne 13457
mp 389 13447 13458
intro 13459
intro 13460
gen 13461
gen 13462
gen 13463
gen 13464
mp 397 13443 13465
intro 13466
imp 342 89
all 13468
= 338 13098
= 2936 1480
= 132 117
imp 13471 13472
= 2620 13
= 331 5
imp 13474 13475
all 13476
spec 46 117 1408
spec 13477 17 13478
spec 13473 337 13479
+ 10543 132
= 13481 1
= 256 1
+ 10082 117
+ 10543 117
= 13484 13485
imp 702 4670
imp 126 13487
spec 219 5 1408
spec 13488 1 13489
= 449 332
imp 13491 89
all 13492
imp 13493 89
= 330 505
imp 13495 89
all 13496
imp 13497 89
+ 576 117
= 13499 256
+ 10082 132
= 13501 256
imp 13502 209
imp 13500 13503
imp 13498 13504
= 4165 1090
imp 13506 89
all 13507
imp 13508 89
+ 1758 132
= 13510 432
* 505 1
+ 13512 331
= 13513 432
imp 13514 209
imp 13511 13515
imp 13509 13516
all 13517
= 5086 2264
imp 13519 89
all 13520
imp 13521 89
+ 2430 331
= 13523 510
* 1090 1
+ 13525 17
= 13526 510
imp 13527 209
imp 13524 13528
imp 13522 13529
all 13530
all 13531
= 330 2457
imp 13533 89
all 13534
imp 13535 89
+ 12057 117
= 13537 559
* 2264 1
+ 13539 17
= 13540 559
imp 13541 209
imp 13538 13542
imp 13536 13543
all 13544
all 13545
all 13546
= 338 1667
= 341 1667
imp 13549 209
imp 13548 13550
imp 336 13551
all 13552
all 13553
all 13554
all 13555
spec 350 331 1408
spec 13556 132 13557
spec 13547 17 13558
spec 13532 117 13559
spec 13518 1 13560
spec 13505 5 13561
mp 13494 13562 1408
mp 342 13563 1408
mp 339 13564 1408
mp 113 13490 13565
= 4165 505
imp 13567 89
all 13568
imp 13569 89
= 13481 256
= 13484 256
imp 13572 702
imp 13571 13573
imp 13570 13574
= 5086 1090
imp 13576 89
all 13577
imp 13578 89
+ 1758 331
= 13580 432
+ 13512 132
= 13582 432
imp 13583 209
imp 13581 13584
imp 13579 13585
all 13586
= 4777 2264
imp 13588 89
all 13589
imp 13590 89
+ 2430 256
= 13592 510
imp 13593 13528
imp 13591 13594
all 13595
all 13596
spec 13547 117 13558
spec 13597 17 13598
spec 13587 5 13599
spec 13575 1 13600
mp 336 13601 1408
mp 339 13602 1408
mp 342 13603 1408
mp 209 13566 13604
subst 2304 5 1 13605 2573
subst 1128 1 5 13606 9217
refl 13098
law 13608
subst 13486 5 1 13607 13609
= 1 13499
refl 341
law 13612
subst 13611 341 331 1408 13613
subst 13483 341 13098 13610 13614
subst 13482 331 13098 13615 1408
mp 13470 13480 13616
mp 12124 1408 13617
intro 13618
gen 13619
mp 13469 1408 13620
intro 13621
dne 13622
mp 37 1408 13623
intro 13624
gen 13625
mp 361 1408 13626
intro 13627
dne 13628
intro 13629
mp 374 1408 1408
intro 13631
intro 13632
mp 376 1408 13633
intro 13634
dne 13635
mp 374 13630 13636
intro 13637
mp 376 1408 13175
intro 13639
dne 13640
mp 369 13638 13641
intro 13642
mp 377 13643 1408
intro 13644
mp 362 1408 1408
intro 13646
intro 13647
mp 364 1408 13648
intro 13649
dne 13650
mp 362 13645 13651
intro 13652
mp 356 1408 1408
intro 13654
intro 13655
mp 364 1408 13656
intro 13657
dne 13658
mp 356 13653 13659
intro 13660
mp 365 13661 1408
intro 13662
intro 13663
gen 13664
gen 13665
gen 13666
gen 13667
mp 383 13467 13668
intro 13669
s 13481
+ 13671 1
= 13672 13481
imp 13673 89
all 13674
imp 13675 89
spec 186 338 1408
+ 13499 1
= 13678 13481
imp 13679 89
all 13680
imp 13681 89
= 13672 13499
imp 13683 89
all 13684
imp 13685 89
+ 12742 331
s 13687
+ 13688 1
* 505 17
+ 13690 132
= 13689 13691
imp 13692 89
all 13693
imp 13694 89
+ 13691 1
= 13696 5
imp 13697 89
all 13698
imp 13699 89
= 13689 5
imp 13701 89
all 13702
imp 13703 89
imp 13700 13704
imp 13695 13705
* 1090 132
+ 13707 256
s 13708
+ 13709 1
= 13710 17
imp 13711 89
all 13712
imp 13713 89
= 13710 5
imp 13715 89
all 13716
imp 13717 89
imp 113 13718
imp 13714 13719
all 13720
s 338
spec 130 13722 1408
spec 13721 341 13723
spec 13706 338 13724
+ 10543 332
+ 13726 1
= 13727 13499
imp 13728 89
all 13729
imp 13730 89
= 13672 13726
imp 13732 89
all 13733
imp 13734 89
+ 12742 505
= 13689 13736
imp 13737 89
all 13738
imp 13739 89
+ 13736 1
= 13741 5
imp 13742 89
all 13743
imp 13744 89
imp 13745 13704
imp 13740 13746
spec 13721 13134 13723
spec 13747 341 13748
+ 10543 329
+ 13750 1
= 13751 13726
imp 13752 89
all 13753
imp 13754 89
= 13672 13750
imp 13756 89
all 13757
imp 13758 89
+ 12742 332
= 13689 13760
imp 13761 89
all 13762
imp 13763 89
+ 13760 1
= 13765 5
imp 13766 89
all 13767
imp 13768 89
imp 13769 13704
imp 13764 13770
+ 337 352
spec 13721 13772 13723
spec 13771 13134 13773
= 13722 13772
= 13671 1
imp 13776 13704
spec 115 13722 1408
spec 13777 13772 13778
= 1 13750
addS 337 117
law 13781
refl 13772
law 13783
subst 13780 13772 13722 13782 13784
mp 13775 13779 13785
mp 13759 13774 13786
+ 10543 1
= 13788 10543
imp 13789 89
all 13790
imp 13791 89
+ 12742 1
= 13793 12742
imp 13794 89
all 13795
imp 13796 89
= 4165 5
imp 13798 89
all 13799
imp 13800 89
+ 12742 5
= 13765 13802
imp 13803 89
all 13804
imp 13805 89
imp 13801 13806
imp 13797 13807
+ 13707 1
= 13809 13707
imp 13810 89
all 13811
imp 13812 89
+ 13707 17
+ 13814 1
+ 13707 5
= 13815 13816
imp 13817 89
all 13818
imp 13819 89
imp 113 13820
imp 13813 13821
all 13822
+ 4891 1
= 13824 117
imp 13825 89
all 13826
imp 13827 89
+ 4891 17
+ 13829 1
= 13830 140
imp 13831 89
all 13832
imp 13833 89
imp 113 13834
imp 13828 13835
all 13836
all 13837
spec 149 337 1408
spec 13838 337 13839
spec 13823 352 13840
spec 13808 329 13841
spec 97 337 1408
mp 13792 13842 13843
mp 336 13844 1408
mp 13755 13787 13845
mp 13735 13749 13846
+ 576 1
= 13848 13499
imp 13849 89
all 13850
imp 13851 89
= 13727 576
imp 13853 89
all 13854
imp 13855 89
= 13741 13690
imp 13857 89
all 13858
imp 13859 89
+ 13690 1
= 13861 5
imp 13862 89
all 13863
imp 13864 89
imp 13865 13745
imp 13860 13866
+ 13707 1090
+ 13868 1
= 13869 17
imp 13870 89
all 13871
imp 13872 89
= 13869 5
imp 13874 89
all 13875
imp 13876 89
imp 113 13877
imp 13873 13878
all 13879
spec 130 13134 1408
spec 13880 340 13881
spec 13867 341 13882
* 332 173
+ 13884 1
= 13885 576
imp 13886 89
all 13887
imp 13888 89
= 13727 13884
imp 13890 89
all 13891
imp 13892 89
* 505 352
= 13741 13894
imp 13895 89
all 13896
imp 13897 89
+ 13894 1
= 13899 5
imp 13900 89
all 13901
imp 13902 89
imp 13903 13745
imp 13898 13904
spec 13880 13130 13881
spec 13905 340 13906
= 13134 13130
= 13726 1
imp 13909 13745
spec 115 13134 1408
spec 13910 13130 13911
= 1 13884
mulS 329 5
law 13914
refl 13130
law 13916
subst 13913 13130 13134 13915 13917
mp 13908 13912 13918
mp 13893 13907 13919
= 13899 1758
imp 13921 89
all 13922
imp 13923 89
imp 4362 13924
imp 12741 13925
= 4777 1090
imp 13927 89
all 13928
imp 13929 89
* 1090 17
+ 13931 1
= 13932 2430
imp 13933 89
all 13934
imp 13935 89
imp 113 13936
imp 13930 13937
all 13938
= 4790 117
imp 13940 89
all 13941
imp 13942 89
* 2264 17
+ 13944 1
= 13945 153
imp 13946 89
all 13947
imp 13948 89
imp 113 13949
imp 13943 13950
all 13951
all 13952
spec 162 329 1408
spec 13953 329 13954
spec 13939 6 13955
spec 13926 1 13956
mp 12737 13957 12780
mp 191 13958 1408
mp 13889 13920 13959
mp 13856 13883 13960
= 341 341
spec 13850 17 1408
mp 13962 13963 13613
intro 13964
mp 13852 13961 13965
mp 13731 13847 13966
mp 13686 13725 13967
= 341 338
= 13499 1
imp 13970 13700
spec 115 341 1408
spec 13971 338 13972
= 1 13481
refl 338
law 13975
subst 13974 338 331 1408 13976
subst 13970 331 338 13977 1408
mp 13969 13973 13978
mp 13682 13968 13979
mp 13676 13677 13980
intro 13981
imp 209 89
spec 327 1 1408
spec 326 5 13984
mp 13983 13985 1408
mp 191 13982 13986
intro 13987
dne 13988
intro 13989
intro 13990
intro 13991
gen 13992
gen 13993
gen 13994
gen 13995
gen 13996
gen 13997
mp 351 13670 13998
intro 13999
imp 1128 89
spec 214 5 9198
mp 209 14002 3478
spec 11717 1 11718
subst 1128 1 5 1408 9217
mp 109 14004 14005
mp 113 1408 14006
intro 14007
mp 14001 14003 14008
intro 14009
gen 14010
gen 14011
mp 328 14000 14012
intro 14013
= 0 229
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 227 14019
imp 14020 89
imp 606 266
all 14022
= 0 279
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 277 14028
imp 14029 89
imp 14023 14030
imp 14023 89
= 0 293
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 292 14037
imp 14038 89
imp 14032 14039
imp 14040 89
imp 14031 14041
imp 14042 89
imp 6020 14043
imp 240 14044
all 14045
all 14046
imp 14021 89
imp 14047 14048
imp 14049 89
imp 14050 89
imp 14021 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
spec 318 0 1408
* 51 0
s 14058
= 221 14059
imp 14060 89
all 14061
imp 14062 89
* 1 14059
+ 14064 0
= 0 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 14063 14070
imp 14071 89
* 173 0
s 14073
= 7 14074
imp 14075 89
all 14076
imp 14077 89
* 1 14074
+ 14079 5
= 0 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14078 14085
imp 14086 89
* 271 0
s 14088
= 270 14089
imp 14090 89
all 14091
imp 14092 89
* 1 14089
+ 14094 6
= 0 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14093 14100
imp 14101 89
imp 1047 14102
= 7 14089
imp 14104 89
all 14105
imp 14106 89
+ 14094 5
= 0 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14107 14113
imp 14114 89
imp 1048 14115
imp 14116 89
imp 14103 14117
imp 14118 89
imp 14087 14119
imp 240 14120
all 14121
all 14122
imp 14072 89
imp 14123 14124
imp 14125 89
imp 14126 89
imp 14072 14127
imp 14128 89
spec 14054 0 1408
+ 51 0
= 14131 14059
spec 14061 0 1408
= 14131 1
= 1 14059
= 14059 198
mul0 51
law 14137
refl 14059
law 14139
subst 14136 14058 0 14138 14140
subst 14135 14059 51 14141 14140
add0 51
law 14143
subst 14134 51 14059 14142 14144
mp 14132 14133 14145
intro 14146
mp 14063 1408 14147
* 0 14059
+ 14149 0
= 0 14150
spec 14067 0 1408
= 1 14150
= 14150 1
+ 0 0
add0 0
law 14156
= 14150 1512
= 14149 1
* 0 51
spec 49 51 1408
= 14149 48
refl 14149
law 14163
subst 14162 14059 51 14141 14164
subst 14159 14160 0 14161 14165
refl 14150
law 14167
subst 14158 14149 0 14166 14168
subst 14154 14155 0 14157 14169
subst 14153 14150 0 14170 14168
mp 14151 14152 14171
intro 14172
mp 14069 14148 14173
intro 14174
mp 14072 1408 14175
mp 14123 1408 6060
mp 14072 14177 14175
intro 14178
mp 14126 14176 14179
intro 14180
mp 14129 14130 14181
intro 14182
mp 14056 14057 14183
intro 14184
gen 14185
mp 321 14014 14186
intro 14187
spec 6047 1 6048
spec 8967 5 14189
spec 4673 1 4674
mp 113 14191 1408
mp 192 14192 1408
mp 191 14190 14193
mp 209 14194 1408
mp 6029 6030 14195
intro 14196
dne 14197
intro 14198
intro 14199
gen 14200
gen 14201
mp 220 14188 14202
intro 14203
mp 197 11452 1408
= 330 117
imp 14206 89
all 14207
imp 14208 89
spec 14207 1 1408
+ 329 5
= 14211 1
= 1 138
refl 140
law 14214
subst 14213 140 17 1408 14215
subst 3203 17 140 14216 3205
= 14211 133
+ 2613 1
+ 2668 5
= 14220 1
+ 2668 1
= 14222 2944
spec 9369 117 9370
spec 14223 1 14224
subst 14221 2671 2928 2942 14225
= 14211 13
refl 449
law 14228
subst 14227 352 2613 8363 14229
subst 14212 14219 2928 14226 14230
subst 14212 2928 2925 2959 14231
subst 14218 198 5 10692 14232
subst 14212 140 17 14217 14233
mp 8962 14210 14234
intro 14235
mp 14209 1408 14236
intro 14237
gen 14238
mp 201 14205 14239
intro 14240
dne 14241
mp 8965 1408 14242
intro 14243
= 117 118
subst 14245 0 1 11458 2152
subst 12337 25 5 1408 14246
mp 37 1408 14247
intro 14248
dne 14249
mp 8965 1408 14250
intro 14251
mp 197 14244 14252
intro 14253
dne 14254
mp 8965 1408 14255
intro 14256
gen 14257
mp 112 1408 14258
intro 14259
dne 14260
intro 14261
intro 14262
gen 14263
gen 14264
mp 216 14204 14265
intro 14266
imp 191 89
= 8 173
imp 14269 89
all 14270
imp 14271 89
imp 14268 14272
all 14273
imp 211 14274
all 14275
imp 102 89
imp 14277 1155
all 14278
ind 211
mp 102 1408 3583
intro 14281
dne 14282
intro 14283
gen 14284
mp 14279 14280 14285
= 25 352
imp 14287 89
all 14288
imp 14289 89
spec 180 1 1408
spec 179 17 14291
imp 11544 747
spec 14293 1 1408
= 330 6
imp 14295 89
all 14296
imp 14297 89
imp 911 14298
spec 180 17 1408
spec 14299 1 14300
mp 126 14301 1408
subst 6044 198 5 10692 14302
mp 8965 1408 14303
intro 14304
mp 710 14294 14305
mp 702 14292 14306
subst 11540 198 5 10692 14307
mp 14290 1408 14308
intro 14309
gen 14310
mp 201 14205 14311
intro 14312
dne 14313
mp 14272 1408 14314
intro 14315
spec 102 6 1408
subst 11469 0 1 11458 14317
mp 14272 1408 14318
intro 14319
mp 197 14316 14320
intro 14321
dne 14322
intro 14323
gen 14324
intro 14325
gen 14326
mp 14276 14286 14327
mp 212 14267 14328
intro 14329
= 198 0
imp 14331 89
= 6 198
imp 14333 89
all 14334
imp 14335 89
imp 14332 14336
imp 203 14337
all 14338
= 0 0
imp 14340 89
= 0 198
imp 14342 89
all 14343
imp 14344 89
imp 14341 14345
ind 203
refl 0
law 14348
mp 14340 1408 14349
intro 14350
dne 14351
intro 14352
mp 14346 14347 14353
= 198 198
spec 14334 1 1408
refl 198
law 14357
mp 14355 14356 14358
intro 14359
intro 14360
intro 14361
gen 14362
mp 14339 14354 14363
mp 204 14330 14364
intro 14365
mp 191 14190 1408
spec 115 1 1408
spec 114 5 14368
subst 2304 5 1 1408 2573
mp 1128 14369 14370
mp 209 14367 14371
mp 6029 6030 14372
intro 14373
intro 14374
gen 14375
gen 14376
mp 195 14366 14377
intro 14378
nz 1
law 14380
+ 5 198
= 14382 1514
+ 1 6
= 14384 1512
= 6 0
imp 14385 14386
+ 1 173
= 14388 13
= 173 5
imp 14389 14390
all 14391
spec 46 198 1408
spec 14392 0 14393
spec 14387 5 14394
+ 17 6
= 14396 1
subst 9916 5 1514 2158 1408
+ 17 1477
= 14399 1
+ 17 221
= 14401 9925
spec 7618 51 7619
spec 14402 1 14403
subst 14400 2966 9913 9923 14404
= 14396 25
refl 14382
law 14407
subst 14406 198 221 1528 14408
subst 14397 2965 9913 14405 14409
subst 14397 9913 7 9950 14410
subst 14397 7 1514 14398 14411
mp 14383 14395 14412
mp 14331 14381 14413
mp 89 1408 14414
intro 14415
gen 14416
mp 184 1408 14417
intro 14418
dne 14419
intro 14420
gen 14421
mp 187 14379 14422
intro 14423
spec 11826 1 1408
+ 352 5
= 14426 198
= 1 140
refl 25
law 14429
subst 14428 25 5 1408 14430
subst 2304 5 25 14431 2573
= 14426 1
+ 51 42
s 25
s 140
= 1 14436
= 14436 1
+ 42 51
+ 5 117
+ 14440 51
= 14441 1
+ 1 2611
spec 2967 17 2969
+ 1 2641
+ 5 2643
= 14446 8
refl 14445
law 14448
subst 14447 2641 2611 2642 14449
+ 14440 1
= 14451 7616
spec 22 17 2980
spec 14452 51 14453
subst 14442 14445 14443 14450 14454
subst 14442 14443 14434 14444 14455
s 42
= 1 14441
+ 42 0
s 14459
+ 14440 0
s 14461
= 14462 198
add0 42
law 14464
refl 14460
law 14466
subst 14463 14459 42 14465 14467
addS 42 0
law 14469
subst 14442 14460 14457 14468 14470
refl 14439
law 14472
subst 14458 14439 14457 14471 14473
= 14436 198
spec 1481 1 1482
refl 14435
law 14477
subst 14475 25 42 14476 14478
subst 14438 14457 14439 14474 14479
subst 14438 14439 14434 14456 14480
subst 14437 14435 14434 14481 14478
+ 2613 5
= 14483 1
+ 51 140
= 14485 221
refl 9925
law 14487
subst 14486 25 42 14476 14488
= 14219 2671
spec 9369 17 9370
spec 14490 1 14491
subst 14484 9925 14434 14489 14492
= 14426 13
refl 174
law 14495
subst 14494 173 2611 2658 14496
subst 14433 9924 14434 14493 14497
subst 14433 14434 14435 14482 14498
subst 14427 25 5 14432 14499
mp 175 14425 14500
intro 14501
mp 11828 1408 14502
intro 14503
gen 14504
mp 112 1408 14505
intro 14506
dne 14507
intro 14508
gen 14509
gen 14510
mp 181 14424 14511
intro 14512
spec 135 1 1408
+ 118 5
= 14515 18
= 2693 118
= 2692 117
imp 14517 14518
= 5462 8
= 5461 5
imp 14520 14521
all 14522
spec 40 118 1408
spec 14523 17 14524
spec 14519 5 14525
+ 2692 17
= 14527 1
+ 1 14440
+ 138 5
= 1 14530
= 14530 1
+ 2606 5
= 14533 1
+ 5 1480
spec 32 117 7634
+ 17 2692
= 14537 25
refl 7616
law 14539
subst 14538 118 1480 2939 14540
+ 2606 1
+ 17 133
= 14542 14543
spec 7281 117 7282
spec 14544 1 14545
subst 14534 7616 14535 14541 14546
subst 14534 14535 14529 14536 14547
= 14530 13
spec 2937 5 2938
refl 164
law 14551
subst 14549 140 14440 14550 14552
subst 14532 14451 14529 14548 14553
subst 14531 164 14529 14554 14552
+ 1480 5
+ 2961 17
= 14557 1
+ 1 140
+ 5 138
= 14560 8
refl 14559
law 14562
subst 14561 140 14440 14550 14563
spec 2979 5 2981
subst 14558 14559 14529 14564 14565
= 14527 42
refl 14515
law 14568
subst 14567 118 1480 2939 14569
subst 14528 14556 14529 14566 14570
subst 14528 14529 164 14555 14571
subst 14528 164 18 1408 14572
mp 14516 14526 14573
mp 119 14514 14574
intro 14575
mp 137 1408 14576
intro 14577
gen 14578
mp 167 1408 14579
intro 14580
dne 14581
intro 14582
gen 14583
gen 14584
gen 14585
mp 172 14513 14586
intro 14587
* 331 117
+ 14589 1
= 14590 151
imp 14591 89
all 14592
imp 14593 89
* 256 132
+ 14595 1
= 14596 14589
imp 14597 89
all 14598
imp 14599 89
+ 1469 3179
+ 14589 14601
= 14602 151
spec 14598 14601 1408
+ 8009 64
+ 14595 14605
= 14606 1503
= 1 7165
refl 831
law 14609
subst 14608 831 132 1408 14610
subst 6685 132 831 14611 6687
* 7165 5
+ 8009 14613
+ 14595 14614
* 7165 1
= 14615 14616
= 1 2692
subst 14618 118 17 1408 2765
subst 3203 17 118 14619 3205
= 14615 1
+ 1469 1266
+ 7205 14622
+ 64 14623
* 831 118
* 7165 2692
= 1 14626
= 14626 1
+ 5 331
* 14629 1480
+ 17 256
* 14631 2961
= 14632 1
+ 64 1469
+ 7205 1266
+ 14634 14635
+ 1576 8009
+ 7224 1544
+ 14637 14638
= 14639 1
+ 1469 14635
+ 64 14641
+ 8009 14638
+ 1576 14643
= 14644 8026
+ 8009 7251
+ 7224 9354
= 14646 14647
spec 10363 7205 10364
spec 14648 1266 14649
refl 14642
law 14651
subst 14645 14641 14623 14650 14652
+ 14637 1
+ 1576 9354
= 14654 14655
spec 8136 1469 8137
spec 14656 14635 14657
subst 14640 14642 14624 14653 14658
* 5 1480
* 331 1480
+ 14660 14661
* 17 2961
* 256 2961
+ 14663 14664
= 14665 1
+ 14634 14661
+ 14637 14664
= 14668 14654
= 14664 1
+ 3187 14589
+ 3432 14595
= 14672 1
+ 7205 14589
+ 7224 14595
= 14675 7251
spec 7840 117 7841
refl 14674
law 14678
subst 14676 14589 1266 14677 14679
+ 1 14595
= 14672 14681
refl 14671
law 14683
subst 14682 3187 7205 7842 14684
subst 14673 14674 14635 14680 14685
spec 3532 1 3533
spec 3617 117 14687
subst 14670 14671 14635 14686 14688
refl 14667
law 14690
subst 14669 14661 14635 14689 14691
+ 1 14664
= 14665 14693
= 14663 1
+ 59 1469
+ 69 8009
= 14697 10200
refl 14696
law 14699
subst 14698 59 64 9414 14700
spec 7391 1 7392
spec 72 117 14702
subst 14695 14696 14634 14701 14703
refl 14662
law 14705
subst 14694 14660 14634 14704 14706
subst 14666 14667 14636 14692 14707
* 14631 1
+ 70 3198
= 14709 14710
* 140 1
+ 676 59
= 14712 14713
all 14714
spec 80 5 1408
spec 14715 331 14716
spec 14711 1480 14717
subst 14633 14662 14636 14708 14718
subst 14633 14636 14624 14659 14719
* 14629 118
* 14631 2692
= 14722 14709
refl 14721
law 14724
subst 14723 118 1480 2939 14725
* 1 2692
= 14626 14727
spec 7484 5 7485
refl 14625
law 14730
subst 14728 831 14629 14729 14731
subst 14628 14721 14630 14726 14732
subst 14628 14630 14624 14720 14733
subst 14627 14625 14624 14734 14731
+ 7205 1469
+ 64 14736
+ 1266 14737
+ 7224 8009
+ 1576 14739
+ 1544 14740
= 14741 1
+ 1266 14736
+ 64 14743
+ 1544 14739
+ 1576 14745
= 14746 8026
= 14745 1
+ 1266 1469
+ 7205 14749
+ 1544 8009
+ 7224 14751
= 14752 7251
+ 1544 1
+ 1 1544
= 14754 14755
spec 15 1266 1408
spec 14756 1469 14757
refl 14750
law 14759
subst 14753 14749 14622 14758 14760
+ 1544 7251
+ 7224 14754
= 14762 14763
+ 1255 8
+ 1255 1
+ 5 14766
= 14765 14767
all 14768
spec 34 1266 1408
spec 14769 7205 14770
spec 14764 1469 14771
subst 14748 14750 14623 14761 14772
refl 14744
law 14774
subst 14747 14743 14623 14773 14775
+ 1544 8026
+ 1576 14754
= 14777 14778
spec 14769 64 14770
spec 14779 14736 14780
subst 14742 14744 14624 14776 14781
* 831 1
+ 1469 14783
+ 1266 14784
+ 1544 14614
= 14786 14754
= 14614 1
+ 64 7205
+ 1469 14789
+ 1576 7224
+ 8009 14791
= 14792 1
+ 1469 7205
+ 64 14794
+ 8009 7224
+ 1576 14796
= 14797 8026
spec 10201 7205 10202
refl 14795
law 14800
subst 14798 14794 14736 14799 14801
+ 8009 8026
= 14803 14655
spec 10363 64 10364
spec 14804 7205 14805
subst 14793 14795 14737 14802 14806
= 14614 9354
= 14613 1
* 14629 1
* 14631 5
= 14811 1
+ 59 3187
+ 69 3432
= 14814 1
+ 64 3187
+ 1576 3432
= 14817 8026
refl 14816
law 14819
subst 14818 3187 7205 7842 14820
= 14814 3499
refl 14813
law 14823
subst 14822 59 64 9414 14824
subst 14815 14816 14789 14821 14825
spec 14711 1 14717
subst 14812 14813 14789 14826 14827
= 14613 64
refl 14783
law 14830
subst 14829 831 14629 14729 14831
subst 14809 14810 14789 14828 14832
refl 14784
law 14834
subst 14808 14783 14789 14833 14835
subst 14788 14790 14737 14807 14836
refl 14785
law 14838
subst 14787 14784 14737 14837 14839
+ 1 14614
= 14615 14841
+ 14589 14784
refl 14843
law 14844
subst 14842 14589 1266 14677 14845
subst 14621 14785 14738 14840 14846
subst 14621 14738 14624 14782 14847
subst 14621 14624 14625 14735 14848
subst 14617 118 17 14620 14849
subst 14607 831 132 14612 14850
mp 14603 14604 14851
intro 14852
mp 14600 1408 14853
intro 14854
gen 14855
mp 121 1408 14856
intro 14857
dne 14858
mp 14594 1408 14859
intro 14860
gen 14861
mp 136 1408 14862
intro 14863
dne 14864
intro 14865
intro 14866
gen 14867
gen 14868
gen 14869
gen 14870
mp 163 14588 14871
intro 14872
+ 1217 1
= 14874 138
imp 14875 89
all 14876
imp 14877 89
+ 1220 1
= 14879 1217
imp 14880 89
all 14881
imp 14882 89
+ 1217 8
= 14884 138
spec 14881 8 1408
+ 1220 18
= 14887 1480
+ 7165 1
= 14887 14889
= 14887 1
+ 5 2665
+ 1 14892
+ 831 118
+ 7165 2692
= 1 14895
= 14895 1
+ 14629 1480
+ 14631 2961
= 14899 1
+ 1 2665
+ 5 14901
spec 32 2665 7634
+ 331 1480
+ 5 14904
+ 256 2961
+ 17 14906
= 14907 25
= 14906 1
+ 1 1217
+ 5 1220
= 14911 8
spec 7484 117 7485
refl 14910
law 14914
subst 14912 1217 2665 14913 14915
+ 432 8
+ 5 3439
= 14917 14918
all 14919
spec 34 331 1408
spec 14920 1 14921
spec 2633 117 14922
subst 14909 14910 14901 14916 14923
refl 14905
law 14925
subst 14908 14904 14901 14924 14926
+ 14631 1
+ 17 2631
= 14928 14929
spec 7281 331 7282
spec 14930 1480 14931
subst 14900 14905 14902 14927 14932
subst 14900 14902 14893 14903 14933
+ 14629 118
+ 14631 2692
= 14936 14928
refl 14935
law 14938
subst 14937 118 1480 2939 14939
+ 1 2692
= 14895 14941
refl 14894
law 14943
subst 14942 831 14629 14729 14944
subst 14897 14935 14898 14940 14945
subst 14897 14898 14893 14934 14946
subst 14896 14894 14893 14947 14944
+ 2665 13
+ 132 256
+ 14950 7332
= 14951 1
+ 1 14629
+ 117 14953
+ 5 14631
+ 132 14955
= 14956 1
+ 117 14629
+ 1 14958
+ 132 14631
+ 5 14960
= 14961 8
+ 132 25
= 14963 14543
spec 2949 5 2950
spec 14964 331 14965
refl 14959
law 14967
subst 14962 14958 14892 14966 14968
spec 2675 14629 7778
subst 14957 14959 14893 14969 14970
+ 331 13
+ 117 14972
+ 256 7332
+ 132 14974
= 14975 133
= 14974 1
+ 1 831
+ 5 7165
= 14979 8
refl 14978
law 14981
subst 14980 831 14629 14729 14982
spec 2633 5 14922
subst 14977 14978 14953 14983 14984
refl 14973
law 14986
subst 14976 14972 14953 14985 14987
+ 14950 1
+ 132 2631
= 14989 14990
= 3232 2946
all 14992
spec 23 117 1408
spec 14993 331 14994
spec 14991 13 14995
subst 14952 14973 14954 14988 14996
subst 14952 14954 14893 14971 14997
+ 2665 8
+ 14950 18
= 15000 14989
refl 14999
law 15002
subst 15001 8 13 7576 15003
+ 1 18
= 14887 15005
refl 14884
law 15007
subst 15006 1217 2665 14913 15008
subst 14891 14999 14949 15004 15009
subst 14891 14949 14893 14998 15010
subst 14891 14893 14894 14948 15011
subst 14890 118 17 14620 15012
subst 14888 831 132 14612 15013
mp 14885 14886 15014
intro 15015
mp 14883 1408 15016
intro 15017
gen 15018
mp 121 1408 15019
intro 15020
dne 15021
mp 14878 1408 15022
intro 15023
gen 15024
mp 136 1408 15025
intro 15026
dne 15027
intro 15028
intro 15029
gen 15030
gen 15031
gen 15032
gen 15033
mp 150 14873 15034
intro 15035
= 2673 17
spec 11740 8 1408
+ 331 18
= 15039 1
= 15039 13
= 1 5461
subst 15042 2692 117 1408 5598
refl 117
law 15044
subst 9154 117 2692 15043 15045
+ 1 2961
+ 5461 5
= 1 15048
= 15048 1
+ 5781 5
= 15051 1
+ 5 2936
spec 32 132 7634
+ 17 831
= 15055 25
spec 2621 1 2622
refl 2674
law 15058
subst 15056 133 2936 15057 15059
+ 5781 1
+ 17 2619
= 15061 15062
spec 7281 132 7282
spec 15063 1 15064
subst 15052 2674 15053 15060 15065
subst 15052 15053 15047 15054 15066
= 15048 13
spec 2621 5 2622
refl 2693
law 15070
subst 15068 2692 2961 15069 15071
subst 15050 2978 15047 15067 15072
subst 15049 2693 15047 15073 15071
+ 132 13
+ 331 7332
= 15076 1
+ 5 5461
= 15078 8
refl 14941
law 15080
subst 15079 2692 2961 15069 15081
spec 2634 1 2635
spec 2948 5 15083
subst 15077 14941 15047 15082 15084
= 15039 2619
refl 2673
law 15087
subst 15086 8 13 7576 15088
subst 15040 15075 15047 15085 15089
subst 15040 15047 2693 15074 15090
subst 15041 2692 117 15046 15091
subst 15040 118 17 14620 15092
mp 15037 15038 15093
intro 15094
mp 11742 1408 15095
intro 15096
gen 15097
mp 121 1408 15098
intro 15099
dne 15100
mp 6831 1408 15101
intro 15102
gen 15103
mp 121 1408 15104
intro 15105
dne 15106
intro 15107
intro 15108
gen 15109
gen 15110
gen 15111
mp 131 15036 15112
intro 15113
= 1514 1
spec 111 0 1408
= 2145 1
subst 15117 5 1 1408 2155
mp 15115 15116 15118
intro 15119
intro 15120
gen 15121
gen 15122
mp 116 15114 15123
intro 15124
= 1506 198
spec 105 51 1408
subst 1126 198 221 1528 14358
subst 1511 221 198 15128 1508
mp 15126 15127 15129
intro 15130
gen 15131
mp 108 15125 15132
intro 15133
spec 100 1 1408
spec 3 1 1408
mp 3 15135 15136
intro 15137
gen 15138
mp 103 15134 15139
intro 15140
= 1512 1
spec 95 0 1408
mp 15142 15143 1518
intro 15144
gen 15145
mp 98 15141 15146
intro 15147
* 1 0
= 15149 0
spec 90 0 1408
mul0 1
law 15152
mp 15150 15151 15153
intro 15154
gen 15155
mp 93 15148 15156
intro 15157
* 69 198
* 5 198
* 17 15160
= 15159 15161
imp 84 15162
all 15163
* 59 0
* 5 15149
= 15165 15166
ind 84
* 69 0
= 15169 1
* 5 0
* 17 0
= 15172 70
= 1 15171
refl 15149
law 15175
subst 15174 15149 0 15153 15176
refl 15171
law 15178
subst 15173 0 15149 15177 15179
= 1 15172
mul0 5
law 15182
subst 15181 15171 0 15183 15179
subst 2040 15171 15166 15180 15184
mul0 59
law 15186
subst 15170 0 15166 15185 15187
mp 15167 15168 15188
* 732 6
= 15190 1
+ 82 69
* 732 5
+ 15193 732
= 15194 1
+ 83 69
+ 10614 732
= 15197 1
+ 59 5
* 17 15199
+ 69 17
* 117 15201
= 15202 676
* 17 6
= 1 15204
mulS 5 1
law 15206
refl 15160
law 15208
subst 15205 15160 15199 15207 15209
refl 15200
law 15211
subst 15203 15199 15160 15210 15212
= 1 15202
+ 69 1
* 117 15215
+ 10614 676
= 15216 15217
spec 8200 59 8201
spec 15218 5 15219
subst 15214 15200 15196 15220 15212
subst 15198 15200 15161 15213 15221
= 15194 9718
refl 15192
law 15224
subst 15223 82 83 1408 15225
subst 15195 15196 15161 15222 15226
mulS 69 1
law 15228
subst 15191 15192 15161 15227 15229
intro 15230
gen 15231
mp 15164 15189 15232
gen 15233
gen 15234
mp 87 15158 15235
intro 15236
* 1163 5
= 15238 1
* 1 18
* 5 1163
= 15241 1
+ 1466 64
+ 1469 1576
= 15244 1
+ 70 64
+ 153 1576
+ 153 1
= 15247 15248
spec 66 1 1408
spec 65 5 15250
refl 15246
law 15252
subst 15249 64 59 15251 15253
= 15244 1591
spec 65 17 15250
refl 15243
law 15257
subst 15255 1466 70 15256 15258
subst 15245 15246 77 15254 15259
* 5 118
+ 1469 59
= 15261 15262
spec 73 17 7428
spec 15263 5 15264
subst 15242 15243 77 15260 15265
* 1163 1
* 1 1163
= 15267 15268
spec 66 18 1408
spec 15269 1 15270
subst 15239 15240 77 15266 15271
gen 15272
gen 15273
gen 15274
mp 81 15237 15275
intro 15276
* 17 14382
* 17 198
+ 69 15279
= 15278 15280
imp 72 15281
all 15282
* 5 1512
+ 59 15171
= 15284 15285
ind 72
* 17 1514
= 15288 1
= 69 1
+ 59 0
+ 69 0
= 15292 15215
refl 15291
law 15294
subst 15293 0 15171 15184 15295
= 1 15292
add0 59
law 15298
subst 15297 15291 59 15299 15295
subst 15290 15291 15285 15296 15300
= 15288 70
refl 15284
law 15303
subst 15302 1512 1 1518 15304
subst 15289 59 15285 15301 15305
mp 15286 15287 15306
* 117 14396
= 15308 1
* 17 9
s 18
* 117 15311
= 15312 1
+ 68 17
* 117 18
+ 15315 117
= 15316 1
+ 71 17
+ 732 153
+ 15319 117
= 15320 1
+ 70 17
+ 69 15322
+ 153 117
+ 732 15324
+ 732 1
= 15325 15326
* 117 6
= 1 15328
mulS 17 1
law 15330
refl 15279
law 15332
subst 15329 15279 15322 15331 15333
refl 15323
law 15335
subst 15327 15322 15279 15334 15336
+ 15319 1
+ 732 15248
= 15338 15339
+ 7981 5
+ 15341 1
+ 7981 8
= 15342 15343
all 15344
spec 23 69 1408
spec 15345 70 15346
spec 15340 17 15347
subst 15321 15323 15280 15337 15348
= 15316 1480
refl 15314
law 15351
subst 15350 68 71 1408 15352
subst 15317 15318 15280 15349 15353
mulS 17 8
law 15355
subst 15313 15314 15280 15354 15356
= 15308 676
addS 5 1
law 15359
refl 15278
law 15361
subst 15358 14382 9 15360 15362
subst 15309 15310 15280 15357 15363
intro 15364
gen 15365
mp 15283 15307 15366
gen 15367
gen 15368
mp 75 15277 15369
intro 15370
= 15160 1575
imp 65 15372
all 15373
= 15149 48
ind 65
= 15171 1
subst 15377 0 48 1431 15153
mp 15375 15376 15378
= 15204 1
= 15201 1
spec 62 1 1408
spec 61 5 15382
subst 1581 1575 1579 15383 1602
= 15201 42
refl 15199
law 15386
subst 15385 59 64 1408 15387
subst 15381 1579 1575 15384 15388
subst 15380 15199 1575 15389 15207
intro 15390
gen 15391
mp 15374 15379 15392
gen 15393
mp 67 15371 15394
intro 15395
* 6 198
+ 15160 198
= 15397 15398
imp 61 15399
all 15400
+ 15149 0
= 13018 15402
ind 61
= 13022 1
+ 15171 0
= 1 15406
add0 15149
law 15408
refl 15402
law 15410
subst 15407 15402 15149 15409 15411
subst 2040 15149 15402 15412 15177
subst 15405 0 15402 15413 13026
mp 15403 15404 15414
* 173 6
= 15416 1
+ 10165 173
= 15418 1
+ 60 6
+ 69 5
+ 15421 173
= 15422 1
+ 60 5
s 15424
+ 15421 17
s 15426
= 15427 1
+ 15199 1
s 15429
+ 15201 5
s 15431
= 15432 1
+ 15199 198
+ 15201 6
= 15435 14384
refl 15434
law 15437
subst 15436 15199 15160 15210 15438
= 1 15435
addS 15199 1
law 15441
subst 15440 15434 15430 15442 15438
subst 15433 15434 15398 15439 15443
= 15427 198
+ 15421 1
+ 15215 5
= 15446 15447
+ 814 1
+ 15326 5
= 15449 15450
all 15451
spec 29 59 1408
spec 15452 1 15453
spec 15448 5 15454
refl 15425
law 15456
subst 15445 15424 15429 15455 15457
subst 15428 15430 15398 15444 15458
addS 60 5
law 15460
subst 15423 15425 15398 15459 15461
= 15418 14388
subst 15463 58 60 1408 13146
subst 15419 15420 15398 15462 15464
mulS 6 1
law 15466
subst 15417 13144 15398 15465 15467
intro 15468
gen 15469
mp 15401 15415 15470
gen 15471
mp 63 15396 15472
intro 15473
* 51 198
= 15475 198
imp 56 15476
all 15477
= 14058 0
ind 56
mp 15479 15480 14138
* 51 6
= 15482 1
+ 55 51
+ 222 51
= 15485 1
+ 55 0
s 15487
+ 222 0
s 15489
= 15490 1
s 55
= 223 198
refl 15492
law 15494
subst 15493 55 1 1408 15495
= 15490 198
add0 55
law 15498
refl 15488
law 15500
subst 15497 15487 55 15499 15501
subst 15491 15492 198 15496 15502
addS 55 0
law 15504
subst 15486 15488 198 15503 15505
mulS 51 1
law 15507
subst 15483 15484 198 15506 15508
intro 15509
gen 15510
mp 15478 15481 15511
mp 57 15474 15512
intro 15513
= 7374 1
+ 15149 1
+ 15171 5
= 15517 1
= 15517 13
refl 15516
law 15520
subst 15519 15149 0 15153 15521
subst 15518 2 1 15136 15522
mulS 1 0
law 15524
subst 15515 15516 1 15523 15525
gen 15526
mp 54 15514 15527
intro 15528
* 0 198
= 15530 0
imp 49 15531
all 15532
* 0 0
= 15534 0
ind 49
mul0 0
law 15537
mp 15535 15536 15538
* 0 6
= 15540 1
+ 48 0
+ 1405 0
= 15543 1
add0 48
law 15545
subst 15544 48 0 1408 15546
mulS 0 1
law 15548
subst 15541 15542 0 15547 15549
intro 15550
gen 15551
mp 15533 15539 15552
mp 50 15529 15553
intro 15554
= 118 25
imp 15556 12124
= 133 8
= 132 5
imp 15558 15559
all 15560
spec 40 17 1408
spec 15561 5 15562
spec 15557 1 15563
= 140 1
= 14440 1
spec 14 5 1507
subst 15566 13 8 15567 1408
subst 15565 42 8 15568 14476
mp 36 15564 15569
intro 15570
gen 15571
gen 15572
gen 15573
mp 47 15555 15574
intro 15575
+ 17 198
= 15577 14382
imp 15578 37
imp 38 15579
all 15580
= 1514 1512
imp 15582 109
ind 38
subst 15117 1512 1 1518 1408
subst 4670 1514 1 15585 2158
intro 15586
mp 15583 15584 15587
= 14435 9
inj 25 8
law 15590
+ 117 6
= 15592 1
subst 15593 14382 9 15360 1408
= 1 15592
addS 17 1
law 15596
refl 15577
law 15598
subst 15595 15577 14435 15597 15599
subst 14438 15577 9 15594 15600
mp 15589 15591 15601
mp 36 1408 15602
intro 15603
intro 15604
gen 15605
mp 15581 15588 15606
gen 15607
gen 15608
mp 41 15576 15609
intro 15610
+ 117 18
= 15612 1
+ 1163 5
= 15614 1
+ 7332 1
+ 3286 1
= 15617 8053
spec 7281 17 7282
spec 15618 1 15619
= 15614 13
spec 1481 5 1482
refl 19
law 15623
subst 15621 18 7332 15622 15624
subst 15615 15616 31 15620 15625
= 1 15614
+ 1163 1
= 15628 8052
spec 2695 5 2696
spec 15629 1 15630
subst 15627 19 20 15631 15624
subst 15613 19 31 15626 15632
gen 15633
gen 15634
gen 15635
mp 35 15611 15636
intro 15637
+ 17 13
+ 140 17
= 1 15640
spec 2695 1 2696
spec 7280 5 15642
refl 26
law 15644
subst 15641 26 15639 15643 15645
= 15612 118
refl 20
law 15648
subst 15647 8 13 7576 15649
subst 15613 15639 26 15646 15650
subst 15615 20 26 15651 15631
gen 15652
gen 15653
gen 15654
mp 30 15638 15655
intro 15656
+ 18 198
+ 17 14382
= 15658 15659
imp 21 15660
all 15661
+ 8 0
+ 5 1512
= 15663 15664
ind 21
+ 18 0
= 15667 1
= 18 25
= 1 1514
refl 1512
law 15671
subst 15670 1512 1 1518 15672
refl 8
law 15674
subst 15669 1 1512 15673 15675
add0 8
law 15677
subst 15668 8 15664 15676 15678
mp 15665 15666 15679
+ 1163 6
= 15681 1
s 19
s 15614
= 15684 1
s 20
s 15612
= 15687 1
+ 17 9
+ 117 15311
= 15690 118
= 1 14396
subst 15692 14382 9 15360 14408
refl 15689
law 15694
subst 15691 9 14382 15693 15695
= 1 15690
addS 17 8
law 15698
subst 15697 15689 15686 15699 15695
subst 15688 15689 15659 15696 15700
= 15684 198
refl 15683
law 15703
subst 15702 19 20 1408 15704
subst 15685 15686 15659 15701 15705
addS 18 1
law 15707
subst 15682 15683 15659 15706 15708
intro 15709
gen 15710
mp 15662 15680 15711
gen 15712
gen 15713
mp 24 15657 15714
intro 15715
= 14382 9908
imp 14 15717
all 15718
= 1512 2
ind 14
= 1 3222
refl 2
law 15723
subst 15722 2 1 15136 15724
subst 15115 1 2 15725 1518
mp 15720 15721 15726
= 15311 1
s 13
= 1 9911
spec 11 1 1408
spec 10 5 15731
subst 15730 9908 15729 15732 9956
= 15311 198
refl 9
law 15735
subst 15734 8 13 1408 15736
subst 15728 15729 9908 15733 15737
subst 14397 9 9908 15738 15360
intro 15739
gen 15740
mp 15719 15727 15741
gen 15742
mp 16 15716 15743
intro 15744
+ 6 198
s 14382
= 15746 15747
imp 10 15748
all 15749
+ 198 0
= 15751 1513
ind 10
+ 6 0
= 15754 1
subst 14333 1 1512 15673 14358
add0 198
law 15757
subst 15755 198 1513 15756 15758
mp 15752 15753 15759
+ 173 6
= 15761 1
s 7
s 9914
= 15764 1
s 9
s 15311
= 15767 198
refl 15766
law 15769
subst 15768 9 14382 15693 15770
= 15764 198
refl 15763
law 15773
subst 15772 7 9 1408 15774
subst 15765 15766 15747 15771 15775
addS 6 1
law 15777
subst 15762 15763 15747 15776 15778
intro 15779
gen 15780
mp 15750 15760 15781
gen 15782
mp 12 15745 15783
intro 15784
+ 0 198
= 15786 198
imp 3 15787
all 15788
= 14155 0
ind 3
mp 15790 15791 14157
+ 0 6
= 15793 1
s 2
s 3222
= 15796 198
refl 15795
law 15798
subst 15797 2 1 1408 15799
addS 0 1
law 15801
subst 15794 15795 198 15800 15802
intro 15803
gen 15804
mp 15789 15792 15805
mp 4 15785 15806"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n2 * n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ (n2 * n1)) + n5) = (Nat.succ ((Nat.succ (n2 * n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n2 * n0)) * n4))) + (n2 * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n2 * n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ (n2 * n1)) + n5) = (Nat.succ ((Nat.succ (n2 * n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n2 * n0)) * n4))) + (n2 * n1))))))))))))) :=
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
