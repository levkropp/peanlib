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
  peanis_table% "v n2
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 3
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 0 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
s 0
+ 27 1
v n6
= 28 29
imp 30 5
all 31
imp 32 5
s 3
+ 34 1
v n3
* 27 36
s 37
= 35 38
imp 39 5
all 40
imp 41 5
v n4
* 1 38
+ 44 3
= 43 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
* 3 1
v n8
= 53 54
imp 55 5
all 56
imp 57 5
= 53 36
imp 59 5
all 60
imp 61 5
= 1 10
imp 62 63
imp 58 64
all 65
s 34
+ 67 1
s 27
* 69 36
s 70
= 68 71
imp 72 5
all 73
imp 74 5
* 1 71
+ 76 34
= 43 77
imp 78 5
all 79
imp 80 5
imp 81 5
imp 75 82
imp 83 5
imp 66 84
imp 66 5
= 35 71
imp 87 5
all 88
imp 89 5
+ 76 3
= 43 91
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
imp 33 103
all 104
all 105
s 36
+ 107 1
s 43
* 109 3
s 110
= 108 111
imp 112 5
all 113
imp 114 5
* 1 111
+ 116 36
= 0 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 115 122
imp 123 5
imp 124 5
imp 106 125
imp 126 5
imp 127 5
imp 26 128
imp 129 5
imp 130 5
all 131
imp 132 5
imp 133 5
all 134
imp 135 5
v n9
* 137 54
= 53 138
imp 139 5
all 140
imp 141 5
imp 142 64
all 143
imp 144 84
imp 144 5
imp 146 98
imp 147 5
imp 145 148
imp 149 5
imp 52 150
imp 33 151
all 152
all 153
imp 154 125
imp 155 5
imp 156 5
imp 26 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
imp 136 165
all 166
all 167
imp 8 168
all 169
all 170"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
+ 51 1
* 51 5
s 372
= 371 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 0
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
= 184 0
imp 387 89
all 388
imp 389 89
v n7
= 59 391
imp 392 89
all 393
imp 394 89
= 59 127
imp 396 89
all 397
imp 398 89
= 1 51
imp 399 400
imp 395 401
all 402
s 6
+ 404 1
s 183
* 406 127
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 6
= 142 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 403 421
imp 403 89
= 7 408
imp 424 89
all 425
imp 426 89
+ 413 5
= 142 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 423 435
imp 436 89
imp 422 437
imp 438 89
imp 322 439
imp 390 440
all 441
all 442
+ 276 1
= 444 373
imp 445 89
all 446
imp 447 89
+ 378 127
= 17 449
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 456 89
imp 443 457
imp 458 89
imp 459 89
imp 386 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
all 470
= 371 6
imp 472 89
all 473
imp 474 89
all 475
= 294 17
imp 477 89
all 478
imp 479 89
imp 480 89
imp 293 481
imp 482 89
imp 483 89
all 484
imp 485 89
all 486
all 487
imp 331 322
all 489
all 490
all 491
all 492
imp 322 89
all 494
imp 495 89
all 496
all 497
all 498
v n6
s 500
= 184 501
imp 502 89
all 503
imp 504 89
v n8
= 59 506
imp 507 89
all 508
imp 509 89
imp 510 401
all 511
imp 512 421
imp 512 89
imp 514 435
imp 515 89
imp 513 516
imp 517 89
imp 322 518
imp 505 519
all 520
all 521
s 253
* 523 5
s 524
= 444 525
imp 526 89
all 527
imp 528 89
* 1 525
+ 530 127
= 17 531
imp 532 89
all 533
imp 534 89
imp 535 89
imp 529 536
imp 537 89
imp 538 89
imp 522 539
imp 540 89
imp 541 89
imp 386 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
= 184 391
imp 551 89
all 552
imp 553 89
v n9
= 59 555
imp 556 89
all 557
imp 558 89
imp 559 401
all 560
imp 561 421
imp 561 89
imp 563 435
imp 564 89
imp 562 565
imp 566 89
imp 322 567
imp 554 568
all 569
all 570
* 256 5
s 572
= 444 573
imp 574 89
all 575
imp 576 89
* 1 573
+ 578 127
= 17 579
imp 580 89
all 581
imp 582 89
imp 583 89
imp 577 584
imp 585 89
imp 586 89
imp 571 587
imp 588 89
imp 589 89
imp 386 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
= 59 255
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 606 400
imp 602 607
all 608
imp 609 209
imp 609 89
imp 611 119
imp 612 89
imp 610 613
imp 614 89
imp 615 89
imp 598 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 550 621
all 622
all 623
all 624
= 254 573
imp 626 89
all 627
imp 628 89
+ 578 142
= 17 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 629 635
imp 636 89
imp 637 89
imp 571 638
imp 639 89
imp 640 89
imp 386 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
imp 598 119
imp 649 650
all 651
all 652
all 653
all 654
= 59 500
imp 656 89
all 657
imp 658 89
imp 659 401
all 660
imp 661 421
imp 661 89
imp 663 435
imp 664 89
imp 662 665
imp 666 89
imp 322 667
imp 390 668
all 669
all 670
imp 386 89
imp 671 672
imp 673 89
imp 674 89
imp 386 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
all 683
= 371 17
imp 685 89
all 686
imp 687 89
= 371 5
imp 689 89
all 690
imp 691 89
= 371 69
imp 693 89
all 694
imp 695 89
imp 692 696
imp 688 697
all 698
all 699
* 127 1
= 701 17
imp 702 89
all 703
imp 704 89
= 701 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 188 123
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 692 720
all 721
all 722
= 8 127
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 692 732
all 733
imp 136 89
imp 734 735
imp 736 89
imp 737 89
imp 692 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
imp 692 212
all 746
* 5 5
* 5 748
s 749
= 58 750
imp 751 89
all 752
imp 753 89
imp 692 754
all 755
* 127 17
* 757 59
* 163 70
= 758 759
all 760
all 761
all 762
all 763
= 371 142
imp 765 89
all 766
imp 767 89
= 8 142
imp 769 89
all 770
imp 771 89
imp 772 602
imp 692 773
all 774
= 25 127
imp 776 89
all 777
imp 778 89
* 183 255
s 780
* 781 5
* 276 255
s 783
* 784 1
s 785
= 782 786
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 249 793
imp 779 794
imp 775 795
imp 768 796
all 797
all 798
all 799
all 800
s 70
* 5 802
+ 803 1
* 17 804
s 805
s 69
* 807 802
= 806 808
all 809
all 810
all 811
imp 219 399
imp 692 813
all 814
= 7 127
imp 816 89
all 817
imp 818 89
* 6 142
s 820
* 821 1
* 338 17
s 823
= 822 824
imp 825 89
all 826
imp 827 89
imp 819 828
all 829
imp 830 89
all 831
imp 832 89
imp 815 833
imp 688 834
all 835
all 836
s 281
+ 757 5
* 838 839
+ 17 840
* 1 839
+ 842 17
* 843 276
+ 844 5
= 841 845
all 846
all 847
all 848
all 849
* 338 1
= 851 5
imp 852 89
all 853
imp 854 89
+ 255 5
= 856 344
imp 857 89
all 858
imp 859 89
imp 860 89
imp 342 861
imp 862 89
imp 855 863
imp 351 864
all 865
all 866
all 867
all 868
all 869
= 371 127
imp 871 89
all 872
imp 873 89
imp 727 606
imp 692 875
all 876
= 5 344
imp 878 89
all 879
imp 880 89
imp 881 89
imp 342 882
imp 883 89
= 184 255
imp 885 89
all 886
imp 887 89
* 183 500
s 889
= 7 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 5
= 391 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
= 127 896
imp 904 89
all 905
imp 906 89
imp 907 89
imp 894 908
imp 909 89
imp 903 910
imp 888 911
all 912
all 913
imp 914 89
imp 884 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 727 920
imp 877 921
imp 874 922
all 923
all 924
all 925
all 926
imp 322 772
all 928
all 929
all 930
all 931
= 143 5
imp 933 89
all 934
imp 935 89
* 183 142
s 937
= 7 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 5
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
imp 903 951
imp 888 952
all 953
all 954
imp 955 89
all 956
imp 957 89
imp 936 958
imp 734 959
imp 692 960
all 961
all 962
all 963
all 964
s 261
= 444 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
= 184 500
imp 980 89
all 981
imp 982 89
* 183 391
s 984
= 7 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 5
= 506 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
imp 998 322
imp 983 999
all 1000
all 1001
imp 1002 89
imp 979 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
all 1011
all 1012
all 1013
all 1014
* 183 506
s 1016
= 7 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 5
= 555 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 903
imp 888 1031
all 1032
all 1033
= 184 127
imp 1035 89
all 1036
imp 1037 89
= 255 944
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 942 1043
imp 1044 89
imp 1045 903
imp 1038 1046
imp 1034 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
imp 983 519
all 1056
all 1057
imp 979 89
imp 1058 1059
imp 1060 89
imp 1061 89
imp 386 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 606 401
all 1071
imp 1072 89
imp 1073 550
imp 1070 1074
all 1075
all 1076
all 1077
s 276
+ 1079 1
= 1080 525
imp 1081 89
all 1082
imp 1083 89
+ 530 276
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 522 1093
imp 1094 89
imp 1095 89
imp 386 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1072 1104
imp 1070 1105
all 1106
all 1107
all 1108
imp 1070 89
all 1110
imp 1111 89
all 1112
all 1113
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 568
all 1120
all 1121
s 256
* 1123 5
s 1124
= 444 1125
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
imp 386 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 1 6
imp 609 1151
= 1 5
imp 611 1153
imp 1154 89
imp 1152 1155
imp 1156 89
imp 1150 1157
imp 649 1158
all 1159
all 1160
all 1161
all 1162
= 70 5
imp 1164 89
all 1165
imp 1166 89
= 701 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 705 1172
all 1173
all 1174
all 1175
imp 731 400
imp 399 1177
all 1178
imp 606 1177
all 1180
imp 1179 1181
imp 705 1182
all 1183
all 1184
all 1185
imp 231 89
all 1187
imp 1188 89
imp 1189 206
all 1190
imp 731 731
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
imp 819 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 692 1212
all 1213
all 1214
= 17 0
= 1 127
imp 1216 1217
+ 701 5
= 1219 142
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 819 1224
imp 1225 89
imp 874 1226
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
imp 249 1244
imp 1245 89
imp 688 1246
imp 1247 89
imp 1238 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
all 1253
all 1254
imp 399 731
imp 606 1256
all 1257
imp 1258 89
imp 731 1259
imp 1260 89
imp 1261 89
imp 399 1262
imp 1263 89
imp 606 731
imp 399 1265
all 1266
imp 1267 89
imp 399 1268
imp 1269 89
imp 1270 89
imp 731 1271
imp 1272 89
imp 1264 1273
all 1274
all 1275
all 1276
= 701 18
imp 1278 89
all 1279
imp 1280 89
imp 1281 1171
imp 705 1282
all 1283
all 1284
all 1285
imp 1281 705
imp 1171 1287
all 1288
all 1289
all 1290
+ 17 163
+ 0 701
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
* 255 5
+ 142 1304
* 255 1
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
imp 602 731
imp 606 1374
all 1375
imp 1376 89
imp 606 1377
imp 1378 89
imp 1379 89
imp 399 1380
imp 1381 89
imp 399 1374
all 1383
imp 1384 89
imp 606 1385
imp 1386 89
imp 1387 89
imp 731 1388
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
+ 757 1
= 1402 142
imp 1403 89
imp 1401 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 874 1409
imp 1410 89
imp 1397 1411
imp 1412 89
imp 1206 1413
all 1414
all 1415
all 1416
all 1417
imp 1236 206
imp 688 1209
imp 1420 89
imp 1419 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
all 1426
all 1427
= 444 255
imp 1429 89
all 1430
imp 1431 89
* 142 127
+ 1433 17
= 1434 255
imp 1435 89
imp 1432 1436
imp 1437 89
= 7 255
imp 1439 89
all 1440
imp 1441 89
+ 1337 1
= 1443 255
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
imp 874 1462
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
+ 142 701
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
imp 768 1500
imp 1501 89
imp 1488 1502
imp 1503 89
imp 602 1265
all 1505
imp 1506 89
imp 399 1507
imp 1508 89
imp 1509 89
imp 606 1510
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
imp 779 1521
all 1522
all 1523
all 1524
all 1521
all 1526
* 757 1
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
= 701 255
imp 1543 89
all 1544
imp 1545 89
= 701 142
imp 1547 89
all 1548
imp 1549 89
imp 602 606
imp 659 1551
all 1552
imp 1553 89
imp 1550 1554
imp 1555 89
imp 1556 89
imp 1546 1557
imp 1558 89
* 17 255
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
imp 731 1593
imp 399 1594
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
imp 731 401
all 1606
= 59 757
imp 1608 89
all 1609
imp 1610 89
imp 1611 399
imp 399 1611
imp 1613 89
imp 1612 1614
imp 1615 89
imp 1607 1616
all 1617
all 1618
all 1619
imp 731 607
all 1621
imp 1611 731
imp 731 1611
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
* 555 506
= 59 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 401
all 1657
imp 1658 421
imp 1658 89
imp 1660 435
imp 1661 89
imp 1659 1662
imp 1663 89
imp 322 1664
imp 983 1665
all 1666
all 1667
imp 1668 1059
imp 1669 89
imp 1670 89
imp 386 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1070 1679
all 1680
imp 505 1665
all 1682
all 1683
imp 1684 539
imp 1685 89
imp 1686 89
imp 386 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 550 1695
all 1696
imp 1681 1697
all 1698
* 506 391
= 59 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 401
all 1705
imp 1706 421
imp 1706 89
imp 1708 435
imp 1709 89
imp 1707 1710
imp 1711 89
imp 322 1712
imp 390 1713
all 1714
all 1715
imp 1716 457
imp 1717 89
imp 1718 89
imp 386 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 468 1727
all 1728
ind 1681
imp 390 1665
all 1731
all 1732
imp 1733 457
imp 1734 89
imp 1735 89
imp 386 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 443 672
imp 1745 89
imp 1746 89
imp 386 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 390 519
all 1756
all 1757
imp 1758 672
imp 1759 89
imp 1760 89
imp 386 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1758 457
imp 1770 89
imp 1771 89
imp 386 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
= 0 1
imp 1780 1781
imp 1769 1782
imp 390 568
all 1784
all 1785
= 254 373
imp 1787 89
all 1788
imp 1789 89
+ 378 142
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1790 1796
imp 1797 89
imp 1798 89
imp 1786 1799
imp 1800 89
imp 1801 89
imp 386 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1786 457
imp 1811 89
imp 1812 89
imp 386 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 119
imp 1810 1822
all 1823
v n10
= 59 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 401
all 1830
imp 1831 421
imp 1831 89
imp 1833 435
imp 1834 89
imp 1832 1835
imp 1836 89
imp 322 1837
imp 554 1838
all 1839
all 1840
imp 1841 638
imp 1842 89
imp 1843 89
imp 386 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1841 587
imp 1853 89
imp 1854 89
imp 386 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 119
imp 1852 1864
all 1865
all 1866
hyp
spec 654 5 1868
spec 1867 0 1869
spec 1824 0 1870
spec 1783 1 1871
spec 683 5 1868
mp 1755 1872 1873
mp 468 1874 1868
spec 683 69 1868
subst 1744 0 1 1875 1876
intro 1877
gen 1878
mp 1729 1730 1879
imp 598 89
all 1881
imp 983 1838
all 1883
all 1884
imp 1885 1059
imp 1886 89
imp 1887 89
imp 386 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
spec 1113 17 1868
spec 1899 5 1900
* 1825 555
= 59 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 401
all 1907
imp 1908 421
imp 1908 89
imp 1910 435
imp 1911 89
imp 1909 1912
imp 1913 89
imp 322 1914
imp 1119 1915
all 1916
all 1917
= 254 1125
imp 1919 89
all 1920
imp 1921 89
+ 1130 142
= 17 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 89
imp 1918 1931
imp 1932 89
imp 1933 89
imp 386 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 554 1915
all 1943
all 1944
imp 1945 587
imp 1946 89
imp 1947 89
imp 386 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
s 506
= 184 1957
imp 1958 89
all 1959
imp 1960 89
v n11
* 1962 1825
= 59 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 401
all 1968
imp 1969 421
imp 1969 89
imp 1971 435
imp 1972 89
imp 1970 1973
imp 1974 89
imp 322 1975
imp 1961 1976
all 1977
all 1978
s 501
* 1980 5
s 1981
= 444 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 127
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1979 1996
imp 1997 89
imp 1998 89
imp 386 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1122 1931
imp 2008 89
imp 2009 89
imp 386 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 184 506
imp 2019 89
all 2020
imp 2021 89
imp 2022 1838
all 2023
all 2024
* 501 5
s 2026
= 254 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 142
= 17 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2040 89
imp 2025 2041
imp 2042 89
imp 2043 89
imp 386 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1961 1838
all 2053
all 2054
imp 2055 1996
imp 2056 89
imp 2057 89
imp 386 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 602 400
imp 659 2067
all 2068
imp 2069 1151
imp 2069 89
imp 2071 1153
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2066 2075
imp 2052 2076
= 184 555
imp 2078 89
all 2079
imp 2080 89
= 59 1962
imp 2082 89
all 2083
imp 2084 89
imp 2085 401
all 2086
imp 2087 421
imp 2087 89
imp 2089 435
imp 2090 89
imp 2088 2091
imp 2092 89
imp 322 2093
imp 2081 2094
all 2095
all 2096
* 1115 5
s 2098
= 254 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 142
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2097 2113
imp 2114 89
imp 2115 89
imp 386 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
s 555
= 184 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 2094
all 2130
all 2131
s 1115
* 2133 5
s 2134
= 444 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 127
= 17 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
imp 2148 89
imp 2132 2149
imp 2150 89
imp 2151 89
imp 386 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 659 400
imp 395 2161
all 2162
imp 2163 1151
imp 2163 89
imp 2165 1153
imp 2166 89
imp 2164 2167
imp 2168 89
imp 2160 2169
imp 2124 2170
all 2171
v n12
= 59 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 401
all 2178
imp 2179 421
imp 2179 89
imp 2181 435
imp 2182 89
imp 2180 2183
imp 2184 89
imp 322 2185
imp 554 2186
all 2187
all 2188
imp 2189 638
imp 2190 89
imp 2191 89
imp 386 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 1119 2186
all 2201
all 2202
imp 2203 1139
imp 2204 89
imp 2205 89
imp 386 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 510 607
all 2215
imp 2216 1151
imp 2216 89
imp 2218 1153
imp 2219 89
imp 2217 2220
imp 2221 89
imp 2214 2222
imp 2200 2223
all 2224
all 2225
spec 1162 127 1868
spec 2226 17 2227
spec 2172 1 2228
spec 2077 5 2229
mp 598 2230 1868
mp 2018 2231 1868
mp 612 1868 1868
intro 2233
intro 2234
mp 614 2232 2235
intro 2236
dne 2237
mp 611 2238 1868
refl 5
law 2240
subst 1237 5 1 2239 2241
* 500 255
= 59 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 607
all 2248
imp 2249 89
imp 2022 1976
all 2251
all 2252
= 444 2027
imp 2254 89
all 2255
imp 2256 89
+ 2032 127
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2257 2263
imp 2264 89
imp 2265 89
imp 2253 2266
imp 2267 89
imp 2268 89
imp 386 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
* 391 500
= 59 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 2067
all 2283
imp 2284 89
imp 2285 2007
imp 2277 2286
* 2173 1962
= 59 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 401
all 2293
imp 2294 421
imp 2294 89
imp 2296 435
imp 2297 89
imp 2295 2298
imp 2299 89
imp 322 2300
imp 983 2301
all 2302
all 2303
imp 2304 1059
imp 2305 89
imp 2306 89
imp 386 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 505 2301
all 2316
all 2317
imp 2318 539
imp 2319 89
imp 2320 89
imp 386 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 1708 2329
imp 2315 2330
all 2331
spec 1077 1433 1868
spec 2332 17 2333
spec 2287 1 2334
mp 1956 2335 1868
* 255 142
= 1339 2337
imp 2338 89
all 2339
imp 2340 89
= 1306 2243
imp 2342 89
all 2343
imp 2344 89
imp 2282 1177
all 2346
imp 659 1177
all 2348
imp 2347 2349
imp 2345 2350
* 500 1
= 2352 17
imp 2353 89
all 2354
imp 2355 89
imp 395 1177
all 2357
imp 1179 2358
imp 2356 2359
all 2360
spec 1185 127 1868
spec 2361 1433 2362
spec 2351 17 2363
* 127 142
= 2365 1433
spec 2339 142 1868
= 1 2337
* 1 255
= 1306 2369
spec 66 142 1868
spec 2370 127 2371
refl 1433
law 2373
subst 2368 1433 2365 2372 2374
mp 2366 2367 2375
intro 2376
mp 2341 2364 2377
mp 2249 2378 1868
mp 609 1868 2379
intro 2380
mp 2250 2336 2381
subst 2007 1 5 2242 2382
mp 1942 1868 2383
intro 2384
mp 610 1868 1868
intro 2386
intro 2387
mp 614 2232 2388
intro 2389
dne 2390
mp 609 2391 1868
subst 1237 5 208 2392 2241
= 1080 1982
imp 2394 89
all 2395
imp 2396 89
+ 1987 276
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
imp 2405 89
imp 1979 2406
imp 2407 89
imp 2408 89
imp 386 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2284 2417
imp 2277 2418
imp 2318 1093
imp 2420 89
imp 2421 89
imp 386 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 1706 2430
imp 2315 2431
all 2432
spec 1108 1433 1868
spec 2433 17 2434
spec 2419 1 2435
mp 1956 2436 1868
imp 659 607
all 2438
imp 2439 611
imp 2440 89
imp 2249 2441
imp 2441 2249
imp 2443 89
imp 2442 2444
imp 2349 89
imp 2358 2446
imp 2447 89
imp 2347 2448
imp 2448 2347
imp 2450 89
imp 2449 2451
imp 2452 89
* 506 127
= 59 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 1177
all 2459
imp 510 1177
all 2461
imp 2462 1641
imp 2463 89
imp 2460 2464
imp 2464 2460
imp 2466 89
imp 2465 2467
imp 2468 89
all 2469
spec 1650 142 1868
spec 2470 127 2471
spec 2453 17 2472
mp 2443 1868 1868
intro 2474
intro 2475
mp 2445 2473 2476
intro 2477
dne 2478
= 1306 142
imp 2480 89
all 2481
imp 2482 89
= 2352 255
imp 2484 89
all 2485
imp 2486 89
imp 2349 2358
imp 2487 2488
* 391 1
= 2490 17
imp 2491 89
all 2492
imp 2493 89
imp 1179 2462
imp 2494 2495
all 2496
spec 1185 142 1868
spec 2497 127 2498
spec 2489 17 2499
mp 2483 2500 1868
mp 609 2501 1868
mp 2439 1868 2502
mp 609 2503 1868
intro 2504
mp 2441 2479 2505
mp 2249 2437 2506
subst 2007 208 5 2393 2507
mp 1942 1868 2508
intro 2509
mp 611 2385 2510
intro 2511
dne 2512
intro 2513
imp 2025 2266
imp 2515 89
imp 2516 89
imp 386 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 2277
spec 2526 1 1868
mp 598 2527 1868
mp 1956 2514 2528
mp 1942 1868 2529
intro 2530
gen 2531
mp 1882 1901 2532
intro 2533
dne 2534
intro 2535
gen 2536
intro 2537
gen 2538
mp 1699 1880 2539
intro 2540
gen 2541
gen 2542
intro 2543
= 701 757
imp 2545 89
all 2546
imp 2547 89
= 1339 1433
imp 2549 89
all 2550
imp 2551 89
= 59 2337
imp 2553 89
all 2554
imp 2555 89
imp 2556 1177
all 2557
imp 602 1177
all 2559
imp 2558 2560
imp 2552 2561
= 1306 17
imp 2563 89
all 2564
imp 2565 89
imp 1179 2349
imp 2566 2567
all 2568
spec 1185 17 1868
spec 2569 69 2570
spec 2562 1 2571
= 69 69
spec 2546 5 1868
refl 69
law 2575
mp 2573 2574 2576
intro 2577
mp 2548 2572 2578
mp 1640 2579 1868
mp 1181 1868 2580
= 70 757
imp 2582 89
all 2583
imp 2584 89
= 701 1433
imp 2586 89
all 2587
imp 2588 89
imp 2558 1181
imp 2589 2590
= 1339 17
imp 2592 89
all 2593
imp 2594 89
imp 1179 2560
imp 2595 2596
all 2597
spec 1185 5 1868
spec 2598 69 2599
spec 2591 1 2600
* 5 17
= 2602 69
spec 2583 17 1868
= 1 757
* 1 127
= 701 2606
spec 66 17 1868
spec 2607 5 2608
subst 2605 69 2602 2609 2576
mp 2603 2604 2610
intro 2611
mp 2585 2601 2612
mp 1640 2613 1868
mp 1179 2581 2614
intro 2615
intro 2616
mp 1644 1868 2617
spec 1071 1 1868
imp 1638 399
imp 399 1638
imp 2621 89
imp 2620 2622
imp 731 2067
all 2624
imp 731 2161
all 2626
imp 2556 606
imp 606 2556
imp 2629 89
imp 2628 2630
imp 2631 89
imp 2627 2632
imp 395 400
imp 731 2634
all 2635
* 500 17
= 59 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 731
imp 731 2641
imp 2643 89
imp 2642 2644
imp 2645 89
imp 2636 2646
all 2647
spec 1630 127 1868
spec 2648 17 2649
spec 2633 1 2650
imp 399 2067
all 2652
= 70 127
imp 2654 89
all 2655
imp 2656 89
imp 1181 1179
imp 2657 2658
spec 1185 1 1868
spec 1184 5 2660
spec 2659 127 2661
mp 731 2662 1868
imp 602 401
all 2664
imp 2349 2627
spec 1633 127 1868
spec 2666 5 2667
mp 2665 2668 1868
mp 2653 2663 2669
mp 2625 2651 2670
mp 2620 1868 1868
intro 2672
intro 2673
mp 2623 2671 2674
intro 2675
dne 2676
mp 1638 2677 1868
mp 399 2619 2678
mp 731 2679 1868
intro 2680
intro 2681
gen 2682
intro 2683
mp 1179 1868 1868
intro 2685
intro 2686
mp 1642 1868 2687
intro 2688
dne 2689
mp 1179 2684 2690
intro 2691
mp 1181 1868 1868
intro 2693
intro 2694
mp 1642 1868 2695
intro 2696
dne 2697
mp 1181 2692 2698
intro 2699
mp 1643 2700 1868
intro 2701
mp 1645 2618 2702
intro 2703
gen 2704
gen 2705
gen 2706
mp 1651 2544 2707
intro 2708
mp 399 2619 1868
mp 731 2710 1868
intro 2711
intro 2712
gen 2713
intro 2714
gen 2715
gen 2716
mp 1634 2709 2717
intro 2718
imp 1574 731
imp 731 1574
imp 2721 89
imp 2720 2722
= 59 2365
imp 2724 89
all 2725
imp 2726 89
imp 2727 399
imp 399 2727
imp 2729 89
imp 2728 2730
imp 2731 89
imp 2625 2732
= 59 161
imp 2734 89
all 2735
imp 2736 89
imp 2737 606
imp 606 2737
imp 2739 89
imp 2738 2740
imp 2741 89
imp 1607 2742
all 2743
spec 1619 5 1868
spec 2744 17 2745
spec 2733 1 2746
mp 1622 2747 1868
mp 2720 1868 1868
intro 2749
intro 2750
mp 2723 2748 2751
intro 2752
dne 2753
subst 1167 69 2602 2609 1868
mp 1574 2754 2755
intro 2756
mp 1623 1868 2757
= 70 163
imp 2759 89
all 2760
imp 2761 89
imp 2657 2762
spec 712 1 1868
spec 711 5 2764
spec 2763 17 2765
mp 731 2766 1868
subst 1167 2602 69 2610 2767
intro 2768
mp 1624 2758 2769
intro 2770
intro 2771
gen 2772
gen 2773
gen 2774
mp 1631 2719 2775
intro 2776
* 17 51
spec 53 17 1868
= 59 163
imp 2780 89
all 2781
imp 2782 89
imp 399 1593
imp 731 2784
all 2785
imp 2786 89
imp 1589 2787
imp 2788 89
imp 2789 89
imp 97 2790
imp 2791 89
= 55 127
imp 2793 89
all 2794
imp 2795 89
imp 606 1593
imp 399 2797
all 2798
imp 2799 89
imp 2796 2800
imp 2801 89
imp 2802 89
imp 1589 2803
imp 2804 89
* 142 51
= 59 2806
imp 2807 89
all 2808
imp 2809 89
imp 1638 2810
imp 2737 2811
imp 2805 2812
= 55 142
imp 2814 89
all 2815
imp 2816 89
imp 602 1593
imp 606 2818
all 2819
imp 2820 89
imp 2817 2821
imp 2822 89
imp 2823 89
imp 2796 2824
imp 2825 89
= 59 2778
imp 2827 89
all 2828
imp 2829 89
imp 1569 2830
imp 1574 2831
imp 2826 2832
all 2833
imp 659 606
imp 602 2835
all 2836
imp 2837 89
imp 1546 2838
imp 2839 89
imp 2840 89
imp 1550 2841
imp 2842 89
imp 1564 1574
imp 1569 2844
imp 2843 2845
all 2846
all 2847
spec 1581 1 1868
spec 1580 5 2849
spec 2848 51 2850
spec 2834 17 2851
spec 2813 1 2852
spec 1604 1 1868
spec 1603 5 2854
mp 1607 2855 1868
mp 2792 2853 2856
* 1 17
= 2858 70
spec 2781 17 1868
= 1 163
spec 2607 1 2608
refl 70
law 2863
subst 2861 70 2858 2862 2864
mp 2859 2860 2865
intro 2866
mp 2783 2857 2867
mp 1611 2868 1868
subst 1167 2778 17 2779 2869
intro 2870
mp 1612 1868 2871
= 70 142
imp 2873 89
all 2874
imp 2875 89
= 70 1337
imp 2877 89
all 2878
imp 2879 89
imp 2876 2880
spec 711 17 2764
spec 2881 5 2882
mp 399 2883 1868
intro 2884
mp 1613 2872 2885
intro 2886
intro 2887
gen 2888
gen 2889
gen 2890
mp 1620 2777 2891
intro 2892
spec 97 5 1868
mp 1589 1868 2894
spec 97 1 1868
mp 97 1868 2896
spec 1584 1 1868
spec 1583 51 2898
mp 400 2899 2711
intro 2900
intro 2901
gen 2902
mp 1596 2897 2903
intro 2904
mp 1599 2895 2905
intro 2906
intro 2907
gen 2908
gen 2909
mp 1605 2893 2910
intro 2911
spec 92 5 1868
subst 1171 5 1 1868 2913
intro 2914
gen 2915
gen 2916
mp 1585 2912 2917
intro 2918
imp 1236 89
* 127 500
= 59 2921
imp 2922 89
all 2923
imp 2924 89
* 127 255
= 59 2926
imp 2927 89
all 2928
imp 2929 89
* 142 391
= 59 2931
imp 2932 89
all 2933
imp 2934 89
* 142 500
= 59 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 731
imp 2935 2941
all 2942
imp 2943 89
imp 2930 2944
imp 2945 89
imp 2946 89
imp 2925 2947
imp 2948 89
imp 2949 89
all 2950
* 255 506
= 59 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 1256
all 2957
imp 2958 89
imp 731 2959
imp 2960 89
imp 2961 89
imp 2935 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
* 5 127
* 5 142
spec 1526 2969 1868
spec 2967 2968 2970
= 70 2365
imp 2972 89
all 2973
imp 2974 89
= 701 2926
imp 2976 89
all 2977
imp 2978 89
= 701 2921
imp 2980 89
all 2981
imp 2982 89
mp 2946 1868 1868
intro 2984
intro 2985
mp 2948 1868 2986
intro 2987
dne 2988
mp 2943 1868 1868
intro 2990
intro 2991
mp 2945 2989 2992
intro 2993
dne 2994
spec 2942 17 2995
= 1560 1560
spec 2981 255 1868
refl 1560
law 2999
mp 2997 2998 3000
intro 3001
mp 2983 2996 3002
= 1565 1565
spec 2977 142 1868
refl 1565
law 3006
mp 3004 3005 3007
intro 3008
mp 2979 3003 3009
* 142 255
= 701 3011
imp 3012 89
all 3013
imp 3014 89
= 70 3011
imp 3016 89
all 3017
imp 3018 89
= 1339 5
imp 3020 89
all 3021
imp 3022 89
imp 1171 3023
imp 1364 3024
= 1306 5
imp 3026 89
all 3027
imp 3028 89
imp 1167 3029
imp 2566 3030
all 3031
spec 1175 17 1868
spec 3032 5 3033
spec 3025 2365 3034
= 701 2936
imp 3036 89
all 3037
imp 3038 89
= 701 2931
imp 3040 89
all 3041
imp 3042 89
* 255 391
= 59 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 399
imp 2956 3049
= 70 2936
imp 3051 89
all 3052
imp 3053 89
all 3050
imp 3055 89
imp 3054 3056
= 70 2931
imp 3058 89
all 3059
imp 3060 89
imp 3057 89
imp 3062 89
imp 3061 3063
mp 3062 1868 1868
intro 3065
intro 3066
mp 3064 1868 3067
intro 3068
dne 3069
mp 3055 1868 1868
intro 3071
intro 3072
mp 3057 3070 3073
intro 3074
dne 3075
spec 3050 17 3076
mp 3043 3077 1868
mp 3039 3078 1868
mp 705 3035 3079
* 255 500
= 59 3081
imp 3082 89
all 3083
imp 3084 89
* 255 17
* 3086 1
= 3087 1304
imp 3088 89
all 3089
imp 3090 89
imp 1167 3091
* 2637 1
* 500 5
= 3093 3094
imp 3095 89
all 3096
imp 3097 89
imp 1167 3098
all 3099
spec 1535 127 1868
spec 3100 1 3101
spec 3092 142 3102
imp 395 659
imp 510 3104
= 1306 500
imp 3106 89
all 3107
imp 3108 89
all 3105
imp 3110 89
imp 3109 3111
= 1306 391
imp 3113 89
all 3114
imp 3115 89
imp 3112 89
imp 3117 89
imp 3116 3118
mp 3117 1868 1868
intro 3120
intro 3121
mp 3119 1868 3122
intro 3123
dne 3124
mp 3110 1868 1868
intro 3126
intro 3127
mp 3112 3125 3128
intro 3129
dne 3130
spec 3105 1 3131
* 1337 1
= 3133 2931
imp 3134 89
all 3135
imp 3136 89
imp 1486 89
= 142 0
imp 3139 89
imp 3091 1167
imp 3140 3141
= 255 0
imp 3143 89
imp 3098 1167
imp 3144 3145
all 3146
spec 1541 127 1868
spec 3147 1 3148
spec 3142 500 3149
mp 3138 3150 1868
= 1 1337
refl 701
law 3153
subst 3152 701 5 1868 3154
mp 3061 1868 1868
intro 3156
intro 3157
mp 3064 1868 3158
intro 3159
dne 3160
subst 2956 5 701 3155 3161
mp 3137 3151 3162
mp 395 3132 3163
= 3133 2936
imp 3165 89
all 3166
imp 3167 89
spec 3142 255 3149
mp 3138 3169 1868
mp 3054 1868 1868
intro 3171
intro 3172
mp 3057 3070 3173
intro 3174
dne 3175
subst 3048 5 701 3155 3176
mp 3168 3170 3177
mp 659 3164 3178
mp 602 3103 3179
subst 3085 701 5 1868 3180
mp 3019 3080 3181
mp 3015 1868 3182
intro 3183
gen 3184
mp 1170 3010 3185
intro 3186
dne 3187
mp 2975 1868 3188
intro 3189
gen 3190
mp 2951 2971 3191
intro 3192
dne 3193
mp 1574 1868 3194
intro 3195
= 1 1570
= 2606 0
subst 1237 5 0 1868 2241
spec 49 17 1868
subst 3198 0 5 3199 3200
refl 2602
law 3202
subst 3197 2602 0 3201 3203
spec 102 1 1868
subst 1167 0 2602 3204 3205
mp 1574 1868 3206
intro 3207
mp 2920 3196 3208
intro 3209
dne 3210
intro 3211
intro 3212
intro 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1582 2919 3219
intro 3220
spec 703 1 1868
= 142 208
imp 3223 89
all 3224
spec 213 127 1868
mp 3138 3226 1868
= 163 17
* 163 208
= 3229 235
* 161 208
* 127 208
= 3231 3232
= 161 127
imp 3233 3234
* 255 127
* 3236 208
= 3237 236
= 3236 5
imp 3238 3239
all 3240
spec 244 163 1868
spec 3241 17 3242
spec 3235 1 3243
* 161 1
= 3245 701
* 161 255
= 3247 1
* 1433 5
* 2337 17
= 3250 1
spec 2370 17 2371
subst 3251 161 1565 3252 1868
* 5 2365
= 1 3250
* 2365 5
* 3011 17
= 3257 1
* 127 2969
* 142 1560
= 3260 1
* 2968 142
* 1565 1
* 17 1339
= 3263 3264
* 163 1
* 127 59
= 3266 3267
all 3268
spec 86 5 1868
spec 3269 127 3270
spec 3265 142 3271
* 163 142
= 3247 2369
* 1 142
= 1339 3275
spec 66 127 1868
spec 3276 5 3277
refl 3273
law 3279
subst 3274 163 2968 3278 3280
= 1 3247
* 142 70
= 3245 3283
* 1304 1
* 255 59
= 3285 3286
all 3287
spec 86 127 1868
spec 3288 5 3289
spec 3284 142 3290
subst 3282 3273 3259 3291 3280
subst 3261 3273 3262 3281 3292
subst 3261 3262 3254 3272 3293
* 127 1337
* 142 3086
= 3296 1339
spec 2370 5 2371
refl 3295
law 3299
subst 3297 1337 2969 3298 3300
* 3011 1
* 142 1306
= 3302 3303
spec 3288 142 3289
spec 3304 5 3305
subst 3258 3295 3259 3301 3306
subst 3258 3259 3254 3294 3307
= 3250 2858
refl 3249
law 3310
subst 3309 1433 2365 2372 3311
subst 3251 3256 3254 3308 3312
subst 3255 3249 3254 3313 3311
subst 3248 3262 3254 3272 3281
subst 3248 3254 3249 3314 3315
subst 3248 3249 1565 3253 3316
subst 3246 142 208 1868 3317
mp 3230 3244 3318
mp 3228 1868 3319
intro 3320
gen 3321
mp 3225 3227 3322
intro 3323
dne 3324
mp 1164 3222 3325
intro 3326
mp 705 1868 3327
intro 3328
gen 3329
mp 1531 1868 3330
intro 3331
dne 3332
intro 3333
intro 3334
gen 3335
gen 3336
gen 3337
mp 1542 3221 3338
intro 3339
* 1433 1
= 3341 161
imp 3342 89
all 3343
imp 3344 89
spec 3343 1 1868
= 3249 1
* 127 70
* 142 163
= 3349 1339
refl 3348
law 3351
subst 3350 70 5 1868 3352
* 1 1570
= 1 3349
= 3349 1
* 127 2858
* 142 2968
= 3358 1
* 1 757
* 5 1433
= 3361 59
spec 3276 17 3277
refl 3360
law 3364
subst 3362 757 1570 3363 3365
* 2606 17
* 2969 1
* 5 1339
= 3368 3369
spec 86 1 1868
spec 85 127 3371
spec 3370 17 3372
* 701 17
* 1337 127
= 3375 2606
spec 3276 1 3277
refl 3374
law 3378
subst 3376 701 2606 3377 3379
= 1 3375
* 142 59
= 3133 3382
spec 3288 1 3289
spec 3383 17 3384
subst 3381 3374 3357 3385 3379
subst 3359 3374 3367 3380 3386
subst 3359 3367 3360 3373 3387
subst 3359 3360 3354 3366 3388
subst 3350 70 2858 2862 3352
subst 3356 3357 3354 3389 3390
subst 3355 3348 3354 3391 3352
* 1570 1
= 3256 1
* 17 2606
= 3259 1
* 2858 127
* 2968 1
* 5 701
= 3398 3399
spec 85 17 3371
spec 3400 127 3401
* 70 127
= 3273 3275
refl 3403
law 3405
subst 3404 70 2858 2862 3406
= 1 3273
all 3383
spec 86 17 1868
spec 3409 1 3410
spec 3268 127 3411
subst 3408 3403 3395 3412 3406
subst 3396 3403 3397 3407 3413
subst 3396 3397 3354 3402 3414
* 17 701
= 3295 701
refl 3416
law 3418
subst 3417 701 2606 3377 3419
* 2365 1
* 127 1339
= 3421 3422
spec 3409 127 3410
spec 3423 1 3424
subst 3394 3416 3395 3420 3425
subst 3394 3395 3354 3415 3426
= 3249 64
refl 1528
law 3429
subst 3428 757 1570 3363 3430
subst 3347 3393 3354 3427 3431
subst 3347 3354 3348 3392 3432
subst 3347 3348 163 3353 3433
mp 1529 3346 3434
intro 3435
mp 3345 1868 3436
intro 3437
gen 3438
mp 1166 1868 3439
intro 3440
dne 3441
intro 3442
gen 3443
gen 3444
gen 3445
mp 1536 3340 3446
intro 3447
= 25 17
imp 3449 89
all 3450
imp 3451 89
= 128 127
imp 3453 89
all 3454
imp 3455 89
imp 602 1256
all 3457
imp 3458 89
imp 731 3459
imp 3460 89
imp 3461 89
imp 606 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3456 3467
= 25 142
imp 3469 89
all 3470
imp 3471 89
imp 3472 1521
all 3473
spec 1524 5 1868
spec 3474 5 3475
spec 3468 1 3476
spec 107 5 1868
mp 3452 3477 3478
gen 3479
gen 3480
mp 1527 3448 3481
intro 3482
= 25 276
imp 3484 89
all 3485
imp 3486 89
imp 3487 1521
all 3488
all 3489
imp 1524 3490
all 3491
= 25 0
imp 3493 89
all 3494
imp 3495 89
imp 3496 1521
all 3497
all 3498
ind 1524
imp 399 1192
all 3501
imp 3502 89
imp 92 3503
imp 3504 89
imp 3505 89
imp 731 3506
imp 3507 89
spec 1519 1 1868
= 70 17
imp 3510 89
all 3511
imp 3512 89
imp 399 399
imp 731 3514
all 3515
imp 3516 89
imp 3513 3517
imp 3518 89
imp 3519 89
imp 1167 3520
imp 3521 89
spec 1190 5 1868
mp 3496 3523 1868
subst 1237 5 0 3524 2241
spec 1200 1 1868
subst 3522 0 5 3525 3526
mp 3508 3509 3527
intro 3528
intro 3529
gen 3530
gen 3531
mp 3499 3500 3532
imp 1216 1153
= 1219 17
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 819 3539
imp 3540 89
imp 874 3541
imp 3542 89
imp 3534 3543
imp 3544 89
imp 3545 89
all 3546
spec 1254 1 1868
spec 1253 5 3548
imp 1512 89
all 3550
imp 3551 89
imp 1390 89
all 3553
= 25 255
imp 3555 89
all 3556
imp 3557 89
imp 3558 1521
= 25 500
imp 3560 89
all 3561
imp 3562 89
imp 3563 1521
all 3564
spec 3565 1 1868
spec 3559 17 3566
= 7 253
imp 3568 89
all 3569
imp 3570 89
spec 715 1 1868
spec 714 127 3572
= 128 253
imp 3574 89
all 3575
imp 3576 89
imp 936 201
imp 1492 3578
= 444 17
imp 3580 89
all 3581
imp 3582 89
= 444 5
imp 3584 89
all 3585
imp 3586 89
imp 123 3587
imp 3583 3588
all 3589
spec 140 208 1868
spec 3590 17 3591
spec 3579 276 3592
mp 3542 1868 1868
intro 3594
intro 3595
mp 3544 1868 3596
intro 3597
dne 3598
= 0 17
imp 3600 89
= 2 127
imp 3602 89
all 3603
imp 3604 89
imp 1781 89
imp 3606 692
imp 112 3607
spec 225 0 1868
spec 3608 17 3609
spec 112 17 1868
mp 3605 3610 3611
refl 0
law 3613
subst 206 0 17 1868 3614
mp 1216 1868 3615
intro 3616
mp 3601 3612 3617
mp 874 3599 3618
mp 819 1868 1868
intro 3620
intro 3621
mp 3540 3619 3622
intro 3623
dne 3624
mp 819 3593 3625
mp 3577 3626 1868
mp 3571 3573 3627
mp 772 3567 3628
imp 659 1374
all 3630
imp 3631 89
imp 606 3632
imp 3633 89
imp 3634 89
imp 602 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
spec 3638 1 1868
= 17 127
imp 3139 3642
= 371 255
imp 3644 89
all 3645
imp 3646 89
+ 1306 127
= 3648 142
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 1432 3653
imp 3654 89
imp 3647 3655
imp 3656 89
imp 3643 3657
imp 3658 89
imp 659 731
imp 606 3660
all 3661
imp 3662 89
imp 602 3663
imp 3664 89
imp 3665 89
imp 399 3666
imp 3667 89
imp 3668 3637
imp 3659 3669
= 5 142
imp 3143 3671
= 371 500
imp 3673 89
all 3674
imp 3675 89
+ 2352 17
= 3677 255
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 983 3682
imp 3683 89
imp 3676 3684
imp 3685 89
imp 3672 3686
imp 3687 89
imp 395 731
imp 399 3689
all 3690
imp 3691 89
imp 659 3692
imp 3693 89
imp 3694 89
imp 731 3695
imp 3696 89
imp 395 3660
all 3698
imp 3699 89
imp 602 3700
imp 3701 89
imp 3702 89
imp 659 3703
imp 3704 89
imp 3697 3705
imp 3688 3706
all 3707
= 500 0
imp 3709 1487
= 371 391
imp 3711 89
all 3712
imp 3713 89
+ 2490 17
= 3715 127
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 554 3720
imp 3721 89
imp 3714 3722
imp 3723 89
imp 3710 3724
imp 3725 89
imp 510 731
imp 399 3727
all 3728
imp 3729 89
imp 395 3730
imp 3731 89
imp 3732 89
imp 731 3733
imp 3734 89
imp 510 1265
all 3736
imp 3737 89
imp 399 3738
imp 3739 89
imp 3740 89
imp 395 3741
imp 3742 89
imp 3735 3743
imp 3726 3744
all 3745
all 3746
spec 1517 127 1868
spec 3747 17 3748
spec 3708 5 3749
spec 3670 1 3750
mp 1504 3751 1868
mp 1390 3752 1868
mp 1512 3641 3753
intro 3754
mp 3640 1868 3755
intro 3756
gen 3757
mp 3554 3629 3758
intro 3759
dne 3760
mp 3552 1868 3761
intro 3762
gen 3763
mp 3547 3549 3764
intro 3765
dne 3766
mp 1521 1868 3767
intro 3768
subst 3522 0 5 3199 3526
mp 3508 3509 3770
intro 3771
mp 1521 1868 3772
intro 3773
mp 2920 3769 3774
intro 3775
dne 3776
intro 3777
gen 3778
gen 3779
intro 3780
gen 3781
mp 3492 3533 3782
mp 1525 3483 3783
intro 3784
imp 602 3660
all 3786
imp 3787 89
imp 602 3788
imp 3789 89
imp 3790 89
imp 606 3791
imp 3792 89
imp 3793 3637
imp 659 1256
all 3795
imp 3796 89
imp 731 3797
imp 3798 89
imp 3799 89
imp 602 3800
imp 3801 89
imp 399 3660
all 3803
imp 3804 89
imp 602 3805
imp 3806 89
imp 3807 89
imp 731 3808
imp 3809 89
imp 3802 3810
all 3811
spec 1276 17 1868
spec 3812 127 3813
spec 3794 1 3814
+ 142 1306
= 1315 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
+ 142 3094
+ 255 2352
= 3824 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3668 3793
imp 3832 3833
* 391 5
+ 255 3835
+ 127 2490
= 3836 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 602 3689
all 3845
imp 3846 89
imp 659 3847
imp 3848 89
imp 3849 89
imp 606 3850
imp 3851 89
imp 3852 3697
imp 3844 3853
all 3854
* 506 5
+ 142 3856
* 506 1
+ 127 3858
= 3857 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 606 3727
all 3867
imp 3868 89
imp 395 3869
imp 3870 89
imp 3871 89
imp 399 3872
imp 3873 89
imp 3874 3735
imp 3866 3875
all 3876
all 3877
spec 1395 127 1868
spec 3878 5 3879
spec 3855 17 3880
spec 3834 1 3881
imp 3139 1217
+ 1306 5
= 3884 142
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 1442 3889
imp 3890 89
imp 3647 3891
imp 3892 89
imp 3883 3893
imp 3894 89
+ 17 3094
= 3896 3825
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3895 3903
= 1 142
imp 1236 3905
= 1239 255
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 249 3911
imp 3912 89
imp 688 3913
imp 3914 89
imp 3906 3915
imp 3916 89
+ 500 701
= 1292 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3917 3925
all 3926
spec 1484 17 1868
spec 3927 127 3928
spec 3904 5 3929
mp 1504 3930 1868
mp 3823 3882 3931
mp 1390 3932 1868
mp 1382 3815 3933
intro 3934
intro 3935
gen 3936
gen 3937
gen 3938
gen 3939
mp 1518 3785 3940
intro 3941
imp 1216 206
+ 163 1
= 3944 142
imp 3945 89
imp 1401 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 874 3951
imp 3952 89
imp 3943 3953
imp 3954 89
imp 3955 89
all 3956
= 1202 255
imp 3958 89
imp 819 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 688 3964
imp 3965 89
imp 1419 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
spec 1427 17 1868
spec 3971 5 3972
+ 255 1339
= 1338 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
spec 3979 1 1868
+ 5 70
* 17 0
+ 127 3984
= 3983 3985
spec 1476 0 1868
= 1292 1
+ 163 17
= 3989 1
* 127 0
+ 142 3991
= 1 3992
= 3992 1
+ 127 0
add0 127
law 3996
= 3992 143
mul0 17
law 3999
refl 3985
law 4001
subst 3998 3984 0 4000 4002
subst 3994 3995 127 3997 4003
subst 3993 3985 127 4004 4002
= 5 127
imp 1216 4006
+ 701 17
= 4008 142
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 1038 4013
imp 4014 89
imp 874 4015
imp 4016 89
imp 4007 4017
imp 4018 89
imp 1486 1236
= 162 255
imp 4021 89
imp 1442 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 768 4027
imp 4028 89
imp 4020 4029
imp 4030 89
imp 1486 3905
+ 1339 5
= 4033 255
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 1401 4038
imp 4039 89
imp 768 4040
imp 4041 89
imp 4032 4042
imp 4043 89
imp 4044 3945
imp 4031 4045
imp 3139 1236
= 7 500
imp 4048 89
all 4049
imp 4050 89
+ 3086 1
= 4052 500
imp 4053 89
imp 4051 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 3647 4059
imp 4060 89
imp 4047 4061
imp 4062 89
= 1 255
imp 3139 4064
= 3884 500
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 1442 4070
imp 4071 89
imp 3647 4072
imp 4073 89
imp 4065 4074
imp 4075 89
imp 4076 1444
imp 4063 4077
all 4078
= 1402 391
imp 4080 89
imp 1401 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 874 4086
imp 4087 89
imp 1397 4088
imp 4089 89
= 1 500
imp 1216 4091
= 1219 391
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 819 4097
imp 4098 89
imp 874 4099
imp 4100 89
imp 4092 4101
imp 4102 89
= 1202 500
imp 4103 4104
imp 4090 4105
all 4106
all 4107
spec 1472 127 1868
spec 4108 17 4109
spec 4079 1 4110
spec 4046 5 4111
mp 3955 4112 1868
mp 4019 4113 1868
subst 3990 127 3985 4005 4114
+ 2858 5
= 1 3989
= 3989 42
refl 1239
law 4119
subst 4118 70 2858 2862 4120
subst 4117 1239 4116 4121 4120
+ 5 2858
= 25 42
spec 15 5 1868
spec 4124 2858 4125
= 1292 25
refl 3983
law 4128
subst 4127 70 2858 2862 4129
subst 3988 4123 4116 4126 4130
subst 3988 4116 1239 4122 4131
subst 3988 1239 3985 4115 4132
mp 3986 3987 4133
intro 4134
mp 1478 3982 4135
intro 4136
mp 3981 1868 4137
intro 4138
gen 4139
mp 3957 3973 4140
intro 4141
dne 4142
intro 4143
gen 4144
gen 4145
gen 4146
mp 1485 3942 4147
intro 4148
imp 1486 1216
+ 1433 1
= 4151 255
imp 4152 89
imp 1442 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 768 4158
imp 4159 89
imp 4150 4160
imp 4161 89
imp 4044 1406
imp 4162 4163
imp 768 4164
imp 4076 1447
imp 4063 4166
imp 3647 4167
all 4168
imp 4104 89
imp 819 4170
imp 4171 89
imp 4103 4172
imp 4090 4173
imp 874 4174
all 4175
all 4176
spec 1466 127 1868
spec 4177 17 4178
spec 4169 5 4179
spec 4165 1 4180
mp 874 4181 3618
mp 1413 4182 1868
mp 1230 4183 1868
mp 1203 1868 1868
intro 4185
intro 4186
mp 1205 4184 4187
intro 4188
dne 4189
mp 1203 1868 4190
intro 4191
= 839 1
mp 1218 1868 1868
intro 4194
intro 4195
mp 1229 1868 4196
intro 4197
dne 4198
mp 1216 4199 1868
spec 3 1 1868
= 839 13
= 757 1
* 0 5
spec 49 5 1868
= 757 2858
subst 4206 17 0 1868 2576
subst 4203 4204 0 4205 4207
refl 1202
law 4209
subst 4202 69 0 4208 4210
subst 4193 2 1 4201 4211
subst 4193 1 127 4200 4212
mp 1203 1868 4213
intro 4214
mp 1537 4192 4215
intro 4216
dne 4217
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
mp 1473 4149 4224
intro 4225
mp 1410 1868 1868
intro 4227
intro 4228
mp 1412 1868 4229
intro 4230
dne 4231
mp 874 4232 1868
= 839 142
imp 4234 89
imp 1492 4235
imp 4236 89
= 1493 255
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 1492 4242
imp 4243 89
imp 1432 4239
imp 4245 89
+ 2337 1
= 4247 500
imp 4248 89
imp 4051 4249
imp 4250 89
= 127 1
imp 1487 89
imp 4252 4253
+ 1433 5
= 4255 255
imp 4256 89
imp 888 4257
imp 4258 89
= 444 500
imp 4260 89
all 4261
imp 4262 89
+ 2337 17
= 4264 500
imp 4265 89
imp 4263 4266
imp 4267 89
+ 1304 1
= 4269 500
imp 4270 89
imp 4051 4271
imp 4272 89
= 142 5
imp 4274 1450
imp 4275 89
imp 4273 4276
imp 4268 4277
= 254 391
imp 4279 89
all 4280
imp 4281 89
+ 2243 127
= 4283 391
imp 4284 89
imp 4282 4285
imp 4286 89
= 7 391
imp 4288 89
all 4289
imp 4290 89
+ 3094 1
= 4292 391
imp 4293 89
imp 4291 4294
imp 4295 89
= 255 5
imp 4252 89
imp 4297 4298
imp 4299 89
imp 4296 4300
imp 4287 4301
all 4302
= 444 506
imp 4304 89
all 4305
imp 4306 89
+ 2278 17
= 4308 506
imp 4309 89
imp 4307 4310
imp 4311 89
= 7 506
imp 4313 89
all 4314
imp 4315 89
+ 3835 1
= 4317 506
imp 4318 89
imp 4316 4319
imp 4320 89
= 500 5
imp 4322 1450
imp 4323 89
imp 4321 4324
imp 4312 4325
all 4326
all 4327
= 444 555
imp 4329 89
all 4330
imp 4331 89
+ 2454 17
= 4333 555
imp 4334 89
imp 4332 4335
imp 4336 89
= 7 555
imp 4338 89
all 4339
imp 4340 89
+ 3856 1
= 4342 555
imp 4343 89
imp 4341 4344
imp 4345 89
imp 4346 1452
imp 4337 4347
all 4348
all 4349
all 4350
= 1434 1825
imp 4352 89
imp 1432 4353
imp 4354 89
= 1443 1825
imp 4356 89
imp 1442 4357
imp 4358 89
imp 4359 1452
imp 4355 4360
all 4361
all 4362
all 4363
all 4364
spec 1459 255 1868
spec 4365 142 4366
spec 4351 127 4367
spec 4328 5 4368
spec 4303 1 4369
spec 4278 17 4370
mp 4259 4371 1868
mp 4246 4372 1868
mp 1487 1868 1868
intro 4374
intro 4375
mp 4254 4373 4376
intro 4377
dne 4378
subst 4251 5 17 4379 1868
intro 4380
mp 1432 1868 1868
mp 4238 4382 1868
intro 4383
mp 4246 4381 4384
mp 1438 1868 4385
intro 4386
gen 4387
mp 4240 1868 4388
intro 4389
dne 4390
intro 4391
mp 4241 1868 1868
intro 4393
intro 4394
mp 4243 1868 4395
intro 4396
dne 4397
mp 4241 4392 4398
intro 4399
mp 1492 1868 1868
intro 4401
intro 4402
mp 4243 1868 4403
intro 4404
dne 4405
mp 1492 4400 4406
intro 4407
imp 1486 3671
imp 768 4244
imp 4410 89
imp 4409 4411
mp 4410 1868 1868
intro 4413
intro 4414
mp 4412 1868 4415
intro 4416
dne 4417
mp 768 4418 1868
mp 4244 4408 4419
intro 4420
mp 1403 1868 1868
intro 4422
intro 4423
mp 1405 1868 4424
intro 4425
dne 4426
mp 1403 4421 4427
intro 4428
mp 1401 1868 1868
intro 4430
intro 4431
mp 1405 1868 4432
intro 4433
dne 4434
mp 1401 4429 4435
intro 4436
mp 1406 4437 1868
mp 4237 1868 4438
intro 4439
gen 4440
mp 1408 4233 4441
intro 4442
dne 4443
intro 4444
intro 4445
intro 4446
gen 4447
gen 4448
gen 4449
gen 4450
mp 1467 4226 4451
intro 4452
= 255 208
imp 4454 89
all 4455
spec 746 142 1868
= 371 276
imp 4458 89
all 4459
imp 4460 89
= 371 253
imp 4462 89
all 4463
imp 4464 89
= 254 5
imp 4466 89
all 4467
imp 4468 89
imp 4469 692
imp 4465 4470
imp 123 692
imp 688 4472
all 4473
spec 140 51 1868
spec 4474 183 4475
spec 4471 142 4476
imp 112 475
spec 190 0 1868
spec 4478 17 4479
mp 3605 4480 3611
mp 4461 4477 4481
intro 4382
intro 4483
mp 1437 1868 4484
intro 4485
dne 4486
mp 1432 4482 4487
mp 3647 4457 4488
= 142 17
imp 1448 89
imp 4490 4491
imp 4492 89
= 254 6
imp 4494 89
all 4495
imp 4496 89
* 208 142
+ 4498 127
= 4499 500
imp 4500 89
imp 4497 4501
imp 4502 89
* 208 17
+ 4504 5
= 4505 500
imp 4506 89
imp 188 4507
imp 4508 89
= 128 255
imp 4510 89
all 4511
imp 4512 89
+ 255 1
= 4514 127
imp 4515 89
all 4516
imp 4517 89
+ 500 1
= 4519 5
imp 4520 89
all 4521
imp 4522 89
= 8 500
imp 4524 89
all 4525
imp 4526 89
= 255 1
imp 4527 4528
imp 4523 4529
spec 229 142 1868
spec 4530 17 4531
= 444 183
imp 4533 89
all 4534
imp 4535 89
* 6 127
+ 4537 17
= 4538 391
+ 58 142
= 4540 391
imp 4541 772
imp 4539 4542
imp 4536 4543
= 254 276
imp 4545 89
all 4546
imp 4547 89
* 183 5
+ 4549 127
= 4550 506
* 183 1
+ 4552 255
= 4553 506
imp 4554 219
imp 4551 4555
imp 4548 4556
all 4557
+ 256 1
= 4559 253
imp 4560 89
all 4561
imp 4562 89
* 276 5
+ 4564 142
= 4565 555
= 282 555
imp 4567 219
imp 4566 4568
imp 4563 4569
all 4570
all 4571
= 262 1825
= 265 1825
imp 4574 219
imp 4573 4575
imp 260 4576
all 4577
all 4578
all 4579
= 262 1962
= 265 1962
imp 4582 219
imp 4581 4583
imp 260 4584
all 4585
all 4586
all 4587
all 4588
spec 274 500 1868
spec 4589 1 4590
spec 4580 5 4591
spec 4572 127 4592
spec 4558 17 4593
spec 4544 142 4594
mp 188 4595 1868
mp 4506 4596 1868
mp 4500 4597 1868
mp 4518 4532 4598
= 4559 183
imp 4600 89
all 4601
imp 4602 89
* 6 255
+ 4604 142
= 4605 391
+ 58 17
= 4607 391
imp 4608 4527
imp 4606 4609
imp 4603 4610
+ 501 1
= 4612 276
imp 4613 89
all 4614
imp 4615 89
+ 4549 255
= 4617 506
+ 4552 127
= 4619 506
imp 4620 219
imp 4618 4621
imp 4616 4622
all 4623
+ 1115 1
= 4625 253
imp 4626 89
all 4627
imp 4628 89
+ 4564 500
= 4630 555
imp 4631 4568
imp 4629 4632
all 4633
all 4634
spec 4580 127 4591
spec 4635 5 4636
spec 4624 142 4637
spec 4611 17 4638
mp 4497 4639 1868
mp 4500 4640 1868
mp 4506 4641 1868
mp 4513 4599 4642
mp 4490 1868 4643
+ 4498 5
= 4499 4645
+ 1 142
= 4647 42
imp 4648 4490
+ 1 255
= 4650 13
imp 4651 4297
all 4652
spec 46 127 1868
spec 4653 5 4654
spec 4649 4498 4655
= 4605 1
= 391 1
= 4538 4607
refl 142
law 4660
subst 4064 142 17 4643 4661
refl 4505
law 4663
subst 4659 17 142 4662 4664
= 1 4538
subst 4666 4505 500 1868 4664
subst 4658 4505 4645 4665 4667
subst 4657 500 4645 4668 1868
mp 4646 4656 4669
mp 1448 4644 4670
intro 4671
intro 4672
mp 4506 1868 1868
intro 4674
intro 4675
mp 4508 1868 4676
intro 4677
dne 4678
mp 4506 4673 4679
intro 4680
mp 188 1868 1868
intro 4682
intro 4683
mp 4508 1868 4684
intro 4685
dne 4686
mp 188 4681 4687
intro 4688
+ 2606 17
= 4690 391
imp 4691 89
imp 3587 4692
imp 4693 89
subst 4694 255 208 1868 1868
mp 4509 4689 4695
intro 4696
mp 4500 1868 1868
intro 4698
intro 4699
mp 4502 1868 4700
intro 4701
dne 4702
mp 4500 4697 4703
intro 4704
mp 4497 1868 1868
intro 4706
intro 4707
mp 4502 1868 4708
intro 4709
dne 4710
mp 4497 4705 4711
intro 4712
= 4559 5
imp 4714 89
all 4715
imp 4716 89
+ 2369 142
= 4718 391
imp 4719 89
imp 4717 4720
imp 4721 89
subst 4722 255 208 1868 1868
mp 4503 4713 4723
mp 4493 1868 4724
intro 4725
gen 4726
mp 4456 4489 4727
intro 4728
dne 4729
intro 4730
intro 4731
gen 4732
gen 4733
gen 4734
gen 4735
gen 4736
gen 4737
mp 1460 4453 4738
intro 4739
= 1202 142
imp 4741 89
imp 819 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 692 4750
spec 1214 5 1868
spec 4751 1 4752
spec 3608 1 3609
spec 112 1 1868
mp 112 4754 4755
subst 206 0 1 1868 3614
mp 206 1868 4757
intro 4758
mp 3606 4756 4759
mp 692 4753 4760
imp 3957 89
imp 1486 206
imp 1447 89
all 4764
imp 4765 89
imp 768 4766
imp 4767 89
imp 4763 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
spec 4771 5 1868
imp 1406 4162
imp 1447 4063
all 4776
imp 4172 4090
all 4778
all 4779
spec 1417 127 1868
spec 4780 17 4781
spec 4777 5 4782
spec 4775 1 4783
mp 1206 4784 1868
mp 1413 4774 4785
intro 4786
mp 4773 1868 4787
intro 4788
gen 4789
mp 1208 1868 4790
intro 4791
dne 4792
mp 4762 1868 4793
intro 4794
gen 4795
mp 1211 4761 4796
intro 4797
dne 4798
mp 1426 1868 4799
intro 4800
= 0 0
imp 206 4802
* 5 0
+ 4804 1
= 4805 17
imp 4806 89
imp 249 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 692 4812
imp 4813 89
imp 4803 4814
imp 4815 89
spec 1424 0 1868
intro 3614
mp 4803 1868 4818
imp 692 3606
spec 204 0 1868
spec 4820 1 4821
mp 692 4822 1868
refl 1
law 4824
subst 1153 1 0 1868 4825
mp 1781 4823 4826
intro 4827
dne 4828
intro 4829
mp 4813 4819 4830
intro 4831
mp 4816 4817 4832
intro 4833
mp 1426 1868 4834
intro 4835
mp 207 4801 4836
intro 4837
dne 4838
gen 4839
gen 4840
mp 1428 4740 4841
intro 4842
spec 4820 17 4821
= 371 183
imp 4845 89
all 4846
imp 4847 89
imp 201 692
imp 4848 4849
spec 4474 208 4475
spec 4850 17 4851
spec 4478 1 4479
mp 112 4853 4755
mp 475 4852 4854
mp 1205 1868 3622
intro 4856
dne 4857
mp 819 4855 4858
mp 874 4844 4859
refl 17
law 4861
subst 1217 17 0 1868 4862
mp 3600 4860 4863
intro 4864
dne 4865
intro 4866
mp 1397 1868 4867
spec 1407 1 1868
mp 1206 4869 1868
intro 4870
intro 4871
mp 1410 4868 4872
intro 4873
intro 4874
gen 4875
gen 4876
gen 4877
gen 4878
mp 1418 4843 4879
intro 4880
+ 127 69
+ 0 70
= 4882 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
spec 1302 1 1868
spec 1301 5 4891
+ 142 69
= 4893 4883
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
+ 142 70
= 4882 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
+ 142 163
+ 255 701
= 4909 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
+ 255 163
+ 17 701
= 4918 4919
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
= 4909 4919
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4926 4933
imp 4917 4934
+ 255 1337
= 4936 1349
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 4936 1340
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 1347 4950
imp 4943 4951
all 4952
spec 1335 1 1868
spec 1334 5 4954
spec 4953 17 4955
spec 4935 0 4956
+ 127 70
= 4893 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
= 1292 4910
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4926 4972
spec 1359 1 1868
spec 1358 17 4974
spec 4973 5 4975
= 70 255
imp 4977 89
all 4978
imp 4979 89
+ 255 3094
+ 17 2352
= 4981 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 4926
imp 4980 4990
= 701 500
imp 4992 89
all 4993
imp 4994 89
+ 127 3835
+ 17 2490
= 4996 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 1347
imp 4995 5005
all 5006
spec 1369 1 1868
spec 1368 127 5008
spec 5007 17 5009
spec 4991 5 5010
mp 1379 1868 1868
intro 5012
intro 5013
mp 1381 1868 5014
intro 5015
dne 5016
mp 606 1868 1868
intro 5018
intro 5019
mp 1378 5017 5020
intro 5021
dne 5022
mp 606 5011 5023
mp 1314 5024 1868
mp 4965 4976 5025
mp 4908 4957 5026
spec 1372 1 1868
spec 1371 17 5028
mp 399 1868 1868
intro 5030
intro 5031
mp 1381 1868 5032
intro 5033
dne 5034
mp 399 5029 5035
mp 4900 5027 5036
mp 4890 4892 5037
mp 731 1868 5038
mp 606 1868 5023
imp 659 399
imp 602 5041
all 5042
imp 5043 89
imp 4980 5044
imp 5045 89
imp 5046 89
imp 2876 5047
mp 5046 1868 1868
intro 5049
intro 5050
mp 5048 1868 5051
intro 5052
dne 5053
mp 5043 1868 1868
intro 5055
intro 5056
mp 5045 5054 5057
intro 5058
dne 5059
spec 5042 1 5060
+ 255 69
= 5062 4883
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
spec 1301 127 4891
= 5062 4901
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
+ 500 163
= 5078 4910
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
= 5078 4919
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 4926 5092
imp 5085 5093
+ 391 1337
= 5095 1349
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
= 5095 1340
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 1347 5109
imp 5102 5110
all 5111
spec 1334 127 4954
spec 5112 17 5113
spec 5094 0 5114
+ 255 70
= 4893 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
spec 4973 127 4975
= 70 500
imp 5125 89
all 5126
imp 5127 89
= 3836 4997
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 4926
imp 5128 5136
= 701 391
imp 5138 89
all 5139
imp 5140 89
+ 127 3856
+ 17 3858
= 5142 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 1347
imp 5141 5151
all 5152
spec 1368 142 5008
spec 5153 17 5154
spec 5137 127 5155
mp 602 5156 1868
+ 142 2352
= 4981 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
+ 500 3835
= 5166 4997
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
+ 17 3835
+ 500 2490
= 5174 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5173 5182
+ 17 3856
= 5184 3859
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5150 5191
all 5192
spec 1359 142 1868
spec 5193 127 5194
spec 5183 17 5195
mp 5165 5196 1868
mp 3832 5157 5197
mp 5123 5124 5198
mp 5077 5115 5199
mp 399 5029 1868
mp 4900 5200 5201
mp 5069 5070 5202
mp 606 5061 5203
mp 602 5204 1868
intro 5205
intro 5206
gen 5207
mp 1384 5040 5208
intro 5209
mp 1387 5039 5210
intro 5211
intro 5212
intro 5213
gen 5214
gen 5215
gen 5216
gen 5217
mp 1396 4881 5218
intro 5219
+ 0 1339
= 1338 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
+ 17 3991
= 5229 1293
imp 5230 89
all 5231
imp 5232 89
spec 5226 0 1868
+ 5 3984
= 5235 4883
spec 5231 1 1868
= 5229 1
= 163 1
+ 0 163
= 1 5240
= 5240 1
+ 0 2858
spec 3 2858 1868
= 5240 2
refl 4883
law 5246
subst 5245 70 2858 2862 5247
subst 5242 5243 2858 5244 5248
subst 5241 4883 2858 5249 5247
subst 5239 2858 4883 5250 2862
subst 2861 70 5 1868 2864
subst 1449 70 4883 5251 5252
+ 5 0
add0 5
law 5255
= 5229 25
refl 5235
law 5258
subst 5257 3984 0 4000 5259
subst 5238 5254 5 5256 5260
subst 5238 5 4883 5253 5261
mp 5236 5237 5262
intro 5263
mp 5233 5234 5264
intro 5265
mp 5228 1868 5266
intro 5267
gen 5268
mp 1166 1868 5269
intro 5270
dne 5271
intro 5272
gen 5273
gen 5274
mp 1373 5220 5275
intro 5276
+ 127 2352
= 3824 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
+ 142 2490
= 3836 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
+ 500 3856
+ 255 3858
= 5294 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
* 391 757
+ 255 5303
= 5304 5286
imp 5305 89
all 5306
imp 5307 89
spec 5300 69 1868
* 500 69
+ 142 5310
* 500 70
+ 127 5312
= 5311 5313
spec 5306 70 1868
= 5304 1
* 2637 5
+ 142 5317
* 391 127
* 5319 17
+ 255 5320
= 5321 1
+ 255 2637
= 5323 1
= 3824 1
+ 127 3093
* 5319 5
+ 142 5327
= 5328 1
* 17 500
* 1 5330
+ 5331 127
* 391 163
+ 142 5333
= 1 5334
= 5334 1
+ 127 5331
= 143 4647
spec 15 127 1868
spec 5338 5331 5339
= 5334 143
= 5333 1
* 500 2858
* 391 2968
= 5344 1
* 1 2637
* 5 5319
= 5347 59
* 1 391
= 2490 5349
spec 66 500 1868
spec 5350 17 5351
refl 5346
law 5353
subst 5348 2637 5330 5352 5354
* 1 500
* 5356 17
* 5 391
* 5358 1
* 5 2490
= 5359 5360
spec 85 500 3371
spec 5361 17 5362
* 2352 17
* 3835 127
= 5365 2606
spec 5350 1 5351
refl 5364
law 5368
subst 5366 2352 5356 5367 5369
= 1 5365
* 3835 1
* 391 59
= 5372 5373
* 3856 1
* 506 59
= 5375 5376
all 5377
spec 86 500 1868
spec 5378 1 5379
spec 5374 17 5380
subst 5371 5364 5343 5381 5369
subst 5345 5364 5357 5370 5382
subst 5345 5357 5346 5363 5383
subst 5345 5346 5331 5355 5384
= 5333 2490
refl 5312
law 5387
subst 5386 70 2858 2862 5388
subst 5342 5343 5331 5385 5389
refl 5313
law 5391
subst 5341 5312 5331 5390 5392
subst 5336 5337 5332 5340 5393
subst 5335 5313 5332 5394 5392
= 5328 143
= 5327 1
* 5330 1
* 127 391
* 5399 5
= 5400 1
* 17 5356
* 127 5358
= 5403 1
* 2858 500
spec 3400 500 3401
* 70 500
* 163 391
= 5408 5349
refl 5407
law 5410
subst 5409 70 2858 2862 5411
= 1 5408
spec 3268 500 3411
subst 5413 5407 5402 5414 5411
subst 5404 5407 5405 5412 5415
subst 5404 5405 5331 5406 5416
* 17 2352
* 127 3835
= 5419 701
refl 5418
law 5421
subst 5420 2352 5356 5367 5422
* 5399 1
* 127 2490
= 5424 5425
spec 3409 500 3410
spec 5426 1 5427
subst 5401 5418 5402 5423 5428
subst 5401 5402 5331 5417 5429
= 5327 64
refl 3093
law 5432
subst 5431 2637 5330 5352 5433
subst 5397 5398 5331 5430 5434
refl 5326
law 5436
subst 5396 3093 5331 5435 5437
subst 5329 5337 5332 5340 5438
subst 5329 5332 5313 5395 5439
+ 142 64
= 3824 5441
= 1 5319
refl 2637
law 5444
subst 5443 2637 255 1868 5445
refl 1307
law 5447
subst 5442 255 2637 5446 5448
subst 5325 5326 5313 5440 5449
subst 5324 1307 5313 5450 1868
+ 255 2858
= 5321 5452
refl 5318
law 5454
subst 5453 2637 255 1868 5455
subst 5322 1305 5313 5451 5456
* 5 5330
+ 5458 142
= 1 5321
+ 142 5458
= 4514 4650
spec 15 142 1868
spec 5462 5458 5463
= 5321 4514
= 5320 1
* 5330 5
* 5399 17
= 5468 1
* 5 500
* 17 5470
* 17 391
* 127 5472
= 5473 1
* 2602 500
= 3393 3416
spec 3269 17 3270
spec 5476 500 5477
* 69 500
* 757 391
= 5480 5349
refl 5479
law 5482
subst 5481 69 2602 2609 5483
= 1 5480
= 1528 3348
spec 3409 5 3410
spec 5486 500 5487
subst 5485 5479 5471 5488 5483
subst 5474 5479 5475 5484 5489
subst 5474 5475 5458 5478 5490
* 17 3094
* 391 17
* 127 5493
= 5494 701
spec 5350 5 5351
refl 5492
law 5497
subst 5495 3094 5470 5496 5498
spec 5426 5 5427
subst 5469 5492 5471 5499 5500
subst 5469 5471 5458 5491 5501
= 5320 2858
refl 5317
law 5504
subst 5503 2637 5330 5352 5505
subst 5466 5467 5458 5502 5506
subst 5465 5317 5458 5507 5455
subst 5322 5461 5459 5464 5508
subst 5460 5318 5459 5509 5455
= 5304 4514
= 5303 1
* 500 2602
* 391 1570
= 5514 1
* 5 2637
* 17 5319
= 5517 70
refl 5516
law 5519
subst 5518 2637 5330 5352 5520
* 5470 17
* 5472 1
* 17 2490
= 5523 5524
spec 3269 500 3270
spec 5525 17 5526
* 3094 17
* 5493 127
= 5529 2606
refl 5528
law 5531
subst 5530 3094 5470 5496 5532
= 1 5529
* 5493 1
* 391 70
= 5535 5536
spec 5378 5 5379
spec 5537 17 5538
subst 5534 5528 5513 5539 5532
subst 5515 5528 5522 5533 5540
subst 5515 5522 5516 5527 5541
subst 5515 5516 5458 5521 5542
= 5303 2490
refl 5310
law 5545
subst 5544 69 2602 2609 5546
subst 5512 5513 5458 5543 5547
refl 5311
law 5549
subst 5511 5310 5458 5548 5550
subst 5316 5461 5459 5464 5551
subst 5316 5459 5318 5510 5552
subst 5316 5318 5313 5457 5553
mp 5314 5315 5554
intro 5555
mp 5308 5309 5556
intro 5557
mp 5302 1868 5558
intro 5559
gen 5560
mp 1310 1868 5561
intro 5562
dne 5563
mp 5293 1868 5564
intro 5565
gen 5566
mp 1313 1868 5567
intro 5568
dne 5569
mp 5285 1868 5570
intro 5571
gen 5572
mp 1363 1868 5573
intro 5574
dne 5575
intro 5576
intro 5577
gen 5578
gen 5579
gen 5580
gen 5581
mp 1370 5277 5582
intro 5583
spec 3830 1 1868
= 1340 1338
spec 3818 5 1868
+ 142 3086
= 1 5588
refl 1338
law 5590
subst 5589 1338 1340 1868 5591
mp 5586 5587 5592
intro 5593
mp 3820 5585 5594
intro 5595
mp 3832 1868 5596
intro 5597
gen 5598
mp 1343 1868 5599
intro 5600
dne 5601
mp 3823 1868 5602
intro 5603
gen 5604
mp 1346 1868 5605
intro 5606
dne 5607
intro 5608
gen 5609
gen 5610
gen 5611
mp 1360 5584 5612
intro 5613
= 4981 5278
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 5166 5286
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
+ 391 3856
= 5629 5295
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
* 555 5
+ 506 5637
* 555 1
+ 500 5639
= 5638 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
* 506 148
+ 391 5648
= 5649 5295
imp 5650 89
all 5651
imp 5652 89
spec 5645 150 1868
* 391 150
+ 500 5655
* 391 25
+ 142 5657
= 5656 5658
spec 5651 25 1868
= 5649 1
+ 500 5319
+ 5662 3835
* 506 142
+ 391 5664
* 506 17
+ 5665 5666
= 5667 1
+ 255 5493
+ 5669 3835
+ 500 2454
+ 5671 5666
= 5672 1
+ 3836 5493
+ 500 5666
+ 5675 2454
= 5676 1
+ 5286 5493
+ 255 3856
+ 5679 2454
= 5680 1
+ 5472 142
+ 5349 5682
* 506 150
+ 255 5684
= 1 5685
= 5685 1
+ 5349 5472
+ 142 5688
* 5 506
* 127 506
+ 5690 5691
+ 255 5692
= 5693 1
+ 142 5472
+ 5349 5695
+ 255 5691
+ 5690 5697
+ 5690 1
= 5698 5699
spec 5462 5472 5463
refl 5696
law 5702
subst 5700 5695 5682 5701 5703
+ 255 5699
+ 5690 4514
= 5705 5706
+ 500 8
+ 5 4519
= 5708 5709
all 5710
spec 34 142 1868
spec 5711 5349 5712
spec 5707 5472 5713
subst 5694 5696 5683 5704 5714
= 5685 4514
= 5684 1
* 391 42
+ 5 127
* 506 5719
= 5720 1
+ 2490 5493
+ 3856 2454
= 5723 1
+ 5349 5493
+ 5690 2454
= 5726 5699
* 1 506
= 3858 5728
spec 66 391 1868
spec 5729 17 5730
refl 5725
law 5732
subst 5727 5493 5472 5731 5733
+ 1 2454
= 5723 5735
spec 5729 1 5730
refl 5722
law 5738
subst 5736 2490 5349 5737 5739
subst 5724 5725 5688 5734 5740
* 506 8
+ 3856 3858
= 5742 5743
* 555 8
+ 5637 5639
= 5745 5746
all 5747
spec 74 391 1868
spec 5748 1 5749
spec 5744 17 5750
subst 5721 5722 5688 5741 5751
= 5684 3858
+ 1 127
= 128 5754
spec 15 17 1868
spec 5755 1 5756
refl 5657
law 5758
subst 5753 25 42 5757 5759
subst 5717 5718 5688 5752 5760
refl 5658
law 5762
subst 5716 5657 5688 5761 5763
subst 5687 5689 5683 5715 5764
subst 5686 5658 5683 5765 5763
+ 5349 142
+ 5767 5472
+ 5690 255
+ 5769 5691
= 5770 1
+ 5769 1
= 5772 5706
* 17 555
+ 5774 5
+ 5775 1
+ 5774 8
= 5776 5777
all 5778
spec 23 5349 1868
spec 5779 142 5780
spec 5773 5472 5781
subst 5771 5696 5683 5704 5782
+ 5767 5493
+ 5769 2454
= 5785 5772
refl 5784
law 5787
subst 5786 5493 5472 5731 5788
= 5680 5735
= 5679 1
+ 142 5349
spec 5462 5349 5463
= 5679 4514
refl 5286
law 5795
subst 5794 2490 5349 5737 5796
subst 5791 5792 5767 5793 5797
refl 5678
law 5799
subst 5790 5286 5767 5798 5800
subst 5681 5784 5768 5789 5801
subst 5681 5768 5683 5783 5802
subst 5681 5683 5658 5766 5803
= 5676 5735
refl 5674
law 5806
subst 5805 3836 5286 1868 5807
subst 5677 5678 5658 5804 5808
+ 5472 255
+ 5358 5810
= 1 5676
+ 5358 255
+ 5813 5472
* 17 506
+ 5815 500
+ 5816 5691
= 5817 1
+ 255 5472
+ 5358 5819
+ 500 5691
+ 5815 5821
+ 5815 1
= 5822 5823
+ 1 500
= 4519 5825
spec 15 255 1868
spec 5826 5472 5827
refl 5820
law 5829
subst 5824 5819 5810 5828 5830
+ 5816 1
+ 5815 4519
= 5832 5833
* 127 555
+ 5835 5
+ 5836 1
+ 5835 8
= 5837 5838
all 5839
spec 23 5358 1868
spec 5840 255 5841
spec 5834 5472 5842
subst 5818 5820 5811 5831 5843
+ 5813 5493
+ 5816 2454
= 5846 5832
refl 5845
law 5848
subst 5847 5493 5472 5731 5849
= 5675 1
+ 255 5358
spec 5826 5358 5827
= 5675 4519
spec 5729 5 5730
refl 3836
law 5856
subst 5854 3835 5358 5855 5857
subst 5851 5852 5813 5853 5858
subst 5805 3836 5813 5859 5807
subst 5677 5845 5814 5850 5860
subst 5677 5814 5811 5844 5861
subst 5812 5674 5811 5862 5807
+ 5810 5358
+ 5691 500
+ 5865 5815
= 5866 1
+ 5472 5813
+ 5691 5823
+ 5691 1
+ 5815 5870
= 5869 5871
* 142 555
+ 5873 8
+ 5873 1
+ 5 5875
= 5874 5876
all 5877
spec 34 5472 1868
spec 5878 5358 5879
spec 5872 255 5880
+ 5472 5852
+ 500 5815
+ 5691 5883
= 5884 5870
refl 5882
law 5886
subst 5885 5852 5813 5853 5887
+ 5865 1
+ 5691 4519
= 5889 5890
+ 5873 5
+ 5892 1
= 5893 5874
all 5894
spec 23 5472 1868
spec 5895 255 5896
spec 5891 5358 5897
subst 5867 5882 5868 5888 5898
subst 5867 5868 5811 5881 5899
+ 5810 3835
+ 5865 5666
= 5902 5889
refl 5901
law 5904
subst 5903 3835 5358 5855 5905
+ 1 5666
= 5672 5907
= 5671 1
= 5671 4519
refl 5669
law 5911
subst 5910 5493 5472 5731 5912
subst 5909 5819 5810 5828 5913
refl 5670
law 5915
subst 5908 5669 5810 5914 5916
subst 5673 5901 5864 5906 5917
subst 5673 5864 5811 5900 5918
subst 5673 5811 5674 5863 5919
subst 5673 5674 5658 5809 5920
= 5667 5907
refl 5663
law 5923
subst 5922 5662 5669 1868 5924
subst 5668 5670 5658 5921 5925
+ 5399 500
+ 5358 5927
= 1 5667
+ 5927 5358
* 142 506
+ 5931 391
+ 5932 5815
= 5933 1
+ 5358 500
+ 5399 5935
+ 5931 5823
+ 5931 1
+ 5815 5938
= 5937 5939
* 255 555
+ 5941 8
+ 5941 1
+ 5 5943
= 5942 5944
all 5945
spec 34 5399 1868
spec 5946 5358 5947
spec 5940 500 5948
+ 500 5358
+ 5399 5950
+ 391 5815
+ 5931 5952
= 5953 5938
+ 391 1
+ 1 391
= 5955 5956
spec 15 500 1868
spec 5957 5358 5958
refl 5951
law 5960
subst 5954 5950 5935 5959 5961
+ 5932 1
+ 5931 5955
= 5963 5964
+ 5941 5
+ 5966 1
= 5967 5942
all 5968
spec 23 5399 1868
spec 5969 500 5970
spec 5965 5358 5971
subst 5934 5951 5936 5962 5972
subst 5934 5936 5928 5949 5973
+ 5927 3835
+ 5932 5666
= 5976 5963
refl 5975
law 5978
subst 5977 3835 5358 5855 5979
= 5665 1
+ 500 5399
spec 5957 5399 5958
= 5665 5955
spec 5729 127 5730
refl 5662
law 5986
subst 5984 5319 5399 5985 5987
subst 5981 5982 5927 5983 5988
subst 5922 5662 5927 5989 5924
subst 5668 5975 5930 5980 5990
subst 5668 5930 5928 5974 5991
subst 5929 5663 5928 5992 5924
+ 5358 5399
+ 500 5994
+ 5815 5931
+ 391 5996
= 5997 1
+ 5358 5982
+ 391 5931
+ 5815 6000
= 6001 5823
refl 5999
law 6003
subst 6002 5982 5927 5983 6004
+ 391 5823
+ 5815 5955
= 6006 6007
+ 506 8
+ 506 1
+ 5 6010
= 6009 6011
all 6012
spec 34 500 1868
spec 6013 5358 6014
spec 6008 5399 6015
subst 5998 5999 5928 6005 6016
= 5649 5955
= 5648 1
* 391 5719
+ 17 142
* 506 6021
= 6022 1
+ 3835 5319
+ 5666 5664
= 6025 1
+ 5358 5319
+ 5815 5664
= 6028 5823
refl 6027
law 6030
subst 6029 5319 5399 5985 6031
+ 1 5664
= 6025 6033
refl 6024
law 6035
subst 6034 3835 5358 5855 6036
subst 6026 6027 5994 6032 6037
* 506 25
+ 5666 3858
= 6039 6040
spec 5748 5 5749
spec 6041 127 6042
subst 6023 6024 5994 6038 6043
= 5648 3858
spec 5338 5 5339
refl 5655
law 6047
subst 6045 150 5719 6046 6048
subst 6019 6020 5994 6044 6049
refl 5656
law 6051
subst 6018 5655 5994 6050 6052
subst 5661 5995 5928 6017 6053
subst 5661 5928 5663 5993 6054
subst 5661 5663 5658 5926 6055
mp 5659 5660 6056
intro 6057
mp 5653 5654 6058
intro 6059
mp 5647 1868 6060
intro 6061
gen 6062
mp 5289 1868 6063
intro 6064
dne 6065
mp 5636 1868 6066
intro 6067
gen 6068
mp 5292 1868 6069
intro 6070
dne 6071
mp 5628 1868 6072
intro 6073
gen 6074
mp 1310 1868 6075
intro 6076
dne 6077
mp 5621 1868 6078
intro 6079
gen 6080
mp 1313 1868 6081
intro 6082
dne 6083
intro 6084
intro 6085
gen 6086
gen 6087
gen 6088
gen 6089
mp 1336 5614 6090
intro 6091
+ 127 161
= 1339 6093
imp 6094 89
all 6095
imp 6096 89
= 1339 161
imp 6098 89
all 6099
imp 6100 89
+ 142 5
= 1306 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 2483
imp 3029 6107
= 2352 5
imp 6109 89
all 6110
imp 6111 89
= 2352 18
imp 6113 89
all 6114
imp 6115 89
imp 6116 2356
imp 6112 6117
all 6118
spec 1290 127 1868
spec 6119 17 6120
spec 6108 163 6121
= 163 163
spec 6099 5 1868
refl 163
law 6125
mp 6123 6124 6126
intro 6127
mp 6101 6122 6128
= 701 1292
spec 6095 1 1868
= 1337 1
= 1 6093
refl 1292
law 6134
subst 6133 1292 1293 1868 6135
+ 0 1337
= 1 6137
= 6137 1
+ 0 2606
spec 3 2606 1868
= 6137 2
refl 1293
law 6143
subst 6142 701 2606 3377 6144
subst 6139 6140 2606 6141 6145
subst 6138 1293 2606 6146 6144
subst 6132 2606 1293 6147 3377
subst 6132 1293 1292 6136 6148
mp 6130 6131 6149
intro 6150
mp 6097 6129 6151
mp 1364 1868 6152
intro 6153
gen 6154
mp 1296 1868 6155
intro 6156
dne 6157
mp 705 1868 6158
intro 6159
gen 6160
mp 1299 1868 6161
intro 6162
dne 6163
intro 6164
gen 6165
gen 6166
mp 1303 6092 6167
intro 6168
+ 5 17
= 701 6170
imp 6171 89
all 6172
imp 6173 89
= 1339 18
imp 6175 89
all 6176
imp 6177 89
imp 6178 3023
imp 2595 6179
= 1306 18
imp 6181 89
all 6182
imp 6183 89
imp 6184 3029
imp 2566 6185
all 6186
spec 1285 17 1868
spec 6187 1 6188
spec 6180 5 6189
mp 1171 6190 1868
spec 4124 1 4125
subst 3023 8 13 6192 1868
mp 6174 6191 6193
intro 6194
intro 6195
gen 6196
gen 6197
gen 6198
mp 1291 6169 6199
intro 6200
+ 127 17
= 1339 6202
imp 6203 89
all 6204
= 1306 127
imp 6206 89
all 6207
imp 6208 89
+ 142 127
+ 6210 1
= 6211 142
imp 6212 89
all 6213
imp 6214 89
spec 102 142 1868
subst 6112 0 17 4863 6216
intro 6217
= 128 0
imp 6219 89
all 6220
imp 6221 89
spec 1190 17 1868
+ 127 142
+ 6224 1
+ 0 142
= 6225 6226
imp 6227 89
all 6228
imp 6229 89
+ 6102 1
+ 0 5
= 6231 6232
imp 6233 89
all 6234
imp 6235 89
= 143 0
imp 6237 89
all 6238
imp 6239 89
imp 6236 6240
+ 856 1
= 6242 18
imp 6243 89
all 6244
imp 6245 89
= 4514 17
imp 6247 89
all 6248
imp 6249 89
imp 6246 6250
all 6251
spec 181 17 1868
spec 6252 0 6253
spec 6241 127 6254
= 6211 6226
imp 6256 89
all 6257
imp 6258 89
= 6225 6210
imp 6260 89
all 6261
imp 6262 89
+ 142 255
+ 6264 1
+ 255 142
= 6265 6266
imp 6267 89
all 6268
imp 6269 89
+ 6266 1
= 6271 5
imp 6272 89
all 6273
imp 6274 89
= 6265 5
imp 6276 89
all 6277
imp 6278 89
imp 6275 6279
imp 6270 6280
+ 0 127
+ 255 500
+ 6283 1
= 6284 17
imp 6285 89
all 6286
imp 6287 89
= 6284 5
imp 6289 89
all 6290
imp 6291 89
imp 123 6292
imp 6288 6293
all 6294
+ 17 127
spec 140 6296 1868
spec 6295 6202 6297
spec 6281 6282 6298
= 6296 6202
= 6224 1
imp 6301 6279
spec 125 6296 1868
spec 6302 6202 6303
= 1 6210
spec 5338 17 5339
refl 6202
law 6307
subst 6305 6202 6296 6306 6308
mp 6300 6304 6309
mp 6263 6299 6310
= 143 6226
imp 6312 89
all 6313
imp 6314 89
= 6271 255
imp 6316 89
all 6317
imp 6318 89
= 4514 5
imp 6320 89
all 6321
imp 6322 89
imp 6323 6275
imp 6319 6324
+ 500 255
+ 6326 1
= 6327 17
imp 6328 89
all 6329
imp 6330 89
= 6327 5
imp 6332 89
all 6333
imp 6334 89
imp 123 6335
imp 6331 6336
all 6337
spec 140 6202 1868
spec 6338 127 6339
spec 6325 6282 6340
mp 6215 6341 1868
= 127 6282
= 142 1
imp 6344 6323
spec 125 127 1868
spec 6345 6282 6346
= 1 6226
spec 3 127 1868
refl 6282
law 6350
subst 6348 6282 127 6349 6351
mp 6343 6347 6352
mp 6315 6342 6353
mp 6259 6311 6354
mp 6230 6255 6355
mp 6222 6223 6356
mp 1216 6218 6357
intro 6358
= 4269 142
imp 6360 89
all 6361
imp 6362 89
= 6211 1304
imp 6364 89
all 6365
imp 6366 89
= 6271 2637
imp 6368 89
all 6369
imp 6370 89
+ 2637 1
= 6372 5
imp 6373 89
all 6374
imp 6375 89
imp 6376 6275
imp 6371 6377
spec 6338 1339 6339
spec 6378 127 6379
= 6202 1339
= 6210 1
imp 6382 6275
spec 125 6202 1868
spec 6383 1339 6384
= 1 1304
refl 1339
law 6387
subst 6386 1339 6202 1868 6388
mp 6381 6385 6389
mp 6367 6380 6390
= 4052 142
imp 6392 89
all 6393
imp 6394 89
= 4269 3086
imp 6396 89
all 6397
imp 6398 89
* 500 127
= 6372 6400
imp 6401 89
all 6402
imp 6403 89
+ 6400 1
= 6405 5
imp 6406 89
all 6407
imp 6408 89
imp 6409 6376
imp 6404 6410
+ 5319 1
= 6412 17
imp 6413 89
all 6414
imp 6415 89
= 6412 5
imp 6417 89
all 6418
imp 6419 89
imp 123 6420
imp 6416 6421
all 6422
spec 140 1339 1868
spec 6423 1337 6424
spec 6411 127 6425
= 4514 255
imp 6427 89
all 6428
imp 6429 89
= 4519 500
imp 6431 89
all 6432
imp 6433 89
= 6372 3094
imp 6435 89
all 6436
imp 6437 89
imp 123 6438
imp 6434 6439
= 5955 391
imp 6441 89
all 6442
imp 6443 89
+ 5493 1
= 6445 3835
imp 6446 89
all 6447
imp 6448 89
imp 123 6449
imp 6444 6450
all 6451
= 6010 127
imp 6453 89
all 6454
imp 6455 89
+ 5666 1
= 6457 163
imp 6458 89
all 6459
imp 6460 89
imp 123 6461
imp 6456 6462
all 6463
all 6464
spec 172 142 1868
spec 6465 142 6466
spec 6452 1 6467
spec 6440 5 6468
spec 107 142 1868
mp 6430 6469 6470
imp 735 727
spec 221 5 1868
spec 6472 1 6473
mp 215 6474 1868
mp 219 6471 6475
mp 6399 6426 6476
= 1337 127
= 3086 1
imp 6479 6409
spec 125 1337 1868
spec 6480 127 6481
mp 6478 6482 1868
mp 6395 6477 6483
mp 6363 6391 6484
mp 6215 6359 6485
mp 6209 1868 6486
intro 6487
= 2352 142
imp 6489 89
all 6490
imp 6491 89
spec 6490 1 1868
= 3816 6210
+ 1 3094
= 6495 4647
= 3094 142
imp 6496 6497
+ 1 5493
= 6499 13
= 5493 5
imp 6500 6501
all 6502
spec 46 1306 1868
spec 6503 127 6504
spec 6498 142 6505
= 4981 1
+ 3086 1306
+ 6400 3094
= 6509 1
* 255 25
* 500 150
= 6512 1
= 6512 2352
refl 6511
law 6515
subst 6514 25 5 1868 6516
subst 6513 1304 6210 1868 6517
= 1 6512
* 500 128
+ 6400 2352
= 6520 6521
* 391 8
+ 3835 2490
= 6523 6524
all 6525
spec 74 255 1868
spec 6526 17 6527
spec 6522 1 6528
subst 6519 6511 6508 6529 6516
subst 6510 6511 6210 6518 6530
= 4981 6495
= 1 6400
refl 3086
law 6534
subst 6533 3086 142 1868 6535
refl 3816
law 6537
subst 6532 142 3086 6536 6538
subst 6507 6508 6210 6531 6539
mp 6494 6506 6540
mp 6206 6493 6541
intro 6542
mp 6492 1868 6543
intro 6544
gen 6545
mp 122 1868 6546
intro 6547
dne 6548
mp 6209 1868 6549
intro 6550
mp 215 6488 6551
intro 6552
dne 6553
mp 6209 1868 6554
intro 6555
gen 6556
mp 6205 1868 6557
intro 6558
dne 6559
mp 2595 1868 6560
intro 6561
gen 6562
mp 704 1868 6563
intro 6564
dne 6565
intro 6566
intro 6567
gen 6568
gen 6569
gen 6570
mp 1286 6201 6571
intro 6572
mp 1261 1868 1868
intro 6574
intro 6575
mp 1263 1868 6576
intro 6577
dne 6578
mp 731 1868 1868
intro 6580
intro 6581
mp 1260 6579 6582
intro 6583
dne 6584
mp 731 1868 6585
mp 1263 1868 5032
intro 6587
dne 6588
mp 399 1868 6589
imp 606 399
imp 602 6591
all 6592
imp 6593 89
imp 2657 6594
imp 6595 89
imp 6596 89
imp 2876 6597
mp 6596 1868 1868
intro 6599
intro 6600
mp 6598 1868 6601
intro 6602
dne 6603
mp 6593 1868 1868
intro 6605
intro 6606
mp 6595 6604 6607
intro 6608
dne 6609
spec 6592 1 6610
mp 606 6611 1868
mp 399 6612 1868
intro 6613
intro 6614
gen 6615
mp 1267 6590 6616
intro 6617
mp 1270 6586 6618
intro 6619
intro 6620
gen 6621
gen 6622
gen 6623
mp 1277 6573 6624
intro 6625
imp 1230 89
all 6627
imp 6628 89
imp 4044 89
all 6630
imp 6631 89
spec 6630 1 1868
imp 1406 4044
imp 1447 4076
all 6635
imp 4172 4103
all 6637
all 6638
spec 1234 127 1868
spec 6639 17 6640
spec 6636 5 6641
spec 6634 1 6642
mp 1206 6643 1868
mp 1230 6633 6644
intro 6645
mp 6632 1868 6646
intro 6647
gen 6648
mp 1208 1868 6649
intro 6650
dne 6651
mp 6629 1868 6652
intro 6653
gen 6654
mp 1211 4761 6655
intro 6656
dne 6657
mp 1253 1868 6658
intro 6659
= 5 5
imp 206 6661
+ 59 17
= 6663 17
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 201 6668
imp 6669 89
imp 692 6670
imp 6671 89
imp 6662 6672
imp 6673 89
spec 1251 5 1868
intro 2241
mp 6662 1868 6676
mp 6671 6677 4830
intro 6678
mp 6674 6675 6679
intro 6680
mp 1253 1868 6681
intro 6682
mp 207 6660 6683
intro 6684
dne 6685
gen 6686
gen 6687
mp 1255 6626 6688
intro 6689
mp 1218 1868 4867
mp 819 1868 4858
spec 1221 5 1868
mp 1205 1868 4187
intro 6694
dne 6695
mp 1203 6693 6696
intro 6697
mp 1223 6692 6698
intro 6699
intro 6700
mp 1227 6691 6701
intro 6702
intro 6703
gen 6704
gen 6705
gen 6706
gen 6707
mp 1235 6690 6708
intro 6709
spec 746 1 1868
mp 692 6711 1868
imp 3951 89
all 6713
imp 6714 89
imp 3964 89
all 6716
imp 6717 89
subst 1237 5 208 1868 2241
= 7 183
imp 6720 89
all 6721
imp 6722 89
+ 4552 5
= 6724 142
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 6723 6729
imp 6730 89
imp 6731 89
all 6732
spec 487 1 1868
spec 486 17 6734
+ 4564 1
= 6736 255
imp 6737 89
imp 3571 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
= 7 256
imp 6747 89
all 6748
imp 6749 89
+ 261 1
= 6751 500
imp 6752 89
imp 6750 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
spec 6759 1 1868
imp 280 6726
imp 6763 89
spec 6741 5 1868
mp 280 1868 1868
mp 6725 6766 1868
intro 6767
mp 6764 6765 6768
intro 6769
mp 6743 6762 6770
intro 6771
mp 6761 1868 6772
intro 6773
gen 6774
mp 6727 1868 6775
intro 6776
dne 6777
intro 6778
mp 6728 1868 1868
intro 6780
intro 6781
mp 6730 1868 6782
intro 6783
dne 6784
mp 6728 6779 6785
intro 6786
mp 6723 1868 1868
intro 6788
intro 6789
mp 6730 1868 6790
intro 6791
dne 6792
mp 6723 6787 6793
intro 6794
mp 6731 6795 1868
mp 6746 1868 6796
intro 6797
gen 6798
mp 6733 6735 6799
intro 6800
dne 6801
subst 6718 208 5 6719 6802
mp 6715 1868 6803
intro 6804
gen 6805
mp 211 6712 6806
intro 6807
dne 6808
intro 6809
gen 6810
gen 6811
mp 1215 6710 6812
intro 6813
mp 102 1868 3205
spec 92 1 1868
mp 92 1868 6816
intro 1868
intro 6818
gen 6819
mp 1194 6817 6820
intro 6821
mp 1197 6815 6822
intro 6823
gen 6824
mp 1201 6814 6825
intro 6826
spec 229 1 1868
spec 228 0 6828
mp 1189 6829 1868
mp 112 6830 4755
intro 6831
gen 6832
mp 1191 6827 6833
intro 6834
imp 3029 1167
imp 4980 6836
spec 1175 1 1868
spec 1174 127 6838
spec 6837 17 6839
mp 606 6840 1868
mp 1364 6841 1868
mp 399 2619 6842
mp 731 6843 1868
intro 6844
intro 6845
gen 6846
intro 6847
intro 6848
gen 6849
gen 6850
gen 6851
mp 1186 6835 6852
intro 6853
= 3382 17
spec 6207 59 1868
* 255 69
= 6857 1
* 3086 5
= 6859 1
= 6859 64
refl 3133
law 6862
subst 6861 1337 127 1868 6863
subst 6860 701 17 1868 6864
= 1 6859
* 255 70
= 3087 6867
* 3094 1
* 500 59
= 6869 6870
all 6871
spec 86 142 1868
spec 6872 5 6873
spec 6868 1 6874
subst 6866 3133 3382 6875 6863
subst 6858 3133 17 6865 6876
mp 6855 6856 6877
intro 6878
mp 6209 1868 6879
intro 6880
gen 6881
mp 704 1868 6882
intro 6883
dne 6884
mp 2595 1868 6885
intro 6886
gen 6887
mp 704 1868 6888
intro 6889
dne 6890
intro 6891
intro 6892
gen 6893
gen 6894
gen 6895
mp 1176 6854 6896
intro 6897
+ 523 1
= 6899 1125
imp 6900 89
all 6901
imp 6902 89
+ 1130 253
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 89
imp 1122 6912
imp 6913 89
imp 6914 89
imp 386 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
= 254 1982
imp 6924 89
all 6925
imp 6926 89
+ 1987 142
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6935 89
imp 2055 6936
imp 6937 89
imp 6938 89
imp 386 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 2066 119
imp 6947 6948
= 254 2135
imp 6950 89
all 6951
imp 6952 89
+ 2140 142
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
imp 2132 6962
imp 6963 89
imp 6964 89
imp 386 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 2160 119
imp 6973 6974
all 6975
imp 2189 587
imp 6977 89
imp 6978 89
imp 386 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 119
imp 2200 6988
all 6989
all 6990
spec 654 127 1868
spec 6991 183 6992
spec 6976 1 6993
spec 6949 6 6994
mp 1150 6995 1868
imp 2055 2406
imp 6997 89
imp 6998 89
imp 386 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 2069 7007
imp 2525 7008
imp 983 2094
all 7010
all 7011
imp 7012 1059
imp 7013 89
imp 7014 89
imp 386 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 505 2094
all 7024
all 7025
imp 7026 1093
imp 7027 89
imp 7028 89
imp 386 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 403 7037
imp 7023 7038
all 7039
spec 1108 127 1868
spec 7040 17 7041
spec 7009 5 7042
mp 649 7043 1868
mp 609 7044 1868
mp 6923 6996 7045
intro 7046
mp 1152 1868 7047
spec 6949 5 6994
mp 1150 7049 1868
imp 2071 2066
imp 2525 7051
imp 7026 539
imp 7053 89
imp 7054 89
imp 386 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 423 7063
imp 7023 7064
all 7065
spec 1077 127 1868
spec 7066 17 7067
spec 7052 5 7068
mp 649 7069 1868
mp 611 7070 1868
mp 2018 7050 7071
intro 7072
mp 1154 7048 7073
intro 7074
intro 7075
intro 7076
gen 7077
gen 7078
gen 7079
gen 7080
mp 1163 6898 7081
intro 7082
imp 550 89
all 7084
imp 7085 89
imp 1112 7086
all 7087
imp 468 89
all 7089
imp 7090 89
ind 1112
spec 7089 0 1868
spec 683 1 1868
mp 683 7093 7094
intro 7095
mp 7091 7092 7096
imp 1150 89
all 7098
imp 7099 89
spec 7098 1 1868
imp 611 1150
imp 598 7102
imp 505 1838
all 7104
all 7105
imp 7106 539
imp 7107 89
imp 7108 89
imp 386 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 663 7117
imp 1896 7118
all 7119
spec 1077 17 1868
spec 7120 5 7121
spec 7103 1 7122
mp 1070 7123 1868
mp 1073 7124 1868
mp 550 7101 7125
intro 7126
mp 7100 1868 7127
intro 7128
spec 7098 208 1868
= 1080 1125
imp 7131 89
all 7132
imp 7133 89
+ 1130 276
= 17 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7134 7140
imp 7141 89
imp 7142 89
imp 1122 7143
imp 7144 89
imp 7145 89
imp 386 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 609 7154
imp 598 7155
imp 7106 1093
imp 7157 89
imp 7158 89
imp 386 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 661 7167
imp 1896 7168
all 7169
spec 1108 17 1868
spec 7170 5 7171
spec 7156 1 7172
mp 1070 7173 1868
mp 1072 7174 1868
mp 1104 7130 7175
intro 7176
mp 7100 1868 7177
intro 7178
mp 1073 7129 7179
intro 7180
dne 7181
mp 7100 1868 7182
intro 7183
gen 7184
mp 1111 1868 7185
intro 7186
dne 7187
intro 7188
gen 7189
mp 7088 7097 7190
gen 7191
mp 1114 7083 7192
intro 7193
+ 1123 1
= 7195 1982
imp 7196 89
all 7197
imp 7198 89
+ 1987 256
= 17 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7199 7205
imp 7206 89
imp 7207 89
imp 2055 7208
imp 7209 89
imp 7210 89
imp 386 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
= 7 781
imp 7220 89
all 7221
imp 7222 89
* 1 781
+ 7224 5
= 500 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
imp 7232 322
imp 1961 7233
all 7234
all 7235
imp 7236 89
imp 7207 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 903 322
imp 2129 7245
all 7246
all 7247
imp 7248 89
imp 2148 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
= 555 991
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 989 7262
imp 7263 89
imp 7264 322
imp 983 7265
all 7266
all 7267
imp 7268 89
imp 979 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
all 7277
all 7278
spec 1014 5 1868
spec 7279 1 7280
spec 1012 276 7281
spec 7257 183 7282
+ 1980 1
= 7284 2135
imp 7285 89
all 7286
imp 7287 89
+ 2140 501
= 17 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7296 89
imp 2132 7297
imp 7298 89
imp 7299 89
imp 386 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
s 1825
= 184 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 2186
all 7314
all 7315
+ 2133 1
s 1957
* 7318 5
s 7319
= 7317 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 1115
= 17 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
imp 7333 89
imp 7316 7334
imp 7335 89
imp 7336 89
imp 386 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 510 2634
all 7346
imp 7347 7207
imp 7347 89
= 4559 1982
imp 7350 89
all 7351
imp 7352 89
+ 1987 255
= 17 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7353 7359
imp 7360 89
imp 7349 7361
imp 7362 89
imp 7348 7363
imp 7364 89
= 127 379
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 377 7370
imp 7371 89
= 255 315
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 313 7377
imp 7378 89
= 255 414
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 412 7384
imp 7385 89
imp 2087 7386
= 255 428
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 427 7392
imp 7393 89
imp 2089 7394
imp 7395 89
imp 7387 7396
imp 7397 89
imp 7379 7398
imp 2129 7399
all 7400
all 7401
= 127 7289
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7288 7407
imp 7408 89
imp 7409 89
imp 7402 7410
imp 7411 89
imp 7412 89
imp 7372 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
spec 7343 5 1868
spec 7416 1 1868
* 51 127
s 7421
= 371 7422
imp 7423 89
all 7424
imp 7425 89
* 1 7422
+ 7427 0
= 142 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7426 7433
imp 7434 89
= 371 501
imp 7436 89
all 7437
imp 7438 89
= 371 1115
imp 7440 89
all 7441
imp 7442 89
* 51 142
s 7444
= 7 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 5
= 255 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
* 51 17
s 7459
= 7 7460
imp 7461 89
all 7462
imp 7463 89
* 1 7460
+ 7465 5
= 127 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7464 7471
imp 7472 89
imp 7458 7473
imp 7443 7474
spec 7235 0 1868
spec 7475 0 7476
spec 475 255 1868
mp 7439 7477 7478
mp 7435 7479 1868
mp 386 1868 7480
= 5 391
imp 7482 89
* 406 255
s 7484
= 405 7485
imp 7486 89
all 7487
imp 7488 89
* 1 7485
+ 7490 6
= 500 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7489 7496
imp 7497 89
+ 406 1
= 7499 1957
imp 7500 89
all 7501
imp 7502 89
= 1080 2125
imp 7504 89
all 7505
imp 7506 89
* 1079 500
s 7508
= 7 7509
imp 7510 89
all 7511
imp 7512 89
* 1 7509
+ 7514 5
= 391 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7513 7520
imp 7521 89
* 1079 142
s 7523
= 7 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 5
= 255 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
imp 7522 7537
imp 7507 7538
imp 998 7232
imp 7313 7540
all 7541
spec 7542 6 1868
spec 7539 208 7543
= 1080 6
imp 7545 89
all 7546
imp 7547 89
imp 3587 7548
spec 190 6 1868
spec 7549 391 7550
mp 2022 7551 1868
mp 7503 7544 7552
imp 1831 7498
= 7 7485
imp 7555 89
all 7556
imp 7557 89
+ 7490 5
= 500 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
imp 1833 7566
imp 7567 89
imp 7554 7568
* 276 500
s 7570
= 7 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 5
= 391 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
imp 2085 607
all 7585
= 405 7509
imp 7587 89
all 7588
imp 7589 89
+ 7514 6
= 391 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7586 7598
imp 7586 89
imp 7600 7522
imp 7601 89
imp 7599 7602
imp 7603 89
imp 7584 7604
imp 4332 7605
= 184 1825
imp 7607 89
all 7608
imp 7609 89
* 406 391
s 7611
= 405 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 6
= 506 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 2179 7625
= 7 7612
imp 7627 89
all 7628
imp 7629 89
+ 7617 5
= 506 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
imp 2181 7638
imp 7639 89
imp 7626 7640
imp 7641 89
imp 998 7642
imp 7610 7643
all 7644
spec 7645 5 1868
spec 7606 1 7646
mp 2022 7647 1868
all 7542
s 1962
= 184 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 1031
all 7655
all 7656
= 444 2125
imp 7658 89
all 7659
imp 7660 89
imp 363 7584
imp 7661 7662
imp 7657 7663
s 2173
= 184 7665
imp 7666 89
all 7667
imp 7668 89
* 183 555
s 7670
= 7 7671
imp 7672 89
all 7673
imp 7674 89
* 1 7671
+ 7676 5
= 1825 7677
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
imp 7675 7682
imp 7683 89
imp 7684 998
imp 7669 7685
all 7686
all 7687
imp 7232 998
imp 7313 7689
imp 7688 7690
all 7691
* 183 1825
s 7693
= 7 7694
imp 7695 89
all 7696
imp 7697 89
* 1 7694
+ 7699 5
= 1962 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7698 7705
imp 7706 89
imp 7707 1030
imp 888 7708
all 7709
all 7710
imp 903 1030
imp 1038 7712
imp 7711 7713
all 7714
all 7715
* 183 1962
s 7717
= 7 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 5
= 2173 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
= 1825 896
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 894 7736
imp 7737 89
imp 7731 7738
imp 888 7739
all 7740
all 7741
= 506 944
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 942 7747
imp 7748 89
imp 7749 7684
imp 1038 7750
imp 7742 7751
all 7752
all 7753
all 7754
* 183 2173
s 7756
= 7 7757
imp 7758 89
all 7759
imp 7760 89
v n13
* 1 7757
+ 7763 5
= 7762 7764
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 7761 7769
imp 7770 89
imp 7771 903
imp 888 7772
all 7773
all 7774
imp 1045 7707
imp 1038 7776
imp 7775 7777
all 7778
all 7779
all 7780
all 7781
v n14
= 7783 1023
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 1021 7788
imp 7789 89
imp 7790 903
imp 888 7791
all 7792
all 7793
= 2173 896
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
imp 894 7799
imp 7800 89
imp 1045 7801
imp 1038 7802
imp 7794 7803
all 7804
all 7805
all 7806
all 7807
all 7808
spec 1054 255 1868
spec 7809 142 7810
spec 7782 127 7811
spec 7755 17 7812
spec 7716 1115 7813
spec 7692 5 7814
spec 7664 1 7815
mp 7649 7816 1868
mp 1961 7817 1868
mp 322 7818 1868
mp 7232 7648 7819
mp 7554 1868 1868
intro 7821
intro 7822
mp 7569 7820 7823
intro 7824
dne 7825
mp 1831 7826 1868
mp 7498 7553 7827
intro 7828
mp 1832 1868 7829
spec 7539 1 7543
mp 7503 7831 7552
mp 7567 1868 1868
intro 7833
intro 7834
mp 7569 7820 7835
intro 7836
dne 7837
mp 1833 7838 1868
mp 7566 7832 7839
intro 7840
mp 1834 7830 7841
intro 7842
intro 7843
= 25 506
imp 7845 89
all 7846
imp 7847 89
imp 1450 3587
imp 136 7849
spec 225 5 1868
spec 7850 391 7851
= 444 6
imp 7853 89
all 7854
imp 7855 89
imp 7856 136
spec 715 5 1868
spec 7857 391 7858
mp 1961 7859 1868
mp 7848 7852 7860
mp 7483 7861 1868
mp 2022 7844 7862
mp 1837 1868 7863
intro 7864
imp 2085 1177
all 7866
* 404 142
s 7868
= 7499 7869
imp 7870 89
all 7871
imp 7872 89
* 1 7869
+ 7874 183
= 255 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7873 7880
imp 7881 89
imp 7867 7882
imp 7867 89
= 184 7869
imp 7885 89
all 7886
imp 7887 89
+ 7874 17
= 255 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7888 7894
imp 7895 89
imp 7884 7896
imp 7897 89
imp 7883 7898
imp 7899 89
subst 1237 5 391 1868 2241
imp 1829 400
imp 2085 7902
all 7903
s 2125
* 7905 142
s 7906
= 405 7907
imp 7908 89
all 7909
imp 7910 89
* 1 7907
+ 7912 6
= 255 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7911 7918
imp 7919 89
imp 7904 7920
imp 7904 89
= 7 7907
imp 7923 89
all 7924
imp 7925 89
+ 7912 5
= 255 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 7922 7934
imp 7935 89
imp 7921 7936
imp 7937 89
* 1957 127
s 7939
= 7 7940
imp 7941 89
all 7942
imp 7943 89
* 1 7940
+ 7945 5
= 142 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7944 7951
imp 7952 89
= 4625 7940
imp 7954 89
all 7955
imp 7956 89
+ 7945 391
= 142 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
+ 1957 1
* 2125 142
s 7967
= 7966 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 506
= 255 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
= 7 7968
imp 7982 89
all 7983
imp 7984 89
+ 7973 5
= 255 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 7985 7991
imp 7992 89
imp 7993 4658
imp 7981 7994
* 7309 255
s 7996
= 184 7997
imp 7998 89
all 7999
imp 8000 89
* 1 7997
+ 8002 17
= 500 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8001 8008
imp 8009 89
= 7 7997
imp 8011 89
all 8012
imp 8013 89
+ 8002 5
= 500 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
imp 8022 119
imp 8010 8023
all 8024
= 184 7571
imp 8026 89
all 8027
imp 8028 89
+ 7576 17
= 391 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 7584 119
imp 8037 8038
all 8039
all 8040
= 506 344
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 342 8046
imp 8047 89
= 506 356
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 355 8053
imp 8054 89
imp 8055 119
imp 8048 8056
all 8057
all 8058
all 8059
spec 369 127 1868
spec 8060 17 8061
spec 8041 391 8062
spec 8025 500 8063
spec 7995 1 8064
* 1957 255
s 8066
= 4625 8067
imp 8068 89
all 8069
imp 8070 89
* 1 8067
+ 8072 391
= 500 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8071 8078
imp 8079 89
= 7966 1957
imp 8081 89
all 8082
imp 8083 89
+ 2125 1
= 8085 2125
imp 8086 89
all 8087
imp 8088 89
* 2125 500
s 8090
= 7 8091
imp 8092 89
all 8093
imp 8094 89
* 1 8091
+ 8096 5
= 391 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8095 8102
imp 8103 89
imp 8104 7993
imp 8089 8105
spec 7542 391 1868
spec 8106 500 8107
spec 107 1115 1868
mp 8084 8108 8109
mp 8080 8110 1868
mp 7965 8065 8111
= 184 821
imp 8113 89
all 8114
imp 8115 89
* 1 821
+ 8117 17
= 255 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 8116 8123
imp 8124 89
subst 8125 5 391 1868 1868
mp 7953 8112 8126
subst 7938 500 1 8127 1868
subst 7900 391 5 7901 8128
mp 1837 1868 8129
intro 8130
mp 7483 7865 8131
intro 8132
dne 8133
intro 8134
intro 8135
gen 8136
gen 8137
mp 2055 1868 8138
mp 7207 8139 1868
intro 8140
mp 7210 7481 8141
intro 8142
mp 7213 7420 8143
intro 8144
mp 7418 7419 8145
intro 8146
intro 8147
mp 7348 1868 6818
mp 7347 1868 1868
intro 8150
dne 8151
intro 8152
mp 7362 8149 8153
intro 8154
mp 7365 8148 8155
intro 8156
mp 7236 1868 1868
intro 8158
intro 8159
mp 7238 1868 8160
intro 8161
dne 8162
mp 7236 8157 8163
intro 8164
mp 7207 1868 1868
intro 8166
intro 8167
mp 7238 1868 8168
intro 8169
dne 8170
mp 7207 8165 8171
intro 8172
mp 7239 8173 1868
mp 7345 1868 8174
intro 8175
gen 8176
mp 7241 1868 8177
intro 8178
dne 8179
mp 7308 1868 8180
intro 8181
gen 8182
mp 7244 7283 8183
intro 8184
dne 8185
intro 8186
mp 979 1868 1868
intro 8188
intro 8189
mp 1060 1868 8190
intro 8191
dne 8192
mp 979 8187 8193
intro 8194
mp 1058 1868 1868
intro 8196
intro 8197
mp 1060 1868 8198
intro 8199
dne 8200
mp 1058 8195 8201
intro 8202
mp 1061 1868 1868
intro 8204
intro 8205
mp 1063 1868 8206
intro 8207
dne 8208
mp 1061 8203 8209
intro 8210
mp 386 1868 1868
intro 8212
intro 8213
mp 1063 1868 8214
intro 8215
dne 8216
mp 386 8211 8217
intro 8218
mp 1064 8219 1868
mp 7219 1868 8220
intro 8221
gen 8222
mp 1066 1868 8223
intro 8224
dne 8225
mp 6923 1868 8226
intro 8227
gen 8228
mp 1069 1868 8229
intro 8230
dne 8231
intro 8232
intro 8233
gen 8234
gen 8235
gen 8236
mp 1109 7194 8237
intro 8238
imp 7361 89
imp 2055 8240
imp 8241 89
imp 8242 89
imp 386 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 7361 7237
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
spec 7257 17 7282
= 4612 2135
imp 8260 89
all 8261
imp 8262 89
+ 2140 500
= 17 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8263 8269
imp 8270 89
imp 8271 89
imp 2132 8272
imp 8273 89
imp 8274 89
imp 386 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
= 4625 7320
imp 8284 89
all 8285
imp 8286 89
+ 7325 391
= 17 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
imp 8295 89
imp 7316 8296
imp 8297 89
imp 8298 89
imp 386 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
= 127 8264
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 8263 8312
imp 8313 89
imp 8314 89
imp 7402 8315
imp 8316 89
imp 8317 89
imp 7372 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
spec 8305 5 1868
spec 8321 1 1868
mp 7361 8139 1868
intro 8326
mp 8242 7481 8327
intro 8328
mp 8245 8325 8329
intro 8330
mp 8323 8324 8331
intro 8332
intro 8333
mp 7348 1868 8153
mp 7362 8335 6818
intro 8336
mp 7365 8334 8337
intro 8338
mp 8252 1868 8160
intro 8340
dne 8341
mp 7236 8339 8342
intro 8343
mp 7361 1868 1868
intro 8345
intro 8346
mp 8252 1868 8347
intro 8348
dne 8349
mp 7361 8344 8350
intro 8351
mp 8253 8352 1868
mp 8307 1868 8353
intro 8354
gen 8355
mp 8255 1868 8356
intro 8357
dne 8358
mp 8283 1868 8359
intro 8360
gen 8361
mp 8258 8259 8362
intro 8363
dne 8364
intro 8365
mp 979 8366 8193
intro 8367
mp 1058 8368 8201
intro 8369
mp 1061 8370 8209
intro 8371
mp 386 8372 8217
intro 8373
mp 1064 8374 1868
mp 8251 1868 8375
intro 8376
gen 8377
mp 1066 1868 8378
intro 8379
dne 8380
mp 2018 1868 8381
intro 8382
gen 8383
mp 1069 1868 8384
intro 8385
dne 8386
intro 8387
intro 8388
gen 8389
gen 8390
gen 8391
mp 1078 8239 8392
intro 8393
* 276 391
s 8395
= 7 8396
imp 8397 89
all 8398
imp 8399 89
* 1 8396
+ 8401 5
= 506 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
imp 8409 89
all 8410
imp 1030 89
all 8412
imp 8413 89
= 1825 315
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 313 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
all 8424
spec 498 500 1868
spec 8425 255 8426
spec 8414 5 8427
= 184 8396
imp 8429 89
all 8430
imp 8431 89
+ 8401 17
= 506 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
* 253 506
s 8441
= 7 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 5
= 555 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
= 184 784
imp 8456 89
all 8457
imp 8458 89
* 1 784
+ 8460 17
= 500 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8459 8466
imp 8467 89
= 7 784
imp 8469 89
all 8470
imp 8471 89
+ 8460 5
= 500 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
* 253 500
s 8481
= 184 8482
imp 8483 89
all 8484
imp 8485 89
* 1 8482
+ 8487 17
= 391 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8486 8493
imp 8494 89
= 7 8482
imp 8496 89
all 8497
imp 8498 89
+ 8487 5
= 391 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8499 8505
imp 8506 89
imp 8507 119
imp 8495 8508
* 256 391
s 8510
= 184 8511
imp 8512 89
all 8513
imp 8514 89
* 1 8511
+ 8516 17
= 506 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8515 8522
imp 8523 89
= 7 8511
imp 8525 89
all 8526
imp 8527 89
+ 8516 5
= 506 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 8528 8534
imp 8535 89
imp 8536 119
imp 8524 8537
all 8538
* 276 506
s 8540
= 184 8541
imp 8542 89
all 8543
imp 8544 89
* 1 8541
+ 8546 17
= 555 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 8545 8552
imp 8553 89
= 7 8541
imp 8555 89
all 8556
imp 8557 89
+ 8546 5
= 555 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8566 119
imp 8554 8567
all 8568
all 8569
= 1825 344
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 342 8575
imp 8576 89
= 1825 356
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 355 8582
imp 8583 89
imp 8584 119
imp 8577 8585
all 8586
all 8587
all 8588
spec 369 255 1868
spec 8589 142 8590
spec 8570 17 8591
spec 8539 1 8592
spec 8509 5 8593
= 444 142
imp 8595 89
all 8596
imp 8597 89
= 254 255
imp 8599 89
all 8600
imp 8601 89
imp 8455 8507
imp 8602 8603
imp 983 7685
all 8605
spec 8606 17 1868
spec 8604 1 8607
mp 8598 8608 1868
mp 8409 8609 1868
mp 8480 8594 8610
mp 8468 8611 1868
subst 8455 1 5 8612 1868
mp 8440 1868 8613
intro 8614
gen 8615
mp 8411 8428 8616
intro 8617
dne 8618
intro 8619
intro 8620
intro 8621
gen 8622
gen 8623
gen 8624
gen 8625
gen 8626
gen 8627
gen 8628
mp 1055 8394 8629
intro 8630
imp 772 731
imp 692 8632
all 8633
+ 255 17
+ 8635 1
= 8636 5
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8634 8641
imp 8642 89
imp 8643 89
imp 692 8644
imp 8645 89
imp 8646 89
all 8647
+ 500 127
+ 8649 1
= 8650 5
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 734 8655
imp 8656 89
imp 8657 89
imp 692 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
spec 744 128 1868
spec 8663 5 8664
imp 1030 322
imp 554 8666
all 8667
all 8668
imp 8669 89
imp 637 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 998 951
imp 983 8679
all 8680
all 8681
imp 8682 89
all 8683
= 8 255
imp 8685 89
all 8686
imp 8687 89
imp 8688 731
imp 692 8689
all 8690
imp 1030 951
imp 554 8692
all 8693
all 8694
imp 8695 89
all 8696
imp 8697 89
imp 4523 8698
imp 8691 8699
imp 692 8700
= 5955 5
imp 8702 89
all 8703
imp 8704 89
imp 7684 951
imp 888 8706
all 8707
all 8708
imp 8709 89
all 8710
imp 8711 89
imp 8705 8712
imp 734 8713
imp 692 8714
all 8715
= 6010 5
imp 8717 89
all 8718
imp 8719 89
= 1962 896
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 894 8725
imp 8726 89
imp 8727 951
imp 888 8728
all 8729
all 8730
imp 8731 89
all 8732
imp 8733 89
imp 8720 8734
imp 734 8735
imp 692 8736
all 8737
all 8738
spec 964 142 1868
spec 8739 127 8740
spec 8716 17 8741
spec 8701 1 8742
mp 692 8743 1868
mp 8634 8744 1868
= 4514 8635
imp 8746 89
all 8747
imp 8748 89
= 4519 8649
imp 8750 89
all 8751
imp 8752 89
imp 8654 4523
imp 8753 8754
= 5955 17
imp 8756 89
all 8757
imp 8758 89
imp 123 8705
imp 8759 8760
all 8761
spec 140 142 1868
spec 8762 6102 8763
spec 8755 1 8764
= 6102 6102
spec 8747 5 1868
refl 6102
law 8768
mp 8766 8767 8769
intro 8770
mp 8749 8765 8771
mp 8640 8772 1868
mp 6323 8745 8773
= 4559 2027
imp 8775 89
all 8776
imp 8777 89
+ 2032 255
= 17 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 7684 322
imp 2022 8787
all 8788
all 8789
imp 8790 89
imp 8786 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
* 256 127
s 8800
= 254 8801
imp 8802 89
all 8803
imp 8804 89
* 1 8801
+ 8806 142
= 5 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8805 8812
imp 8813 89
= 142 7225
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 7223 8819
imp 8820 89
= 127 7225
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 7223 8826
imp 8827 89
imp 8821 8828
imp 554 8829
all 8830
all 8831
imp 8832 89
imp 8814 8833
imp 8834 89
imp 8835 89
all 8836
imp 8688 399
imp 692 8838
all 8839
imp 4527 606
imp 692 8841
all 8842
* 501 142
s 8844
= 184 8845
imp 8846 89
all 8847
imp 8848 89
* 1 8845
+ 8850 17
= 5 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8849 8856
imp 8857 89
= 255 896
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 894 8863
imp 8864 89
imp 8865 910
imp 2022 8866
all 8867
all 8868
imp 8869 89
imp 8858 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 727 8875
imp 8843 8876
imp 874 8877
imp 727 602
imp 692 8879
all 8880
= 5 8461
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
imp 8459 8886
imp 8887 89
= 500 991
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 989 8893
imp 8894 89
= 127 991
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 989 8900
imp 8901 89
imp 8895 8902
imp 888 8903
all 8904
all 8905
imp 8906 89
imp 8888 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 772 8912
imp 8881 8913
imp 768 8914
all 8915
spec 926 1 1868
spec 925 5 8917
spec 8916 127 8918
spec 8878 17 8919
mp 688 8920 1868
mp 8840 8921 1868
= 8650 17
imp 8923 89
all 8924
imp 8925 89
= 128 8649
imp 8927 89
all 8928
imp 8929 89
+ 391 142
= 143 8931
imp 8932 89
all 8933
imp 8934 89
+ 8931 1
= 8936 5
imp 8937 89
all 8938
imp 8939 89
imp 8940 936
imp 8935 8941
imp 123 6323
imp 6250 8943
all 8944
spec 140 17 1868
spec 8945 8635 8946
spec 8942 5 8947
+ 17 255
= 8949 8635
spec 8928 255 1868
spec 5755 255 5756
mp 8950 8951 8952
intro 8953
mp 8930 8948 8954
mp 8926 8955 1868
mp 132 8922 8956
= 4612 2099
imp 8958 89
all 8959
imp 8960 89
+ 2104 500
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 7707 322
imp 2081 8970
all 8971
all 8972
imp 8973 89
imp 8969 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
spec 8980 1 1868
imp 1030 8828
imp 554 8984
all 8985
all 8986
imp 8987 89
imp 8814 8988
imp 8989 89
spec 8794 17 1868
mp 8814 1868 1868
= 255 7577
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 7575 8997
imp 8998 89
= 142 7577
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 7575 9004
imp 9005 89
imp 8999 9006
imp 4307 9007
= 255 991
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 989 9013
imp 9014 89
imp 8895 9015
imp 2081 9016
all 9017
spec 9018 5 1868
spec 9008 1 9019
mp 554 9020 1868
* 276 555
s 9022
= 7 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 5
= 1825 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
imp 9036 8999
imp 4307 9037
imp 7707 8895
imp 2081 9039
all 9040
spec 9041 5 1868
spec 9038 1 9042
mp 554 9043 1868
mp 1030 9044 1868
mp 8821 9021 9045
intro 9046
intro 9047
gen 9048
gen 9049
mp 8987 8992 9050
intro 9051
mp 8990 8991 9052
intro 9053
mp 8796 8983 9054
intro 9055
intro 9056
mp 8832 1868 1868
intro 9058
intro 9059
mp 8834 1868 9060
intro 9061
dne 9062
mp 8832 9057 9063
intro 9064
intro 8992
intro 9066
mp 8834 1868 9067
intro 9068
dne 9069
mp 8814 9065 9070
intro 9071
mp 8835 9072 1868
mp 8982 1868 9073
intro 9074
gen 9075
mp 8837 8957 9076
intro 9077
dne 9078
mp 8799 1868 9079
intro 9080
gen 9081
mp 8684 8774 9082
intro 9083
dne 9084
intro 9085
mp 8640 1868 1868
intro 9087
intro 9088
mp 8642 1868 9089
intro 9090
dne 9091
mp 8640 9086 9092
intro 9093
mp 8634 1868 1868
intro 9095
intro 9096
mp 8642 1868 9097
intro 9098
dne 9099
mp 8634 9094 9100
intro 9101
mp 8643 1868 1868
intro 9103
intro 9104
mp 8645 1868 9105
intro 9106
dne 9107
mp 8643 9102 9108
intro 9109
mp 692 1868 1868
intro 9111
intro 9112
mp 8645 1868 9113
intro 9114
dne 9115
mp 692 9110 9116
intro 9117
mp 8646 9118 1868
mp 8678 1868 9119
intro 9120
gen 9121
mp 8648 8665 9122
intro 9123
dne 9124
gen 9125
gen 9126
gen 9127
gen 9128
mp 1015 8631 9129
intro 9130
imp 998 8828
imp 1492 9132
all 9133
all 9134
imp 9135 89
all 9136
imp 9137 89
imp 727 9138
all 9139
spec 9139 5 1868
mp 3452 9141 3478
intro 9142
= 184 253
imp 9144 89
all 9145
imp 9146 89
imp 9147 9132
all 9148
all 9149
imp 9150 89
all 9151
imp 9152 89
imp 819 9153
imp 9139 9154
all 9155
= 2 17
imp 9157 89
all 9158
imp 9159 89
imp 390 952
all 9161
all 9162
imp 9163 89
all 9164
imp 9165 89
imp 9160 9166
ind 9139
= 0 315
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 313 9173
imp 9174 89
imp 7232 9175
imp 390 9176
all 9177
all 9178
spec 9164 0 1868
= 184 17
imp 9181 89
all 9182
imp 9183 89
spec 196 5 1868
= 444 0
imp 9186 89
all 9187
imp 9188 89
imp 112 3587
imp 9189 9190
= 254 17
imp 9192 89
all 9193
imp 9194 89
imp 123 4469
imp 9195 9196
all 9197
spec 140 6 1868
spec 9198 0 9199
spec 9191 5 9200
mp 390 9201 1868
spec 112 5 1868
mp 9160 9202 9203
mp 9184 9185 9204
intro 9205
dne 9206
intro 9207
intro 9208
gen 9209
gen 9210
mp 9179 9180 9211
intro 9212
intro 9213
mp 9167 9168 9214
mp 727 1868 1868
= 184 256
imp 9217 89
all 9218
imp 9219 89
imp 1030 910
imp 9220 9221
all 9222
all 9223
imp 9224 89
all 9225
imp 9226 89
imp 7584 89
all 9228
imp 998 89
all 9230
imp 9231 89
= 555 315
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 313 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
all 9242
spec 498 255 1868
spec 9243 142 9244
spec 9232 5 9245
imp 7684 8902
imp 505 9247
all 9248
all 9249
imp 9250 89
all 9251
imp 9252 89
* 253 255
s 9254
= 184 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 17
= 5 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9015 8902
imp 983 9269
all 9270
all 9271
imp 9272 89
imp 9268 9273
imp 9274 89
imp 9275 89
all 9276
imp 8688 659
imp 692 9278
all 9279
* 256 500
s 9281
= 184 9282
imp 9283 89
all 9284
imp 9285 89
* 1 9282
+ 9287 17
= 5 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9286 9293
imp 9294 89
= 500 1023
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 1021 9300
imp 9301 89
= 127 1023
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 1021 9307
imp 9308 89
imp 9302 9309
imp 554 9310
all 9311
all 9312
imp 9313 89
imp 9295 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 8688 9319
imp 9280 9320
imp 3647 9321
imp 727 395
imp 692 9323
all 9324
= 5 8433
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 8432 9330
imp 9331 89
= 391 7677
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 7675 9337
imp 9338 89
= 127 7677
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 7675 9344
imp 9345 89
imp 9339 9346
imp 888 9347
all 9348
all 9349
imp 9350 89
imp 9332 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 4527 9356
imp 9325 9357
imp 3676 9358
all 9359
= 506 896
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 894 9365
imp 9366 89
imp 9367 910
imp 888 9368
all 9369
all 9370
imp 9371 89
imp 884 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 727 9377
imp 877 9378
imp 874 9379
all 9380
all 9381
spec 926 5 1868
spec 9382 127 9383
spec 9360 17 9384
spec 9322 1 9385
mp 768 9386 1868
= 8 391
imp 9388 89
all 9389
imp 9390 89
imp 9391 659
imp 692 9392
spec 9393 1 1868
mp 692 9394 1868
= 143 500
imp 9396 89
all 9397
imp 9398 89
imp 6323 123
imp 3558 9400
spec 140 1 1868
spec 139 127 9402
spec 9401 255 9403
mp 772 9404 1868
mp 9399 9405 1868
mp 4527 9395 9406
intro 9407
intro 9408
gen 9409
mp 775 9387 9410
= 5955 142
imp 9412 89
all 9413
imp 9414 89
imp 8720 123
imp 7848 9416
spec 139 500 9402
spec 9417 127 9418
* 253 391
s 9420
= 7 9421
imp 9422 89
all 9423
imp 9424 89
* 1 9421
+ 9426 5
= 506 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9425 9432
imp 9433 89
= 8 506
imp 9435 89
all 9436
imp 9437 89
imp 9434 9438
= 8 555
imp 9440 89
all 9441
imp 9442 89
imp 1030 9443
all 9444
= 8 1825
imp 9446 89
all 9447
imp 9448 89
imp 8421 9449
all 9450
all 9451
spec 931 500 1868
spec 9452 255 9453
spec 9445 17 9454
spec 9439 1 9455
mp 7584 9456 1868
mp 9391 9419 9457
mp 9415 9458 1868
mp 772 9411 9459
imp 7707 9309
imp 1119 9461
all 9462
all 9463
imp 9464 89
all 9465
imp 9466 89
spec 9465 1 1868
= 5 255
imp 9469 89
= 444 391
imp 9471 89
all 9472
imp 9473 89
= 500 8559
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
imp 8558 9479
imp 9480 89
= 142 8559
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 8558 9486
imp 9487 89
imp 9481 9488
imp 9474 9489
= 255 7677
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 7675 9495
imp 9496 89
imp 9339 9497
imp 2022 9498
all 9499
spec 9500 5 1868
spec 9490 1 9501
mp 983 9502 1868
* 276 1825
s 9504
= 7 9505
imp 9506 89
all 9507
imp 9508 89
* 1 9505
+ 9510 5
= 1962 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9509 9516
imp 9517 89
imp 9518 9481
imp 9474 9519
imp 7731 9339
imp 2022 9521
all 9522
spec 9523 5 1868
spec 9520 1 9524
mp 983 9525 1868
mp 7684 9526 1868
mp 9015 9503 9527
intro 9528
spec 7850 255 7851
spec 7857 255 7858
mp 505 9531 1868
mp 3563 9530 9532
mp 9470 9533 1868
mp 983 9529 9534
mp 8902 1868 9535
intro 9536
* 6 506
s 9538
= 184 9539
imp 9540 89
all 9541
imp 9542 89
* 1 9539
+ 9544 17
= 142 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9543 9550
imp 9551 89
subst 1237 5 255 1868 2241
* 501 555
s 9554
= 7 9555
imp 9556 89
all 9557
imp 9558 89
* 1 9555
+ 9560 5
= 1825 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9559 9566
imp 9567 89
* 1115 506
s 9569
= 7 9570
imp 9571 89
all 9572
imp 9573 89
* 1 9570
+ 9575 5
= 142 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9574 9581
imp 9582 89
= 254 9555
imp 9584 89
all 9585
imp 9586 89
+ 9560 142
= 1825 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
* 1115 1825
s 9596
= 4559 9597
imp 9598 89
all 9599
imp 9600 89
* 1 9597
+ 9602 255
= 1962 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9601 9608
imp 9609 89
= 7 9597
imp 9611 89
all 9612
imp 9613 89
+ 9602 5
= 1962 9615
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
imp 9614 9620
imp 9621 89
imp 9622 6344
imp 9610 9623
* 1957 1962
s 9625
= 184 9626
imp 9627 89
all 9628
imp 9629 89
* 1 9626
+ 9631 17
= 2173 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9630 9637
imp 9638 89
= 7 9626
imp 9640 89
all 9641
imp 9642 89
+ 9631 5
= 2173 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9643 9649
imp 9650 89
imp 9651 119
imp 9639 9652
all 9653
* 276 2173
s 9655
= 184 9656
imp 9657 89
all 9658
imp 9659 89
* 1 9656
+ 9661 17
= 7762 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9660 9667
imp 9668 89
= 7 9656
imp 9670 89
all 9671
imp 9672 89
+ 9661 5
= 7762 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
imp 9681 119
imp 9669 9682
all 9683
all 9684
= 7783 344
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 342 9690
imp 9691 89
= 7783 356
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 355 9697
imp 9698 89
imp 9699 119
imp 9692 9700
all 9701
all 9702
all 9703
spec 369 555 1868
spec 9704 506 9705
spec 9685 255 9706
spec 9654 127 9707
spec 9624 1 9708
mp 9595 9709 1868
mp 9568 9710 1868
subst 9583 127 1 9711 1868
intro 9712
* 6 1825
s 9714
= 184 9715
imp 9716 89
all 9717
imp 9718 89
* 1 9715
+ 9720 17
= 1962 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9719 9726
imp 9727 89
refl 255
law 9729
subst 4091 255 5 9553 9730
subst 9728 5 255 9731 1868
mp 9568 9713 9732
subst 9552 255 5 9553 9733
mp 8902 1868 9734
intro 9735
mp 9470 9537 9736
intro 9737
dne 9738
intro 9739
intro 9740
gen 9741
gen 9742
mp 9250 9468 9743
intro 9744
intro 9745
mp 9272 1868 1868
intro 9747
intro 9748
mp 9274 1868 9749
intro 9750
dne 9751
mp 9272 9746 9752
intro 9753
mp 9268 1868 1868
intro 9755
intro 9756
mp 9274 1868 9757
intro 9758
dne 9759
mp 9268 9754 9760
intro 9761
mp 9275 9762 1868
mp 9467 1868 9763
intro 9764
gen 9765
mp 9277 9460 9766
intro 9767
dne 9768
mp 9253 1868 9769
intro 9770
gen 9771
mp 9229 9246 9772
intro 9773
dne 9774
mp 9227 1868 9775
intro 9776
gen 9777
mp 9137 9216 9778
intro 9779
dne 9780
intro 9781
= 25 183
imp 9783 89
all 9784
imp 9785 89
imp 201 123
imp 9786 9787
spec 139 208 9402
spec 9788 17 9789
spec 117 1 1868
mp 117 9790 9791
mp 819 9792 1868
mp 727 9782 9793
intro 9794
intro 9795
gen 9796
mp 9156 9215 9797
mp 9140 9143 9798
intro 9799
intro 9800
intro 9801
gen 9802
gen 9803
gen 9804
gen 9805
mp 965 9131 9806
intro 9807
mp 319 1868 1868
intro 9809
intro 9810
mp 321 1868 9811
intro 9812
dne 9813
+ 5 314
= 9815 142
spec 3556 314 1868
* 5 338
+ 17 9818
= 9819 1
subst 4064 142 315 1868 4661
spec 4124 314 4125
subst 9820 315 142 9821 9822
mp 9816 9817 9823
intro 9824
mp 3558 1868 9825
intro 9826
gen 9827
mp 318 9814 9828
intro 9829
dne 9830
intro 9831
gen 9832
gen 9833
gen 9834
gen 9835
mp 932 9808 9836
intro 9837
s 4604
* 9839 1
* 9255 17
s 9841
= 9840 9842
imp 9843 89
all 9844
imp 9845 89
imp 1401 9846
all 9847
imp 9848 89
all 9849
imp 219 602
imp 692 9851
all 9852
* 6 500
s 9854
* 9855 1
* 7571 17
s 9857
= 9856 9858
imp 9859 89
all 9860
imp 9861 89
imp 819 9862
all 9863
imp 9864 89
all 9865
imp 9866 89
imp 9853 9867
imp 768 9868
spec 836 17 1868
spec 9869 5 9870
mp 874 9871 1868
mp 877 9872 1868
= 444 9255
imp 9874 89
all 9875
imp 9876 89
+ 9260 127
= 5 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9877 9883
imp 9884 89
imp 998 8902
imp 983 9886
all 9887
all 9888
imp 9889 89
imp 9885 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
* 338 5
s 9896
* 337 255
+ 9898 17
* 9897 9899
+ 255 9900
= 9901 344
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 342 9906
imp 9907 89
* 9282 127
s 9909
* 9281 391
+ 9911 142
* 9910 9912
+ 391 9913
= 9914 896
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 894 9919
imp 9920 89
imp 903 9921
imp 888 9922
all 9923
all 9924
imp 9925 89
imp 9908 9926
imp 9927 89
s 323
* 308 142
+ 9930 5
* 9929 9931
+ 142 9932
spec 9893 9933 1868
= 25 337
imp 9935 89
all 9936
imp 9937 89
imp 136 7856
spec 190 5 1868
spec 9939 308 9940
= 143 337
imp 9942 89
all 9943
imp 9944 89
imp 6323 136
imp 4513 9946
= 143 17
imp 9948 89
all 9949
imp 9950 89
imp 123 936
imp 9951 9952
all 9953
spec 140 5 1868
spec 9954 127 9955
spec 9947 308 9956
mp 3472 9957 1868
+ 7444 1
= 9959 337
imp 9960 89
all 9961
imp 9962 89
= 143 7444
imp 9964 89
all 9965
imp 9966 89
* 51 255
= 4514 9968
imp 9969 89
all 9970
imp 9971 89
+ 9968 1
= 9973 5
imp 9974 89
all 9975
imp 9976 89
imp 9977 6323
imp 9972 9978
= 4519 17
imp 9980 89
all 9981
imp 9982 89
imp 123 4523
imp 9983 9984
all 9985
spec 140 127 1868
spec 9986 7421 9987
spec 9979 308 9988
= 127 7421
spec 6345 7421 6346
= 1 7444
spec 56 127 1868
refl 7421
law 9994
subst 9992 7421 127 9993 9995
mp 9990 9991 9996
mp 9967 9989 9997
= 143 142
imp 9999 89
all 10000
imp 10001 89
= 9973 261
imp 10003 89
all 10004
imp 10005 89
imp 6323 10006
imp 4465 10007
= 371 256
imp 10009 89
all 10010
imp 10011 89
+ 7459 1
= 10013 572
imp 10014 89
all 10015
imp 10016 89
imp 123 10017
imp 10012 10018
all 10019
= 10013 163
imp 10021 89
all 10022
imp 10023 89
imp 123 10024
imp 874 10025
all 10026
all 10027
spec 172 51 1868
spec 10028 183 10029
spec 10020 127 10030
spec 10008 127 10031
spec 475 17 1868
mp 4461 10032 10033
spec 107 127 1868
mp 10002 10034 10035
mp 9963 9998 10036
mp 9945 9958 10037
mp 9938 9941 10038
mp 342 1868 10039
* 1 9931
+ 10041 142
* 10042 309
+ 10043 5
= 9933 10044
spec 9903 10042 1868
s 851
* 10047 9899
+ 255 10048
* 1 9899
+ 10050 255
* 10051 338
+ 10052 17
= 10049 10053
* 9255 1
s 10055
* 9254 500
+ 10057 5
* 10056 10058
+ 500 10059
* 1 10058
+ 10061 500
* 10062 9255
+ 10063 5
= 10060 10064
all 10065
* 9282 1
s 10067
* 9281 17
+ 10069 5
* 10068 10070
+ 17 10071
* 1 10070
+ 10073 17
* 10074 9282
+ 10075 5
= 10072 10076
all 10077
all 10078
spec 849 308 1868
spec 10079 142 10080
spec 10066 5 10081
spec 10054 1 10082
mp 10045 10046 10083
intro 10084
mp 9905 10040 10085
intro 10086
mp 9908 1868 10087
* 890 1
= 10089 9913
imp 10090 89
all 10091
imp 10092 89
* 8396 1
= 10094 5
imp 10095 89
all 10096
imp 10097 89
+ 506 5
= 10099 8433
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 8432 10104
imp 10105 89
imp 10098 10106
imp 8440 10107
+ 10057 127
* 9842 10109
= 184 8442
imp 10111 89
all 10112
imp 10113 89
+ 8447 17
= 555 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10114 10120
imp 10121 89
* 8442 1
= 10123 5
imp 10124 89
all 10125
imp 10126 89
+ 555 5
= 10128 10115
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10114 10133
imp 10134 89
imp 10127 10135
imp 10122 10136
all 10137
= 184 9023
imp 10139 89
all 10140
imp 10141 89
+ 9028 17
= 1825 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10142 10148
imp 10149 89
* 9023 1
= 10151 5
imp 10152 89
all 10153
imp 10154 89
+ 1825 5
= 10156 10143
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10142 10161
imp 10162 89
imp 10155 10163
imp 10150 10164
all 10165
all 10166
= 1962 344
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 342 10172
imp 10173 89
+ 1962 5
= 10175 344
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 342 10180
imp 10181 89
imp 855 10182
imp 10174 10183
all 10184
all 10185
all 10186
spec 869 500 1868
spec 10187 255 10188
spec 10167 5 10189
spec 10138 1 10190
spec 10108 10110 10191
mp 903 10192 1868
= 10089 9910
imp 10194 89
all 10195
imp 10196 89
* 501 391
s 10198
* 10199 142
s 10200
= 10094 10201
imp 10202 89
all 10203
imp 10204 89
* 10201 5
= 10094 10206
imp 10207 89
all 10208
imp 10209 89
imp 10205 10210
= 10123 17
imp 10212 89
all 10213
imp 10214 89
= 10123 69
imp 10216 89
all 10217
imp 10218 89
imp 10215 10219
all 10220
spec 712 9839 1868
spec 10221 9842 10222
spec 10211 10109 10223
* 6 391
s 10225
* 10226 1
= 10227 10201
imp 10228 89
all 10229
imp 10230 89
imp 4051 10231
spec 10232 5 1868
mp 888 10233 1868
mp 10197 10224 10234
mp 10093 10193 10235
intro 10236
intro 10237
gen 10238
gen 10239
mp 9925 10088 10240
intro 10241
mp 9928 9934 10242
intro 10243
mp 9895 1868 10244
intro 10245
gen 10246
mp 9850 9873 10247
intro 10248
dne 10249
intro 10250
intro 10251
intro 10252
gen 10253
gen 10254
gen 10255
gen 10256
mp 927 9838 10257
intro 10258
mp 342 1868 1868
intro 10260
intro 10261
mp 350 1868 10262
intro 10263
dne 10264
mp 342 1868 10265
mp 348 1868 1868
intro 10267
intro 10268
mp 350 1868 10269
intro 10270
dne 10271
+ 500 17
= 10273 9878
imp 10274 89
all 10275
imp 10276 89
= 10055 17
imp 10278 89
all 10279
+ 391 127
+ 9287 142
= 10281 10282
imp 10283 89
all 10284
imp 10285 89
* 8 9255
+ 10287 127
= 10273 10288
spec 10284 8 1868
* 18 9282
+ 10291 142
= 5754 10292
* 5 9255
+ 10294 127
= 1 391
refl 500
law 10297
subst 10296 500 10295 1868 10298
* 17 9282
+ 10300 142
+ 10301 1
= 10302 10292
* 9282 5
= 1 10304
refl 10055
law 10306
subst 10305 10055 17 1868 10307
subst 1217 17 10055 10308 4862
+ 10301 10304
= 10310 1
* 1 3011
* 5 3011
* 5 255
+ 10314 127
+ 10313 10315
+ 5 10316
+ 2369 10317
+ 10312 10318
+ 1 10319
= 1 10292
= 10292 1
+ 10313 10314
+ 5 10323
+ 2369 10324
+ 10312 10325
+ 1 10326
+ 10327 127
* 5 3081
* 17 3081
+ 10330 5330
+ 17 10331
+ 5470 10332
+ 10329 10333
+ 5 10334
+ 10335 142
= 10336 1
+ 10326 127
+ 1 10338
+ 10334 142
+ 5 10340
= 10341 8
= 10340 1
+ 10325 127
+ 10312 10344
+ 10333 142
+ 10329 10346
+ 10329 1
= 10347 10348
= 10346 1
+ 10324 127
+ 2369 10351
+ 10332 142
+ 5470 10353
+ 5470 1
= 10354 10355
= 10353 1
+ 10323 127
+ 5 10358
+ 10331 142
+ 17 10360
= 10361 25
+ 10331 1
+ 5330 1
+ 10330 10364
= 10363 10365
* 500 391
* 127 10367
+ 10368 5
+ 10369 1
+ 10368 8
= 10370 10371
all 10372
spec 23 10313 1868
spec 10373 10314 10374
spec 10366 127 10375
refl 10359
law 10377
subst 10362 10358 10316 10376 10378
+ 10332 1
+ 17 10363
= 10380 10381
+ 127 8
= 174 10383
all 10384
spec 23 5 1868
spec 10385 10323 10386
spec 10382 127 10387
subst 10357 10359 10317 10379 10388
refl 10352
law 10390
subst 10356 10351 10317 10389 10391
+ 10333 1
+ 5470 10380
= 10393 10394
+ 5472 5
+ 10396 1
+ 5472 8
= 10397 10398
all 10399
spec 23 2369 1868
spec 10400 10324 10401
spec 10395 127 10402
subst 10350 10352 10318 10392 10403
refl 10345
law 10405
subst 10349 10344 10318 10404 10406
+ 10334 1
+ 10329 10393
= 10408 10409
* 17 10367
+ 10411 5
+ 10412 1
+ 10411 8
= 10413 10414
all 10415
spec 23 10312 1868
spec 10416 10325 10417
spec 10410 127 10418
subst 10343 10345 10319 10407 10419
refl 10339
law 10421
subst 10342 10338 10319 10420 10422
+ 10335 1
+ 5 10408
= 10424 10425
spec 23 1 1868
spec 22 10326 10427
spec 10426 127 10428
subst 10337 10339 10320 10423 10429
= 10292 4647
= 10291 1
+ 3011 255
+ 51 10433
* 13 10434
+ 3081 500
+ 51 10436
* 6170 10437
= 10438 1
+ 10312 2369
+ 1 10440
+ 10441 10324
+ 10329 5470
+ 5 10443
+ 10444 10332
= 10445 1
+ 10440 10324
+ 1 10447
+ 10443 10332
+ 5 10449
= 10450 8
+ 10443 1
+ 10329 10355
= 10452 10453
spec 10416 2369 10417
spec 10454 10324 10455
refl 10448
law 10457
subst 10451 10447 10326 10456 10458
+ 10444 1
+ 5 10452
= 10460 10461
spec 22 10440 10427
spec 10462 10324 10463
subst 10446 10448 10327 10459 10464
* 1 10434
* 5 10434
+ 10466 10467
* 5 10437
* 17 10437
+ 10469 10470
= 10471 1
+ 10441 10467
+ 10444 10470
= 10474 10460
= 10470 1
* 5 51
* 5 10433
+ 10477 10478
* 17 10436
+ 2778 10480
= 10481 1
+ 5 10478
+ 17 10480
= 10484 25
+ 3081 1
* 17 10486
+ 10330 70
= 10487 10488
* 127 8
+ 163 701
= 10490 10491
all 10492
spec 74 5 1868
spec 10493 3011 10494
spec 10489 255 10495
refl 10483
law 10497
subst 10485 10478 10323 10496 10498
+ 1 10480
= 10481 10500
spec 53 5 1868
refl 10479
law 10503
subst 10501 10477 5 10502 10504
subst 10482 10483 10324 10499 10505
* 17 371
+ 2778 70
= 10507 10508
spec 10493 51 10494
spec 10509 10433 10510
subst 10476 10479 10324 10506 10511
refl 10473
law 10513
subst 10475 10467 10324 10512 10514
+ 1 10470
= 10471 10516
= 10469 1
* 1 10433
+ 52 10519
* 5 10436
+ 10477 10521
= 10522 1
+ 1 10519
+ 5 10521
= 10525 8
* 5 10486
+ 10329 59
= 10527 10528
spec 74 1 1868
spec 73 3011 10530
spec 10529 255 10531
refl 10524
law 10533
subst 10526 10519 10440 10532 10534
+ 1 10521
= 10522 10536
spec 53 1 1868
refl 10520
law 10539
subst 10537 52 1 10538 10540
subst 10523 10524 10441 10535 10541
* 5 371
+ 10477 59
= 10543 10544
spec 73 51 10530
spec 10545 10433 10546
subst 10518 10520 10441 10542 10547
refl 10468
law 10549
subst 10517 10466 10441 10548 10550
subst 10472 10473 10442 10515 10551
* 6170 1
+ 59 70
= 10553 10554
spec 80 1 1868
spec 79 5 10556
spec 10555 10434 10557
subst 10439 10468 10442 10552 10558
subst 10439 10442 10327 10465 10559
* 13 9255
* 6170 9282
= 10562 10553
= 9282 1
+ 10433 51
+ 10436 51
= 10566 1
+ 51 255
+ 3011 10568
+ 3081 371
+ 51 10486
= 10570 10571
+ 10367 8
+ 10367 1
+ 5 10574
= 10573 10575
all 10576
spec 34 3011 1868
spec 10577 51 10578
spec 10572 255 10579
+ 255 51
+ 3011 10581
+ 500 51
+ 3081 10583
= 10584 10486
spec 5826 51 5827
refl 10582
law 10587
subst 10585 10581 10568 10586 10588
+ 10436 1
+ 3081 4519
= 10590 10591
+ 10367 5
+ 10593 1
= 10594 10573
all 10595
spec 23 3011 1868
spec 10596 255 10597
spec 10592 51 10598
subst 10567 10582 10569 10589 10599
subst 10567 10569 10434 10580 10600
s 10433
= 1 10566
+ 10433 0
s 10604
+ 10436 0
s 10606
= 10607 208
add0 10433
law 10609
refl 10605
law 10611
subst 10608 10604 10433 10610 10612
addS 10433 0
law 10614
subst 10567 10605 10602 10613 10615
refl 10565
law 10617
subst 10603 10565 10602 10616 10618
= 9282 208
= 9281 1
+ 51 142
* 10622 255
* 10568 500
= 10624 1
+ 255 3011
spec 5826 3011 5827
+ 9968 3011
* 51 500
+ 10629 3081
+ 1 3081
= 10630 10631
spec 56 255 1868
refl 10628
law 10634
subst 10632 9968 255 10633 10635
* 10568 1
+ 55 1306
= 10637 10638
+ 51 5
* 10640 1
+ 55 59
= 10641 10642
all 10643
spec 80 51 1868
spec 10644 142 10645
spec 10639 255 10646
subst 10625 10628 10626 10636 10647
subst 10625 10626 10433 10627 10648
= 9281 5356
= 256 1
+ 142 51
spec 5462 51 5463
= 1 10581
= 10581 1
+ 142 0
s 10656
+ 255 0
s 10658
= 10659 208
add0 142
law 10661
refl 10657
law 10663
subst 10660 10656 142 10662 10664
addS 142 0
law 10666
subst 10655 10657 253 10665 10667
refl 10652
law 10669
subst 10654 10652 253 10668 10670
subst 10651 10652 10622 10653 10671
refl 9254
law 10673
subst 10650 253 10622 10672 10674
subst 10621 10623 10433 10649 10675
refl 9255
law 10677
subst 10620 9254 10433 10676 10678
subst 10564 10602 10565 10619 10679
subst 10564 10565 10434 10601 10680
refl 10561
law 10682
subst 10563 9255 10434 10681 10683
= 10291 9287
refl 10287
law 10686
subst 10685 8 13 6192 10687
subst 10432 10561 10435 10684 10688
subst 10432 10435 10327 10560 10689
refl 10288
law 10691
subst 10431 10287 10327 10690 10692
subst 10322 10328 10320 10430 10693
subst 10321 10288 10320 10694 10692
+ 10317 10441
+ 5330 142
+ 10330 10697
+ 17 10698
+ 10699 10444
= 10700 1
+ 2369 10316
+ 10312 10702
+ 1 10703
+ 5 10704
+ 5470 10698
+ 10329 10706
+ 5 10707
+ 17 10708
= 10709 1
+ 5 10703
+ 1 10711
+ 17 10707
+ 5 10713
= 10714 8
= 10713 1
+ 5 10702
+ 10312 10717
+ 17 10706
+ 10329 10719
= 10720 10348
+ 17 10355
+ 5470 25
= 10722 10723
+ 5 128
= 10383 10725
all 10726
spec 34 5 1868
spec 10727 2369 10728
spec 10724 10316 10729
refl 10718
law 10731
subst 10721 10717 10318 10730 10732
+ 17 10348
+ 10329 25
= 10734 10735
spec 10727 10312 10728
spec 10736 10702 10737
subst 10716 10718 10319 10733 10738
refl 10712
law 10740
subst 10715 10711 10319 10739 10741
spec 10727 1 10728
spec 32 10703 10743
subst 10710 10712 10320 10742 10744
+ 10316 10441
+ 5 10746
+ 10698 10444
+ 17 10748
= 10749 25
= 10748 1
+ 2369 10315
+ 10312 10752
+ 1 10753
+ 10313 10754
+ 5470 10697
+ 10329 10756
+ 5 10757
+ 10330 10758
= 10759 1
+ 10313 10753
+ 1 10761
+ 10330 10757
+ 5 10763
= 10764 8
= 10763 1
+ 10313 10752
+ 10312 10767
+ 10330 10756
+ 10329 10769
= 10770 10348
+ 10330 10355
+ 10330 1
+ 5470 10773
= 10772 10774
+ 10368 1
+ 5 10776
= 10371 10777
all 10778
spec 34 10313 1868
spec 10779 2369 10780
spec 10775 10315 10781
refl 10768
law 10783
subst 10771 10767 10702 10782 10784
+ 10330 10348
+ 10329 10773
= 10786 10787
spec 10779 10312 10780
spec 10788 10752 10789
subst 10766 10768 10703 10785 10790
refl 10762
law 10792
subst 10765 10761 10703 10791 10793
+ 10330 8
+ 5 10773
= 10795 10796
spec 10779 1 10780
spec 10797 10753 10798
subst 10760 10762 10704 10794 10799
+ 10315 10441
+ 10313 10801
+ 10697 10444
+ 10330 10803
= 10804 10773
= 10803 1
+ 2369 127
+ 10312 10807
+ 1 10808
+ 10314 10809
+ 5470 142
+ 10329 10811
+ 5 10812
+ 5330 10813
= 10814 1
+ 10314 10808
+ 1 10816
+ 5330 10812
+ 5 10818
= 10819 8
= 10818 1
+ 10314 10807
+ 10312 10822
+ 5330 10811
+ 10329 10824
= 10825 10348
+ 5330 10355
+ 5470 10364
= 10827 10828
+ 5399 8
+ 5399 1
+ 5 10831
= 10830 10832
all 10833
spec 34 10314 1868
spec 10834 2369 10835
spec 10829 127 10836
refl 10823
law 10838
subst 10826 10822 10752 10837 10839
+ 5330 10348
+ 10329 10364
= 10841 10842
spec 10834 10312 10835
spec 10843 10807 10844
subst 10821 10823 10753 10840 10845
refl 10817
law 10847
subst 10820 10816 10753 10846 10848
+ 5330 8
+ 5 10364
= 10850 10851
spec 10834 1 10835
spec 10852 10808 10853
subst 10815 10817 10754 10849 10854
+ 127 10441
+ 10314 10856
+ 142 10444
+ 5330 10858
= 10859 10364
= 10858 1
+ 127 10440
+ 1 10862
+ 142 10443
+ 5 10864
= 10865 8
= 10864 1
+ 127 2369
+ 10312 10868
+ 142 5470
+ 10329 10870
= 10871 10348
spec 5338 2369 5339
refl 10869
law 10874
subst 10872 10868 10807 10873 10875
+ 142 10348
+ 10329 143
= 10877 10878
+ 255 8
+ 5 4514
= 10880 10881
all 10882
spec 34 127 1868
spec 10883 10312 10884
spec 10879 2369 10885
subst 10867 10869 10808 10876 10886
refl 10863
law 10888
subst 10866 10862 10808 10887 10889
+ 142 8
+ 5 143
= 10891 10892
spec 10883 1 10884
spec 10893 10440 10894
subst 10861 10863 10809 10890 10895
refl 10857
law 10897
subst 10860 10856 10809 10896 10898
+ 10697 1
+ 5330 143
= 10900 10901
+ 5399 5
+ 10903 1
= 10904 10830
all 10905
spec 23 10314 1868
spec 10906 127 10907
spec 10902 10441 10908
subst 10806 10857 10810 10899 10909
subst 10806 10810 10754 10855 10910
refl 10802
law 10912
subst 10805 10801 10754 10911 10913
+ 10698 1
+ 10330 10900
= 10915 10916
spec 10373 10315 10374
spec 10917 10441 10918
subst 10751 10802 10755 10914 10919
subst 10751 10755 10704 10800 10920
refl 10747
law 10922
subst 10750 10746 10704 10921 10923
+ 10699 1
+ 17 10915
= 10925 10926
spec 10385 10316 10386
spec 10927 10441 10928
subst 10701 10747 10705 10924 10929
subst 10701 10705 10320 10745 10930
+ 10317 10055
+ 10699 10304
= 10933 10925
= 10304 1
* 10434 1
* 10437 5
= 10937 1
* 10433 1
+ 55 10939
* 10436 5
+ 372 10941
= 10942 1
+ 1 10939
+ 5 10941
= 10945 8
= 10941 1
+ 3302 1306
* 3081 5
+ 10949 3094
= 10950 1
+ 10312 1306
+ 10329 3094
= 10953 10348
= 2352 5356
spec 66 255 1868
spec 10955 1 10956
refl 10952
law 10958
subst 10954 1306 2369 10957 10959
= 10950 6495
= 10949 1
* 142 2369
* 255 5470
= 10964 1
* 3275 255
* 10314 1
* 5 1306
= 10967 10968
spec 85 142 3371
spec 10969 255 10970
* 1339 255
* 1304 500
= 10973 5356
spec 2370 1 2371
refl 10972
law 10976
subst 10974 1339 3275 10975 10977
= 1 10973
spec 6872 1 6873
spec 3287 255 10980
subst 10979 10972 10963 10981 10977
subst 10965 10972 10966 10978 10982
subst 10965 10966 10312 10971 10983
* 255 3094
= 10985 1306
refl 3303
law 10987
subst 10986 1306 2369 10957 10988
* 3081 1
* 255 2352
= 10990 10991
spec 6872 255 6873
spec 10992 1 10993
subst 10962 3303 10963 10989 10994
subst 10962 10963 10312 10984 10995
refl 10948
law 10997
subst 10961 3302 10312 10996 10998
subst 10951 10952 10440 10960 10999
* 10436 1
+ 10990 2352
= 11001 11002
* 10593 1
* 10367 1
+ 11005 59
= 11004 11006
all 11007
spec 80 3011 1868
spec 11008 255 11009
spec 11003 1 11010
subst 10947 10948 10440 11000 11011
refl 10944
law 11013
subst 10946 10939 10440 11012 11014
+ 1 10941
= 10942 11016
spec 56 1 1868
refl 10940
law 11019
subst 11017 55 1 11018 11020
subst 10943 10944 10441 11015 11021
* 10437 1
+ 55 11001
= 11023 11024
spec 10644 10433 10645
spec 11025 1 11026
subst 10938 10940 10441 11022 11027
= 10304 64
subst 11029 9255 10434 10681 10307
subst 10935 10936 10441 11028 11030
refl 10932
law 11032
subst 10934 10055 10441 11031 11033
+ 1 10304
= 10310 11035
= 10301 1
= 10301 4647
= 10300 1
= 10300 70
refl 10294
law 11041
subst 11040 9255 10434 10681 11042
subst 11039 10467 10324 10512 11043
refl 10295
law 11045
subst 11038 10294 10324 11044 11046
subst 11037 10351 10317 10389 11047
+ 10295 10055
refl 11049
law 11050
subst 11036 10295 10317 11048 11051
subst 10311 10932 10696 11034 11052
subst 10311 10696 10320 10931 11053
subst 10311 10320 10288 10695 11054
subst 10303 10055 17 10309 11055
subst 10293 10295 500 10299 11056
mp 10289 10290 11057
intro 11058
mp 10286 1868 11059
intro 11060
gen 11061
mp 10280 1868 11062
intro 11063
dne 11064
mp 10277 1868 11065
intro 11066
gen 11067
mp 347 10272 11068
intro 11069
dne 11070
mp 860 10266 11071
intro 11072
intro 11073
intro 11074
gen 11075
gen 11076
gen 11077
gen 11078
gen 11079
mp 870 10259 11080
intro 11081
* 966 1434
+ 127 11083
= 11084 1
* 1 2968
* 127 127
* 17 11087
* 1 11088
+ 17 1570
+ 5 11090
+ 11089 11091
+ 3354 11092
+ 11086 11093
+ 64 11094
* 5 1434
+ 11096 127
* 11097 253
+ 11098 17
= 1 11099
= 11099 1
+ 11089 11090
+ 3354 11102
+ 11086 11103
+ 64 11104
+ 11105 5
* 5 1565
* 142 142
* 127 11108
* 5 11109
+ 127 2365
+ 11110 11111
+ 3254 11112
+ 11107 11113
+ 2602 11114
+ 11115 17
= 11116 1
+ 11104 5
+ 64 11118
+ 11114 17
+ 2602 11120
+ 2602 1
= 11121 11122
= 11120 1
+ 11103 5
+ 11086 11125
+ 11113 17
+ 11107 11127
+ 11107 1
= 11128 11129
= 11127 1
+ 11102 5
+ 3354 11132
+ 11112 17
+ 3254 11134
+ 3254 1
= 11135 11136
= 11134 1
+ 11090 5
+ 11089 11139
+ 11111 17
+ 11110 11141
+ 11110 1
= 11142 11143
= 11141 1
+ 5 1570
+ 17 11146
+ 127 25
+ 17 128
= 11148 11149
all 10893
spec 34 17 1868
spec 11151 5 11152
spec 11150 1570 11153
+ 1570 5
+ 17 11155
+ 2365 17
+ 127 11157
= 11158 128
+ 2365 1
+ 1 2365
= 11160 11161
spec 15 1570 1868
spec 11162 5 11163
refl 11156
law 11165
subst 11159 11155 11146 11164 11166
+ 11111 1
+ 127 11160
= 11168 11169
= 6231 10891
all 11171
spec 23 17 1868
spec 11172 1570 11173
spec 11170 5 11174
subst 11145 11156 11147 11167 11175
subst 11145 11147 11091 11154 11176
refl 11140
law 11178
subst 11144 11139 11091 11177 11179
+ 11112 1
+ 11110 11168
= 11181 11182
* 255 255
* 142 11184
* 17 11185
+ 11186 5
+ 11187 1
+ 11186 8
= 11188 11189
all 11190
spec 23 11089 1868
spec 11191 11090 11192
spec 11183 5 11193
subst 11138 11140 11092 11180 11194
refl 11133
law 11196
subst 11137 11132 11092 11195 11197
+ 11113 1
+ 3254 11181
= 11199 11200
* 17 3011
+ 11202 5
+ 11203 1
+ 11202 8
= 11204 11205
all 11206
spec 23 3354 1868
spec 11207 11102 11208
spec 11201 5 11209
subst 11131 11133 11093 11198 11210
refl 11126
law 11212
subst 11130 11125 11093 11211 11213
+ 11114 1
+ 11107 11199
= 11215 11216
* 17 2926
+ 11218 5
+ 11219 1
+ 11218 8
= 11220 11221
all 11222
spec 23 11086 1868
spec 11223 11103 11224
spec 11217 5 11225
subst 11124 11126 11094 11214 11226
refl 11119
law 11228
subst 11123 11118 11094 11227 11229
+ 11115 1
+ 2602 11215
= 11231 11232
+ 11155 1
+ 1570 8
= 11234 11235
all 11236
spec 23 64 1868
spec 11237 11104 11238
spec 11233 5 11239
subst 11117 11119 11095 11230 11240
= 11099 42
= 11098 1
+ 3354 17
+ 64 11244
+ 51 127
* 11245 11246
+ 3254 127
+ 2602 11248
* 11249 10622
= 11250 1
+ 64 11086
+ 11252 11103
+ 2602 11107
+ 11254 1
+ 2602 11129
= 11255 11256
spec 11237 11086 11238
spec 11257 11103 11258
* 64 11246
* 11244 11246
+ 11260 11261
* 2602 10622
* 11248 10622
+ 11263 11264
= 11265 1
+ 11252 11261
+ 11254 11264
= 11268 11255
= 11264 1
+ 3354 11089
+ 11271 11090
+ 3254 11110
+ 11273 1
+ 3254 11143
= 11274 11275
spec 11207 11089 11208
spec 11276 11090 11277
* 3354 11246
* 17 11246
+ 11279 11280
* 3254 10622
* 127 10622
+ 11282 11283
= 11284 1
+ 11271 11280
+ 11273 11283
= 11287 11274
= 11283 1
+ 2778 1570
* 127 51
+ 11291 2365
= 11292 11161
refl 11290
law 11294
subst 11293 2778 17 2779 11295
* 127 371
+ 11291 701
= 11297 11298
* 142 8
+ 1337 1339
= 11300 11301
all 11302
spec 74 17 1868
spec 11303 51 11304
spec 11299 127 11305
subst 11289 11290 11090 11296 11306
refl 11286
law 11308
subst 11288 11280 11090 11307 11309
+ 1 11283
= 11284 11311
= 11282 1
* 3354 51
* 3354 127
+ 11314 11315
* 3254 51
* 3254 142
+ 11317 11318
= 11319 1
+ 3354 11315
+ 3254 11318
= 11322 11136
= 11318 1
* 1570 127
* 1 11325
* 2365 142
* 5 11327
= 11328 59
spec 3423 127 3424
refl 11326
law 11331
subst 11329 11325 11088 11330 11332
* 3254 1
* 5 3421
= 11334 11335
spec 85 1570 3371
spec 11336 127 11337
subst 11324 11326 11089 11333 11338
refl 11321
law 11340
subst 11323 11315 11089 11339 11341
+ 1 11318
= 11319 11343
spec 53 3354 1868
refl 11316
law 11346
subst 11344 11314 3354 11345 11347
subst 11320 11321 11271 11342 11348
* 3254 371
+ 11317 11334
= 11350 11351
* 11202 8
* 11202 5
* 11202 1
+ 11354 11355
= 11353 11356
all 11357
spec 74 3354 1868
spec 11358 51 11359
spec 11352 127 11360
subst 11313 11316 11271 11349 11361
refl 11281
law 11363
subst 11312 11279 11271 11362 11364
subst 11285 11286 11272 11310 11365
* 11248 1
+ 11334 701
= 11367 11368
* 11203 1
+ 11355 59
= 11370 11371
all 11372
spec 80 3354 1868
spec 11373 17 11374
spec 11369 11246 11375
subst 11270 11281 11272 11366 11376
subst 11270 11272 11103 11278 11377
refl 11267
law 11379
subst 11269 11261 11103 11378 11380
+ 1 11264
= 11265 11382
= 11263 1
* 64 51
* 64 127
+ 11385 11386
* 2602 51
* 2602 142
+ 11388 11389
= 11390 1
+ 64 11386
+ 2602 11389
= 11393 11122
* 2602 1
* 5 70
= 11395 11396
spec 85 5 3371
spec 11397 127 11398
refl 11392
law 11400
subst 11394 11386 11086 11399 11401
+ 1 11389
= 11390 11403
spec 53 64 1868
refl 11387
law 11406
subst 11404 11385 64 11405 11407
subst 11391 11392 11252 11402 11408
* 2602 371
+ 11388 11395
= 11410 11411
* 1570 8
* 1570 5
+ 11414 3393
= 11413 11415
all 11416
spec 74 64 1868
spec 11417 51 11418
spec 11412 127 11419
subst 11384 11387 11252 11409 11420
refl 11262
law 11422
subst 11383 11260 11252 11421 11423
subst 11266 11267 11253 11381 11424
* 11249 1
+ 11395 11367
= 11426 11427
* 11155 1
+ 3393 59
= 11429 11430
all 11431
spec 80 64 1868
spec 11432 11244 11433
spec 11428 11246 11434
subst 11251 11262 11253 11425 11435
subst 11251 11253 11105 11259 11436
* 11245 276
* 11249 253
= 11439 11426
= 253 1
+ 127 51
spec 5338 51 5339
= 1 10652
= 10652 1
s 3995
= 10657 208
refl 11446
law 11448
subst 11447 3995 127 3997 11449
addS 127 0
law 11451
subst 11445 11446 276 11450 11452
refl 11442
law 11454
subst 11444 11442 276 11453 11455
subst 11441 11442 11246 11443 11456
refl 11438
law 11458
subst 11440 276 11246 11457 11459
* 1 253
= 11098 11461
= 11097 1
+ 64 3354
+ 11464 17
+ 2602 3254
+ 11466 1
+ 2602 11136
= 11467 11468
spec 11237 3354 11238
spec 11469 17 11470
= 11097 5754
= 11096 1
* 1 11146
* 5 25
+ 2602 59
= 11475 11476
spec 73 5 10530
spec 11477 1570 11478
= 11096 59
= 1434 1
= 1434 42
refl 839
law 11483
subst 11482 757 1570 3363 11484
subst 11481 11155 11146 11164 11485
refl 842
law 11487
subst 11480 839 11146 11486 11488
subst 11473 11474 11464 11479 11489
refl 843
law 11491
subst 11472 842 11464 11490 11492
subst 11463 11465 11245 11471 11493
refl 844
law 11495
subst 11462 843 11245 11494 11496
subst 11243 11438 11247 11460 11497
subst 11243 11247 11105 11437 11498
refl 845
law 11500
subst 11242 844 11105 11499 11501
subst 11101 11106 11095 11241 11502
subst 11100 845 11095 11503 11501
+ 11089 11146
+ 3354 11505
+ 11086 11506
+ 64 11507
+ 17 11508
+ 17 2365
+ 11110 11510
+ 3254 11511
+ 11107 11512
+ 2602 11513
+ 127 11514
= 11515 1
+ 17 11507
+ 64 11517
+ 127 11513
+ 2602 11519
= 11520 11122
= 11519 1
+ 17 11506
+ 11086 11523
+ 127 11512
+ 11107 11525
= 11526 11129
= 11525 1
+ 17 11505
+ 3354 11529
+ 127 11511
+ 3254 11531
= 11532 11136
= 11531 1
+ 11089 11147
+ 127 11510
+ 11110 11536
= 11537 11143
refl 11535
law 11539
subst 11538 11147 11091 11154 11540
+ 127 11143
+ 11110 128
= 11542 11543
spec 11151 11089 11152
spec 11544 11146 11545
subst 11534 11535 11092 11541 11546
refl 11530
law 11548
subst 11533 11529 11092 11547 11549
+ 127 11136
+ 3254 128
= 11551 11552
spec 11151 3354 11152
spec 11553 11505 11554
subst 11528 11530 11093 11550 11555
refl 11524
law 11557
subst 11527 11523 11093 11556 11558
+ 127 11129
+ 11107 128
= 11560 11561
spec 11151 11086 11152
spec 11562 11506 11563
subst 11522 11524 11094 11559 11564
refl 11518
law 11566
subst 11521 11517 11094 11565 11567
+ 127 11122
+ 2602 128
= 11569 11570
spec 11151 64 11152
spec 11571 11507 11572
subst 11516 11518 11095 11568 11573
= 11084 128
= 11083 1
+ 1 2606
+ 51 11577
* 11578 11146
+ 5 2969
+ 51 11580
* 11581 11510
= 11582 1
+ 11086 11271
+ 64 11584
+ 11146 11585
+ 11107 11273
+ 2602 11587
+ 11510 11588
= 11589 1
+ 11089 1570
+ 3354 11591
+ 11086 11592
+ 64 11593
+ 5 11594
+ 11110 2365
+ 3254 11596
+ 11107 11597
+ 2602 11598
+ 17 11599
= 11600 1
+ 5 11593
+ 64 11602
+ 17 11598
+ 2602 11604
= 11605 11122
= 11604 1
+ 5 11592
+ 11086 11608
+ 17 11597
+ 11107 11610
= 11611 11129
= 11610 1
+ 5 11591
+ 3354 11614
+ 17 11596
+ 3254 11616
= 11617 11136
+ 17 11143
+ 11110 25
= 11619 11620
spec 10727 11089 10728
spec 11621 1570 11622
refl 11615
law 11624
subst 11618 11614 11505 11623 11625
+ 17 11136
+ 3254 25
= 11627 11628
spec 10727 3354 10728
spec 11629 11591 11630
subst 11613 11615 11506 11626 11631
refl 11609
law 11633
subst 11612 11608 11506 11632 11634
+ 17 11129
+ 11107 25
= 11636 11637
spec 10727 11086 10728
spec 11638 11592 11639
subst 11607 11609 11507 11635 11640
refl 11603
law 11642
subst 11606 11602 11507 11641 11643
+ 17 11122
+ 2602 25
= 11645 11646
spec 10727 64 10728
spec 11647 11593 11648
subst 11601 11603 11508 11644 11649
+ 1570 11585
+ 5 11651
+ 2365 11588
+ 17 11653
= 11654 25
= 11653 1
+ 1570 11584
+ 64 11657
+ 2365 11587
+ 2602 11659
= 11660 11122
= 11659 1
+ 1570 11271
+ 11086 11663
+ 2365 11273
+ 11107 11665
= 11666 11129
= 11665 1
+ 1570 11089
+ 3354 11669
+ 2365 11110
+ 3254 11671
= 11672 11136
spec 11162 11089 11163
refl 11670
law 11675
subst 11673 11669 11591 11674 11676
+ 2365 11136
+ 3254 11160
= 11678 11679
+ 3011 8
+ 3011 1
+ 5 11682
= 11681 11683
all 11684
spec 34 1570 1868
spec 11685 3354 11686
spec 11680 11089 11687
subst 11668 11670 11592 11677 11688
refl 11664
law 11690
subst 11667 11663 11592 11689 11691
+ 2365 11129
+ 11107 11160
= 11693 11694
spec 11685 11086 11686
spec 11695 11271 11696
subst 11662 11664 11593 11692 11697
refl 11658
law 11699
subst 11661 11657 11593 11698 11700
+ 2365 11122
+ 2602 11160
= 11702 11703
spec 11685 64 11686
spec 11704 11584 11705
subst 11656 11658 11594 11701 11706
refl 11652
law 11708
subst 11655 11651 11594 11707 11709
+ 11510 1
+ 17 11160
= 11711 11712
spec 10385 1570 10386
spec 11713 11585 11714
subst 11590 11652 11595 11710 11715
subst 11590 11595 11508 11650 11716
* 51 11146
* 11577 11146
+ 11718 11719
* 51 11510
* 11580 11510
+ 11721 11722
= 11723 1
+ 11146 11719
+ 11510 11722
= 11726 11711
= 11722 1
+ 11086 11089
+ 11464 11729
+ 11107 11110
+ 11466 11731
= 11732 1
+ 3354 11729
+ 64 11734
+ 3254 11731
+ 2602 11736
= 11737 11122
+ 3254 11129
+ 11107 11136
= 11739 11740
+ 11202 1
+ 5 11742
= 11205 11743
all 11744
spec 34 3354 1868
spec 11745 11086 11746
spec 11741 11089 11747
refl 11735
law 11749
subst 11738 11734 11584 11748 11750
spec 11469 11729 11470
subst 11733 11735 11585 11751 11752
* 2606 11146
+ 11474 11754
* 5 11510
* 2969 11510
+ 11756 11757
= 11758 1
+ 11464 11754
+ 11466 11757
= 11761 11467
= 11757 1
* 2606 5
* 2606 1570
+ 11764 11765
* 2969 17
* 2969 2365
+ 11767 11768
= 11769 1
+ 11086 11765
+ 11107 11768
= 11772 11129
= 11768 1
* 127 1570
* 1 11775
* 142 2365
* 5 11777
= 11778 59
= 11777 1
* 757 127
* 1433 142
= 11782 3275
refl 11781
law 11784
subst 11783 757 1570 3363 11785
= 1 11782
* 142 701
= 3341 11788
spec 3288 17 3289
spec 11789 127 11790
subst 11787 11781 11775 11791 11785
subst 11780 11781 11325 11786 11792
subst 11780 11325 11088 11330 11793
refl 11776
law 11795
subst 11779 11775 11088 11794 11796
spec 3370 1570 3372
subst 11774 11776 11089 11797 11798
refl 11771
law 11800
subst 11773 11765 11089 11799 11801
+ 1 11768
= 11769 11803
= 11767 1
* 1 163
* 5 161
= 11807 59
refl 11806
law 11809
subst 11808 163 2968 3278 11810
spec 3370 5 3372
subst 11805 11806 11086 11811 11812
refl 11766
law 11814
subst 11804 11764 11086 11813 11815
subst 11770 11771 11729 11802 11816
* 2969 25
+ 11767 3368
= 11818 11819
* 1560 8
* 1560 5
* 1560 1
+ 11822 11823
= 11821 11824
all 11825
spec 74 2606 1868
spec 11826 5 11827
spec 11820 1570 11828
subst 11763 11766 11729 11817 11829
refl 11760
law 11831
subst 11762 11754 11729 11830 11832
+ 1 11757
= 11758 11834
refl 11755
law 11836
subst 11835 11474 11464 11479 11837
subst 11759 11760 11730 11833 11838
* 11580 1
+ 59 3368
= 11840 11841
spec 79 2606 10556
spec 11842 11146 11843
subst 11728 11755 11730 11839 11844
subst 11728 11730 11585 11753 11845
refl 11725
law 11847
subst 11727 11719 11585 11846 11848
+ 1 11722
= 11723 11850
= 11721 1
* 51 1570
+ 372 11853
* 51 2365
+ 7459 11855
= 11856 1
+ 5 11853
+ 17 11855
= 11859 25
spec 56 1570 1868
refl 11858
law 11862
subst 11860 11853 1570 11861 11863
+ 1 11855
= 11856 11865
spec 56 5 1868
refl 11854
law 11868
subst 11866 372 5 11867 11869
subst 11857 11858 11146 11864 11870
* 51 25
+ 7459 55
= 11872 11873
* 51 8
+ 372 55
= 11875 11876
all 11877
spec 74 51 1868
spec 11878 5 11879
spec 11874 1570 11880
subst 11852 11854 11146 11871 11881
refl 11720
law 11883
subst 11851 11718 11146 11882 11884
subst 11724 11725 11586 11849 11885
* 11581 1
+ 55 11840
= 11887 11888
spec 10644 11577 10645
spec 11889 11146 11890
subst 11583 11720 11586 11886 11891
subst 11583 11586 11508 11717 11892
* 11578 839
* 11581 1434
= 11895 11887
refl 11894
law 11897
subst 11896 839 11146 11486 11898
* 1 1434
= 11083 11900
= 966 1
+ 11577 51
+ 11580 51
= 11904 1
+ 51 2606
+ 1 11906
+ 5 371
+ 51 8
= 11908 11909
spec 34 1 1868
spec 33 51 11911
spec 11910 2606 11912
+ 2606 51
+ 1 11914
+ 2969 51
+ 5 11916
= 11917 8
+ 2969 1
+ 1 2969
= 11919 11920
spec 15 2606 1868
spec 11921 51 11922
refl 11915
law 11924
subst 11918 11914 11906 11923 11925
+ 11580 1
+ 5 11919
= 11927 11928
spec 22 2606 10427
spec 11929 51 11930
subst 11905 11915 11907 11926 11931
subst 11905 11907 11578 11913 11932
s 11577
= 1 11904
+ 11577 0
s 11936
+ 11580 0
s 11938
= 11939 208
add0 11577
law 11941
refl 11937
law 11943
subst 11940 11936 11577 11942 11944
addS 11577 0
law 11946
subst 11905 11937 11934 11945 11947
refl 11903
law 11949
subst 11935 11903 11934 11948 11950
= 966 208
= 261 1
* 11246 1
* 10622 5
= 11955 1
+ 55 701
+ 372 1337
= 11958 1
+ 1 701
+ 5 1337
= 11961 8
refl 11960
law 11963
subst 11962 701 2606 3377 11964
+ 1 1337
= 11958 11966
refl 11957
law 11968
subst 11967 55 1 11018 11969
subst 11959 11960 11577 11965 11970
* 10622 1
+ 55 1339
= 11972 11973
spec 10644 127 10645
spec 11974 1 11975
subst 11956 11957 11577 11971 11976
= 261 64
refl 281
law 11979
subst 11978 276 11246 11457 11980
subst 11953 11954 11577 11977 11981
refl 838
law 11983
subst 11952 281 11577 11982 11984
subst 11902 11934 11903 11951 11985
subst 11902 11903 11578 11933 11986
refl 840
law 11988
subst 11901 838 11578 11987 11989
subst 11576 11894 11579 11899 11990
subst 11576 11579 11508 11893 11991
refl 841
law 11993
subst 11575 840 11508 11992 11994
subst 11085 11509 11095 11574 11995
subst 11085 11095 845 11504 11996
gen 11997
gen 11998
gen 11999
gen 12000
mp 850 11082 12001
intro 12002
imp 819 9846
all 12004
imp 12005 89
all 12006
imp 12007 89
imp 219 12008
all 12009
spec 12009 1 1868
spec 107 1 1868
mp 107 12011 12012
intro 12013
imp 293 9846
all 12015
imp 12016 89
all 12017
imp 12018 89
imp 249 12019
imp 12009 12020
all 12021
= 7 0
imp 12023 89
all 12024
imp 12025 89
imp 12026 828
all 12027
imp 12028 89
all 12029
imp 12030 89
imp 112 12031
ind 12009
s 4537
* 12034 1
* 309 0
s 12036
= 12035 12037
imp 12038 89
all 12039
imp 12040 89
imp 12026 12041
all 12042
spec 12029 0 1868
spec 196 1 1868
imp 112 201
imp 390 12046
spec 3590 0 3591
spec 12047 1 12048
mp 12026 12049 1868
mp 112 12050 4755
mp 195 12045 12051
intro 12052
dne 12053
intro 12054
gen 12055
mp 12043 12044 12056
intro 12057
intro 12058
mp 12032 12033 12059
spec 9788 5 9789
mp 117 12061 9791
mp 249 12062 1868
mp 219 1868 12063
* 9282 17
s 12065
= 9856 12066
imp 12067 89
all 12068
imp 12069 89
imp 3571 12070
all 12071
imp 12072 89
all 12073
imp 12074 89
* 784 5
= 12076 10056
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
* 890 5
= 12083 10068
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 1401 12090
imp 10002 12091
imp 9280 12092
imp 3647 12093
imp 4527 395
imp 692 12095
all 12096
* 985 5
s 10094
= 12098 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 249 12106
imp 3558 12107
imp 12097 12108
imp 3676 12109
all 12110
imp 772 510
imp 692 12112
all 12113
* 1017 5
* 8541 1
s 12116
= 12115 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 249 12124
imp 779 12125
imp 12114 12126
imp 3714 12127
all 12128
all 12129
spec 800 127 1868
spec 12130 17 12131
spec 12111 17 12132
spec 12094 5 12133
mp 768 12134 1868
mp 775 12135 1868
spec 107 17 1868
mp 3456 12136 12137
mp 1038 12138 1868
* 10199 17
s 12140
= 10227 12141
imp 12142 89
all 12143
imp 12144 89
imp 6750 12145
all 12146
imp 12147 89
all 12148
imp 12149 89
= 7 501
imp 12151 89
all 12152
imp 12153 89
* 9539 1
* 9570 17
s 12156
= 12155 12157
imp 12158 89
all 12159
imp 12160 89
imp 12154 12161
all 12162
imp 12163 89
all 12164
imp 12165 89
* 142 12141
+ 12167 17
* 10199 12168
s 12169
= 10227 12170
imp 12171 89
all 12172
imp 12173 89
imp 6750 12174
all 12175
* 17 10056
+ 12177 1
spec 12164 12178 1868
* 1017 1
= 12180 5
imp 12181 89
all 12182
imp 12183 89
s 10304
* 9910 12185
* 127 12185
+ 12187 5
* 9282 12188
s 12189
= 1 12170
* 10199 1
s 12192
* 142 12193
+ 12194 1
* 10199 12195
s 12196
* 10201 12193
= 12197 12198
* 9570 1
s 12200
* 5 12201
+ 12202 1
* 9570 12203
s 12204
* 9570 5
s 12206
* 12207 12201
= 12205 12208
all 12209
spec 811 9282 1868
spec 12210 127 12211
spec 12199 5 12212
refl 12190
law 12214
subst 12191 12190 12186 12213 12215
imp 3905 89
* 10201 12141
= 10227 12218
imp 12219 89
all 12220
imp 12221 89
* 9570 255
s 12223
= 12180 12224
imp 12225 89
all 12226
imp 12227 89
* 12224 5
= 12180 12229
imp 12230 89
all 12231
imp 12232 89
imp 12228 12233
= 10151 17
imp 12235 89
all 12236
imp 12237 89
= 10151 69
imp 12239 89
all 12240
imp 12241 89
imp 12238 12242
all 12243
* 208 500
s 12245
spec 712 12246 1868
spec 12244 9910 12247
spec 12234 12185 12248
= 12155 12224
imp 12250 89
all 12251
imp 12252 89
imp 4051 12253
spec 12254 1 1868
spec 225 1 1868
spec 224 142 12256
spec 714 142 3572
mp 6750 12258 1868
mp 8688 12257 12259
mp 12217 12260 1868
mp 1442 12255 12261
mp 10231 12249 12262
mp 12222 1868 12263
intro 12264
* 9570 127
s 12266
* 12224 12267
= 12155 12268
imp 12269 89
all 12270
imp 12271 89
subst 1153 1 142 1868 4825
* 501 506
s 12274
* 12275 1
= 12276 5
imp 12277 89
all 12278
imp 12279 89
* 12185 9910
= 1 12218
* 10201 1
* 1 10201
= 12283 12284
spec 66 9910 1868
spec 12285 12185 12286
refl 12186
law 12288
subst 12282 12186 12281 12287 12289
* 8511 1
= 12291 12141
imp 12292 89
all 12293
imp 12294 89
= 12276 12267
imp 12296 89
all 12297
imp 12298 89
* 12267 5
= 12276 12300
imp 12301 89
all 12302
imp 12303 89
imp 12299 12304
* 1115 555
s 12306
* 12307 1
= 12308 17
imp 12309 89
all 12310
imp 12311 89
= 12308 69
imp 12313 89
all 12314
imp 12315 89
imp 12312 12316
all 12317
spec 712 8482 1868
spec 12318 12185 12319
spec 12305 9910 12320
* 8482 17
= 12322 12185
spec 12293 17 1868
mp 12323 12324 1868
intro 12325
mp 12295 12321 12326
subst 12280 12281 12186 12290 12327
subst 12272 142 1 12273 12328
mp 12222 1868 12329
intro 12330
mp 12217 12265 12331
intro 12332
dne 12333
subst 12184 12186 12190 12216 12334
intro 12335
gen 12336
mp 12176 12179 12337
intro 12338
mp 12166 1868 12339
intro 12340
gen 12341
mp 12079 1868 12342
intro 12343
dne 12344
mp 12150 1868 12345
intro 12346
gen 12347
mp 12082 12139 12348
intro 12349
dne 12350
mp 12075 1868 12351
intro 12352
gen 12353
mp 12007 12064 12354
intro 12355
dne 12356
intro 12357
intro 12358
gen 12359
mp 12022 12060 12360
mp 12010 12014 12361
intro 12362
intro 12363
gen 12364
gen 12365
mp 837 12003 12366
intro 12367
s 163
* 17 12369
+ 12370 5
* 127 12371
s 12372
= 12373 1
* 17 17
* 5 12375
* 1 12376
+ 2858 2602
+ 12377 12378
+ 51 12379
s 757
* 12381 12369
= 1 12382
= 12382 1
+ 51 2602
+ 51 2858
* 12385 12386
+ 51 1570
+ 51 2968
* 12388 12389
= 12390 1
+ 12377 2602
+ 12386 12392
* 5 11088
+ 12394 1570
+ 12389 12395
= 12396 1
+ 2858 12392
+ 51 12398
+ 2968 12395
+ 51 12400
= 12401 371
+ 12394 1
+ 2968 12403
+ 2968 1
+ 12394 12405
= 12404 12406
+ 1565 8
+ 1565 1
+ 5 12409
= 12408 12410
all 12411
spec 34 2858 1868
spec 12412 12377 12413
spec 12407 2602 12414
refl 12399
law 12416
subst 12402 12398 12379 12415 12417
+ 12389 1
+ 51 12405
= 12419 12420
+ 10640 1
= 12422 11909
all 12423
spec 23 51 1868
spec 12424 2858 12425
spec 12421 12392 12426
subst 12397 12399 12380 12418 12427
* 51 12386
* 2602 12386
+ 12429 12430
* 51 12389
* 1570 12389
+ 12432 12433
= 12434 1
+ 12386 12430
+ 12389 12433
= 12437 12419
= 12433 1
+ 2602 12377
+ 1570 1
+ 1 1570
= 12441 12442
spec 15 2602 1868
spec 12443 12377 12444
* 2602 2858
+ 11388 12446
* 1570 51
* 1570 2968
+ 12448 12449
= 12450 1
+ 2602 12446
+ 1570 12449
= 12453 12441
= 12449 1
* 1 12375
* 5 12456
* 5 11087
* 17 12458
= 12459 1
* 64 12375
spec 11397 12375 11398
* 59 12375
* 69 11087
* 1 11087
= 12464 12465
= 70 2858
spec 66 5 1868
spec 12467 1 12468
refl 12463
law 12470
subst 12466 59 64 12469 12471
= 1 12464
spec 3269 1 3270
spec 84 12375 12474
subst 12473 12463 12457 12475 12471
subst 12460 12463 12461 12472 12476
subst 12460 12461 12377 12462 12477
* 17 2858
* 5 12479
* 127 2968
* 17 12481
= 12482 70
= 12481 1
* 2858 17
spec 3400 17 3401
* 70 17
* 163 127
= 12488 2606
refl 12487
law 12490
subst 12489 70 2858 2862 12491
= 1 12488
spec 3268 17 3411
subst 12493 12487 12479 12494 12491
subst 12484 12487 12485 12492 12495
subst 12484 12485 12456 12486 12496
refl 12480
law 12498
subst 12483 12479 12456 12497 12499
spec 5476 2858 5477
subst 12455 12480 12457 12500 12501
subst 12455 12457 12377 12478 12502
refl 12452
law 12504
subst 12454 12446 12377 12503 12505
+ 1 12449
= 12450 12507
spec 53 2602 1868
refl 12447
law 12510
subst 12508 11388 2602 12509 12511
subst 12451 12452 12440 12506 12512
* 1570 371
+ 12448 3393
= 12514 12515
* 2365 8
+ 3256 3421
= 12517 12518
all 12519
spec 74 2602 1868
spec 12520 51 12521
spec 12516 2858 12522
subst 12439 12447 12440 12513 12523
subst 12439 12440 12392 12445 12524
refl 12436
law 12526
subst 12438 12430 12392 12525 12527
+ 1 12433
= 12434 12529
= 12432 1
* 51 51
* 51 2858
+ 12532 12533
* 51 2968
+ 12532 12535
= 12536 1
+ 51 12533
+ 51 12535
= 12539 371
spec 56 2858 1868
refl 12538
law 12542
subst 12540 12533 2858 12541 12543
+ 1 12535
= 12536 12545
spec 56 51 1868
refl 12534
law 12548
subst 12546 12532 51 12547 12549
subst 12537 12538 12386 12544 12550
* 51 371
+ 12532 55
= 12552 12553
spec 11878 51 11879
spec 12554 2858 12555
subst 12531 12534 12386 12551 12556
refl 12431
law 12558
subst 12530 12429 12386 12557 12559
subst 12435 12436 12393 12528 12560
* 12388 1
+ 55 3393
= 12562 12563
spec 10644 2602 10645
spec 12564 12386 12565
subst 12391 12431 12393 12561 12566
subst 12391 12393 12380 12428 12567
* 12385 802
* 12388 12369
= 12570 12562
= 12369 1
+ 2858 51
+ 1 2968
= 12405 12574
spec 15 2858 1868
spec 12575 51 12576
s 2858
+ 2968 51
= 1 12579
= 12579 1
+ 2858 0
s 12582
+ 2968 0
s 12584
= 12585 208
add0 2858
law 12587
refl 12583
law 12589
subst 12586 12582 2858 12588 12590
addS 2858 0
law 12592
subst 12581 12583 12578 12591 12593
refl 12573
law 12595
subst 12580 12573 12578 12594 12596
= 12369 208
refl 802
law 12599
subst 12598 70 2858 2862 12600
subst 12572 12578 12573 12597 12601
subst 12572 12573 12386 12577 12602
refl 12569
law 12604
subst 12571 802 12386 12603 12605
* 1 12369
= 12382 12607
= 12381 1
+ 2602 51
spec 12443 51 12444
s 2602
+ 1570 51
= 1 12613
= 12613 1
+ 2602 0
s 12616
+ 1570 0
s 12618
= 12619 208
add0 2602
law 12621
refl 12617
law 12623
subst 12620 12616 2602 12622 12624
addS 2602 0
law 12626
subst 12615 12617 12612 12625 12627
refl 12610
law 12629
subst 12614 12610 12612 12628 12630
= 12381 208
refl 807
law 12633
subst 12632 69 2602 2609 12634
subst 12609 12612 12610 12631 12635
subst 12609 12610 12385 12611 12636
refl 808
law 12638
subst 12608 807 12385 12637 12639
subst 12384 12569 12387 12606 12640
subst 12384 12387 12380 12568 12641
subst 12383 808 12380 12642 12639
+ 12379 51
+ 2968 1570
+ 12394 12645
+ 12646 51
= 12647 1
+ 51 12378
+ 12377 12649
+ 12394 371
+ 51 12403
= 12651 12652
* 17 11109
+ 12654 8
+ 12654 1
+ 5 12656
= 12655 12657
all 12658
spec 34 12377 1868
spec 12659 51 12660
spec 12653 12378 12661
+ 12378 51
+ 12377 12663
+ 12645 51
+ 12394 12665
= 12666 12403
= 12665 1
+ 2858 12385
+ 2968 371
= 12670 12420
spec 12412 51 12413
spec 12671 2602 12672
+ 2858 12610
+ 2968 12613
= 12675 12405
refl 12674
law 12677
subst 12676 12610 12385 12611 12678
+ 12645 1
+ 2968 12441
= 12680 12681
+ 1565 5
+ 12683 1
= 12684 12408
all 12685
spec 23 2858 1868
spec 12686 2602 12687
spec 12682 51 12688
subst 12668 12674 12669 12679 12689
subst 12668 12669 12649 12673 12690
refl 12664
law 12692
subst 12667 12663 12649 12691 12693
+ 12646 1
+ 12394 12680
= 12695 12696
+ 12654 5
+ 12698 1
= 12699 12655
all 12700
spec 23 12377 1868
spec 12701 12378 12702
spec 12697 51 12703
subst 12648 12664 12650 12694 12704
subst 12648 12650 12380 12662 12705
s 12379
= 1 12647
+ 12379 0
s 12709
+ 12646 0
s 12711
= 12712 208
add0 12379
law 12714
refl 12710
law 12716
subst 12713 12709 12379 12715 12717
addS 12379 0
law 12719
subst 12648 12710 12707 12718 12720
refl 12644
law 12722
subst 12708 12644 12707 12721 12723
= 12373 208
= 12372 1
* 1 2602
+ 12727 5
+ 1 12728
* 17 12729
* 5 1570
+ 12731 17
+ 5 12732
* 127 12733
= 12734 1
* 17 12728
+ 70 12736
* 127 12732
+ 163 12738
= 12739 1
+ 2858 12736
+ 2968 12738
= 12742 12405
= 12738 1
* 17 12727
+ 12745 69
* 127 12731
+ 12747 757
= 12748 1
+ 12377 69
+ 12394 757
= 12751 12403
refl 12750
law 12753
subst 12752 69 2602 2609 12754
+ 1 757
= 12748 12756
= 12747 1
* 17 2602
* 1 12759
* 5 11775
= 12761 59
= 11775 1
* 2602 17
spec 5476 17 5477
* 69 17
= 11781 2606
refl 12766
law 12768
subst 12767 69 2602 2609 12769
= 1 11781
spec 5486 17 5487
subst 12771 12766 12759 12772 12769
subst 12763 12766 12764 12770 12773
subst 12763 12764 12376 12765 12774
refl 12760
law 12776
subst 12762 12759 12376 12775 12777
* 2858 2602
spec 3400 2602 3401
* 70 2602
* 163 1570
= 12782 3354
refl 12781
law 12784
subst 12783 70 2858 2862 12785
= 1 12782
spec 3268 2602 3411
subst 12787 12781 12745 12788 12785
subst 12758 12781 12779 12786 12789
subst 12758 12779 12760 12780 12790
subst 12758 12760 12377 12778 12791
refl 12746
law 12793
subst 12757 12745 12377 12792 12794
subst 12749 12750 12392 12755 12795
+ 12731 1
* 127 12797
+ 12747 701
= 12798 12799
spec 11303 12727 11304
spec 12800 5 12801
subst 12744 12746 12392 12796 12802
refl 12741
law 12804
subst 12743 12736 12392 12803 12805
+ 1 12738
= 12739 12807
refl 12737
law 12809
subst 12808 70 2858 2862 12810
subst 12740 12741 12398 12806 12811
spec 11303 1 11304
spec 10492 12728 12813
subst 12735 12737 12398 12812 12814
subst 12735 12398 12379 12415 12815
= 12372 701
= 12371 1
+ 12728 1
+ 12732 5
= 12820 1
+ 12727 13
+ 12731 8
+ 5 12797
= 12823 12824
* 17 2365
+ 12826 8
+ 12826 1
+ 5 12828
= 12827 12829
all 12830
spec 34 12727 1868
spec 12831 1 12832
spec 12825 5 12833
+ 12727 8
+ 12731 18
= 12836 12797
refl 12835
law 12838
subst 12837 8 13 6192 12839
+ 12732 1
+ 12731 25
= 12841 12842
+ 12826 5
+ 12844 1
= 12845 12827
all 12846
spec 23 12727 1868
spec 12847 5 12848
spec 12843 1 12849
subst 12821 12835 12822 12840 12850
subst 12821 12822 12729 12834 12851
= 12371 13
= 12370 1
* 5 12386
* 17 12389
= 12856 1
+ 5 12727
spec 4124 12727 4125
* 5 2858
+ 10477 12860
* 17 2968
+ 2778 12862
= 12863 1
+ 5 12860
+ 17 12862
= 12866 25
= 12862 1
* 64 17
spec 11397 17 11398
* 59 17
* 69 127
= 12872 2606
refl 12871
law 12874
subst 12873 59 64 12469 12875
= 1 12872
spec 84 17 12474
subst 12877 12871 12860 12878 12875
subst 12868 12871 12869 12876 12879
subst 12868 12869 12727 12870 12880
refl 12865
law 12882
subst 12867 12860 12727 12881 12883
+ 1 12862
= 12863 12885
refl 12861
law 12887
subst 12886 10477 5 10502 12888
subst 12864 12865 12858 12884 12889
spec 10509 2858 10510
subst 12857 12861 12858 12890 12891
subst 12857 12858 12728 12859 12892
= 12370 70
refl 803
law 12895
subst 12894 802 12386 12603 12896
subst 12854 12855 12728 12893 12897
refl 804
law 12899
subst 12853 803 12728 12898 12900
subst 12818 12819 12729 12852 12901
refl 805
law 12903
subst 12817 804 12729 12902 12904
subst 12726 12730 12379 12816 12905
refl 806
law 12907
subst 12725 805 12379 12906 12908
subst 12374 12707 12644 12724 12909
subst 12374 12644 12380 12706 12910
subst 12374 12380 808 12643 12911
gen 12912
gen 12913
gen 12914
mp 812 12368 12915
intro 12916
* 7571 5
* 8482 1
s 12919
= 12918 12920
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
= 58 255
imp 12928 89
all 12929
spec 9279 208 1868
spec 475 1 1868
mp 475 12931 12932
= 128 142
imp 12934 89
all 12935
imp 12936 89
spec 3579 127 3592
+ 208 5
= 12939 17
spec 817 5 1868
+ 6 17
= 12942 1
+ 51 13
+ 183 5
= 1 12945
= 12945 1
+ 51 17
+ 12948 5
= 12949 1
+ 51 18
= 12951 371
refl 11909
law 12953
subst 12952 8 13 6192 12954
+ 12948 1
+ 51 25
= 12956 12957
spec 12424 5 12425
spec 12958 1 12959
subst 12950 11909 12944 12955 12960
= 12945 13
= 183 1
+ 5 51
spec 4124 51 4125
+ 17 51
= 1 12966
= 12966 1
s 5254
+ 17 0
s 12970
= 12971 208
refl 12969
law 12973
subst 12972 5254 5 5256 12974
addS 5 0
law 12976
subst 12968 12969 6 12975 12977
refl 12964
law 12979
subst 12967 12964 6 12978 12980
subst 12963 12964 10640 12965 12981
refl 7
law 12983
subst 12962 6 10640 12982 12984
subst 12947 12422 12944 12961 12985
subst 12946 7 12944 12986 12984
+ 371 5
spec 12424 1 12425
spec 12423 5 12989
= 12942 42
= 6 1
+ 1 51
spec 15 1 1868
spec 14 51 12994
= 1 12964
= 12964 1
+ 1 0
s 12998
= 12969 208
add0 1
law 13001
refl 12999
law 13003
subst 13000 12998 1 13002 13004
addS 1 0
law 13006
subst 12997 12999 208 13005 13007
refl 12993
law 13009
subst 12996 12993 208 13008 13010
subst 12992 12993 371 12995 13011
refl 12939
law 13013
subst 12991 208 371 13012 13014
subst 12943 12988 12944 12990 13015
subst 12943 12944 7 12987 13016
subst 12943 7 17 1868 13017
mp 12940 12941 13018
intro 13019
mp 819 12938 13020
mp 12937 13021 1868
mp 1401 12933 13022
* 9421 5
s 12291
= 13024 13025
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
* 7571 1
* 7570 7570
* 7570 13034
s 13035
= 13033 13036
imp 13037 89
all 13038
= 371 7570
imp 13040 89
all 13041
imp 13042 89
spec 755 780 1868
= 371 261
imp 13045 89
all 13046
imp 13047 89
imp 692 13048
imp 4465 13049
spec 699 183 1868
spec 13050 255 13051
mp 4461 13052 10033
mp 3676 13053 1868
mp 13043 13044 13054
* 256 506
s 13056
* 13057 5
s 12276
= 13058 13059
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
* 253 17
* 253 9420
* 13067 13068
+ 13069 5
* 9421 13070
= 13071 13025
imp 13072 89
all 13073
imp 13074 89
* 276 7570
* 4564 13076
+ 13077 1
spec 13064 13078 1868
* 7571 13078
* 8482 13077
s 13081
= 13080 13082
spec 13073 13077 1868
= 13071 1
* 7571 13077
+ 13086 13033
* 9421 13069
+ 13088 13024
= 13089 1
+ 13086 13036
* 9420 9420
* 9420 13092
s 13093
+ 13088 13094
= 13095 1
* 889 13077
s 13097
+ 13086 13098
* 8395 13069
s 13100
+ 13088 13101
= 13102 1
+ 7571 889
* 13104 13077
s 13105
+ 9421 8395
* 13107 13069
s 13108
* 1 13069
s 13110
= 13109 13111
= 1 8511
= 8511 1
+ 276 183
* 13115 500
s 13116
+ 253 276
* 13118 391
s 13119
= 13120 1
+ 7570 889
s 13122
= 1 13107
+ 9421 1
+ 9420 1
s 13126
= 13125 13127
spec 11 7570 1868
spec 13128 889 13129
refl 13104
law 13131
subst 13124 13104 13123 13130 13132
= 13120 208
* 13118 1
+ 264 281
= 13135 13136
+ 256 5
* 13138 1
* 256 1
+ 13140 59
= 13139 13141
all 13142
spec 80 276 1868
spec 13143 183 13144
spec 13137 500 13145
refl 13117
law 13147
subst 13134 13116 13122 13146 13148
subst 13121 13123 13104 13133 13149
s 5349
= 8511 13151
+ 276 17
s 13153
= 1 13118
addS 276 17
law 13156
refl 13115
law 13158
subst 13155 13115 13154 13157 13159
= 256 208
+ 253 127
= 1 13162
refl 13153
law 13164
subst 13163 13153 142 1868 13165
refl 253
law 13167
subst 13161 142 13153 13166 13168
subst 10651 13154 13115 13160 13169
refl 8482
law 13171
subst 13152 253 13115 13170 13172
subst 13114 13117 13104 13150 13173
subst 13113 8482 13104 13174 13172
refl 13106
law 13176
subst 13112 13104 8482 13175 13177
+ 13086 13097
s 13179
+ 13088 13100
s 13181
= 13182 208
= 1 13108
* 13107 1
* 9421 1
* 8395 1
+ 13186 13187
= 13185 13188
+ 13057 5
* 13190 1
* 13057 1
+ 13192 59
= 13191 13193
all 13194
spec 80 7571 1868
spec 13195 889 13196
spec 13189 13077 13197
refl 13105
law 13199
subst 13184 13105 13179 13198 13200
refl 13180
law 13202
subst 13183 13179 13105 13201 13203
addS 13086 13097
law 13205
subst 13103 13180 13106 13204 13206
subst 13103 13106 13082 13178 13207
+ 13088 208
= 13095 13209
= 1 13100
= 13100 1
* 183 4564
* 500 13076
* 13213 13214
* 391 13068
* 1 13216
= 13217 13093
* 276 13067
= 1 13219
= 13219 1
* 276 4549
* 276 17
* 253 13223
= 13224 264
refl 13222
law 13226
subst 13225 4549 500 1868 13227
+ 12731 2968
+ 2602 13229
+ 5 13230
= 1 13224
= 13224 1
+ 5 2602
* 11246 13234
* 10622 11090
= 13236 1
+ 13234 13229
+ 11090 1
+ 17 12441
= 13239 13240
spec 10385 2602 10386
spec 13241 13229 13242
* 51 13234
* 127 13234
+ 13244 13245
* 51 11090
* 142 11090
+ 13247 13248
= 13249 1
+ 13234 13245
+ 11090 13248
= 13252 13239
= 13248 1
+ 2968 12731
+ 1 1565
= 12409 13256
spec 15 2968 1868
spec 13257 12731 13258
* 127 2602
+ 163 13260
* 142 1570
+ 161 13262
= 13263 1
+ 2968 13260
+ 1565 13262
= 13266 12409
= 13262 1
* 5 757
* 17 1433
= 13270 70
refl 13269
law 13272
subst 13271 757 1570 3363 13273
* 2968 17
spec 3265 17 3271
* 163 17
* 161 127
= 13278 2606
refl 13277
law 13280
subst 13279 163 2968 3278 13281
= 1 13278
spec 3284 17 3290
subst 13283 13277 13260 13284 13281
subst 13268 13277 13275 13282 13285
subst 13268 13275 13269 13276 13286
subst 13268 13269 12731 13274 13287
refl 13265
law 13289
subst 13267 13260 12731 13288 13290
+ 1 13262
= 13263 13292
refl 13261
law 13294
subst 13293 163 2968 3278 13295
subst 13264 13265 13255 13291 13296
* 142 25
+ 161 1339
= 13298 13299
* 255 8
+ 1304 1306
= 13301 13302
all 13303
spec 74 127 1868
spec 13304 5 13305
spec 13300 2602 13306
subst 13254 13261 13255 13297 13307
subst 13254 13255 13229 13259 13308
refl 13251
law 13310
subst 13253 13245 13229 13309 13311
+ 1 13248
= 13249 13313
= 13247 1
* 51 2602
+ 372 13316
+ 7459 11853
= 13318 1
+ 5 13316
+ 17 11853
= 13321 25
spec 56 2602 1868
refl 13320
law 13324
subst 13322 13316 2602 13323 13325
+ 1 11853
= 13318 13327
refl 13317
law 13329
subst 13328 372 5 11867 13330
subst 13319 13320 13234 13326 13331
spec 11874 2602 11880
subst 13315 13317 13234 13332 13333
refl 13246
law 13335
subst 13314 13244 13234 13334 13336
subst 13250 13251 13238 13312 13337
spec 11974 13234 11975
subst 13237 13246 13238 13338 13339
subst 13237 13238 13231 13243 13340
* 11246 4549
* 10622 13223
= 13343 11972
= 13223 1
* 12948 5
* 11246 17
= 13347 1
+ 372 69
+ 7459 757
= 13350 1
+ 5 69
+ 17 757
= 13353 25
refl 13352
law 13355
subst 13354 69 2602 2609 13356
= 13350 12756
refl 13349
law 13359
subst 13358 372 5 11867 13360
subst 13351 13352 13234 13357 13361
= 11954 11957
spec 10644 17 10645
spec 13363 5 13364
subst 13348 13349 13234 13362 13365
= 13223 2858
= 276 1
spec 5755 51 5756
= 1 11442
= 11442 1
= 11446 208
add0 17
law 13373
refl 12971
law 13375
subst 13372 12970 17 13374 13376
addS 17 0
law 13378
subst 13371 12971 183 13377 13379
refl 12966
law 13381
subst 13370 12966 183 13380 13382
subst 13368 12966 12948 13369 13383
refl 4549
law 13385
subst 13367 183 12948 13384 13386
subst 13345 13346 13234 13366 13387
refl 13342
law 13389
subst 13344 4549 13234 13388 13390
* 1 13223
= 13224 13392
subst 13393 276 11246 11457 13227
subst 13233 13342 13235 13391 13394
subst 13233 13235 13231 13341 13395
subst 13232 13222 13231 13396 13227
+ 5 2968
* 12948 13398
+ 17 1565
* 11246 13400
= 13401 1
+ 2602 12731
+ 13398 13403
+ 1570 12826
+ 13400 13405
= 13406 1
+ 2968 13403
+ 5 13408
+ 1565 13405
+ 17 13410
= 13411 25
= 13410 1
+ 2602 13255
+ 1565 12826
+ 1570 13415
= 13416 12441
refl 13414
law 13418
subst 13417 13255 13229 13259 13419
+ 1565 12441
+ 1570 12409
= 13421 13422
+ 2926 8
+ 2926 1
+ 5 13425
= 13424 13426
all 13427
spec 34 2968 1868
spec 13428 2602 13429
spec 13423 12731 13430
subst 13413 13414 13230 13420 13431
refl 13409
law 13433
subst 13412 13408 13230 13432 13434
+ 13400 1
+ 17 12409
= 13436 13437
spec 10385 2968 10386
spec 13438 13403 13439
subst 13407 13409 13231 13435 13440
* 51 13398
* 17 13398
+ 13442 13443
* 51 13400
* 127 13400
+ 13445 13446
= 13447 1
+ 13398 13443
+ 13400 13446
= 13450 13436
= 13446 1
+ 69 12862
* 127 1565
+ 757 13454
= 13455 1
+ 2602 12862
+ 1570 13454
= 13458 12441
= 13454 1
* 2602 127
spec 5476 127 5477
* 757 142
= 13463 3275
refl 12872
law 13465
subst 13464 69 2602 2609 13466
= 1 13463
spec 5486 127 5487
subst 13468 12872 12862 13469 13466
subst 13460 12872 13461 13467 13470
subst 13460 13461 12731 13462 13471
refl 13457
law 13473
subst 13459 12862 12731 13472 13474
+ 1 13454
= 13455 13476
refl 13453
law 13478
subst 13477 69 2602 2609 13479
subst 13456 13457 13403 13475 13480
* 127 25
+ 757 701
= 13482 13483
spec 11303 5 11304
spec 13484 2968 13485
subst 13452 13453 13403 13481 13486
refl 13449
law 13488
subst 13451 13443 13403 13487 13489
+ 1 13446
= 13447 13491
= 13445 1
+ 372 12535
* 51 1565
+ 7459 13495
= 13496 1
+ 5 12535
+ 17 13495
= 13499 25
spec 56 2968 1868
refl 13498
law 13502
subst 13500 12535 2968 13501 13503
+ 1 13495
= 13496 13505
refl 13494
law 13507
subst 13506 372 5 11867 13508
subst 13497 13498 13398 13504 13509
spec 11874 2968 11880
subst 13493 13494 13398 13510 13511
refl 13444
law 13513
subst 13492 13442 13398 13512 13514
subst 13448 13449 13404 13490 13515
spec 13363 13398 13364
subst 13402 13444 13404 13516 13517
subst 13402 13404 13231 13441 13518
* 12948 4564
* 11246 13067
= 13521 11954
= 13067 1
* 11246 5
* 10622 17
= 13525 1
+ 372 163
+ 7459 161
= 13528 1
+ 5 163
+ 17 161
= 13531 25
refl 13530
law 13533
subst 13532 163 2968 3278 13534
+ 1 161
= 13528 13536
refl 13527
law 13538
subst 13537 372 5 11867 13539
subst 13529 13530 13398 13535 13540
spec 11974 5 11975
subst 13526 13527 13398 13541 13542
= 13067 2858
refl 4564
law 13545
subst 13544 276 11246 11457 13546
subst 13523 13524 13398 13543 13547
refl 13520
law 13549
subst 13522 4564 13398 13548 13550
* 1 13067
= 13219 13552
refl 13213
law 13554
subst 13553 183 12948 13384 13555
subst 13221 13520 13399 13551 13556
subst 13221 13399 13231 13519 13557
subst 13221 13231 13222 13397 13558
subst 13221 13222 7570 13228 13559
subst 13220 13213 7570 13560 13555
* 9420 1
= 13562 13093
= 1 13216
= 13216 1
* 500 276
* 13566 7570
* 391 253
* 13568 9420
* 1 9420
= 13569 13570
spec 5350 276 5351
refl 13567
law 13573
subst 13571 13566 7570 13572 13574
= 1 13569
* 13568 1
* 391 264
= 13577 13578
spec 5378 276 5379
spec 13579 7570 13580
subst 13576 13567 13214 13581 13574
subst 13565 13567 13034 13575 13582
refl 13214
law 13584
subst 13564 13214 13034 13583 13585
refl 13035
law 13587
subst 13563 13034 13214 13586 13588
subst 13218 7570 13213 13561 13589
* 13067 1
* 8395 13591
* 13219 2490
= 13592 13593
* 8441 59
* 261 3858
= 13595 13596
all 13597
* 256 17
* 13599 59
* 572 70
= 13600 13601
all 13602
all 13603
spec 763 183 1868
spec 13604 500 13605
spec 13598 4564 13606
spec 13594 13076 13607
subst 13212 13215 13035 13590 13608
refl 13097
law 13610
subst 13211 13097 13035 13609 13611
refl 13091
law 13613
subst 13210 13035 13097 13612 13614
subst 13096 13099 13082 13208 13615
+ 13088 1
= 13089 13617
refl 13087
law 13619
subst 13618 13033 13036 1868 13620
subst 13090 13091 13082 13616 13621
+ 13069 1
* 9421 13623
+ 13088 13186
= 13624 13625
* 13057 8
+ 13058 13192
= 13627 13628
all 13629
spec 74 7571 1868
spec 13630 13077 13631
spec 13626 1 13632
subst 13085 13087 13082 13622 13633
mp 13083 13084 13634
intro 13635
mp 13075 13079 13636
intro 13637
mp 13066 1868 13638
intro 13639
gen 13640
mp 13039 13055 13641
intro 13642
dne 13643
mp 13032 1868 13644
intro 13645
gen 13646
mp 12930 13023 13647
intro 13648
dne 13649
mp 12927 1868 13650
intro 13651
gen 13652
mp 248 1868 13653
intro 13654
dne 13655
intro 13656
intro 13657
intro 13658
intro 13659
gen 13660
gen 13661
gen 13662
gen 13663
mp 801 12917 13664
intro 13665
* 1433 69
= 13667 1
* 127 83
* 127 69
* 142 13670
= 13671 1
* 127 11396
* 161 163
= 1 13674
spec 3284 70 3290
refl 759
law 13677
subst 13675 759 13673 13676 13678
= 13671 1339
= 13670 1
* 17 163
= 1 13682
= 13682 1
= 13682 70
refl 11396
law 13686
subst 13685 70 2858 2862 13687
subst 13684 12860 12727 12881 13688
subst 13683 11396 12727 13689 13687
* 17 64
= 13260 1
* 1 69
= 13269 59
refl 13693
law 13695
subst 13694 69 2602 2609 13696
* 2858 5
spec 3400 5 3401
* 70 5
= 13277 2858
refl 13700
law 13702
subst 13701 70 2858 2862 13703
= 1 13277
spec 3268 5 3411
subst 13705 13700 13691 13706 13703
subst 13692 13700 13698 13704 13707
subst 13692 13698 13693 13699 13708
subst 13692 13693 12727 13697 13709
= 13670 701
refl 83
law 13712
subst 13711 59 64 12469 13713
subst 13681 13691 12727 13710 13714
subst 13681 12727 11396 13690 13715
refl 13669
law 13717
subst 13680 83 11396 13716 13718
subst 13672 13673 759 13679 13719
spec 11789 59 11790
subst 13668 13669 759 13720 13721
gen 13722
gen 13723
gen 13724
gen 13725
mp 764 13666 13726
intro 13727
* 17 12375
s 13729
= 4552 13730
imp 13731 89
all 13732
imp 13733 89
s 59
* 6 13735
= 13736 750
spec 13732 13735 1868
s 64
* 208 13739
* 1 1
* 1 13741
s 13742
= 13740 13743
* 6 5
s 13745
* 404 13746
= 13747 1
+ 13741 13742
+ 13741 13749
+ 13741 13750
+ 1 13751
+ 1 13752
+ 1 13753
+ 51 13754
+ 51 13755
* 208 208
* 208 13757
s 13758
* 6 6
* 6 13760
s 13761
= 1 13762
= 13762 1
+ 13755 51
+ 748 749
+ 748 13766
+ 748 13767
+ 5 13768
+ 5 13769
+ 5 13770
+ 51 13771
+ 13772 51
= 13773 1
+ 13754 51
+ 51 13775
+ 13771 51
+ 51 13777
= 13778 371
= 13777 1
+ 51 13753
+ 1 13781
spec 11910 13753 11912
+ 13753 51
+ 1 13784
+ 13770 51
+ 5 13786
= 13787 8
= 13786 1
+ 51 13752
+ 1 13790
spec 11910 13752 11912
+ 13752 51
+ 1 13793
+ 13769 51
+ 5 13795
= 13796 8
= 13795 1
+ 51 13751
+ 1 13799
spec 11910 13751 11912
+ 13751 51
+ 1 13802
+ 13768 51
+ 5 13804
= 13805 8
= 13804 1
+ 51 13750
+ 13741 13808
+ 748 371
+ 748 1
+ 51 13811
= 13810 13812
+ 12375 8
+ 12375 1
+ 5 13815
= 13814 13816
all 13817
spec 34 13741 1868
spec 13818 51 13819
spec 13813 13750 13820
+ 13750 51
+ 13741 13822
+ 13767 51
+ 748 13824
= 13825 13811
= 13824 1
+ 51 13749
+ 13741 13828
spec 13813 13749 13820
+ 13749 51
+ 13741 13831
+ 13766 51
+ 748 13833
= 13834 13811
= 13833 1
+ 51 13742
+ 13741 13837
spec 13813 13742 13820
+ 13742 51
+ 13741 13840
+ 749 51
+ 748 13842
= 13843 13811
+ 749 1
+ 1 749
= 13845 13846
spec 15 13742 1868
spec 13847 51 13848
refl 13841
law 13850
subst 13844 13840 13837 13849 13851
+ 13766 1
+ 748 13845
= 13853 13854
+ 12375 5
+ 13856 1
= 13857 13814
all 13858
spec 23 13741 1868
spec 13859 13742 13860
spec 13855 51 13861
subst 13836 13841 13838 13852 13862
subst 13836 13838 13828 13839 13863
refl 13832
law 13865
subst 13835 13831 13828 13864 13866
+ 13767 1
+ 748 13853
= 13868 13869
spec 13859 13749 13860
spec 13870 51 13871
subst 13827 13832 13829 13867 13872
subst 13827 13829 13808 13830 13873
refl 13823
law 13875
subst 13826 13822 13808 13874 13876
+ 13768 1
+ 748 13868
= 13878 13879
spec 13859 13750 13860
spec 13880 51 13881
subst 13807 13823 13809 13877 13882
subst 13807 13809 13799 13821 13883
refl 13803
law 13885
subst 13806 13802 13799 13884 13886
+ 13769 1
+ 5 13878
= 13888 13889
spec 22 13751 10427
spec 13890 51 13891
subst 13798 13803 13800 13887 13892
subst 13798 13800 13790 13801 13893
refl 13794
law 13895
subst 13797 13793 13790 13894 13896
+ 13770 1
+ 5 13888
= 13898 13899
spec 22 13752 10427
spec 13900 51 13901
subst 13789 13794 13791 13897 13902
subst 13789 13791 13781 13792 13903
refl 13785
law 13905
subst 13788 13784 13781 13904 13906
+ 13771 1
+ 5 13898
= 13908 13909
spec 22 13753 10427
spec 13910 51 13911
subst 13780 13785 13782 13907 13912
subst 13780 13782 13755 13783 13913
refl 13776
law 13915
subst 13779 13775 13755 13914 13916
+ 13772 1
+ 51 13908
= 13918 13919
spec 12424 13754 12425
spec 13920 51 13921
subst 13774 13776 13756 13917 13922
s 13755
= 1 13773
+ 13755 0
s 13926
+ 13772 0
s 13928
= 13929 208
add0 13755
law 13931
refl 13927
law 13933
subst 13930 13926 13755 13932 13934
addS 13755 0
law 13936
subst 13774 13927 13924 13935 13937
refl 13765
law 13939
subst 13925 13765 13924 13938 13940
= 13762 208
= 13761 1
+ 1 13741
+ 1 13944
+ 51 13945
* 371 13946
+ 5 748
+ 5 13948
+ 51 13949
* 10640 13950
= 13951 1
+ 1 13750
+ 13946 13953
+ 5 13767
+ 13950 13955
= 13956 1
+ 13945 13953
+ 51 13958
+ 13949 13955
+ 51 13960
= 13961 371
= 13960 1
+ 13944 13953
+ 1 13964
+ 13948 13955
+ 5 13966
= 13967 8
= 13966 1
+ 13741 13953
+ 1 13970
+ 748 13955
+ 5 13972
= 13973 8
+ 748 8
+ 5 13811
= 13975 13976
spec 13818 1 13819
spec 13977 13750 13978
refl 13971
law 13980
subst 13974 13970 13752 13979 13981
+ 13948 1
= 13983 13976
spec 22 13741 10427
spec 13984 13953 13985
subst 13969 13971 13753 13982 13986
refl 13965
law 13988
subst 13968 13964 13753 13987 13989
+ 13949 1
+ 5 13983
= 13991 13992
spec 22 13944 10427
spec 13993 13953 13994
subst 13963 13965 13754 13990 13995
refl 13959
law 13997
subst 13962 13958 13754 13996 13998
+ 13950 1
+ 51 13991
= 14000 14001
spec 12424 13945 12425
spec 14002 13953 14003
subst 13957 13959 13755 13999 14004
* 51 13946
* 1 13946
+ 14006 14007
* 51 13950
* 5 13950
+ 14009 14010
= 14011 1
+ 13946 14007
+ 13950 14010
= 14014 14000
= 14010 1
* 1 13945
+ 52 14017
* 5 13949
+ 10477 14019
= 14020 1
+ 1 14017
+ 5 14019
= 14023 8
= 14019 1
* 1 13944
+ 13741 14026
* 5 13948
+ 748 14028
= 14029 13811
* 5 8
+ 748 59
= 14031 14032
spec 73 1 10530
spec 14033 13741 14034
refl 14027
law 14036
subst 14030 14026 13749 14035 14037
spec 14033 13944 14034
subst 14025 14027 13750 14038 14039
refl 14022
law 14041
subst 14024 14017 13750 14040 14042
+ 1 14019
= 14020 14044
refl 14018
law 14046
subst 14045 52 1 10538 14047
subst 14021 14022 13953 14043 14048
spec 10545 13945 10546
subst 14016 14018 13953 14049 14050
refl 14013
law 14052
subst 14015 14007 13953 14051 14053
+ 1 14010
= 14011 14055
= 14009 1
* 51 13945
+ 12532 14058
* 51 13949
+ 12532 14060
= 14061 1
+ 51 14058
+ 51 14060
= 14064 371
= 14060 1
* 51 13944
+ 55 14067
* 51 13948
+ 372 14069
= 14070 1
+ 1 14067
+ 5 14069
= 14073 8
= 14069 1
* 51 13741
+ 55 14076
* 51 748
+ 372 14078
= 14079 1
+ 1 14076
+ 5 14078
= 14082 8
spec 56 13741 1868
refl 14081
law 14085
subst 14083 14076 13741 14084 14086
+ 1 14078
= 14079 14088
refl 14077
law 14090
subst 14089 55 1 11018 14091
subst 14080 14081 13944 14087 14092
spec 11878 1 11879
spec 11877 13741 14094
subst 14075 14077 13944 14093 14095
refl 14072
law 14097
subst 14074 14067 13944 14096 14098
+ 1 14069
= 14070 14100
refl 14068
law 14102
subst 14101 55 1 11018 14103
subst 14071 14072 13945 14099 14104
spec 11877 13944 14094
subst 14066 14068 13945 14105 14106
refl 14063
law 14108
subst 14065 14058 13945 14107 14109
+ 1 14060
= 14061 14111
refl 14059
law 14113
subst 14112 12532 51 12547 14114
subst 14062 14063 13946 14110 14115
spec 12554 13945 12555
subst 14057 14059 13946 14116 14117
refl 14008
law 14119
subst 14056 14006 13946 14118 14120
subst 14012 14013 13954 14054 14121
spec 10644 1 10645
spec 10643 13946 14123
subst 13952 14008 13954 14122 14124
subst 13952 13954 13755 14005 14125
* 371 13757
* 10640 13760
= 14128 10641
= 13760 1
* 371 371
* 10640 10640
= 14132 1
+ 371 13944
spec 12423 13944 12989
* 1 371
+ 12552 14136
* 51 10640
* 5 10640
+ 14138 14139
= 14140 1
+ 371 14136
+ 10640 14139
= 14143 12422
= 14139 1
+ 52 13741
+ 10477 748
+ 1 748
= 14147 14148
refl 14146
law 14150
subst 14149 52 1 10538 14151
spec 10545 1 10546
subst 14145 14146 13944 14152 14153
refl 14142
law 14155
subst 14144 14136 13944 14154 14156
+ 1 14139
= 14140 14158
= 14138 1
+ 12532 372
= 14161 1
+ 51 55
+ 51 372
= 14164 371
refl 14163
law 14166
subst 14165 55 1 11018 14167
+ 1 372
= 14161 14169
refl 12553
law 14171
subst 14170 12532 51 12547 14172
subst 14162 14163 371 14168 14173
spec 12554 1 12555
subst 14160 12553 371 14174 14175
refl 14137
law 14177
subst 14159 12552 371 14176 14178
subst 14141 14142 14134 14157 14179
spec 10643 371 14123
subst 14133 14137 14134 14180 14181
subst 14133 14134 13946 14135 14182
* 371 208
* 10640 6
= 14185 10641
refl 14184
law 14187
subst 14186 208 371 13012 14188
* 1 6
= 13760 14190
refl 13757
law 14192
subst 14191 208 371 13012 14193
subst 14130 14184 14131 14189 14194
subst 14130 14131 13946 14183 14195
refl 14127
law 14197
subst 14129 13757 13946 14196 14198
* 1 13760
= 13761 14200
refl 13758
law 14202
subst 14201 208 371 13012 14203
subst 13943 14127 13947 14199 14204
subst 13943 13947 13755 14126 14205
refl 13759
law 14207
subst 13942 13758 13755 14206 14208
subst 13764 13924 13765 13941 14209
subst 13764 13765 13756 13923 14210
subst 13763 13759 13756 14211 14208
+ 51 371
+ 51 13944
* 14213 14214
+ 51 10640
+ 51 13948
* 14216 14217
= 14218 1
+ 1 13953
+ 51 14220
+ 14214 14221
+ 5 13955
+ 51 14223
+ 14217 14224
= 14225 1
+ 13944 14221
+ 51 14227
+ 13948 14224
+ 51 14229
= 14230 371
= 14229 1
+ 13741 14221
+ 1 14233
+ 748 14224
+ 5 14235
= 14236 8
= 14235 1
+ 13741 14220
+ 51 14239
+ 748 14223
+ 51 14241
= 14242 371
= 14241 1
spec 13977 13953 13978
subst 14244 13971 13753 13982 14245
refl 14240
law 14247
subst 14243 14239 13753 14246 14248
spec 13813 14220 13820
subst 14238 14240 13781 14249 14250
refl 14234
law 14252
subst 14237 14233 13781 14251 14253
spec 13984 14221 13985
subst 14232 14234 13782 14254 14255
subst 14232 13782 13755 13783 14256
refl 14228
law 14258
subst 14231 14227 13755 14257 14259
+ 14217 1
+ 51 13983
= 14261 14262
spec 12424 13944 12425
spec 14263 14221 14264
subst 14226 14228 13756 14260 14265
* 51 14214
* 371 14214
+ 14267 14268
* 51 14217
* 10640 14217
+ 14270 14271
= 14272 1
+ 14214 14268
+ 14217 14271
= 14275 14261
= 14271 1
+ 1 13749
+ 14214 14278
+ 5 13766
+ 14217 14280
= 14281 1
+ 13944 14278
+ 51 14283
+ 13948 14280
+ 51 14285
= 14286 371
= 14285 1
+ 13741 14278
+ 1 14289
+ 748 14280
+ 5 14291
= 14292 8
spec 13977 13749 13978
refl 14290
law 14295
subst 14293 14289 13953 14294 14296
spec 13984 14278 13985
subst 14288 14290 14220 14297 14298
refl 14284
law 14300
subst 14287 14283 14220 14299 14301
spec 14263 14278 14264
subst 14282 14284 14221 14302 14303
* 1 14214
+ 14267 14305
* 5 14217
+ 14270 14307
= 14308 1
+ 14214 14305
+ 14217 14307
= 14311 14261
= 14307 1
+ 52 14026
+ 10477 14028
= 14315 1
+ 1 14026
+ 5 14028
= 14318 8
refl 14317
law 14320
subst 14319 14026 13749 14035 14321
+ 1 14028
= 14315 14323
refl 14314
law 14325
subst 14324 52 1 10538 14326
subst 14316 14317 14278 14322 14327
spec 10545 13944 10546
subst 14313 14314 14278 14328 14329
refl 14310
law 14331
subst 14312 14305 14278 14330 14332
+ 1 14307
= 14308 14334
= 14270 1
+ 12532 14067
+ 12532 14069
= 14338 1
+ 51 14067
+ 51 14069
= 14341 371
refl 14340
law 14343
subst 14342 14067 13944 14096 14344
= 14338 14100
refl 14337
law 14347
subst 14346 12532 51 12547 14348
subst 14339 14340 14214 14345 14349
spec 12554 13944 12555
subst 14336 14337 14214 14350 14351
refl 14306
law 14353
subst 14335 14267 14214 14352 14354
subst 14309 14310 14279 14333 14355
spec 10643 14214 14123
subst 14277 14306 14279 14356 14357
subst 14277 14279 14221 14304 14358
refl 14274
law 14360
subst 14276 14268 14221 14359 14361
+ 1 14271
= 14272 14363
refl 14269
law 14365
subst 14364 14267 14214 14352 14366
subst 14273 14274 14222 14362 14367
* 14216 1
+ 55 10641
= 14369 14370
spec 10644 371 10645
spec 14371 14214 14372
subst 14219 14269 14222 14368 14373
subst 14219 14222 13756 14266 14374
* 208 1
s 14376
* 14213 14377
* 14216 13746
= 14379 14369
= 13746 1
+ 13944 51
+ 13948 51
= 14383 1
+ 51 13741
+ 1 14385
spec 11910 13741 11912
+ 13741 51
+ 1 14388
+ 748 51
+ 5 14390
= 14391 8
= 13811 14148
spec 15 13741 1868
spec 14393 51 14394
refl 14389
law 14396
subst 14392 14388 14385 14395 14397
spec 13984 51 13985
subst 14384 14389 14386 14398 14399
subst 14384 14386 14214 14387 14400
s 13944
= 1 14383
+ 13944 0
s 14404
+ 13948 0
s 14406
= 14407 208
add0 13944
law 14409
refl 14405
law 14411
subst 14408 14404 13944 14410 14412
addS 13944 0
law 14414
subst 14384 14405 14402 14413 14415
refl 14382
law 14417
subst 14403 14382 14402 14416 14418
= 13746 208
= 13745 1
* 371 1
* 10640 5
= 14423 1
+ 55 13741
+ 372 748
= 14426 14148
refl 14425
law 14428
subst 14427 55 1 11018 14429
spec 10643 1 14123
subst 14424 14425 13944 14430 14431
= 13745 64
refl 14376
law 14434
subst 14433 208 371 13012 14435
subst 14421 14422 13944 14432 14436
refl 14377
law 14438
subst 14420 14376 13944 14437 14439
subst 14381 14402 14382 14419 14440
subst 14381 14382 14214 14401 14441
refl 14378
law 14443
subst 14380 14377 14214 14442 14444
* 1 13746
= 13747 14446
s 208
= 404 1
+ 371 51
+ 10640 51
= 14451 1
+ 51 12993
+ 51 12964
= 14454 371
refl 14453
law 14456
subst 14455 12993 371 12995 14457
spec 12423 51 12989
subst 14452 14453 14213 14458 14459
s 371
= 1 14451
+ 371 0
s 14463
+ 10640 0
s 14465
= 14466 208
add0 371
law 14468
refl 14464
law 14470
subst 14467 14463 371 14469 14471
addS 371 0
law 14473
subst 14452 14464 14461 14472 14474
refl 14450
law 14476
subst 14462 14450 14461 14475 14477
= 404 208
refl 14448
law 14480
subst 14479 208 371 13012 14481
subst 14449 14461 14450 14478 14482
subst 14449 14450 14213 14460 14483
* 14448 14377
refl 14485
law 14486
subst 14447 14448 14213 14484 14487
subst 13748 14378 14215 14445 14488
subst 13748 14215 13756 14375 14489
subst 13748 13756 13759 14212 14490
subst 13744 208 5 6719 14491
mp 13737 13738 14492
intro 14493
mp 13734 1868 14494
intro 14495
gen 14496
mp 211 6712 14497
intro 14498
dne 14499
intro 14500
gen 14501
mp 756 13728 14502
intro 14503
spec 213 1 1868
mp 207 14505 4828
intro 14506
gen 14507
mp 747 14504 14508
intro 14509
= 8 276
imp 14511 89
all 14512
imp 14513 89
imp 14514 731
imp 692 14515
all 14516
imp 14517 735
imp 14518 89
imp 14519 89
imp 692 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 743 14525
all 14526
imp 1189 731
imp 692 14528
all 14529
imp 14530 215
imp 14531 89
imp 14532 89
imp 692 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
ind 743
= 59 183
imp 14540 89
all 14541
imp 14542 89
imp 1189 14543
imp 692 14544
all 14545
imp 117 89
imp 14546 14547
imp 14548 89
imp 14549 89
imp 475 14550
imp 14551 89
spec 14536 208 1868
mp 475 1868 12932
= 371 0
imp 14555 89
all 14556
imp 14557 89
spec 196 0 1868
spec 4474 1 4475
spec 4473 0 14560
mp 692 14561 1868
mp 1189 14562 1868
mp 14558 14559 14563
intro 14564
dne 14565
intro 14566
intro 14567
gen 14568
mp 14546 1868 14569
mp 117 14570 9791
intro 14571
mp 14549 14554 14572
intro 14573
mp 14552 14553 14574
intro 14575
mp 14538 14539 14576
= 8 253
imp 14578 89
all 14579
imp 14580 89
imp 14581 731
imp 692 14582
all 14583
imp 936 89
imp 14584 14585
imp 14586 89
imp 14587 89
imp 692 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
* 5 183
= 371 14594
imp 14595 89
all 14596
imp 14597 89
* 17 276
= 59 14599
imp 14600 89
all 14601
imp 14602 89
imp 14514 14603
imp 692 14604
all 14605
= 128 14594
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 14606 14611
imp 14612 89
imp 14613 89
imp 14598 14614
imp 14615 89
spec 14591 14190 1868
spec 699 1 1868
spec 698 6 14618
mp 692 14619 1868
spec 475 5 1868
mp 4848 14620 14621
mp 14598 1868 14622
= 1 183
imp 14624 89
spec 2763 183 2765
imp 772 399
imp 692 14627
spec 14628 1 1868
mp 692 14629 1868
spec 714 17 3572
spec 224 183 12256
mp 14514 14632 1868
mp 14625 14633 1868
mp 293 14631 14634
mp 727 14630 14635
mp 731 14626 14636
mp 14603 1868 14637
intro 14638
= 64 14594
spec 14601 5 1868
= 2858 14599
subst 1153 1 183 1868 4825
* 1 276
= 281 14644
spec 66 183 1868
spec 14645 5 14646
subst 14642 183 1 14643 14647
mp 14640 14641 14648
intro 14649
mp 14603 1868 14650
intro 14651
mp 14625 14639 14652
intro 14653
dne 14654
intro 14655
intro 14656
gen 14657
mp 14606 1868 14658
= 8 14594
imp 14660 89
all 14661
imp 14662 89
spec 8945 1 8946
spec 9953 14190 14664
mp 136 14665 1868
spec 722 1 1868
spec 721 6 14667
mp 4848 14668 14621
mp 14663 14666 14669
mp 14610 14659 14670
intro 14671
mp 14613 14623 14672
intro 14673
mp 14616 14617 14674
intro 14675
intro 14676
mp 136 1868 1868
intro 14678
intro 14679
mp 736 1868 14680
intro 14681
dne 14682
mp 136 14677 14683
intro 14684
mp 734 1868 1868
intro 14686
intro 14687
mp 736 1868 14688
intro 14689
dne 14690
mp 734 14685 14691
intro 14692
mp 737 1868 1868
intro 14694
intro 14695
mp 739 1868 14696
intro 14697
dne 14698
mp 737 14693 14699
intro 14700
mp 739 1868 9113
intro 14702
dne 14703
mp 692 14701 14704
intro 14705
mp 740 14706 1868
mp 14593 1868 14707
intro 14708
gen 14709
mp 742 1868 14710
intro 14711
dne 14712
intro 14713
gen 14714
mp 14527 14577 14715
gen 14716
mp 745 14510 14717
intro 14718
+ 2778 1
= 14720 69
imp 14721 89
all 14722
imp 14723 89
= 25 2778
imp 14725 89
all 14726
imp 14727 89
= 128 11291
imp 14729 89
all 14730
imp 14731 89
+ 11291 1
= 14733 5
imp 14734 89
all 14735
imp 14736 89
imp 14737 136
imp 14732 14738
spec 9954 10477 9955
spec 14739 59 14740
= 5 10477
imp 1449 136
spec 125 5 1868
spec 14743 10477 14744
= 1 2778
refl 10477
law 14747
subst 14746 10477 5 10502 14748
mp 14742 14745 14749
mp 14728 14741 14750
= 14733 163
imp 14752 89
all 14753
imp 14754 89
imp 692 14755
imp 3456 14756
= 162 1337
imp 14758 89
all 14759
imp 14760 89
imp 123 14761
imp 10002 14762
all 14763
= 4052 163
imp 14765 89
all 14766
imp 14767 89
imp 123 14768
imp 4518 14769
all 14770
all 14771
spec 172 5 1868
spec 14772 5 14773
spec 14764 51 14774
spec 14757 1 14775
mp 3452 14776 3478
mp 692 14777 1868
mp 14724 14751 14778
intro 14779
gen 14780
gen 14781
mp 723 14719 14782
intro 14783
+ 12966 1
= 14785 12964
imp 14786 89
all 14787
imp 14788 89
= 6231 18
imp 14790 89
all 14791
imp 14792 89
imp 14793 9951
all 14794
spec 181 5 1868
spec 14795 1 14796
spec 179 51 14797
= 184 12964
imp 14799 89
all 14800
imp 14801 89
= 14785 183
imp 14803 89
all 14804
imp 14805 89
+ 11442 1
= 14807 276
imp 14808 89
all 14809
imp 14810 89
= 14807 5
imp 14812 89
all 14813
imp 14814 89
imp 3587 14815
imp 14811 14816
+ 10652 1
= 14818 17
imp 14819 89
all 14820
imp 14821 89
= 14818 5
imp 14823 89
all 14824
imp 14825 89
imp 123 14826
imp 14822 14827
all 14828
spec 140 12964 1868
spec 14829 6 14830
spec 14817 12993 14831
= 12964 6
imp 12968 14815
spec 125 12964 1868
spec 14834 6 14835
refl 6
law 14837
subst 14624 6 10640 12982 14838
subst 12968 10640 6 14839 12965
mp 14833 14836 14840
mp 14806 14832 14841
= 7 12964
imp 14843 89
all 14844
imp 14845 89
imp 201 3587
imp 4536 14847
spec 9198 208 9199
spec 14848 12993 14849
mp 188 14850 1868
= 208 12993
imp 12992 201
spec 125 208 1868
spec 14853 12993 14854
subst 12996 12993 371 12995 13010
subst 12992 371 12993 14856 13012
mp 14852 14855 14857
mp 14846 14851 14858
mp 14802 14842 14859
mp 14789 14798 14860
intro 14861
gen 14862
gen 14863
mp 716 14784 14864
intro 14865
= 1339 757
imp 14867 89
all 14868
imp 14869 89
* 127 64
= 14871 69
spec 14868 64 1868
* 142 2602
= 14874 1
* 701 5
* 1337 17
= 14877 2858
refl 14876
law 14879
subst 14878 701 17 1868 14880
= 1 14877
spec 3383 5 3384
subst 14882 14876 14871 14883 14880
subst 14875 14876 69 14881 14884
mp 14872 14873 14885
intro 14886
mp 14870 1868 14887
intro 14888
gen 14889
mp 704 1868 14890
intro 14891
dne 14892
intro 14893
gen 14894
gen 14895
gen 14896
mp 713 14866 14897
intro 14898
+ 12532 1
= 14900 69
imp 14901 89
all 14902
imp 14903 89
= 371 12532
imp 14905 89
all 14906
imp 14907 89
= 14900 5
imp 14909 89
all 14910
imp 14911 89
imp 14912 692
imp 14908 14913
spec 4474 12532 4475
spec 14914 59 14915
= 51 12532
= 51 1
imp 14918 692
spec 125 51 1868
spec 14919 12532 14920
= 1 12532
refl 12532
law 14923
subst 14922 12532 51 12547 14924
mp 14917 14921 14925
mp 14908 14916 14926
= 14900 163
imp 14928 89
all 14929
imp 14930 89
imp 692 14931
imp 874 14932
= 10013 1337
imp 14934 89
all 14935
imp 14936 89
imp 123 14937
imp 768 14938
all 14939
spec 10028 5 10029
spec 14940 51 14941
spec 14933 1 14942
mp 688 14943 1868
mp 692 14944 1868
mp 14904 14927 14945
intro 14946
intro 14947
gen 14948
gen 14949
mp 700 14899 14950
intro 14951
= 0 379
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 377 14957
imp 14958 89
= 0 414
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 412 14964
imp 14965 89
imp 2665 14966
imp 2665 89
= 0 428
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 427 14973
imp 14974 89
imp 14968 14975
imp 14976 89
imp 14967 14977
imp 14978 89
imp 9175 14979
imp 390 14980
all 14981
all 14982
imp 14959 89
imp 14983 14984
imp 14985 89
imp 14986 89
imp 14959 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
spec 681 0 1868
* 51 0
s 14994
= 371 14995
imp 14996 89
all 14997
imp 14998 89
* 1 14995
+ 15000 0
= 0 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 14999 15006
imp 15007 89
* 183 0
s 15009
= 7 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 5
= 0 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
* 406 0
s 15024
= 405 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 6
= 0 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
imp 1072 15038
= 7 15025
imp 15040 89
all 15041
imp 15042 89
+ 15030 5
= 0 15044
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15043 15049
imp 15050 89
imp 1073 15051
imp 15052 89
imp 15039 15053
imp 15054 89
imp 15023 15055
imp 390 15056
all 15057
all 15058
imp 15008 89
imp 15059 15060
imp 15061 89
imp 15062 89
imp 15008 15063
imp 15064 89
spec 14990 0 1868
+ 51 0
= 15067 14995
spec 14997 0 1868
= 15067 1
= 1 14995
= 14995 208
mul0 51
law 15073
refl 14995
law 15075
subst 15072 14994 0 15074 15076
subst 15071 14995 51 15077 15076
add0 51
law 15079
subst 15070 51 14995 15078 15080
mp 15068 15069 15081
intro 15082
mp 14999 1868 15083
* 0 14995
+ 15085 0
= 0 15086
spec 15003 0 1868
= 1 15086
= 15086 1
+ 0 0
add0 0
law 15092
= 15086 12998
= 15085 1
* 0 51
spec 49 51 1868
= 15085 48
refl 15085
law 15099
subst 15098 14995 51 15077 15100
subst 15095 15096 0 15097 15101
refl 15086
law 15103
subst 15094 15085 0 15102 15104
subst 15090 15091 0 15093 15105
subst 15089 15086 0 15106 15104
mp 15087 15088 15107
intro 15108
mp 15005 15084 15109
intro 15110
mp 15008 1868 15111
mp 15059 1868 9211
mp 15008 15113 15111
intro 15114
mp 15062 15112 15115
intro 15116
mp 15065 15066 15117
intro 15118
mp 14992 14993 15119
intro 15120
gen 15121
mp 684 14952 15122
intro 15123
imp 1150 119
imp 2018 15125
all 15126
all 15127
imp 653 15128
all 15129
imp 1758 1799
imp 15131 89
imp 15132 89
imp 386 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
imp 1780 119
imp 15141 15142
all 15143
all 15144
ind 653
imp 1821 206
spec 470 17 1868
spec 15147 1 15148
mp 1780 15149 1868
subst 1153 1 0 15150 4825
spec 15147 5 15148
mp 15141 15152 1868
subst 1449 0 1 15151 15153
intro 15154
intro 15155
gen 15156
gen 15157
mp 15145 15146 15158
= 17 208
imp 2069 15160
imp 2071 1449
imp 15162 89
imp 15161 15163
imp 15164 89
imp 15165 89
imp 2525 15166
imp 15167 89
imp 15168 89
all 15169
= 444 2099
imp 15171 89
all 15172
imp 15173 89
+ 2104 127
= 17 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15182 89
imp 2097 15183
imp 15184 89
imp 15185 89
imp 386 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 2163 209
imp 2165 119
imp 15196 89
imp 15195 15197
imp 15198 89
imp 15199 89
imp 15194 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 2066 15205
imp 2216 209
imp 2218 119
imp 15208 89
imp 15207 15209
imp 15210 89
imp 15211 89
imp 6987 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 7063 15217
all 15218
spec 624 127 1868
spec 15219 17 15220
spec 15206 5 15221
mp 2018 15222 1868
imp 2163 15160
imp 2165 1449
imp 15225 89
imp 15224 15226
imp 15227 89
imp 15228 89
imp 15194 15229
imp 15230 89
imp 15231 89
all 15232
imp 7610 2186
all 15234
all 15235
* 1957 5
s 15237
= 444 15238
imp 15239 89
all 15240
imp 15241 89
* 1 15238
+ 15243 127
= 17 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15242 15249
imp 15250 89
imp 15251 89
imp 15236 15252
imp 15253 89
imp 15254 89
imp 386 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 7347 209
imp 7349 119
imp 15265 89
imp 15264 15266
imp 15267 89
imp 15268 89
imp 15263 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 2160 15274
imp 505 2186
all 15276
all 15277
imp 15278 539
imp 15279 89
imp 15280 89
imp 386 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
= 59 7762
imp 15290 89
all 15291
imp 15292 89
imp 15293 401
all 15294
imp 15295 421
imp 15295 89
imp 15297 435
imp 15298 89
imp 15296 15299
imp 15300 89
imp 322 15301
imp 554 15302
all 15303
all 15304
imp 15305 587
imp 15306 89
imp 15307 89
imp 386 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 559 607
all 15317
imp 15318 209
imp 15318 89
imp 15320 119
imp 15321 89
imp 15319 15322
imp 15323 89
imp 15324 89
imp 15316 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 15289 15330
all 15331
spec 624 142 1868
spec 15332 127 15333
spec 15275 5 15334
mp 6947 15335 1868
= 127 17
mp 15225 1868 1868
intro 15338
intro 15339
mp 15227 1868 15340
intro 15341
dne 15342
mp 2165 15343 1868
subst 1217 17 1 15344 4862
= 4559 15238
imp 15346 89
all 15347
imp 15348 89
+ 15243 255
= 17 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 15349 15355
imp 15356 89
imp 15357 89
imp 15236 15358
imp 15359 89
imp 15360 89
imp 386 15361
imp 15362 89
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15263 1449
imp 15369 15370
= 184 1962
imp 15372 89
all 15373
imp 15374 89
imp 15375 15302
all 15376
all 15377
* 2125 5
s 15379
= 254 15380
imp 15381 89
all 15382
imp 15383 89
* 1 15380
+ 15385 142
= 17 15386
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
imp 15384 15391
imp 15392 89
imp 15393 89
imp 15378 15394
imp 15395 89
imp 15396 89
imp 386 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
= 444 15380
imp 15406 89
all 15407
imp 15408 89
+ 15385 127
= 17 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15409 15415
imp 15416 89
imp 15417 89
imp 15378 15418
imp 15419 89
imp 15420 89
imp 386 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 15429 119
imp 15405 15430
all 15431
spec 15432 5 1868
spec 15371 1 15433
mp 2124 15434 1868
mp 15194 15435 1868
subst 1449 1 17 15345 15436
= 127 6
imp 2163 15438
imp 2165 1448
imp 15440 89
imp 15439 15441
mp 15440 1868 1868
intro 15443
intro 15444
mp 15442 1868 15445
intro 15446
dne 15447
mp 2165 15448 1868
subst 6344 5 17 15437 15449
mp 15337 1868 15450
intro 15451
mp 15224 1868 1868
intro 15453
intro 15454
mp 15227 1868 15455
intro 15456
dne 15457
mp 2163 15458 1868
subst 1217 17 208 15459 4862
= 183 208
subst 15461 5 1 15436 14838
subst 12963 208 17 15460 15462
mp 15439 1868 1868
intro 15464
intro 15465
mp 15442 1868 15466
intro 15467
dne 15468
mp 2163 15469 1868
subst 6344 6 17 15463 15470
mp 15337 1868 15471
intro 15472
mp 2165 15452 15473
intro 15474
dne 15475
intro 15476
mp 15228 1868 1868
intro 15478
intro 15479
mp 15230 1868 15480
intro 15481
dne 15482
mp 15228 15477 15483
intro 15484
mp 15194 1868 1868
intro 15486
intro 15487
mp 15230 1868 15488
intro 15489
dne 15490
mp 15194 15485 15491
intro 15492
mp 15231 15493 1868
mp 15337 1868 15494
intro 15495
gen 15496
mp 15233 15336 15497
intro 15498
dne 15499
intro 15500
mp 15165 1868 1868
intro 15502
intro 15503
mp 15167 1868 15504
intro 15505
dne 15506
mp 15165 15501 15507
intro 15508
mp 2525 1868 1868
intro 15510
intro 15511
mp 15167 1868 15512
intro 15513
dne 15514
mp 2525 15509 15515
intro 15516
mp 15168 15517 1868
mp 37 1868 15518
intro 15519
gen 15520
mp 15170 15223 15521
intro 15522
dne 15523
intro 15524
intro 15525
gen 15526
gen 15527
intro 15528
gen 15529
mp 15130 15159 15530
gen 15531
mp 655 15124 15532
intro 15533
imp 15170 89
= 127 208
imp 2163 15536
imp 2165 4252
imp 15538 89
imp 15537 15539
imp 15540 89
imp 15541 89
imp 15194 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
s 13599
= 7 15548
imp 15549 89
all 15550
imp 15551 89
* 1 15548
+ 15553 5
= 127 15554
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15552 15559
imp 15560 89
imp 15561 89
all 15562
imp 7379 89
all 15564
imp 15565 89
all 15566
spec 498 5 1868
spec 15567 1 15568
spec 496 127 15569
imp 7347 3223
imp 7349 6344
imp 15572 89
imp 15571 15573
imp 15574 89
imp 15575 89
imp 15263 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
spec 15579 1 1868
= 142 379
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 377 15587
imp 15588 89
= 500 315
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 313 15594
imp 15595 89
= 500 414
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 412 15601
imp 15602 89
imp 1831 15603
= 500 428
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
imp 427 15609
imp 15610 89
imp 1833 15611
imp 15612 89
imp 15604 15613
imp 15614 89
imp 15596 15615
imp 2022 15616
all 15617
all 15618
= 184 2027
imp 15620 89
all 15621
imp 15622 89
+ 2032 17
= 142 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15623 15629
imp 15630 89
imp 15631 89
imp 15619 15632
imp 15633 89
imp 15634 89
imp 15589 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
spec 15192 17 1868
= 371 7460
imp 15642 89
all 15643
imp 15644 89
+ 7465 0
= 127 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 15645 15651
imp 15652 89
* 406 142
s 15654
= 405 15655
imp 15656 89
all 15657
imp 15658 89
* 1 15655
+ 15660 6
= 255 15661
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 15659 15666
imp 15667 89
imp 561 15668
= 7 15655
imp 15670 89
all 15671
imp 15672 89
+ 15660 5
= 255 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 15673 15679
imp 15680 89
imp 563 15681
imp 15682 89
imp 15669 15683
imp 15684 89
imp 1045 15685
imp 554 15686
all 15687
all 15688
imp 15689 15562
imp 15690 89
imp 15691 89
imp 15653 15692
imp 15693 89
spec 15638 5 1868
mp 15653 1868 1868
= 444 1957
imp 15697 89
all 15698
imp 15699 89
imp 1829 607
all 15701
* 1079 255
s 15703
= 405 15704
imp 15705 89
all 15706
imp 15707 89
* 1 15704
+ 15709 6
= 500 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15708 15715
imp 15716 89
imp 15702 15717
imp 15702 89
= 7 15704
imp 15720 89
all 15721
imp 15722 89
+ 15709 5
= 500 15724
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 15723 15729
imp 15730 89
imp 15719 15731
imp 15732 89
imp 15718 15733
imp 15734 89
imp 8480 15735
imp 15700 15736
* 406 500
s 15738
= 405 15739
imp 15740 89
all 15741
imp 15742 89
* 1 15739
+ 15744 6
= 391 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15743 15750
imp 15751 89
imp 2087 15752
= 7 15739
imp 15754 89
all 15755
imp 15756 89
+ 15744 5
= 391 15758
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 15757 15763
imp 15764 89
imp 2089 15765
imp 15766 89
imp 15753 15767
imp 15768 89
imp 903 15769
imp 2129 15770
all 15771
spec 15772 5 1868
spec 15737 1 15773
= 5955 1115
imp 15775 89
all 15776
imp 15777 89
imp 8720 3587
imp 4307 15779
spec 9198 500 9199
spec 15780 501 15781
mp 554 15782 1868
spec 117 500 1868
mp 15778 15783 15784
mp 1119 15774 15785
mp 1045 15786 1868
intro 15787
intro 15788
gen 15789
gen 15790
mp 15689 1868 15791
mp 15561 15792 1868
intro 15793
mp 15691 15696 15794
intro 15795
mp 15694 15695 15796
intro 15797
mp 15640 15641 15798
intro 15799
mp 15194 1868 15800
* 1123 17
s 15802
= 405 15803
imp 15804 89
all 15805
imp 15806 89
* 1 15803
+ 15808 6
= 127 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 15807 15814
imp 15815 89
= 254 15803
imp 15817 89
all 15818
imp 15819 89
+ 15808 142
= 127 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15820 15826
imp 15827 89
* 1980 127
s 15829
= 4559 15830
imp 15831 89
all 15832
imp 15833 89
* 1 15830
+ 15835 255
= 142 15836
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 15834 15841
imp 15842 89
= 7 15830
imp 15844 89
all 15845
imp 15846 89
+ 15835 5
= 142 15848
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
imp 15847 15853
imp 15854 89
imp 15855 6344
imp 15843 15856
* 2133 142
s 15858
= 184 15859
imp 15860 89
all 15861
imp 15862 89
* 1 15859
+ 15864 17
= 255 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15863 15870
imp 15871 89
= 7 15859
imp 15873 89
all 15874
imp 15875 89
+ 15864 5
= 255 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15876 15882
imp 15883 89
imp 15884 119
imp 15872 15885
all 15886
imp 8480 119
imp 8468 15888
all 15889
all 15890
= 391 344
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 342 15896
imp 15897 89
= 391 356
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 355 15903
imp 15904 89
imp 15905 119
imp 15898 15906
all 15907
all 15908
all 15909
spec 369 17 1868
spec 15910 5 15911
spec 15891 253 15912
spec 15887 127 15913
spec 15857 208 15914
mp 15828 15915 1868
imp 2163 15816
= 7 15803
imp 15918 89
all 15919
imp 15920 89
+ 15808 5
= 127 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 15921 15927
imp 15928 89
imp 2165 15929
imp 15930 89
imp 15917 15931
= 4559 256
imp 15933 89
all 15934
imp 15935 89
= 4612 501
imp 15937 89
all 15938
imp 15939 89
* 501 127
s 15941
= 7 15942
imp 15943 89
all 15944
imp 15945 89
* 1 15942
+ 15947 5
= 142 15948
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
imp 15946 15953
imp 15954 89
= 405 15830
imp 15956 89
all 15957
imp 15958 89
+ 15835 6
= 142 15960
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 15959 15965
imp 15966 89
imp 7347 15967
imp 7349 15855
imp 15969 89
imp 15968 15970
imp 15971 89
imp 15955 15972
imp 15940 15973
imp 1119 15686
all 15975
spec 15976 142 1868
spec 15974 1 15977
spec 107 253 1868
mp 15936 15978 15979
mp 15561 15980 1868
mp 15917 1868 1868
intro 15982
intro 15983
mp 15932 15981 15984
intro 15985
dne 15986
mp 2163 15987 1868
mp 15816 15916 15988
intro 15989
mp 15537 1868 15990
spec 15857 1 15914
mp 15828 15992 1868
mp 15930 1868 1868
intro 15994
intro 15995
mp 15932 15981 15996
intro 15997
dne 15998
mp 2165 15999 1868
mp 15929 15993 16000
intro 16001
mp 15538 15991 16002
intro 16003
mp 15541 15801 16004
intro 16005
mp 15544 15582 16006
intro 16007
mp 15581 1868 16008
intro 16009
gen 16010
mp 15563 15570 16011
intro 16012
dne 16013
intro 16014
mp 538 1868 1868
intro 16016
intro 16017
mp 540 1868 16018
intro 16019
dne 16020
mp 538 16015 16021
intro 16022
mp 522 1868 1868
intro 16024
intro 16025
mp 540 1868 16026
intro 16027
dne 16028
mp 522 16023 16029
intro 16030
mp 541 1868 1868
intro 16032
intro 16033
mp 543 1868 16034
intro 16035
dne 16036
mp 541 16031 16037
intro 16038
mp 543 1868 8214
intro 16040
dne 16041
mp 386 16039 16042
intro 16043
mp 544 16044 1868
mp 15547 1868 16045
intro 16046
gen 16047
mp 546 1868 16048
intro 16049
dne 16050
mp 15535 1868 16051
intro 16052
gen 16053
mp 549 1868 16054
intro 16055
dne 16056
intro 16057
gen 16058
gen 16059
gen 16060
mp 625 15534 16061
intro 16062
imp 331 89
all 16064
+ 851 5
= 16066 17
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 355 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
* 208 5
spec 487 16077 1868
spec 16076 17 16078
imp 363 89
all 16080
imp 16081 89
spec 16080 1 1868
= 16066 255
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 355 16088
imp 16089 89
imp 16090 363
* 781 1
+ 16092 5
= 16093 500
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 7223 16098
imp 16099 89
imp 16100 7232
all 16101
= 324 391
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
imp 313 16107
imp 16108 89
= 391 315
imp 16110 89
all 16111
imp 16112 89
imp 16113 89
imp 313 16114
imp 16115 89
imp 16109 16116
all 16117
all 16118
spec 492 127 1868
spec 16119 17 16120
spec 16102 5 16121
spec 16091 1 16122
mp 331 16123 1868
mp 322 16083 16124
intro 16125
mp 16082 1868 16126
intro 16127
gen 16128
mp 16065 16079 16129
intro 16130
dne 16131
gen 16132
gen 16133
gen 16134
mp 499 16063 16135
intro 16136
mp 313 1868 1868
intro 16138
intro 16139
mp 330 1868 16140
intro 16141
dne 16142
mp 313 1868 16143
mp 328 1868 1868
intro 16145
intro 16146
mp 330 1868 16147
intro 16148
dne 16149
spec 346 1 1868
+ 9896 17
= 16152 42
= 851 343
spec 66 309 1868
spec 16154 1 16155
refl 324
law 16157
subst 16153 323 314 16156 16158
= 1 16152
subst 16160 324 142 1868 16158
subst 4528 324 315 16159 16161
mp 316 16151 16162
intro 16163
mp 348 1868 16164
intro 16165
gen 16166
mp 327 16150 16167
intro 16168
dne 16169
mp 319 16144 16170
intro 16171
intro 16172
gen 16173
gen 16174
gen 16175
gen 16176
mp 493 16137 16177
intro 16178
= 294 183
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 293 16184
imp 16185 89
imp 16186 89
all 16187
imp 16188 89
imp 486 16189
all 16190
= 6724 0
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 6723 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
ind 486
+ 58 0
= 16203 0
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 475 16208
imp 16209 89
spec 16199 0 1868
* 208 0
+ 16212 0
= 16213 0
spec 16205 0 1868
* 6 0
+ 16216 0
= 16217 1
mul0 208
law 16219
add0 16212
law 16221
subst 16218 16212 0 16220 16222
mp 16214 16215 16223
intro 16224
mp 16207 14554 16225
intro 16226
mp 16210 16211 16227
intro 16228
mp 16201 16202 16229
+ 264 5
= 16231 276
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 3571 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
mp 480 1868 1868
intro 16242
intro 16243
mp 482 1868 16244
intro 16245
dne 16246
+ 13140 5
= 16248 253
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 6750 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
= 6 276
imp 16259 89
= 7499 253
imp 16261 89
all 16262
imp 16263 89
+ 264 183
= 16265 276
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 16264 16270
imp 16271 89
spec 16256 6 1868
imp 12963 89
= 1080 5
imp 16275 89
all 16276
imp 16277 89
imp 16274 16278
imp 3587 16279
spec 225 6 1868
spec 16280 276 16281
mp 9147 16282 1868
mp 16260 16283 1868
mp 16264 1868 16284
+ 281 6
= 16286 183
spec 16267 1 1868
+ 261 183
= 16289 1
s 294
+ 261 17
s 16292
= 16293 208
refl 16291
law 16295
subst 16294 294 17 1868 16296
addS 281 5
law 16298
subst 16290 16291 183 16297 16299
mp 16287 16288 16300
intro 16301
mp 16269 16285 16302
intro 16303
mp 16272 16273 16304
intro 16305
mp 16258 1868 16306
intro 16307
+ 264 0
= 16309 276
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 4465 16314
imp 16315 89
spec 16256 0 1868
spec 475 127 1868
mp 4465 1868 16318
* 276 208
+ 16320 0
= 16321 183
spec 16311 208 1868
* 253 6
+ 16324 0
= 16325 1
+ 281 276
+ 261 253
= 16328 1
+ 64 1
+ 64 183
= 16330 16331
= 1 253
subst 14624 6 276 1868 14838
refl 276
law 16335
subst 16333 276 6 16334 16336
+ 58 6
refl 16338
law 16339
subst 16332 6 276 16337 16340
subst 16329 16286 183 16300 16341
mulS 276 1
law 16343
add0 16320
law 16345
subst 16326 16320 16327 16344 16346
subst 16326 16327 183 16342 16347
mp 16322 16323 16348
intro 16349
mp 16313 16319 16350
intro 16351
mp 16316 16317 16352
intro 16353
mp 16258 1868 16354
intro 16355
mp 16260 16308 16356
intro 16357
dne 16358
mp 16258 1868 16359
intro 16360
gen 16361
mp 479 16247 16362
intro 16363
dne 16364
intro 16365
mp 293 1868 1868
intro 16367
intro 16368
mp 482 1868 16369
intro 16370
dne 16371
mp 293 16366 16372
mp 16241 1868 16373
intro 16374
gen 16375
mp 485 1868 16376
intro 16377
dne 16378
intro 16379
gen 16380
mp 16191 16230 16381
gen 16382
mp 488 16179 16383
intro 16384
gen 4854
mp 476 16385 16386
intro 16387
= 254 7460
imp 16389 89
all 16390
imp 16391 89
+ 7465 142
= 127 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
imp 7473 4252
imp 16400 16401
= 184 7422
imp 16403 89
all 16404
imp 16405 89
+ 7427 17
= 142 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
imp 16406 16412
imp 16413 89
= 7 7422
imp 16415 89
all 16416
imp 16417 89
+ 7427 5
= 142 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16418 16424
imp 16425 89
imp 16426 119
imp 16414 16427
all 16428
= 500 344
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 342 16434
imp 16435 89
= 500 356
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 355 16441
imp 16442 89
imp 16443 119
imp 16436 16444
all 16445
all 16446
all 16447
spec 369 5 1868
spec 16448 1 16449
spec 367 0 16450
spec 16429 17 16451
spec 16402 0 16452
mp 456 16453 1868
mp 386 16454 1868
intro 16455
mp 456 1868 1868
intro 16457
intro 16458
mp 458 1868 16459
intro 16460
dne 16461
mp 456 16456 16462
intro 16463
mp 443 1868 1868
intro 16465
intro 16466
mp 458 1868 16467
intro 16468
dne 16469
mp 443 16464 16470
intro 16471
mp 459 1868 1868
intro 16473
intro 16474
mp 461 1868 16475
intro 16476
dne 16477
mp 459 16472 16478
intro 16479
mp 461 1868 8214
intro 16481
dne 16482
mp 386 16480 16483
intro 16484
mp 462 16485 1868
mp 1216 1868 16486
intro 16487
gen 16488
mp 464 1868 16489
intro 16490
dne 16491
mp 1236 1868 16492
intro 16493
gen 16494
mp 467 1868 16495
intro 16496
dne 16497
intro 16498
gen 16499
gen 16500
mp 471 16388 16501
intro 16502
+ 851 17
= 16504 255
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 342 16509
imp 16510 89
+ 10055 127
= 16512 500
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 9877 16517
imp 16518 89
= 7 9255
imp 16520 89
all 16521
imp 16522 89
+ 10055 5
= 16524 500
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 16523 16529
imp 16530 89
imp 16531 1449
imp 16519 16532
+ 10067 17
= 16534 391
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
imp 9286 16539
imp 16540 89
= 7 9282
imp 16542 89
all 16543
imp 16544 89
+ 10067 5
= 16546 391
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 16545 16551
imp 16552 89
imp 16553 119
imp 16541 16554
all 16555
= 282 506
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 280 16561
imp 16562 89
= 294 506
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
imp 293 16568
imp 16569 89
imp 16570 119
imp 16563 16571
all 16572
all 16573
spec 306 142 1868
spec 16574 308 16575
spec 16556 5 16576
spec 16533 1 16577
+ 9260 5
= 500 16579
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 16523 16584
imp 16585 89
imp 16586 16531
+ 10089 5
= 16588 391
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 894 16593
imp 16594 89
imp 903 16595
all 16596
= 506 315
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
imp 313 16602
imp 16603 89
= 324 506
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
imp 313 16609
imp 16610 89
imp 16604 16611
all 16612
all 16613
spec 335 142 1868
spec 16614 127 16615
spec 16597 17 16616
spec 16587 5 16617
mp 351 16618 1868
mp 16511 16578 16619
spec 16587 1 16617
mp 363 16621 1868
mp 16090 16620 16622
intro 16623
intro 16624
gen 16625
gen 16626
gen 16627
gen 16628
gen 16629
mp 370 16503 16630
intro 16631
mp 321 1868 16140
intro 16633
dne 16634
mp 313 1868 16635
spec 16506 1 1868
= 16152 1
subst 16638 315 142 9821 16159
mp 325 16637 16639
intro 16640
mp 16508 1868 16641
intro 16642
gen 16643
mp 318 9814 16644
intro 16645
dne 16646
mp 328 16636 16647
intro 16648
intro 16649
gen 16650
gen 16651
gen 16652
gen 16653
mp 336 16632 16654
intro 16655
imp 266 89
all 16657
= 262 16292
= 4647 5754
= 142 127
imp 16660 16661
spec 4653 17 4654
spec 16662 261 16663
+ 13599 142
= 16665 1
= 500 1
+ 13140 127
+ 13599 127
= 16668 16669
imp 727 1449
imp 136 16671
spec 229 5 1868
spec 16672 1 16673
= 444 256
imp 16675 89
all 16676
imp 16677 89
= 254 501
imp 16679 89
all 16680
imp 16681 89
+ 572 127
= 16683 500
+ 13140 142
= 16685 500
imp 16686 219
imp 16684 16687
imp 16682 16688
= 4559 1115
imp 16690 89
all 16691
imp 16692 89
+ 2026 142
= 16694 391
* 501 1
+ 16696 255
= 16697 391
imp 16698 219
imp 16695 16699
imp 16693 16700
all 16701
= 4612 1957
imp 16703 89
all 16704
imp 16705 89
+ 2098 255
= 16707 506
* 1115 1
+ 16709 17
= 16710 506
imp 16711 219
imp 16708 16712
imp 16706 16713
all 16714
all 16715
= 254 2125
imp 16717 89
all 16718
imp 16719 89
+ 15237 127
= 16721 555
* 1957 1
+ 16723 17
= 16724 555
imp 16725 219
imp 16722 16726
imp 16720 16727
all 16728
all 16729
all 16730
all 4580
spec 274 255 1868
spec 16732 142 16733
spec 16731 17 16734
spec 16716 127 16735
spec 16702 1 16736
spec 16689 5 16737
mp 16678 16738 1868
mp 266 16739 1868
mp 263 16740 1868
mp 123 16674 16741
= 4559 501
imp 16743 89
all 16744
imp 16745 89
= 16665 500
= 16668 500
imp 16748 727
imp 16747 16749
imp 16746 16750
= 4612 1115
imp 16752 89
all 16753
imp 16754 89
+ 2026 255
= 16756 391
+ 16696 142
= 16758 391
imp 16759 219
imp 16757 16760
imp 16755 16761
all 16762
= 4625 1957
imp 16764 89
all 16765
imp 16766 89
+ 2098 500
= 16768 506
imp 16769 16712
imp 16767 16770
all 16771
all 16772
spec 16731 127 16734
spec 16773 17 16774
spec 16763 5 16775
spec 16751 1 16776
mp 260 16777 1868
mp 263 16778 1868
mp 266 16779 1868
mp 219 16742 16780
subst 1237 5 1 16781 2241
subst 1153 1 5 16782 4825
refl 16292
law 16784
subst 16670 5 1 16783 16785
= 1 16683
refl 265
law 16788
subst 16787 265 255 1868 16789
subst 16667 265 16292 16786 16790
subst 16666 255 16292 16791 1868
mp 16659 16664 16792
mp 15337 1868 16793
intro 16794
gen 16795
mp 16658 1868 16796
intro 16797
dne 16798
mp 37 1868 16799
intro 16800
gen 16801
mp 285 1868 16802
intro 16803
dne 16804
intro 16805
mp 298 1868 1868
intro 16807
intro 16808
mp 300 1868 16809
intro 16810
dne 16811
mp 298 16806 16812
intro 16813
mp 300 1868 16369
intro 16815
dne 16816
mp 293 16814 16817
intro 16818
mp 301 16819 1868
intro 16820
mp 286 1868 1868
intro 16822
intro 16823
mp 288 1868 16824
intro 16825
dne 16826
mp 286 16821 16827
intro 16828
intro 6766
intro 16830
mp 288 1868 16831
intro 16832
dne 16833
mp 280 16829 16834
intro 16835
mp 289 16836 1868
intro 16837
intro 16838
gen 16839
gen 16840
gen 16841
gen 16842
mp 307 16656 16843
intro 16844
s 16665
+ 16846 1
= 16847 16665
imp 16848 89
all 16849
imp 16850 89
spec 196 262 1868
+ 16683 1
= 16853 16665
imp 16854 89
all 16855
imp 16856 89
= 16847 16683
imp 16858 89
all 16859
imp 16860 89
+ 15941 255
s 16862
+ 16863 1
* 501 17
+ 16865 142
= 16864 16866
imp 16867 89
all 16868
imp 16869 89
+ 16866 1
= 16871 5
imp 16872 89
all 16873
imp 16874 89
= 16864 5
imp 16876 89
all 16877
imp 16878 89
imp 16875 16879
imp 16870 16880
* 1115 142
+ 16882 500
s 16883
+ 16884 1
= 16885 17
imp 16886 89
all 16887
imp 16888 89
= 16885 5
imp 16890 89
all 16891
imp 16892 89
imp 123 16893
imp 16889 16894
all 16895
s 262
spec 140 16897 1868
spec 16896 265 16898
spec 16881 262 16899
+ 13599 256
+ 16901 1
= 16902 16683
imp 16903 89
all 16904
imp 16905 89
= 16847 16901
imp 16907 89
all 16908
imp 16909 89
+ 15941 501
= 16864 16911
imp 16912 89
all 16913
imp 16914 89
+ 16911 1
= 16916 5
imp 16917 89
all 16918
imp 16919 89
imp 16920 16879
imp 16915 16921
spec 16896 16328 16898
spec 16922 265 16923
+ 13599 253
+ 16925 1
= 16926 16901
imp 16927 89
all 16928
imp 16929 89
= 16847 16925
imp 16931 89
all 16932
imp 16933 89
+ 15941 256
= 16864 16935
imp 16936 89
all 16937
imp 16938 89
+ 16935 1
= 16940 5
imp 16941 89
all 16942
imp 16943 89
imp 16944 16879
imp 16939 16945
+ 261 276
spec 16896 16947 16898
spec 16946 16328 16948
= 16897 16947
= 16846 1
imp 16951 16879
spec 125 16897 1868
spec 16952 16947 16953
= 1 16925
addS 261 127
law 16956
refl 16947
law 16958
subst 16955 16947 16897 16957 16959
mp 16950 16954 16960
mp 16934 16949 16961
+ 13599 1
= 16963 13599
imp 16964 89
all 16965
imp 16966 89
+ 15941 1
= 16968 15941
imp 16969 89
all 16970
imp 16971 89
+ 15941 5
= 16940 16973
imp 16974 89
all 16975
imp 16976 89
imp 4717 16977
imp 16972 16978
+ 16882 1
= 16980 16882
imp 16981 89
all 16982
imp 16983 89
+ 16882 17
+ 16985 1
+ 16882 5
= 16986 16987
imp 16988 89
all 16989
imp 16990 89
imp 123 16991
imp 16984 16992
all 16993
+ 8066 1
= 16995 127
imp 16996 89
all 16997
imp 16998 89
+ 8066 17
+ 17000 1
= 17001 150
imp 17002 89
all 17003
imp 17004 89
imp 123 17005
imp 16999 17006
all 17007
all 17008
spec 159 261 1868
spec 17009 261 17010
spec 16994 276 17011
spec 16979 253 17012
spec 107 261 1868
mp 16967 17013 17014
mp 260 17015 1868
mp 16930 16962 17016
mp 16910 16924 17017
+ 572 1
= 17019 16683
imp 17020 89
all 17021
imp 17022 89
= 16902 572
imp 17024 89
all 17025
imp 17026 89
= 16916 16865
imp 17028 89
all 17029
imp 17030 89
+ 16865 1
= 17032 5
imp 17033 89
all 17034
imp 17035 89
imp 17036 16920
imp 17031 17037
+ 16882 1115
+ 17039 1
= 17040 17
imp 17041 89
all 17042
imp 17043 89
= 17040 5
imp 17045 89
all 17046
imp 17047 89
imp 123 17048
imp 17044 17049
all 17050
spec 140 16328 1868
spec 17051 264 17052
spec 17038 265 17053
* 256 183
+ 17055 1
= 17056 572
imp 17057 89
all 17058
imp 17059 89
= 16902 17055
imp 17061 89
all 17062
imp 17063 89
* 501 276
= 16916 17065
imp 17066 89
all 17067
imp 17068 89
+ 17065 1
= 17070 5
imp 17071 89
all 17072
imp 17073 89
imp 17074 16920
imp 17069 17075
spec 17051 16324 17052
spec 17076 264 17077
= 16328 16324
= 16901 1
imp 17080 16920
spec 125 16328 1868
spec 17081 16324 17082
= 1 17055
mulS 253 5
law 17085
refl 16324
law 17087
subst 17084 16324 16328 17086 17088
mp 17079 17083 17089
mp 17064 17078 17090
= 17070 2026
imp 17092 89
all 17093
imp 17094 89
imp 3587 17095
imp 15940 17096
= 4625 1115
imp 17098 89
all 17099
imp 17100 89
* 1115 17
+ 17102 1
= 17103 2098
imp 17104 89
all 17105
imp 17106 89
imp 123 17107
imp 17101 17108
all 17109
= 7966 127
imp 17111 89
all 17112
imp 17113 89
* 1957 17
+ 17115 1
= 17116 163
imp 17117 89
all 17118
imp 17119 89
imp 123 17120
imp 17114 17121
all 17122
all 17123
spec 172 253 1868
spec 17124 253 17125
spec 17110 6 17126
spec 17097 1 17127
mp 15936 17128 15979
mp 201 17129 1868
mp 17060 17091 17130
mp 17027 17054 17131
= 265 265
spec 17021 17 1868
mp 17133 17134 16789
intro 17135
mp 17023 17132 17136
mp 16906 17018 17137
mp 16861 16900 17138
= 265 262
= 16683 1
imp 17141 16875
spec 125 265 1868
spec 17142 262 17143
= 1 16665
refl 262
law 17146
subst 17145 262 255 1868 17147
subst 17141 255 262 17148 1868
mp 17140 17144 17149
mp 16857 17139 17150
mp 16851 16852 17151
intro 17152
imp 219 89
spec 251 1 1868
spec 250 5 17155
mp 17154 17156 1868
mp 201 17153 17157
intro 17158
dne 17159
intro 17160
intro 17161
intro 17162
gen 17163
gen 17164
gen 17165
gen 17166
gen 17167
gen 17168
mp 275 16845 17169
intro 17170
imp 1153 89
spec 224 5 12256
mp 219 17173 6475
spec 14743 1 14744
subst 1153 1 5 1868 4825
mp 119 17175 17176
mp 123 1868 17177
intro 17178
mp 17172 17174 17179
intro 17180
gen 17181
gen 17182
mp 252 17171 17183
intro 17184
imp 132 89
= 236 235
= 235 3232
imp 17188 3642
imp 12937 17189
= 3232 236
imp 17191 1448
imp 9951 17192
all 17193
spec 241 5 1868
spec 17194 17 17195
spec 17190 1 17196
imp 14585 772
spec 221 17 1868
spec 17198 5 17199
mp 17186 17200 1868
mp 779 17197 17201
* 127 6
= 1 17203
refl 235
law 17205
subst 17204 235 236 1868 17206
mp 17187 17202 17207
subst 1237 5 17 17208 2241
mp 37 1868 17209
intro 17210
= 3232 235
imp 17212 15337
imp 147 17213
* 142 208
= 17215 236
imp 17216 4274
imp 6250 17217
all 17218
spec 241 17 1868
spec 17219 5 17220
spec 17214 1 17221
mp 132 17222 1868
mp 237 17223 1868
mp 37 1868 17224
intro 17225
mp 17186 17211 17226
intro 17227
dne 17228
intro 17229
gen 17230
gen 17231
gen 17232
mp 245 17185 17233
intro 17234
= 14190 0
= 142 143
= 1 10656
refl 3995
law 17239
subst 17238 3995 127 3997 17240
subst 17237 0 1 4826 17241
subst 6344 128 17 1868 17242
intro 17243
= 16330 0
= 11122 0
imp 17246 206
spec 233 64 1868
spec 17247 1 17248
+ 2602 5
= 17250 1
= 1 14594
mulS 1 5
law 17253
refl 14190
law 17255
subst 17252 14190 16330 17254 17256
subst 17251 14190 0 1868 17257
mp 17245 17249 17258
mp 206 17244 17259
intro 17260
+ 17203 14190
+ 17203 0
= 17262 17263
+ 1 14594
= 17265 12998
= 14594 0
imp 17266 17267
+ 1 14599
= 17269 13
= 14599 5
imp 17270 17271
all 17272
spec 46 14190 1868
spec 17273 0 17274
spec 17268 17203 17275
* 142 183
+ 17277 14594
= 17278 1
* 128 6
* 6102 183
= 17281 1
* 17 6
* 127 183
= 17284 1
+ 17277 0
= 1 17286
add0 17203
law 17288
refl 17263
law 17290
subst 17287 17263 17203 17289 17291
= 1 17277
refl 17203
law 17294
subst 17293 17203 17283 1868 17295
subst 17285 17203 17263 17292 17296
* 1 183
= 17281 17298
refl 17280
law 17300
subst 17299 128 17 1868 17301
subst 17282 17283 17263 17297 17302
+ 2968 127
+ 64 17304
+ 1 17305
= 1 17281
* 5754 10640
+ 5 142
* 17309 12948
= 17310 1
+ 1 64
+ 17312 17304
+ 13234 1
+ 5 11122
= 17314 17315
spec 22 64 10427
spec 17316 17304 17317
* 1 10640
* 127 10640
+ 17319 17320
* 5 12948
* 142 12948
+ 17322 17323
= 17324 1
+ 17312 17320
+ 13234 17323
= 17327 17314
= 17323 1
+ 127 2968
spec 5338 2968 5339
+ 11291 163
+ 2806 161
= 17333 1
+ 127 163
+ 142 161
= 17336 143
refl 17335
law 17338
subst 17337 163 2968 3278 17339
= 17333 13536
spec 53 127 1868
refl 17332
law 17343
subst 17341 11291 127 17342 17344
subst 17334 17335 17330 17340 17345
* 142 371
+ 2806 1339
= 17347 17348
spec 13304 51 13305
spec 17349 5 17350
subst 17329 17332 17330 17346 17351
subst 17329 17330 17304 17331 17352
refl 17326
law 17354
subst 17328 17320 17304 17353 17355
+ 1 17323
= 17324 17357
= 17322 1
+ 52 64
+ 10477 2602
+ 1 2602
= 17361 17362
refl 17360
law 17364
subst 17363 52 1 10538 17365
spec 10545 5 10546
subst 17359 17360 17312 17366 17367
refl 17321
law 17369
subst 17358 17319 17312 17368 17370
subst 17325 17326 17313 17356 17371
* 17309 1
+ 59 1339
= 17373 17374
spec 79 127 10556
spec 17375 10640 17376
subst 17311 17321 17313 17372 17377
subst 17311 17313 17306 17318 17378
* 5754 6
* 17309 183
= 17381 17373
refl 17380
law 17383
subst 17382 6 10640 12982 17384
spec 5338 1 5339
subst 17299 128 5754 17386 17301
subst 17282 17380 17308 17385 17387
subst 17282 17308 17306 17379 17388
subst 17307 17280 17306 17389 17301
+ 17304 17312
+ 1565 142
+ 17392 13234
= 17393 1
+ 64 127
+ 1 17395
+ 2968 17396
+ 2602 142
+ 5 17398
+ 1565 17399
= 17400 1
+ 2968 17395
+ 1 17402
+ 1565 17398
+ 5 17404
= 17405 8
+ 1565 11122
+ 2602 12409
= 17407 17408
spec 13428 64 13429
spec 17409 127 17410
refl 17403
law 17412
subst 17406 17402 17305 17411 17413
spec 13428 1 13429
spec 12411 17395 17415
subst 17401 17403 17306 17414 17416
+ 127 17312
+ 2968 17418
+ 142 13234
+ 1565 17420
= 17421 12409
= 17420 1
+ 127 64
+ 1 17424
+ 142 2602
+ 5 17426
= 17427 8
spec 5338 64 5339
refl 17425
law 17430
subst 17428 17424 17395 17429 17431
spec 10893 64 10894
subst 17423 17425 17396 17432 17433
refl 17419
law 17435
subst 17422 17418 17396 17434 17436
+ 17392 1
+ 1565 143
= 17438 17439
+ 2926 5
+ 17441 1
= 17442 13424
all 17443
spec 23 2968 1868
spec 17444 127 17445
spec 17440 17312 17446
subst 17394 17419 17397 17437 17447
subst 17394 17397 17306 17417 17448
+ 17304 14190
+ 17392 14594
= 17451 17438
= 14594 1
= 14594 59
subst 17454 6 10640 12982 17256
subst 17453 17319 17312 17368 17455
refl 17450
law 17457
subst 17452 14190 17312 17456 17458
= 17278 17265
= 17277 1
= 17277 1339
subst 17462 6 10640 12982 17295
subst 17461 17320 17304 17353 17463
refl 17262
law 17465
subst 17460 17203 17304 17464 17466
subst 17279 17450 17391 17459 17467
subst 17279 17391 17306 17449 17468
subst 17279 17306 17280 17390 17469
subst 17279 17280 17263 17303 17470
mp 17264 17276 17471
mp 17236 17261 17472
mp 15337 1868 17473
intro 17474
gen 17475
mp 131 1868 17476
intro 17477
dne 17478
intro 17479
intro 17480
gen 17481
gen 17482
gen 17483
mp 242 17235 17484
intro 17485
+ 5 208
= 17487 0
= 208 0
imp 17488 17489
imp 232 17490
all 17491
= 12998 0
imp 17493 4802
ind 232
mp 17494 17495 4818
= 9 0
nz 8
law 17498
s 18
= 17500 1
+ 17 6
= 1 17502
addS 5 1
law 17504
refl 17487
law 17506
subst 17503 17487 9 17505 17507
subst 17501 17487 0 1868 17508
mp 17497 17499 17509
intro 17510
dne 17511
intro 17512
intro 17513
gen 17514
mp 17492 17496 17515
gen 17516
mp 234 17486 17517
intro 17518
spec 9198 1 9199
spec 3589 5 17520
spec 7850 1 7851
mp 123 17522 1868
mp 202 17523 1868
mp 201 17521 17524
mp 219 17525 1868
mp 9184 9185 17526
intro 17527
dne 17528
intro 17529
intro 17530
gen 17531
gen 17532
mp 230 17519 17533
intro 17534
mp 207 14505 1868
= 254 127
imp 17537 89
all 17538
imp 17539 89
spec 17538 1 1868
+ 253 5
= 17542 1
= 1 148
refl 150
law 17545
subst 17544 150 17 1868 17546
subst 1217 17 150 17547 4862
= 17542 143
+ 51 5754
+ 127 208
+ 142 6
= 1 17552
= 17552 1
+ 127 371
+ 142 10640
= 17556 1
+ 51 128
+ 51 6102
= 17559 371
refl 17558
law 17561
subst 17560 128 5754 17386 17562
+ 142 371
+ 51 143
= 17564 17565
spec 10883 51 10884
spec 17566 1 17567
subst 17557 17558 17550 17563 17568
= 17552 143
refl 17551
law 17571
subst 17570 208 371 13012 17572
subst 17554 17555 17550 17569 17573
subst 17553 17551 17550 17574 17572
+ 11246 1
+ 10622 5
= 17577 1
+ 10622 1
= 17579 17565
spec 12424 127 12425
spec 17580 1 17581
subst 17578 17558 17550 17563 17582
= 17542 13
refl 444
law 17585
subst 17584 276 11246 11457 17586
subst 17543 17576 17550 17583 17587
subst 17543 17550 17551 17575 17588
subst 17549 208 5 6719 17589
subst 17543 150 17 17548 17590
mp 3580 17541 17591
intro 17592
mp 17540 1868 17593
intro 17594
gen 17595
mp 211 17536 17596
intro 17597
dne 17598
mp 3583 1868 17599
intro 17600
= 127 128
= 1 3995
refl 12970
law 17604
subst 17603 12970 17 13374 17605
subst 17602 0 1 4826 17606
subst 4252 25 5 1868 17607
mp 37 1868 17608
intro 17609
dne 17610
mp 3583 1868 17611
intro 17612
mp 207 17601 17613
intro 17614
dne 17615
mp 3583 1868 17616
intro 17617
gen 17618
mp 122 1868 17619
intro 17620
dne 17621
intro 17622
intro 17623
gen 17624
gen 17625
mp 226 17535 17626
intro 17627
imp 201 89
= 8 183
imp 17630 89
all 17631
imp 17632 89
imp 17629 17633
all 17634
imp 221 17635
all 17636
imp 112 89
imp 17638 1189
all 17639
ind 221
mp 112 1868 4755
intro 17642
dne 17643
intro 17644
gen 17645
mp 17640 17641 17646
spec 190 1 1868
spec 189 17 17648
spec 17198 1 1868
imp 936 4497
spec 190 17 1868
spec 17651 1 17652
mp 136 17653 1868
subst 4469 208 5 6719 17654
mp 3583 1868 17655
intro 17656
mp 735 17650 17657
mp 727 17649 17658
subst 14581 208 5 6719 17659
mp 3487 1868 17660
intro 17661
gen 17662
mp 211 17536 17663
intro 17664
dne 17665
mp 17633 1868 17666
intro 17667
spec 112 6 1868
subst 14514 0 1 4826 17669
mp 17633 1868 17670
intro 17671
mp 207 17668 17672
intro 17673
dne 17674
intro 17675
gen 17676
intro 17677
gen 17678
mp 17637 17647 17679
mp 222 17628 17680
intro 17681
imp 17489 89
= 6 208
imp 17684 89
all 17685
imp 17686 89
imp 17683 17687
imp 213 17688
all 17689
imp 4802 89
= 0 208
imp 17692 89
all 17693
imp 17694 89
imp 17691 17695
ind 213
mp 4802 1868 3614
intro 17698
dne 17699
intro 17700
mp 17696 17697 17701
= 208 208
spec 17685 1 1868
refl 208
law 17705
mp 17703 17704 17706
intro 17707
intro 17708
intro 17709
gen 17710
mp 17690 17702 17711
mp 214 17682 17712
intro 17713
mp 201 17521 1868
spec 125 1 1868
spec 124 5 17716
subst 1237 5 1 1868 2241
mp 1153 17717 17718
mp 219 17715 17719
mp 9184 9185 17720
intro 17721
intro 17722
gen 17723
gen 17724
mp 205 17714 17725
intro 17726
nz 1
law 17728
= 17487 5254
+ 1 6
= 17731 12998
= 6 0
imp 17732 17733
+ 1 183
= 17735 13
= 183 5
imp 17736 17737
all 17738
spec 46 208 1868
spec 17739 0 17740
spec 17734 5 17741
= 17502 1
= 1 12970
refl 5254
law 17745
subst 17744 5254 5 5256 17746
subst 12947 5 5254 17747 1868
+ 17 10640
= 17749 1
+ 17 371
= 17751 12957
spec 10727 51 10728
spec 17752 1 17753
subst 17750 11909 12944 12955 17754
= 17502 25
subst 17756 208 371 13012 17507
subst 17743 11908 12944 17755 17757
subst 17743 12944 7 12987 17758
subst 17743 7 5254 17748 17759
mp 17730 17742 17760
mp 17489 17729 17761
mp 89 1868 17762
intro 17763
gen 17764
mp 194 1868 17765
intro 17766
dne 17767
intro 17768
gen 17769
mp 197 17727 17770
intro 17771
spec 4534 1 1868
+ 276 5
= 17774 208
= 1 150
refl 25
law 17777
subst 17776 25 5 1868 17778
subst 1237 5 25 17779 2241
= 17774 1
+ 51 42
s 25
s 150
= 1 17784
= 17784 1
+ 42 51
+ 5719 51
= 17788 1
+ 1 12948
spec 11910 17 11912
+ 1 12966
+ 5 11442
= 17793 8
refl 17792
law 17795
subst 17794 12966 12948 13369 17796
+ 5719 1
= 17798 10725
spec 22 17 10427
spec 17799 51 17800
subst 17789 17792 17790 17797 17801
subst 17789 17790 17782 17791 17802
s 42
= 1 17788
+ 42 0
s 17806
+ 5719 0
s 17808
= 17809 208
add0 42
law 17811
refl 17807
law 17813
subst 17810 17806 42 17812 17814
addS 42 0
law 17816
subst 17789 17807 17804 17815 17817
refl 17787
law 17819
subst 17805 17787 17804 17818 17820
= 17784 208
refl 17783
law 17823
subst 17822 25 42 5757 17824
subst 17786 17804 17787 17821 17825
subst 17786 17787 17782 17803 17826
subst 17785 17783 17782 17827 17824
+ 11246 5
= 17829 1
+ 51 150
= 17831 371
refl 12957
law 17833
subst 17832 25 42 5757 17834
= 17576 17558
spec 12424 17 12425
spec 17836 1 17837
subst 17830 12957 17782 17835 17838
= 17774 13
refl 184
law 17841
subst 17840 183 12948 13384 17842
subst 17781 12956 17782 17839 17843
subst 17781 17782 17783 17828 17844
subst 17775 25 5 17780 17845
mp 185 17773 17846
intro 17847
mp 4536 1868 17848
intro 17849
gen 17850
mp 122 1868 17851
intro 17852
dne 17853
intro 17854
gen 17855
gen 17856
mp 191 17772 17857
intro 17858
spec 145 1 1868
+ 128 5
= 17861 18
= 6231 128
= 6102 127
imp 17863 17864
= 8636 8
= 8635 5
imp 17866 17867
all 17868
spec 40 128 1868
spec 17869 17 17870
spec 17865 5 17871
+ 6102 17
= 17873 1
+ 1 5719
+ 148 5
= 1 17876
= 17876 1
+ 6021 5
= 17879 1
+ 5 5754
spec 32 127 10743
+ 17 6102
= 17883 25
refl 10725
law 17885
subst 17884 128 5754 17386 17886
+ 6021 1
+ 17 143
= 17888 17889
spec 10385 127 10386
spec 17890 1 17891
subst 17880 10725 17881 17887 17892
subst 17880 17881 17875 17882 17893
= 17876 13
refl 174
law 17896
subst 17895 150 5719 6046 17897
subst 17878 17798 17875 17894 17898
subst 17877 174 17875 17899 17897
+ 5754 5
+ 17309 17
= 17902 1
+ 1 150
+ 5 148
= 17905 8
refl 17904
law 17907
subst 17906 150 5719 6046 17908
+ 17309 1
= 17910 10892
spec 22 127 10427
spec 17911 5 17912
subst 17903 17904 17875 17909 17913
= 17873 42
refl 17861
law 17916
subst 17915 128 5754 17386 17917
subst 17874 17901 17875 17914 17918
subst 17874 17875 174 17900 17919
subst 17874 174 18 1868 17920
mp 17862 17872 17921
mp 129 17860 17922
intro 17923
mp 147 1868 17924
intro 17925
gen 17926
mp 177 1868 17927
intro 17928
dne 17929
intro 17930
gen 17931
gen 17932
gen 17933
mp 182 17859 17934
intro 17935
+ 3236 1
= 17937 161
imp 17938 89
all 17939
imp 17940 89
* 500 142
+ 17942 1
= 17943 3236
imp 17944 89
all 17945
imp 17946 89
+ 2968 1339
+ 3236 17948
= 17949 161
spec 17945 17948 1868
+ 1565 64
+ 17942 17952
= 17953 2606
= 1 10273
refl 856
law 17956
subst 17955 856 142 1868 17957
subst 4064 142 856 17958 4661
* 10273 5
+ 1565 17960
+ 17942 17961
* 10273 1
= 17962 17963
= 1 6102
refl 128
law 17966
subst 17965 128 17 1868 17967
subst 1217 17 128 17968 4862
= 17962 1
+ 2968 2926
+ 2369 17971
+ 64 17972
* 856 128
* 10273 6102
= 1 17975
= 17975 1
+ 5 255
* 17978 5754
+ 17 500
* 17980 17309
= 17981 1
+ 64 2968
+ 2369 2926
+ 17983 17984
+ 2602 1565
+ 5470 2936
+ 17986 17987
= 17988 1
+ 2968 17984
+ 64 17990
+ 1565 17987
+ 2602 17992
= 17993 11122
+ 1565 10355
+ 5470 12409
= 17995 17996
spec 13428 2369 13429
spec 17997 2926 17998
refl 17991
law 18000
subst 17994 17990 17972 17999 18001
+ 17986 1
= 18003 17408
spec 11237 2968 11238
spec 18004 17984 18005
subst 17989 17991 17973 18002 18006
* 5 5754
* 255 5754
+ 18008 18009
* 17 17309
* 500 17309
+ 18011 18012
= 18013 1
+ 17983 18009
+ 17986 18012
= 18016 18003
= 18012 1
+ 1306 3236
+ 3094 17942
= 18020 1
+ 2369 3236
+ 5470 17942
= 18023 10355
spec 10955 127 10956
refl 18022
law 18026
subst 18024 3236 2926 18025 18027
+ 1 17942
= 18020 18029
refl 18019
law 18031
subst 18030 1306 2369 10957 18032
subst 18021 18022 17984 18028 18033
* 500 8
+ 3094 2352
= 18035 18036
spec 6526 1 6527
spec 18037 127 18038
subst 18018 18019 17984 18034 18039
refl 18015
law 18041
subst 18017 18009 17984 18040 18042
+ 1 18012
= 18013 18044
= 18011 1
+ 59 2968
+ 69 1565
= 18048 13256
refl 18047
law 18050
subst 18049 59 64 12469 18051
spec 10493 1 10494
spec 72 127 18053
subst 18046 18047 17983 18052 18054
refl 18010
law 18056
subst 18045 18008 17983 18055 18057
subst 18014 18015 17985 18043 18058
* 17980 1
+ 70 2352
= 18060 18061
* 150 1
+ 701 59
= 18063 18064
all 18065
spec 80 5 1868
spec 18066 255 18067
spec 18062 5754 18068
subst 17982 18010 17985 18059 18069
subst 17982 17985 17973 18007 18070
* 17978 128
* 17980 6102
= 18073 18060
refl 18072
law 18075
subst 18074 128 5754 17386 18076
* 1 6102
= 17975 18078
spec 5826 5 5827
refl 17974
law 18081
subst 18079 856 17978 18080 18082
subst 17977 18072 17979 18077 18083
subst 17977 17979 17973 18071 18084
subst 17976 17974 17973 18085 18082
+ 2369 2968
+ 64 18087
+ 2926 18088
+ 5470 1565
+ 2602 18090
+ 2936 18091
= 18092 1
+ 2926 18087
+ 64 18094
+ 2936 18090
+ 2602 18096
= 18097 11122
= 18096 1
+ 2926 2968
+ 2369 18100
+ 2936 1565
+ 5470 18102
= 18103 10355
+ 2936 1
+ 1 2936
= 18105 18106
spec 15 2926 1868
spec 18107 2968 18108
refl 18101
law 18110
subst 18104 18100 17971 18109 18111
+ 2936 10355
+ 5470 18105
= 18113 18114
+ 3044 8
+ 3044 1
+ 5 18117
= 18116 18118
all 18119
spec 34 2926 1868
spec 18120 2369 18121
spec 18115 2968 18122
subst 18099 18101 17972 18112 18123
refl 18095
law 18125
subst 18098 18094 17972 18124 18126
+ 2936 11122
+ 2602 18105
= 18128 18129
spec 18120 64 18121
spec 18130 18087 18131
subst 18093 18095 17973 18127 18132
* 856 1
+ 2968 18134
+ 2926 18135
+ 2936 17961
= 18137 18105
= 17961 1
+ 64 2369
+ 2968 18140
+ 2602 5470
+ 1565 18142
= 18143 1
+ 2968 2369
+ 64 18145
+ 1565 5470
+ 2602 18147
= 18148 11122
spec 13257 2369 13258
refl 18146
law 18151
subst 18149 18145 18087 18150 18152
spec 17409 2369 17410
subst 18144 18146 18088 18153 18154
= 17961 12409
= 17960 1
* 17978 1
* 17980 5
= 18159 1
+ 59 1306
+ 69 3094
= 18162 1
+ 64 1306
+ 2602 3094
= 18165 11122
refl 18164
law 18167
subst 18166 1306 2369 10957 18168
= 18162 6495
refl 18161
law 18171
subst 18170 59 64 12469 18172
subst 18163 18164 18140 18169 18173
spec 18062 1 18068
subst 18160 18161 18140 18174 18175
= 17960 64
refl 18134
law 18178
subst 18177 856 17978 18080 18179
subst 18157 18158 18140 18176 18180
refl 18135
law 18182
subst 18156 18134 18140 18181 18183
subst 18139 18141 18088 18155 18184
refl 18136
law 18186
subst 18138 18135 18088 18185 18187
+ 1 17961
= 17962 18189
+ 3236 18135
refl 18191
law 18192
subst 18190 3236 2926 18025 18193
subst 17970 18136 18089 18188 18194
subst 17970 18089 17973 18133 18195
subst 17970 17973 17974 18086 18196
subst 17964 128 17 17969 18197
subst 17954 856 142 17959 18198
mp 17950 17951 18199
intro 18200
mp 17947 1868 18201
intro 18202
gen 18203
mp 131 1868 18204
intro 18205
dne 18206
mp 17941 1868 18207
intro 18208
gen 18209
mp 146 1868 18210
intro 18211
dne 18212
intro 18213
intro 18214
gen 18215
gen 18216
gen 18217
gen 18218
mp 173 17936 18219
intro 18220
+ 255 127
+ 18222 1
= 18223 148
imp 18224 89
all 18225
imp 18226 89
+ 500 142
+ 18228 1
= 18229 18222
imp 18230 89
all 18231
imp 18232 89
+ 18222 8
= 18234 148
spec 18231 8 1868
+ 18228 18
= 18237 5754
+ 10273 1
= 18237 18239
= 18237 1
+ 127 255
+ 5 18242
+ 1 18243
+ 856 128
+ 10273 6102
= 1 18246
= 18246 1
+ 17978 5754
+ 17980 17309
= 18250 1
+ 1 18242
+ 5 18252
spec 32 18242 10743
+ 255 5754
+ 5 18255
+ 500 17309
+ 17 18257
= 18258 25
= 18257 1
+ 1 18222
+ 5 18228
= 18262 8
spec 5826 127 5827
refl 18261
law 18265
subst 18263 18222 18242 18264 18266
+ 391 8
+ 5 5955
= 18268 18269
all 18270
spec 34 255 1868
spec 18271 1 18272
spec 5710 127 18273
subst 18260 18261 18252 18267 18274
refl 18256
law 18276
subst 18259 18255 18252 18275 18277
+ 17980 1
+ 17 4519
= 18279 18280
spec 10385 255 10386
spec 18281 5754 18282
subst 18251 18256 18253 18278 18283
subst 18251 18253 18244 18254 18284
+ 17978 128
+ 17980 6102
= 18287 18279
refl 18286
law 18289
subst 18288 128 5754 17386 18290
+ 1 6102
= 18246 18292
refl 18245
law 18294
subst 18293 856 17978 18080 18295
subst 18248 18286 18249 18291 18296
subst 18248 18249 18244 18285 18297
subst 18247 18245 18244 18298 18295
+ 18242 13
+ 142 500
+ 18301 6170
= 18302 1
+ 1 17978
+ 127 18304
+ 5 17980
+ 142 18306
= 18307 1
+ 127 17978
+ 1 18309
+ 142 17980
+ 5 18311
= 18312 8
+ 142 25
= 18314 17889
spec 10883 5 10884
spec 18315 255 18316
refl 18310
law 18318
subst 18313 18309 18243 18317 18319
spec 10893 17978 10894
subst 18308 18310 18244 18320 18321
+ 255 13
+ 127 18323
+ 500 6170
+ 142 18325
= 18326 143
= 18325 1
+ 1 856
+ 5 10273
= 18330 8
refl 18329
law 18332
subst 18331 856 17978 18080 18333
spec 5710 5 18273
subst 18328 18329 18304 18334 18335
refl 18324
law 18337
subst 18327 18323 18304 18336 18338
+ 18301 1
+ 142 4519
= 18340 18341
= 6242 10880
all 18343
spec 23 127 1868
spec 18344 255 18345
spec 18342 13 18346
subst 18303 18324 18305 18339 18347
subst 18303 18305 18244 18322 18348
+ 18242 8
+ 18301 18
= 18351 18340
refl 18350
law 18353
subst 18352 8 13 6192 18354
+ 1 18
= 18237 18356
refl 18234
law 18358
subst 18357 18222 18242 18264 18359
subst 18241 18350 18300 18355 18360
subst 18241 18300 18244 18349 18361
subst 18241 18244 18245 18299 18362
subst 18240 128 17 17969 18363
subst 18238 856 142 17959 18364
mp 18235 18236 18365
intro 18366
mp 18233 1868 18367
intro 18368
gen 18369
mp 131 1868 18370
intro 18371
dne 18372
mp 18227 1868 18373
intro 18374
gen 18375
mp 146 1868 18376
intro 18377
dne 18378
intro 18379
intro 18380
gen 18381
gen 18382
gen 18383
gen 18384
mp 160 18221 18385
intro 18386
= 10891 17
spec 4516 8 1868
+ 255 18
= 18390 1
= 18390 13
= 1 8635
subst 18393 6102 127 1868 8769
refl 127
law 18395
subst 3905 127 6102 18394 18396
+ 1 17309
+ 8635 5
= 1 18399
= 18399 1
+ 8949 5
= 18402 1
+ 5 4647
spec 32 142 10743
+ 17 856
= 18406 25
spec 5462 1 5463
refl 10892
law 18409
subst 18407 143 4647 18408 18410
+ 8949 1
+ 17 4514
= 18412 18413
spec 10385 142 10386
spec 18414 1 18415
subst 18403 10892 18404 18411 18416
subst 18403 18404 18398 18405 18417
= 18399 13
spec 5462 5 5463
refl 6231
law 18421
subst 18419 6102 17309 18420 18422
subst 18401 17910 18398 18418 18423
subst 18400 6231 18398 18424 18422
+ 142 13
+ 255 6170
= 18427 1
+ 5 8635
= 18429 8
refl 18292
law 18431
subst 18430 6102 17309 18420 18432
spec 5711 1 5712
spec 10882 5 18434
subst 18428 18292 18398 18433 18435
= 18390 4514
refl 10891
law 18438
subst 18437 8 13 6192 18439
subst 18391 18426 18398 18436 18440
subst 18391 18398 6231 18425 18441
subst 18392 6102 127 18397 18442
subst 18391 128 17 17969 18443
mp 18388 18389 18444
intro 18445
mp 4518 1868 18446
intro 18447
gen 18448
mp 131 1868 18449
intro 18450
dne 18451
mp 9951 1868 18452
intro 18453
gen 18454
mp 131 1868 18455
intro 18456
dne 18457
intro 18458
intro 18459
gen 18460
gen 18461
gen 18462
mp 141 18387 18463
intro 18464
= 5254 1
spec 121 0 1868
= 12970 1
subst 18468 5 1 1868 5256
mp 18466 18467 18469
intro 18470
intro 18471
gen 18472
gen 18473
mp 126 18465 18474
intro 18475
= 12993 208
spec 115 51 1868
subst 1151 208 371 13012 17706
subst 12997 371 208 18479 12995
mp 18477 18478 18480
intro 18481
gen 18482
mp 118 18476 18483
intro 18484
spec 110 1 1868
mp 3 18486 4201
intro 18487
gen 18488
mp 113 18485 18489
intro 18490
= 12998 1
spec 105 0 1868
mp 18492 18493 13002
intro 18494
gen 18495
mp 108 18491 18496
intro 18497
* 1 0
= 18499 0
spec 100 0 1868
mul0 1
law 18502
mp 18500 18501 18503
intro 18504
gen 18505
mp 103 18498 18506
intro 18507
spec 95 1 1868
mp 56 18509 11018
intro 18510
gen 18511
mp 98 18508 18512
intro 18513
spec 90 51 1868
mp 53 18515 10538
intro 18516
gen 18517
mp 93 18514 18518
intro 18519
* 69 208
* 17 236
= 18521 18522
imp 84 18523
all 18524
* 59 0
* 5 18499
= 18526 18527
ind 84
* 69 0
= 18530 1
= 3984 70
= 1 4804
refl 18499
law 18534
subst 18533 18499 0 18503 18535
refl 4804
law 18537
subst 18532 0 18499 18536 18538
= 1 3984
mul0 5
law 18541
subst 18540 4804 0 18542 18538
subst 1781 4804 18527 18539 18543
mul0 59
law 18545
subst 18531 0 18527 18544 18546
mp 18528 18529 18547
* 757 6
= 18549 1
+ 82 69
* 757 5
+ 18552 757
= 18553 1
+ 83 69
+ 13670 757
= 18556 1
+ 59 5
* 17 18558
+ 69 17
* 127 18560
= 18561 701
= 1 17283
mulS 5 1
law 18564
refl 236
law 18566
subst 18563 236 18558 18565 18567
refl 18559
law 18569
subst 18562 18558 236 18568 18570
= 1 18561
* 127 1202
+ 13670 701
= 18573 18574
spec 11303 59 11304
spec 18575 5 18576
subst 18572 18559 18555 18577 18570
subst 18557 18559 18522 18571 18578
= 18553 12756
refl 18551
law 18581
subst 18580 82 83 1868 18582
subst 18554 18555 18522 18579 18583
mulS 69 1
law 18585
subst 18550 18551 18522 18584 18586
intro 18587
gen 18588
mp 18525 18548 18589
gen 18590
gen 18591
mp 87 18520 18592
intro 18593
* 6202 5
= 18595 1
* 1 18
* 5 6202
= 18598 1
+ 2858 64
+ 2968 2602
= 18601 1
+ 70 64
+ 163 2602
= 18604 3944
spec 66 1 1868
spec 65 5 18606
refl 18603
law 18608
subst 18605 64 59 18607 18609
= 18601 17362
spec 65 17 18606
refl 18600
law 18613
subst 18611 2858 70 18612 18614
subst 18602 18603 77 18610 18615
* 5 128
+ 2968 59
= 18617 18618
spec 73 17 10530
spec 18619 5 18620
subst 18599 18600 77 18616 18621
* 6202 1
* 1 6202
= 18623 18624
spec 66 18 1868
spec 18625 1 18626
subst 18596 18597 77 18622 18627
gen 18628
gen 18629
gen 18630
mp 81 18594 18631
intro 18632
* 17 17487
+ 69 235
= 18634 18635
imp 72 18636
all 18637
* 5 12998
+ 59 4804
= 18639 18640
ind 72
* 17 5254
= 18643 1
= 69 1
+ 59 0
+ 69 0
= 18647 1202
refl 18646
law 18649
subst 18648 0 4804 18543 18650
= 1 18647
add0 59
law 18653
subst 18652 18646 59 18654 18650
subst 18645 18646 18640 18651 18655
= 18643 70
refl 18639
law 18658
subst 18657 12998 1 13002 18659
subst 18644 59 18640 18656 18660
mp 18641 18642 18661
* 127 17502
= 18663 1
* 17 9
* 127 17500
= 18666 1
+ 68 17
* 127 18
+ 18669 127
= 18670 1
+ 71 17
+ 757 163
+ 18673 127
= 18674 1
+ 70 17
+ 69 18676
+ 163 127
+ 757 18678
= 18679 1402
mulS 17 1
law 18681
subst 17204 235 18676 18682 17206
refl 18677
law 18684
subst 18680 18676 235 18683 18685
+ 18673 1
+ 757 3944
= 18687 18688
+ 4255 1
+ 1433 8
= 18690 18691
all 18692
spec 23 69 1868
spec 18693 70 18694
spec 18689 17 18695
subst 18675 18677 18635 18686 18696
= 18670 5754
refl 18668
law 18699
subst 18698 68 71 1868 18700
subst 18671 18672 18635 18697 18701
mulS 17 8
law 18703
subst 18667 18668 18635 18702 18704
= 18663 701
refl 18634
law 18707
subst 18706 17487 9 17505 18708
subst 18664 18665 18635 18705 18709
intro 18710
gen 18711
mp 18638 18662 18712
gen 18713
gen 18714
mp 75 18633 18715
intro 18716
= 236 16077
imp 65 18718
all 18719
= 18499 48
ind 65
= 4804 1
= 1 4204
spec 49 1 1868
refl 48
law 18726
subst 18724 48 0 18725 18727
subst 18723 0 48 18728 18503
mp 18721 18722 18729
= 17283 1
= 18560 1
+ 64 5
* 6 17
= 1 18734
spec 62 1 1868
spec 61 5 18736
refl 16077
law 18738
subst 18735 16077 18733 18737 18739
= 18560 42
refl 18558
law 18742
subst 18741 59 64 1868 18743
subst 18732 18733 16077 18740 18744
subst 18731 18558 16077 18745 18565
intro 18746
gen 18747
mp 18720 18730 18748
gen 18749
mp 67 18717 18750
intro 18751
* 6 208
+ 236 208
= 18753 18754
imp 61 18755
all 18756
+ 18499 0
= 16212 18758
ind 61
= 16216 1
+ 4804 0
= 1 18762
add0 18499
law 18764
refl 18758
law 18766
subst 18763 18758 18499 18765 18767
subst 1781 18499 18758 18768 18536
subst 18761 0 18758 18769 16220
mp 18759 18760 18770
* 183 6
= 18772 1
+ 4549 183
= 18774 1
+ 60 6
+ 69 5
+ 18777 183
= 18778 1
+ 60 5
s 18780
+ 18777 17
s 18782
= 18783 1
+ 18558 1
s 18785
+ 18560 5
s 18787
= 18788 1
+ 18558 208
+ 18560 6
= 18791 17731
refl 18790
law 18793
subst 18792 18558 236 18568 18794
= 1 18791
addS 18558 1
law 18797
subst 18796 18790 18786 18798 18794
subst 18789 18790 18754 18795 18799
= 18783 208
+ 18777 1
+ 1202 5
= 18802 18803
+ 839 1
+ 1402 5
= 18805 18806
all 18807
spec 29 59 1868
spec 18808 1 18809
spec 18804 5 18810
refl 18781
law 18812
subst 18801 18780 18785 18811 18813
subst 18784 18786 18754 18800 18814
addS 60 5
law 18816
subst 18779 18781 18754 18815 18817
= 18774 17735
subst 18819 58 60 1868 16340
subst 18775 18776 18754 18818 18820
mulS 6 1
law 18822
subst 18773 16338 18754 18821 18823
intro 18824
gen 18825
mp 18757 18771 18826
gen 18827
mp 63 18752 18828
intro 18829
* 51 208
= 18831 208
imp 56 18832
all 18833
= 14994 0
ind 56
mp 18835 18836 15074
* 51 6
= 18838 1
+ 55 51
+ 372 51
= 18841 1
+ 55 0
s 18843
+ 372 0
s 18845
= 18846 1
s 55
= 373 208
refl 18848
law 18850
subst 18849 55 1 1868 18851
= 18846 208
add0 55
law 18854
refl 18844
law 18856
subst 18853 18843 55 18855 18857
subst 18847 18848 208 18852 18858
addS 55 0
law 18860
subst 18842 18844 208 18859 18861
mulS 51 1
law 18863
subst 18839 18840 208 18862 18864
intro 18865
gen 18866
mp 18834 18837 18867
mp 57 18830 18868
intro 18869
= 10477 1
+ 18499 1
+ 4804 5
= 18873 1
= 18873 13
refl 18872
law 18876
subst 18875 18499 0 18503 18877
subst 18874 2 1 4201 18878
mulS 1 0
law 18880
subst 18871 18872 1 18879 18881
gen 18882
mp 54 18870 18883
intro 18884
* 0 208
= 18886 0
imp 49 18887
all 18888
* 0 0
= 18890 0
ind 49
mul0 0
law 18893
mp 18891 18892 18894
* 0 6
= 18896 1
+ 48 0
+ 4204 0
= 18899 1
add0 48
law 18901
subst 18900 48 0 1868 18902
mulS 0 1
law 18904
subst 18897 18898 0 18903 18905
intro 18906
gen 18907
mp 18889 18895 18908
mp 50 18885 18909
intro 18910
= 128 25
imp 18912 15337
= 143 8
imp 18914 4274
all 18915
spec 40 17 1868
spec 18916 5 18917
spec 18913 1 18918
= 150 1
= 5719 1
spec 14 5 12994
subst 18921 13 8 18922 1868
subst 18920 42 8 18923 5757
mp 36 18919 18924
intro 18925
gen 18926
gen 18927
gen 18928
mp 47 18911 18929
intro 18930
+ 17 208
= 18932 17487
imp 18933 37
imp 38 18934
all 18935
= 5254 12998
imp 18937 119
ind 38
subst 18468 12998 1 13002 1868
subst 1449 5254 1 18940 17747
intro 18941
mp 18938 18939 18942
= 17783 9
inj 25 8
law 18945
+ 127 6
= 18947 1
subst 18948 17487 9 17505 1868
= 1 18947
addS 17 1
law 18951
refl 18932
law 18953
subst 18950 18932 17783 18952 18954
subst 17786 18932 9 18949 18955
mp 18944 18946 18956
mp 36 1868 18957
intro 18958
intro 18959
gen 18960
mp 18936 18943 18961
gen 18962
gen 18963
mp 41 18931 18964
intro 18965
+ 127 18
= 18967 1
+ 6202 5
= 18969 1
+ 6170 1
+ 6296 1
= 18972 11149
spec 10385 17 10386
spec 18973 1 18974
= 18969 13
spec 5755 5 5756
refl 19
law 18978
subst 18976 18 6170 18977 18979
subst 18970 18971 31 18975 18980
= 1 18969
+ 6202 1
= 18983 11148
spec 11172 5 11173
spec 18984 1 18985
subst 18982 19 20 18986 18979
subst 18968 19 31 18981 18987
gen 18988
gen 18989
gen 18990
mp 35 18966 18991
intro 18992
+ 17 13
+ 150 17
= 1 18995
spec 11172 1 11173
spec 10384 5 18997
refl 26
law 18999
subst 18996 26 18994 18998 19000
= 18967 128
refl 20
law 19003
subst 19002 8 13 6192 19004
subst 18968 18994 26 19001 19005
subst 18970 20 26 19006 18986
gen 19007
gen 19008
gen 19009
mp 30 18993 19010
intro 19011
+ 18 208
+ 17 17487
= 19013 19014
imp 21 19015
all 19016
+ 8 0
+ 5 12998
= 19018 19019
ind 21
+ 18 0
= 19022 1
= 18 25
= 1 5254
refl 12998
law 19026
subst 19025 12998 1 13002 19027
refl 8
law 19029
subst 19024 1 12998 19028 19030
add0 8
law 19032
subst 19023 8 19019 19031 19033
mp 19020 19021 19034
+ 6202 6
= 19036 1
s 19
s 18969
= 19039 1
s 20
s 18967
= 19042 1
+ 17 9
+ 127 17500
= 19045 128
refl 19044
law 19047
subst 19046 9 17487 17508 19048
= 1 19045
addS 17 8
law 19051
subst 19050 19044 19041 19052 19048
subst 19043 19044 19014 19049 19053
= 19039 208
refl 19038
law 19056
subst 19055 19 20 1868 19057
subst 19040 19041 19014 19054 19058
addS 18 1
law 19060
subst 19037 19038 19014 19059 19061
intro 19062
gen 19063
mp 19017 19035 19064
gen 19065
gen 19066
mp 24 19012 19067
intro 19068
= 17487 12939
imp 14 19070
all 19071
= 12998 2
ind 14
= 1 6232
refl 2
law 19076
subst 19075 2 1 4201 19077
subst 18466 1 2 19078 13002
mp 19073 19074 19079
s 13
= 1 12942
spec 11 1 1868
spec 10 5 19083
subst 19082 12939 19081 19084 13014
= 17500 208
refl 9
law 19087
subst 19086 8 13 1868 19088
subst 17501 19081 12939 19085 19089
subst 17743 9 12939 19090 17505
intro 19091
gen 19092
mp 19072 19080 19093
gen 19094
mp 16 19069 19095
intro 19096
+ 6 208
s 17487
= 19098 19099
imp 10 19100
all 19101
+ 208 0
= 19103 12999
ind 10
+ 6 0
= 19106 1
subst 17684 1 12998 19028 17706
add0 208
law 19109
subst 19107 208 12999 19108 19110
mp 19104 19105 19111
+ 183 6
= 19113 1
s 7
s 12945
= 19116 1
s 9
s 17500
= 19119 208
refl 19118
law 19121
subst 19120 9 17487 17508 19122
= 19116 208
refl 19115
law 19125
subst 19124 7 9 1868 19126
subst 19117 19118 19099 19123 19127
addS 6 1
law 19129
subst 19114 19115 19099 19128 19130
intro 19131
gen 19132
mp 19102 19112 19133
gen 19134
mp 12 19097 19135
intro 19136
+ 0 208
= 19138 208
imp 3 19139
all 19140
= 15091 0
ind 3
mp 19142 19143 15093
+ 0 6
= 19145 1
s 2
s 6232
= 19148 208
refl 19147
law 19150
subst 19149 2 1 1868 19151
addS 0 1
law 19153
subst 19146 19147 208 19152 19154
intro 19155
gen 19156
mp 19141 19144 19157
mp 4 19137 19158"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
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
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))))))))) :=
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
