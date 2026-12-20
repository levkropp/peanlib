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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
= 27 11
imp 28 7
all 29
imp 30 7
imp 31 7
+ 1 3
* 1 11
s 34
= 33 35
imp 36 7
all 37
imp 38 7
* 3 35
+ 40 0
= 5 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 39 46
imp 47 7
s 5
+ 49 3
v n9
v n7
* 51 52
= 50 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 49 13
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 11
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n10
* 76 51
= 12 77
imp 78 7
all 79
imp 80 7
imp 17 18
imp 81 82
all 83
s 58
+ 85 3
s 49
* 87 13
s 88
= 86 89
imp 90 7
all 91
imp 92 7
* 3 89
+ 94 58
= 66 95
imp 96 7
all 97
imp 98 7
imp 99 7
imp 93 100
imp 101 7
imp 84 102
imp 84 7
= 59 89
imp 105 7
all 106
imp 107 7
+ 94 11
= 66 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 108 114
imp 115 7
imp 104 116
imp 117 7
imp 103 118
imp 119 7
imp 75 120
imp 57 121
all 122
all 123
s 66
+ 125 3
v n5
* 52 127
s 128
* 129 11
s 130
= 126 131
imp 132 7
all 133
imp 134 7
* 3 131
+ 136 66
= 5 137
imp 138 7
all 139
imp 140 7
imp 141 7
imp 135 142
imp 143 7
imp 144 7
imp 124 145
imp 146 7
imp 147 7
imp 48 148
imp 149 7
imp 150 7
all 151
imp 152 7
imp 153 7
all 154
imp 155 7
= 50 52
imp 157 7
all 158
imp 159 7
= 12 51
imp 161 7
all 162
imp 163 7
imp 164 82
all 165
imp 166 102
imp 166 7
imp 168 116
imp 169 7
imp 167 170
imp 171 7
imp 75 172
imp 160 173
all 174
all 175
s 13
+ 177 3
s 127
* 179 11
s 180
= 178 181
imp 182 7
all 183
imp 184 7
* 3 181
+ 186 13
= 5 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 185 192
imp 193 7
imp 194 7
imp 176 195
imp 196 7
imp 197 7
imp 48 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 57 173
all 207
all 208
+ 66 13
s 210
+ 211 3
= 212 131
imp 213 7
all 214
imp 215 7
+ 136 210
= 5 217
imp 218 7
all 219
imp 220 7
imp 221 7
imp 216 222
imp 223 7
imp 224 7
imp 209 225
imp 226 7
imp 227 7
imp 48 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 206 236
imp 156 237
all 238
all 239
all 240
imp 32 241
imp 26 242
all 243
all 244"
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
v n6
= 59 472
imp 473 89
all 474
imp 475 89
imp 476 401
all 477
imp 478 421
imp 478 89
imp 480 435
imp 481 89
imp 479 482
imp 483 89
imp 322 484
imp 390 485
all 486
all 487
imp 386 89
imp 488 489
imp 490 89
imp 491 89
imp 386 492
imp 493 89
imp 494 89
all 495
imp 496 89
imp 497 89
all 498
imp 499 89
all 500
= 371 6
imp 502 89
all 503
imp 504 89
all 505
= 371 17
imp 507 89
all 508
imp 509 89
= 371 5
imp 511 89
all 512
imp 513 89
= 371 69
imp 515 89
all 516
imp 517 89
imp 514 518
imp 510 519
all 520
all 521
* 127 1
= 523 17
imp 524 89
all 525
imp 526 89
= 523 69
imp 528 89
all 529
imp 530 89
imp 527 531
all 532
all 533
all 534
imp 188 123
all 536
all 537
= 25 69
imp 539 89
all 540
imp 541 89
imp 514 542
all 543
all 544
= 8 127
imp 546 89
all 547
imp 548 89
= 59 17
imp 550 89
all 551
imp 552 89
imp 549 553
imp 514 554
all 555
imp 136 89
imp 556 557
imp 558 89
imp 559 89
imp 514 560
imp 561 89
imp 562 89
all 563
imp 564 89
all 565
all 566
= 294 17
imp 568 89
all 569
imp 570 89
imp 571 89
imp 293 572
imp 573 89
imp 574 89
all 575
imp 576 89
all 577
all 578
imp 331 322
all 580
all 581
all 582
all 583
imp 322 89
all 585
imp 586 89
all 587
all 588
all 589
imp 514 212
all 591
* 5 5
* 5 593
s 594
= 58 595
imp 596 89
all 597
imp 598 89
imp 514 599
all 600
* 127 17
* 602 59
* 163 70
= 603 604
all 605
all 606
all 607
all 608
= 371 142
imp 610 89
all 611
imp 612 89
= 8 142
imp 614 89
all 615
imp 616 89
= 59 255
imp 618 89
all 619
imp 620 89
imp 617 621
imp 514 622
all 623
= 25 127
imp 625 89
all 626
imp 627 89
* 183 255
s 629
* 630 5
* 276 255
s 632
* 633 1
s 634
= 631 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 249 642
imp 628 643
imp 624 644
imp 613 645
all 646
all 647
all 648
all 649
s 70
* 5 651
+ 652 1
* 17 653
s 654
s 69
* 656 651
= 655 657
all 658
all 659
all 660
imp 219 399
imp 514 662
all 663
= 7 127
imp 665 89
all 666
imp 667 89
* 6 142
s 669
* 670 1
* 338 17
s 672
= 671 673
imp 674 89
all 675
imp 676 89
imp 668 677
all 678
imp 679 89
all 680
imp 681 89
imp 664 682
imp 510 683
all 684
all 685
s 281
+ 602 5
* 687 688
+ 17 689
* 1 688
+ 691 17
* 692 276
+ 693 5
= 690 694
all 695
all 696
all 697
all 698
* 338 1
= 700 5
imp 701 89
all 702
imp 703 89
+ 255 5
= 705 344
imp 706 89
all 707
imp 708 89
imp 709 89
imp 342 710
imp 711 89
imp 704 712
imp 351 713
all 714
all 715
all 716
all 717
all 718
= 371 127
imp 720 89
all 721
imp 722 89
= 59 142
imp 724 89
all 725
imp 726 89
imp 549 727
imp 514 728
all 729
= 5 344
imp 731 89
all 732
imp 733 89
imp 734 89
imp 342 735
imp 736 89
= 184 255
imp 738 89
all 739
imp 740 89
* 183 472
s 742
= 7 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 5
= 391 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 127 749
imp 757 89
all 758
imp 759 89
imp 760 89
imp 747 761
imp 762 89
imp 756 763
imp 741 764
all 765
all 766
imp 767 89
imp 737 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 549 773
imp 730 774
imp 723 775
all 776
all 777
all 778
all 779
imp 322 617
all 781
all 782
all 783
all 784
= 143 5
imp 786 89
all 787
imp 788 89
* 183 142
s 790
= 7 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 5
= 127 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
imp 756 804
imp 741 805
all 806
all 807
imp 808 89
all 809
imp 810 89
imp 789 811
imp 556 812
imp 514 813
all 814
all 815
all 816
all 817
s 261
= 444 819
imp 820 89
all 821
imp 822 89
* 1 819
+ 824 127
= 17 825
imp 826 89
all 827
imp 828 89
imp 829 89
imp 823 830
imp 831 89
= 184 472
imp 833 89
all 834
imp 835 89
* 183 391
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 322
imp 836 853
all 854
all 855
imp 856 89
imp 832 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 183 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
v n9
* 1 871
+ 877 5
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
imp 885 756
imp 741 886
all 887
all 888
= 184 127
imp 890 89
all 891
imp 892 89
= 255 797
imp 894 89
all 895
imp 896 89
imp 897 89
imp 795 898
imp 899 89
imp 900 756
imp 893 901
imp 889 902
all 903
all 904
all 905
all 906
all 907
all 908
all 909
= 59 843
imp 911 89
all 912
imp 913 89
imp 914 401
all 915
imp 916 421
imp 916 89
imp 918 435
imp 919 89
imp 917 920
imp 921 89
imp 322 922
imp 836 923
all 924
all 925
imp 832 89
imp 926 927
imp 928 89
imp 929 89
imp 386 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 727 401
all 939
imp 940 89
s 472
= 184 942
imp 943 89
all 944
imp 945 89
imp 946 923
all 947
all 948
s 253
* 950 5
s 951
= 444 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 127
= 17 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
imp 965 89
imp 949 966
imp 967 89
imp 968 89
imp 386 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 941 977
imp 938 978
all 979
all 980
all 981
s 276
+ 983 1
= 984 952
imp 985 89
all 986
imp 987 89
+ 957 276
= 17 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 988 994
imp 995 89
imp 996 89
imp 949 997
imp 998 89
imp 999 89
imp 386 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 940 1008
imp 938 1009
all 1010
all 1011
all 1012
imp 938 89
all 1014
imp 1015 89
all 1016
all 1017
= 184 391
imp 1019 89
all 1020
imp 1021 89
= 59 876
imp 1023 89
all 1024
imp 1025 89
imp 1026 401
all 1027
imp 1028 421
imp 1028 89
imp 1030 435
imp 1031 89
imp 1029 1032
imp 1033 89
imp 322 1034
imp 1022 1035
all 1036
all 1037
* 256 5
s 1039
= 444 1040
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
imp 386 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 727 400
imp 621 1066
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
imp 977 1080
all 1081
all 1082
all 1083
= 254 1040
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
imp 386 1100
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
s 391
= 184 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1035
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
= 523 5
imp 1168 89
all 1169
imp 1170 89
imp 1167 1171
imp 527 1172
all 1173
all 1174
all 1175
imp 553 400
imp 399 1177
all 1178
imp 727 1177
all 1180
imp 1179 1181
imp 527 1182
all 1183
all 1184
all 1185
imp 553 401
all 1187
imp 1179 1188
all 1189
all 1190
imp 231 89
all 1192
imp 1193 89
imp 1194 206
all 1195
imp 553 553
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
imp 668 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 514 1217
all 1218
all 1219
= 17 0
= 1 127
imp 1221 1222
+ 523 5
= 1224 142
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 668 1229
imp 1230 89
imp 723 1231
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
imp 249 1249
imp 1250 89
imp 510 1251
imp 1252 89
imp 1243 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
all 1259
imp 399 553
imp 727 1261
all 1262
imp 1263 89
imp 553 1264
imp 1265 89
imp 1266 89
imp 399 1267
imp 1268 89
imp 727 553
imp 399 1270
all 1271
imp 1272 89
imp 399 1273
imp 1274 89
imp 1275 89
imp 553 1276
imp 1277 89
imp 1269 1278
all 1279
all 1280
all 1281
= 523 18
imp 1283 89
all 1284
imp 1285 89
imp 1286 1171
imp 527 1287
all 1288
all 1289
all 1290
imp 1286 527
imp 1171 1292
all 1293
all 1294
all 1295
+ 17 163
+ 0 523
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
* 255 5
+ 142 1309
* 255 1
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
imp 621 553
imp 727 1379
all 1380
imp 1381 89
imp 727 1382
imp 1383 89
imp 1384 89
imp 399 1385
imp 1386 89
imp 399 1379
all 1388
imp 1389 89
imp 727 1390
imp 1391 89
imp 1392 89
imp 553 1393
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
+ 602 1
= 1407 142
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 723 1414
imp 1415 89
imp 1402 1416
imp 1417 89
imp 1211 1418
all 1419
all 1420
all 1421
all 1422
imp 1241 206
imp 510 1214
imp 1425 89
imp 1424 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
all 1431
all 1432
= 444 255
imp 1434 89
all 1435
imp 1436 89
* 142 127
+ 1438 17
= 1439 255
imp 1440 89
imp 1437 1441
imp 1442 89
= 7 255
imp 1444 89
all 1445
imp 1446 89
+ 1342 1
= 1448 255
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
imp 723 1467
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
+ 142 523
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
imp 613 1505
imp 1506 89
imp 1493 1507
imp 1508 89
imp 621 1270
all 1510
imp 1511 89
imp 399 1512
imp 1513 89
imp 1514 89
imp 727 1515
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
imp 628 1526
all 1527
all 1528
all 1529
all 1526
all 1531
* 602 1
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
= 523 255
imp 1548 89
all 1549
imp 1550 89
= 523 142
imp 1552 89
all 1553
imp 1554 89
imp 621 727
imp 476 1556
all 1557
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
* 17 255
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
imp 553 1598
imp 399 1599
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
= 59 602
imp 1611 89
all 1612
imp 1613 89
imp 1614 399
imp 399 1614
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1188 1619
all 1620
all 1621
all 1622
imp 553 1066
all 1624
imp 1614 553
imp 553 1614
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
s 51
+ 1652 1
= 1653 127
imp 1654 89
all 1655
imp 1656 89
imp 400 89
imp 1658 1222
imp 727 1659
all 1660
imp 1661 89
imp 1657 1662
imp 1663 89
imp 527 89
* 876 391
= 184 1666
imp 1667 89
all 1668
imp 1669 89
v n10
* 1671 876
= 59 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 401
all 1677
imp 1678 421
imp 1678 89
imp 1680 435
imp 1681 89
imp 1679 1682
imp 1683 89
imp 322 1684
imp 1670 1685
all 1686
all 1687
* 391 255
s 1689
* 1690 5
s 1691
= 254 1692
imp 1693 89
all 1694
imp 1695 89
* 1 1692
+ 1697 142
= 17 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1696 1703
imp 1704 89
imp 1705 89
imp 1688 1706
imp 1707 89
imp 1708 89
imp 386 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1670 1035
all 1718
all 1719
+ 142 127
s 1721
+ 1722 1
= 1723 1692
imp 1724 89
all 1725
imp 1726 89
+ 1697 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 386 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1065 1747
imp 1717 1748
all 1749
all 1750
s 1666
= 184 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 1685
all 1757
all 1758
s 1690
* 1760 5
s 1761
= 254 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 142
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 386 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1756 1035
all 1788
all 1789
= 1723 1762
imp 1791 89
all 1792
imp 1793 89
+ 1767 1721
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1790 1803
imp 1804 89
imp 1805 89
imp 386 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1150 1814
imp 1787 1815
all 1816
all 1817
imp 1751 1818
imp 1665 1819
imp 1664 1820
all 1821
all 1822
all 1823
imp 621 401
all 1825
= 184 843
imp 1827 89
all 1828
imp 1829 89
v n11
* 1831 1671
= 59 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 401
all 1837
imp 1838 421
imp 1838 89
imp 1840 435
imp 1841 89
imp 1839 1842
imp 1843 89
imp 322 1844
imp 1830 1845
all 1846
all 1847
* 942 5
s 1849
= 254 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 142
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1863 89
imp 1848 1864
imp 1865 89
imp 1866 89
imp 386 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 59 1671
imp 1876 89
all 1877
imp 1878 89
imp 1879 401
all 1880
imp 1881 421
imp 1881 89
imp 1883 435
imp 1884 89
imp 1882 1885
imp 1886 89
imp 322 1887
imp 1022 1888
all 1889
all 1890
imp 1891 1054
imp 1892 89
imp 1893 89
imp 386 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1830 1888
all 1903
all 1904
= 1723 1850
imp 1906 89
all 1907
imp 1908 89
+ 1855 1721
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
imp 386 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1902 1929
imp 1875 1930
all 1931
all 1932
s 843
= 184 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 1845
all 1939
all 1940
s 942
* 1942 5
s 1943
= 254 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 142
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 386 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1938 1888
all 1970
all 1971
= 1723 1944
imp 1973 89
all 1974
imp 1975 89
+ 1949 1721
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
imp 1984 89
imp 1972 1985
imp 1986 89
imp 1987 89
imp 386 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1902 1996
imp 1969 1997
all 1998
all 1999
imp 1933 2000
imp 1826 2001
all 2002
all 2003
all 2004
all 2005
imp 207 123
imp 1167 2007
all 2008
all 2009
* 1671 843
+ 2011 1115
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 1845
all 2017
all 2018
* 843 472
+ 2020 256
s 2021
* 2022 5
s 2023
= 254 2024
imp 2025 89
all 2026
imp 2027 89
* 1 2024
+ 2029 142
= 17 2030
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2028 2035
imp 2036 89
imp 2037 89
imp 2019 2038
imp 2039 89
imp 2040 89
imp 386 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
= 444 1944
imp 2050 89
all 2051
imp 2052 89
+ 1949 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1972 2062
imp 2063 89
imp 2064 89
imp 386 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2016 1888
all 2074
all 2075
= 1723 2024
imp 2077 89
all 2078
imp 2079 89
+ 2029 1721
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2080 2086
imp 2087 89
imp 2088 89
imp 2076 2089
imp 2090 89
imp 2091 89
imp 386 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2073 2100
imp 2049 2101
all 2102
all 2103
imp 1406 2104
all 2105
imp 1751 2106
imp 1665 2107
imp 1664 2108
all 2109
all 2110
all 2111
* 876 1115
= 184 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 1685
all 2118
all 2119
* 391 256
s 2121
* 2122 5
s 2123
= 254 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 142
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2120 2138
imp 2139 89
imp 2140 89
imp 386 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2117 1035
all 2150
all 2151
= 1723 2124
imp 2153 89
all 2154
imp 2155 89
+ 2129 1721
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 2164 89
imp 2152 2165
imp 2166 89
imp 2167 89
imp 386 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1150 2176
imp 2149 2177
all 2178
all 2179
imp 1751 2180
all 2181
* 843 0
= 184 2183
imp 2184 89
all 2185
imp 2186 89
* 876 843
= 59 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 401
all 2193
imp 2194 421
imp 2194 89
imp 2196 435
imp 2197 89
imp 2195 2198
imp 2199 89
imp 322 2200
imp 2187 2201
all 2202
all 2203
* 472 0
s 2205
* 2206 5
s 2207
= 254 2208
imp 2209 89
all 2210
imp 2211 89
* 1 2208
+ 2213 142
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
imp 2204 2222
imp 2223 89
imp 2224 89
imp 386 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 390 923
all 2234
all 2235
imp 2236 457
imp 2237 89
imp 2238 89
imp 386 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2187 923
all 2248
all 2249
= 1723 2208
imp 2251 89
all 2252
imp 2253 89
+ 2213 1721
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2262 89
imp 2250 2263
imp 2264 89
imp 2265 89
imp 386 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2247 2274
imp 2233 2275
all 2276
all 2277
ind 1751
imp 1022 1685
all 2280
all 2281
imp 2282 1097
imp 2283 89
imp 2284 89
imp 386 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 390 1035
all 2294
all 2295
imp 2296 457
imp 2297 89
imp 2298 89
imp 386 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
= 1723 1040
imp 2308 89
all 2309
imp 2310 89
+ 1045 1721
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 2319 89
imp 1038 2320
imp 2321 89
imp 2322 89
imp 386 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2307 2331
imp 2293 2332
all 2333
all 2334
* 5 0
* 17 0
= 1 2337
mul0 5
law 2339
refl 2336
law 2341
subst 2338 2336 0 2340 2342
= 1 18
= 13 5
imp 390 2201
all 2346
all 2347
= 254 373
imp 2349 89
all 2350
imp 2351 89
+ 378 142
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 2360 89
imp 2348 2361
imp 2362 89
imp 2363 89
imp 386 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 390 1685
all 2373
all 2374
imp 2375 457
imp 2376 89
imp 2377 89
imp 386 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 206
hyp
spec 470 602 2388
spec 2387 5 2389
mp 2372 2390 2388
refl 5
law 2392
subst 1242 5 0 2391 2393
spec 3 1 2388
subst 2345 0 5 2394 2395
refl 8
law 2397
subst 2344 8 1 2396 2398
subst 2307 1 8 2399 2388
intro 2400
intro 2401
gen 2402
gen 2403
subst 2335 0 2336 2343 2404
mp 2278 2279 2405
= 127 208
imp 2407 89
all 2408
spec 213 17 2388
= 0 17
= 0 1
imp 2412 89
imp 514 2413
spec 204 0 2388
spec 2414 17 2415
= 371 1652
imp 2417 89
all 2418
imp 2419 89
= 1653 5
imp 2421 89
all 2422
imp 2423 89
imp 2424 514
imp 2420 2425
imp 123 514
imp 510 2427
all 2428
spec 140 51 2388
spec 2429 1652 2430
spec 2426 17 2431
spec 117 51 2388
mp 2420 2432 2433
mp 1657 2388 2388
intro 2435
intro 2436
mp 1663 2388 2437
intro 2438
dne 2439
mp 1657 2434 2440
mp 723 2416 2441
refl 17
law 2443
subst 1222 17 0 2388 2444
mp 2411 2442 2445
intro 2446
mp 1542 2410 2447
* 1671 1934
= 184 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 1845
all 2454
all 2455
* 843 942
s 2457
* 2458 5
s 2459
= 254 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 142
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2456 2474
imp 2475 89
imp 2476 89
imp 386 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2453 1888
all 2486
all 2487
= 1723 2460
imp 2489 89
all 2490
imp 2491 89
+ 2465 1721
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 89
imp 2488 2501
imp 2502 89
imp 2503 89
imp 386 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2073 2512
imp 2485 2513
all 2514
all 2515
v n12
* 2517 1831
= 59 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 401
all 2523
imp 2524 421
imp 2524 89
imp 2526 435
imp 2527 89
imp 2525 2528
imp 2529 89
imp 322 2530
imp 1022 2531
all 2532
all 2533
imp 2534 1097
imp 2535 89
imp 2536 89
imp 386 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
s 876
= 184 2546
imp 2547 89
all 2548
imp 2549 89
= 59 1831
imp 2551 89
all 2552
imp 2553 89
imp 2554 401
all 2555
imp 2556 421
imp 2556 89
imp 2558 435
imp 2559 89
imp 2557 2560
imp 2561 89
imp 322 2562
imp 2550 2563
all 2564
all 2565
s 1115
* 2567 5
s 2568
= 444 2569
imp 2570 89
all 2571
imp 2572 89
* 1 2569
+ 2574 127
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2573 2580
imp 2581 89
imp 2582 89
imp 2566 2583
imp 2584 89
imp 2585 89
imp 386 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 1022 2563
all 2595
all 2596
imp 2597 2320
imp 2598 89
imp 2599 89
imp 386 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2594 2608
imp 2545 2609
all 2610
all 2611
+ 163 208
* 127 6
* 1 17
+ 2615 6
* 1 183
= 2616 2617
= 1 142
refl 127
law 2620
subst 2619 127 208 2388 2621
* 6 17
+ 2623 6
= 2624 1
+ 64 5
+ 1 2626
+ 51 2627
* 208 6
* 6 183
= 1 2630
= 2630 1
+ 51 5
* 371 2633
+ 51 17
* 2633 2635
= 2636 1
+ 1 64
+ 2633 2638
* 5 17
+ 5 2640
+ 2635 2641
= 2642 1
+ 5 2638
+ 51 2644
+ 17 2641
+ 51 2646
= 2647 371
= 2646 1
+ 5 64
+ 1 2650
+ 17 2640
+ 5 2652
= 2653 8
= 25 42
spec 15 5 2388
spec 2655 64 2656
refl 2651
law 2658
subst 2654 2650 2626 2657 2659
+ 127 8
+ 5 128
= 2661 2662
all 2663
spec 34 5 2388
spec 2664 1 2665
spec 32 64 2666
subst 2649 2651 2627 2660 2667
refl 2645
law 2669
subst 2648 2644 2627 2668 2670
+ 2635 1
+ 51 25
= 2672 2673
+ 2633 1
+ 51 8
= 2675 2676
all 2677
spec 23 51 2388
spec 2678 5 2679
spec 2674 2638 2680
subst 2643 2645 2628 2671 2681
* 51 2633
* 1 2633
+ 2683 2684
* 51 2635
* 5 2635
+ 2686 2687
= 2688 1
+ 2633 2684
+ 2635 2687
= 2691 2672
= 2687 1
+ 52 64
* 5 51
+ 2695 2640
+ 1 2640
= 2696 2697
spec 53 1 2388
refl 2694
law 2700
subst 2698 52 1 2699 2701
* 5 371
+ 2695 59
= 2703 2704
spec 74 1 2388
spec 73 51 2706
spec 2705 5 2707
subst 2693 2694 2638 2702 2708
refl 2690
law 2710
subst 2692 2684 2638 2709 2711
+ 1 2687
= 2688 2713
= 2686 1
* 51 51
+ 2716 372
* 51 17
+ 2716 2718
= 2719 1
+ 51 372
+ 51 2718
= 2722 371
spec 56 5 2388
refl 2721
law 2725
subst 2723 372 5 2724 2726
+ 1 2718
= 2719 2728
spec 56 51 2388
refl 2717
law 2731
subst 2729 2716 51 2730 2732
subst 2720 2721 2633 2727 2733
* 51 371
+ 2716 55
= 2735 2736
* 51 8
+ 372 55
= 2738 2739
all 2740
spec 74 51 2388
spec 2741 51 2742
spec 2737 5 2743
subst 2715 2717 2633 2734 2744
refl 2685
law 2746
subst 2714 2683 2633 2745 2747
subst 2689 2690 2639 2712 2748
* 2633 1
+ 55 59
= 2750 2751
all 2752
spec 80 51 2388
spec 2753 1 2754
spec 2752 2633 2755
subst 2637 2685 2639 2749 2756
subst 2637 2639 2628 2682 2757
* 371 6
* 2633 183
= 2760 2750
= 183 1
+ 5 51
spec 2655 51 2656
+ 17 51
= 1 2765
= 2765 1
+ 5 0
s 2768
+ 17 0
s 2770
= 2771 208
add0 5
law 2773
refl 2769
law 2775
subst 2772 2768 5 2774 2776
addS 5 0
law 2778
subst 2767 2769 6 2777 2779
refl 2763
law 2781
subst 2766 2763 6 2780 2782
subst 2762 2763 2633 2764 2783
refl 2759
law 2785
subst 2761 6 2633 2784 2786
= 2630 2617
= 6 1
+ 1 51
spec 15 1 2388
spec 14 51 2791
= 1 2763
= 2763 1
+ 1 0
s 2795
= 2769 208
add0 1
law 2798
refl 2796
law 2800
subst 2797 2795 1 2799 2801
addS 1 0
law 2803
subst 2794 2796 208 2802 2804
refl 2790
law 2806
subst 2793 2790 208 2805 2807
subst 2789 2790 371 2792 2808
refl 2629
law 2810
subst 2788 208 371 2809 2811
subst 2632 2759 2634 2787 2812
subst 2632 2634 2628 2758 2813
subst 2631 2629 2628 2814 2811
+ 2626 371
+ 2640 17
+ 2817 2633
= 2818 1
+ 51 13
+ 64 2820
+ 5 17
+ 51 2822
+ 2640 2823
= 2824 1
+ 64 13
+ 51 2826
+ 2640 2822
+ 51 2828
= 2829 371
+ 2640 8
+ 2640 1
+ 5 2832
= 2831 2833
+ 1575 8
+ 1575 1
+ 5 2836
= 2835 2837
all 2838
spec 34 64 2388
spec 2839 1 2840
spec 2834 5 2841
refl 2827
law 2843
subst 2830 2826 2627 2842 2844
+ 2640 371
+ 51 2832
= 2846 2847
spec 2839 51 2840
spec 2848 13 2849
subst 2825 2827 2628 2845 2850
+ 5 371
+ 64 2852
+ 17 2633
+ 2640 2854
= 2855 2832
= 2854 1
+ 51 18
= 2858 371
spec 2655 1 2656
refl 2676
law 2861
subst 2859 8 13 2860 2862
+ 17 371
= 2864 2673
spec 2664 51 2665
spec 2865 1 2866
subst 2857 2676 2820 2863 2867
refl 2853
law 2869
subst 2856 2852 2820 2868 2870
+ 2817 1
+ 2640 25
= 2872 2873
+ 1575 5
+ 2875 1
= 2876 2835
all 2877
spec 23 64 2388
spec 2878 5 2879
spec 2874 371 2880
subst 2819 2853 2821 2871 2881
subst 2819 2821 2628 2851 2882
+ 2626 208
+ 2817 6
= 2885 2872
refl 2884
law 2887
subst 2886 208 371 2809 2888
+ 1 6
= 2624 2890
* 208 5
= 2623 1
* 371 5
* 2633 17
= 2895 1
+ 372 64
+ 2718 2640
= 2898 2697
refl 2897
law 2900
subst 2899 372 5 2724 2901
spec 2752 5 2755
subst 2896 2897 2650 2902 2903
subst 2896 2650 2626 2657 2904
= 2623 2615
refl 2892
law 2907
subst 2906 208 371 2809 2908
subst 2893 2894 2626 2905 2909
+ 2892 208
refl 2911
law 2912
subst 2891 2892 2626 2910 2913
subst 2625 2884 2816 2889 2914
subst 2625 2816 2628 2883 2915
subst 2625 2628 2629 2815 2916
subst 2618 208 127 2622 2917
* 1831 876
+ 2919 1115
= 184 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 2531
all 2925
all 2926
+ 1666 256
s 2928
* 2929 5
s 2930
= 254 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 142
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2927 2945
imp 2946 89
imp 2947 89
imp 386 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2924 2563
all 2957
all 2958
= 1723 2931
imp 2960 89
all 2961
imp 2962 89
+ 2936 1721
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 2959 2972
imp 2973 89
imp 2974 89
imp 386 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2594 2983
imp 2956 2984
all 2985
all 2986
imp 1447 2987
= 184 2011
imp 2989 89
all 2990
imp 2991 89
imp 2992 1845
all 2993
all 2994
s 2020
* 2996 5
s 2997
= 254 2998
imp 2999 89
all 3000
imp 3001 89
* 1 2998
+ 3003 142
= 17 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3002 3009
imp 3010 89
imp 3011 89
imp 2995 3012
imp 3013 89
imp 3014 89
imp 386 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 444 1850
imp 3024 89
all 3025
imp 3026 89
+ 1855 127
= 17 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3027 3033
imp 3034 89
imp 3035 89
imp 1905 3036
imp 3037 89
imp 3038 89
imp 386 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 2992 1888
all 3048
all 3049
= 1723 2998
imp 3051 89
all 3052
imp 3053 89
+ 3003 1721
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 3050 3063
imp 3064 89
imp 3065 89
imp 386 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3047 3074
imp 3023 3075
all 3076
all 3077
imp 1369 89
= 1653 142
imp 3080 89
all 3081
imp 3082 89
imp 1658 2619
imp 621 3084
all 3085
imp 3086 89
imp 3083 3087
imp 3088 89
= 1653 255
imp 3090 89
all 3091
imp 3092 89
= 1 255
imp 1658 3094
imp 476 3095
all 3096
imp 3097 89
imp 3093 3098
imp 3099 89
= 1311 142
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
* 1831 391
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 2531
all 3111
all 3112
* 876 255
s 3114
* 3115 5
s 3116
= 254 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 142
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3113 3131
imp 3132 89
imp 3133 89
imp 386 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 2597 1054
imp 3143 89
imp 3144 89
imp 386 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3110 2563
all 3154
all 3155
= 1723 3117
imp 3157 89
all 3158
imp 3159 89
+ 3122 1721
= 17 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3167 89
imp 3168 89
imp 3156 3169
imp 3170 89
imp 3171 89
imp 386 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3153 3180
imp 3142 3181
all 3182
all 3183
= 7 472
imp 3185 89
all 3186
imp 3187 89
* 2517 843
+ 3189 1115
= 184 3190
imp 3191 89
all 3192
imp 3193 89
v n13
* 3195 2517
= 59 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 401
all 3201
imp 3202 421
imp 3202 89
imp 3204 435
imp 3205 89
imp 3203 3206
imp 3207 89
imp 322 3208
imp 3194 3209
all 3210
all 3211
* 1671 472
+ 3213 256
s 3214
* 3215 5
s 3216
= 254 3217
imp 3218 89
all 3219
imp 3220 89
* 1 3217
+ 3222 142
= 17 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 3221 3228
imp 3229 89
imp 3230 89
imp 3212 3231
imp 3232 89
imp 3233 89
imp 386 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 59 2517
imp 3243 89
all 3244
imp 3245 89
imp 3246 401
all 3247
imp 3248 421
imp 3248 89
imp 3250 435
imp 3251 89
imp 3249 3252
imp 3253 89
imp 322 3254
imp 1938 3255
all 3256
all 3257
imp 3258 2062
imp 3259 89
imp 3260 89
imp 386 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3194 3255
all 3270
all 3271
= 1723 3217
imp 3273 89
all 3274
imp 3275 89
+ 3222 1721
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3272 3285
imp 3286 89
imp 3287 89
imp 386 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3269 3296
imp 3242 3297
all 3298
all 3299
imp 3188 3300
all 3301
imp 3184 3302
imp 3105 3303
imp 3100 3304
= 1653 472
imp 3306 89
all 3307
imp 3308 89
= 1 472
imp 1658 3310
imp 395 3311
all 3312
imp 3313 89
imp 3309 3314
imp 3315 89
* 472 1
= 3317 17
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
* 2517 391
= 184 3323
imp 3324 89
all 3325
imp 3326 89
* 3195 876
= 59 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 401
all 3333
imp 3334 421
imp 3334 89
imp 3336 435
imp 3337 89
imp 3335 3338
imp 3339 89
imp 322 3340
imp 3327 3341
all 3342
all 3343
* 1671 255
s 3345
* 3346 5
s 3347
= 254 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 142
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
imp 3361 89
imp 3344 3362
imp 3363 89
imp 3364 89
imp 386 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3327 1035
all 3374
all 3375
= 1723 3348
imp 3377 89
all 3378
imp 3379 89
+ 3353 1721
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
imp 3388 89
imp 3376 3389
imp 3390 89
imp 3391 89
imp 386 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 1065 3400
imp 3373 3401
all 3402
all 3403
= 7 391
imp 3405 89
all 3406
imp 3407 89
* 3195 843
+ 3409 1115
= 184 3410
imp 3411 89
all 3412
imp 3413 89
v n14
* 3415 1671
= 59 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 401
all 3421
imp 3422 421
imp 3422 89
imp 3424 435
imp 3425 89
imp 3423 3426
imp 3427 89
imp 322 3428
imp 3414 3429
all 3430
all 3431
* 1831 472
+ 3433 256
s 3434
* 3435 5
s 3436
= 254 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 142
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
imp 3450 89
imp 3432 3451
imp 3452 89
imp 3453 89
imp 386 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3414 1888
all 3463
all 3464
= 1723 3437
imp 3466 89
all 3467
imp 3468 89
+ 3442 1721
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 3465 3478
imp 3479 89
imp 3480 89
imp 386 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 2073 3489
imp 3462 3490
all 3491
all 3492
imp 3408 3493
all 3494
imp 3404 3495
imp 3322 3496
imp 3316 3497
all 3498
spec 2111 127 2388
spec 3499 17 3500
spec 3305 5 3501
mp 3089 3502 2388
mp 3079 3503 2388
mp 3078 3504 2388
spec 2988 1 3505
= 208 127
imp 2789 201
spec 125 208 2388
spec 3508 127 3509
mp 3507 3510 2622
mp 1406 3506 3511
subst 2612 2613 2614 2918 3512
mp 2516 2388 3513
intro 3514
gen 3515
mp 2409 2448 3516
intro 3517
dne 3518
intro 3519
gen 3520
mp 2182 2406 3521
intro 3522
intro 3523
gen 3524
gen 3525
intro 3526
= 405 142
imp 3528 89
all 3529
imp 3530 89
+ 2011 2567
= 184 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 1845
all 3537
all 3538
+ 2020 1123
s 3540
* 3541 5
s 3542
= 254 3543
imp 3544 89
all 3545
imp 3546 89
* 1 3543
+ 3548 142
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
imp 3556 89
imp 3539 3557
imp 3558 89
imp 3559 89
imp 386 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3536 1888
all 3569
all 3570
= 1723 3543
imp 3572 89
all 3573
imp 3574 89
+ 3548 1721
= 17 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 3575 3581
imp 3582 89
imp 3583 89
imp 3571 3584
imp 3585 89
imp 3586 89
imp 386 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 2073 3595
imp 3568 3596
all 3597
all 3598
imp 3531 3599
imp 2105 3600
all 3601
+ 1666 51
= 184 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 1685
all 3608
all 3609
+ 1689 51
s 3611
* 3612 5
s 3613
= 254 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 142
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3627 89
imp 3610 3628
imp 3629 89
imp 3630 89
imp 386 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3607 1035
all 3640
all 3641
= 1723 3614
imp 3643 89
all 3644
imp 3645 89
+ 3619 1721
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3646 3652
imp 3653 89
imp 3654 89
imp 3642 3655
imp 3656 89
imp 3657 89
imp 386 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 1150 3666
imp 3639 3667
all 3668
all 3669
imp 723 3670
ind 2105
imp 1022 1845
all 3673
all 3674
imp 3675 1097
imp 3676 89
imp 3677 89
imp 386 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 1891 2320
imp 3687 89
imp 3688 89
imp 386 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 2073 3697
imp 3686 3698
all 3699
all 3700
+ 70 51
s 163
= 3703 1
+ 51 2615
+ 163 51
= 1 3706
= 3706 1
+ 2615 51
* 5 127
+ 3710 1
+ 1 3710
= 3711 3712
spec 15 2615 2388
spec 3713 51 3714
= 3706 2790
* 1 127
= 523 3717
spec 66 17 2388
spec 3718 1 3719
refl 3702
law 3721
subst 3716 70 2615 3720 3722
subst 3708 3709 3705 3715 3723
subst 3707 3702 3705 3724 3722
s 2615
+ 3710 51
= 1 3727
= 3727 1
+ 2615 0
s 3730
+ 3710 0
s 3732
= 3733 208
add0 2615
law 3735
refl 3731
law 3737
subst 3734 3730 2615 3736 3738
addS 2615 0
law 3740
subst 3729 3731 3726 3739 3741
refl 3709
law 3743
subst 3728 3709 3726 3742 3744
= 3703 208
refl 651
law 3747
subst 3746 70 2615 3720 3748
subst 3704 3726 3709 3745 3749
subst 3704 3709 3705 3715 3750
subst 3704 3705 3702 3725 3751
* 1671 391
= 184 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 1845
all 3758
all 3759
* 843 255
s 3761
* 3762 5
s 3763
= 254 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 142
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3760 3778
imp 3779 89
imp 3780 89
imp 386 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3757 1888
all 3790
all 3791
= 1723 3764
imp 3793 89
all 3794
imp 3795 89
+ 3769 1721
= 17 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 3804 89
imp 3792 3805
imp 3806 89
imp 3807 89
imp 386 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 1902 3816
imp 3789 3817
all 3818
all 3819
s 3753
= 184 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 1845
all 3826
all 3827
s 3762
* 3829 5
s 3830
= 254 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 142
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 3844 89
imp 3828 3845
imp 3846 89
imp 3847 89
imp 386 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 1119 1888
all 3857
all 3858
imp 3859 1139
imp 3860 89
imp 3861 89
imp 386 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3825 1888
all 3871
all 3872
= 1723 3831
imp 3874 89
all 3875
imp 3876 89
+ 3836 1721
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3885 89
imp 3873 3886
imp 3887 89
imp 3888 89
imp 386 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3870 3897
imp 3856 3898
all 3899
all 3900
imp 3820 3901
imp 3079 3902
imp 3089 3903
= 1311 17
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
* 2517 876
= 59 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 401
all 3915
imp 3916 421
imp 3916 89
imp 3918 435
imp 3919 89
imp 3917 3920
imp 3921 89
imp 322 3922
imp 3110 3923
all 3924
all 3925
imp 3926 3131
imp 3927 89
imp 3928 89
imp 386 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3110 1035
all 3938
all 3939
imp 3940 3169
imp 3941 89
imp 3942 89
imp 386 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 1065 3951
imp 3937 3952
all 3953
all 3954
s 3106
= 184 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 3923
all 3961
all 3962
s 3115
* 3964 5
s 3965
= 254 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 142
= 17 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
imp 3979 89
imp 3963 3980
imp 3981 89
imp 3982 89
imp 386 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3960 1035
all 3992
all 3993
= 1723 3966
imp 3995 89
all 3996
imp 3997 89
+ 3971 1721
= 17 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
imp 3998 4004
imp 4005 89
imp 4006 89
imp 3994 4007
imp 4008 89
imp 4009 89
imp 386 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 1150 4018
imp 3991 4019
all 4020
all 4021
imp 3955 4022
imp 3909 4023
imp 3100 4024
all 4025
spec 1823 17 2388
spec 4026 5 4027
spec 3904 1 4028
mp 1664 4029 2388
mp 1665 4030 2388
mp 1751 4031 2388
subst 3701 651 3702 3752 4032
intro 4033
mp 3671 3672 4034
s 2613
s 208
+ 163 4037
+ 161 6
s 4039
= 4040 1
+ 51 3712
+ 51 4042
+ 161 404
= 1 4044
= 4044 1
+ 51 371
+ 3710 4047
+ 51 2633
+ 1570 4049
= 4050 1
+ 3710 371
+ 51 4052
+ 1570 2633
+ 51 4054
= 4055 371
= 4054 1
+ 51 3711
+ 1570 5
+ 51 4059
= 4060 371
+ 1570 1
+ 1 1570
= 4062 4063
spec 15 3710 2388
spec 4064 1 4065
refl 4058
law 4067
subst 4061 3711 3712 4066 4068
+ 1570 371
+ 51 4062
= 4070 4071
* 127 255
+ 4073 8
+ 4073 1
+ 5 4075
= 4074 4076
all 4077
spec 34 3710 2388
spec 4078 51 4079
spec 4072 1 4080
subst 4057 4058 4042 4069 4081
refl 4053
law 4083
subst 4056 4052 4042 4082 4084
spec 4072 371 4080
subst 4051 4053 4043 4085 4086
+ 3710 4037
+ 1570 404
= 4089 4062
= 404 1
+ 371 51
+ 2633 51
= 4093 1
+ 51 2790
+ 51 2763
= 4096 371
refl 4095
law 4098
subst 4097 2790 371 2792 4099
spec 2678 1 2679
spec 2677 51 4101
subst 4094 4095 4047 4100 4102
s 371
= 1 4093
+ 371 0
s 4106
+ 2633 0
s 4108
= 4109 208
add0 371
law 4111
refl 4107
law 4113
subst 4110 4106 371 4112 4114
addS 371 0
law 4116
subst 4094 4107 4104 4115 4117
refl 4092
law 4119
subst 4105 4092 4104 4118 4120
= 404 208
refl 4037
law 4123
subst 4122 208 371 2809 4124
subst 4091 4104 4092 4121 4125
subst 4091 4092 4047 4103 4126
refl 4088
law 4128
subst 4090 4037 4047 4127 4129
+ 1 404
= 4044 4131
* 1 142
= 1344 4133
spec 66 127 2388
spec 4134 5 4135
refl 4038
law 4137
subst 4132 163 3710 4136 4138
subst 4046 4088 4048 4130 4139
subst 4046 4048 4043 4087 4140
subst 4045 4038 4043 4141 4138
+ 4042 51
+ 5 1570
+ 51 4144
+ 4145 51
= 4146 1
+ 3712 51
+ 51 4148
+ 4144 51
+ 51 4150
= 4151 371
= 4150 1
+ 51 3710
+ 1 4154
= 2852 2676
spec 34 1 2388
spec 33 51 4157
spec 4156 3710 4158
+ 1 3727
+ 1570 51
+ 5 4161
= 4162 8
spec 4064 51 4065
refl 4160
law 4165
subst 4163 3727 4154 4164 4166
+ 4144 1
+ 5 4062
= 4168 4169
spec 23 1 2388
spec 22 3710 4171
spec 4170 51 4172
subst 4153 4160 4155 4167 4173
subst 4153 4155 4042 4159 4174
refl 4149
law 4176
subst 4152 4148 4042 4175 4177
+ 4145 1
+ 51 4168
= 4179 4180
spec 2678 3712 2679
spec 4181 51 4182
subst 4147 4149 4043 4178 4183
s 4042
= 1 4146
+ 4042 0
s 4187
+ 4145 0
s 4189
= 4190 208
add0 4042
law 4192
refl 4188
law 4194
subst 4191 4187 4042 4193 4195
addS 4042 0
law 4197
subst 4147 4188 4185 4196 4198
refl 4143
law 4200
subst 4186 4143 4185 4199 4201
= 4040 208
= 4039 1
+ 3710 208
+ 1570 6
= 4206 4062
refl 4205
law 4208
subst 4207 208 371 2809 4209
= 4039 2890
refl 2613
law 4212
subst 4211 163 3710 4136 4213
subst 4204 4205 4052 4210 4214
subst 4204 4052 4042 4082 4215
refl 4036
law 4217
subst 4203 2613 4042 4216 4218
subst 4041 4185 4143 4202 4219
subst 4041 4143 4043 4184 4220
subst 4041 4043 4038 4142 4221
* 255 127
+ 4223 183
= 59 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 400
imp 621 4229
all 4230
* 472 142
+ 4232 276
= 59 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 400
imp 476 4238
all 4239
+ 2919 1934
= 184 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 2531
all 4246
all 4247
+ 1666 942
s 4249
* 4250 5
s 4251
= 254 4252
imp 4253 89
all 4254
imp 4255 89
* 1 4252
+ 4257 142
= 17 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
imp 4265 89
imp 4248 4266
imp 4267 89
imp 4268 89
imp 386 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4245 2563
all 4278
all 4279
= 1723 4252
imp 4281 89
all 4282
imp 4283 89
+ 4257 1721
= 17 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 4280 4293
imp 4294 89
imp 4295 89
imp 386 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 3153 4304
imp 4277 4305
all 4306
all 4307
s 4241
= 184 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 2531
all 4314
all 4315
s 4250
* 4317 5
s 4318
= 254 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 142
= 17 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4332 89
imp 4316 4333
imp 4334 89
imp 4335 89
imp 386 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4313 2563
all 4345
all 4346
= 1723 4319
imp 4348 89
all 4349
imp 4350 89
+ 4324 1721
= 17 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
imp 4351 4357
imp 4358 89
imp 4359 89
imp 4347 4360
imp 4361 89
imp 4362 89
imp 386 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 3153 4371
imp 4344 4372
all 4373
all 4374
imp 4308 4375
imp 4240 4376
imp 1830 3209
all 4378
all 4379
imp 4380 1864
imp 4381 89
imp 4382 89
imp 386 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 1022 3255
all 4392
all 4393
imp 4394 1054
imp 4395 89
imp 4396 89
imp 386 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 1830 3255
all 4406
all 4407
imp 4408 1918
imp 4409 89
imp 4410 89
imp 386 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4405 4419
imp 4391 4420
all 4421
all 4422
imp 1938 3209
all 4424
all 4425
imp 4426 1958
imp 4427 89
imp 4428 89
imp 386 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 3258 1985
imp 4438 89
imp 4439 89
imp 386 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4405 4448
imp 4437 4449
all 4450
all 4451
imp 4423 4452
imp 403 4453
all 4454
imp 1830 3429
all 4456
all 4457
imp 4458 1864
imp 4459 89
imp 4460 89
imp 386 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 1930
all 4470
all 4471
imp 1938 3429
all 4473
all 4474
imp 4475 1958
imp 4476 89
imp 4477 89
imp 386 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 1997
all 4487
all 4488
imp 4472 4489
imp 916 4490
all 4491
all 4492
spec 2005 127 2388
spec 4493 17 4494
spec 4455 2613 4495
spec 4377 6 4496
= 1311 4224
imp 4498 89
all 4499
imp 4500 89
+ 406 1
= 4502 183
imp 4503 89
all 4504
imp 4505 89
spec 196 6 2388
+ 255 1
= 4508 183
imp 4509 89
all 4510
imp 4511 89
= 4502 255
imp 4513 89
all 4514
imp 4515 89
= 984 472
imp 4517 89
all 4518
imp 4519 89
+ 472 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
= 984 5
imp 4526 89
all 4527
imp 4528 89
imp 4525 4529
imp 4520 4530
+ 950 1
= 4532 17
imp 4533 89
all 4534
imp 4535 89
= 4532 5
imp 4537 89
all 4538
imp 4539 89
imp 123 4540
imp 4536 4541
all 4542
spec 140 404 2388
spec 4543 142 4544
spec 4531 6 4545
mp 4516 4546 2388
= 6 0
imp 4548 89
= 1311 183
imp 4550 89
all 4551
imp 4552 89
= 3317 5
imp 4554 89
all 4555
imp 4556 89
imp 207 4525
imp 4557 4558
spec 2009 142 2388
spec 4559 6 4560
= 1311 4223
imp 4562 89
all 4563
imp 4564 89
= 3317 4232
imp 4566 89
all 4567
imp 4568 89
+ 4232 5
= 3317 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 4557
imp 4569 4575
* 391 1
= 4577 17
imp 4578 89
all 4579
imp 4580 89
= 4577 18
imp 4582 89
all 4583
imp 4584 89
= 4577 5
imp 4586 89
all 4587
imp 4588 89
imp 4585 4589
imp 4581 4590
all 4591
spec 1290 142 2388
spec 4592 161 4593
spec 4576 6 4594
= 161 161
spec 4563 17 2388
refl 161
law 4598
mp 4596 4597 4599
intro 4600
mp 4565 4595 4601
mp 4501 4602 2388
mp 4553 4561 4603
nz 5
law 4605
mp 4549 4604 4606
mp 4512 4547 4607
mp 4506 4507 4608
intro 4609
mp 3097 2388 2388
intro 4611
intro 4612
mp 3099 2388 4613
intro 4614
dne 4615
spec 3096 1 4616
mp 621 4617 2388
mp 1658 4618 2388
subst 4237 1 142 4619 2388
mp 4501 4610 4620
intro 4621
dne 4622
intro 4623
intro 4624
gen 4625
mp 4231 4497 4626
= 7 404
imp 4628 89
all 4629
imp 4630 89
= 184 406
imp 4632 89
all 4633
imp 4634 89
= 4502 5
imp 4636 89
all 4637
imp 4638 89
imp 4639 201
imp 4635 4640
= 444 17
imp 4642 89
all 4643
imp 4644 89
= 444 5
imp 4646 89
all 4647
imp 4648 89
imp 123 4649
imp 4645 4650
all 4651
spec 140 208 2388
spec 4652 4037 4653
spec 4641 127 4654
spec 190 1 2388
spec 189 208 4656
spec 117 1 2388
mp 117 4657 4658
mp 4631 4655 4659
mp 3531 4660 2388
mp 1406 2388 4661
mp 2104 4627 4662
subst 2612 4036 4038 4222 4663
intro 4664
intro 4665
gen 4666
mp 3602 4035 4667
intro 4668
intro 4669
intro 4670
gen 4671
gen 4672
gen 4673
mp 2112 3527 4674
intro 4675
+ 163 1
= 4677 17
imp 4678 89
all 4679
imp 4680 89
= 128 163
imp 4682 89
all 4683
imp 4684 89
= 143 161
imp 4686 89
all 4687
imp 4688 89
= 162 5
imp 4690 89
all 4691
imp 4692 89
imp 4693 789
imp 4689 4694
= 4508 17
imp 4696 89
all 4697
imp 4698 89
= 4508 5
imp 4700 89
all 4701
imp 4702 89
imp 123 4703
imp 4699 4704
all 4705
spec 140 17 2388
spec 4706 70 4707
spec 4695 5 4708
= 143 1342
imp 4710 89
all 4711
imp 4712 89
imp 514 4713
spec 544 17 2388
spec 4714 1 4715
imp 2413 514
imp 112 4717
spec 225 0 2388
spec 4718 1 4719
spec 112 1 2388
mp 112 4720 4721
refl 0
law 4723
subst 206 0 1 2388 4724
mp 206 2388 4725
intro 4726
mp 2413 4722 4727
mp 514 4716 4728
mp 4685 4709 4729
= 163 1
imp 4731 4693
spec 125 70 2388
spec 4732 5 4733
mp 1164 4734 2388
mp 4681 4730 4735
intro 4736
mul0 17
law 4738
= 163 523
refl 70
law 4741
subst 4740 1 0 2388 4742
subst 4731 2337 0 4739 4743
= 1 163
subst 4745 70 5 2388 4742
subst 1454 70 0 4744 4746
mp 1241 2388 4747
intro 4748
mp 207 4737 4749
mp 132 2388 4750
intro 4751
gen 4752
mp 1166 2388 4753
intro 4754
dne 4755
intro 4756
intro 4757
gen 4758
gen 4759
mp 2010 4676 4760
intro 4761
= 184 876
imp 4763 89
all 4764
imp 4765 89
imp 4766 2531
all 4767
all 4768
* 1115 5
s 4770
= 444 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 127
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4784 89
imp 4769 4785
imp 4786 89
imp 4787 89
imp 386 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 836 3209
all 4799
all 4800
imp 4801 927
imp 4802 89
imp 4803 89
imp 386 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
* 255 142
spec 1017 4816 2388
spec 4815 127 4817
+ 255 142
s 4819
+ 4820 1
= 4821 2569
imp 4822 89
all 4823
imp 4824 89
+ 2574 4819
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 2566 4834
imp 4835 89
imp 4836 89
imp 386 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4766 2563
all 4846
all 4847
+ 127 142
s 4849
+ 4850 1
= 4851 4771
imp 4852 89
all 4853
imp 4854 89
+ 4776 4849
= 17 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4855 4861
imp 4862 89
imp 4863 89
imp 4848 4864
imp 4865 89
imp 4866 89
imp 386 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 476 400
imp 395 4876
all 4877
imp 4878 89
s 1671
= 184 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 3255
all 4885
all 4886
s 1934
* 4888 5
s 4889
= 444 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 127
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
imp 4903 89
imp 4887 4904
imp 4905 89
imp 4906 89
imp 386 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
= 2822 42
* 843 391
= 59 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 4876
all 4922
imp 4923 89
= 17 208
imp 4923 4925
imp 4924 1454
imp 4927 89
imp 4926 4928
imp 2550 2531
all 4930
all 4931
+ 256 1
= 4933 2569
imp 4934 89
all 4935
imp 4936 89
+ 2574 255
= 17 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4937 4943
imp 4944 89
imp 4945 89
imp 4932 4946
imp 4947 89
imp 4948 89
imp 386 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
= 184 1671
imp 4958 89
all 4959
imp 4960 89
imp 4961 3209
all 4962
all 4963
* 1934 5
s 4965
= 254 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 142
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
imp 4979 89
imp 4964 4980
imp 4981 89
imp 4982 89
imp 386 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4884 3209
all 4992
all 4993
imp 4994 4904
imp 4995 89
imp 4996 89
imp 386 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 395 400
imp 2192 5006
all 5007
imp 5008 1151
imp 5008 89
imp 5010 1153
imp 5011 89
imp 5009 5012
imp 5013 89
imp 5005 5014
imp 4991 5015
= 184 1831
imp 5017 89
all 5018
imp 5019 89
* 3415 3195
= 59 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 401
all 5026
imp 5027 421
imp 5027 89
imp 5029 435
imp 5030 89
imp 5028 5031
imp 5032 89
imp 322 5033
imp 5020 5034
all 5035
all 5036
* 2546 5
s 5038
= 254 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 142
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
imp 5052 89
imp 5037 5053
imp 5054 89
imp 5055 89
imp 386 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
s 1831
= 184 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 5034
all 5070
all 5071
s 2546
* 5073 5
s 5074
= 444 5075
imp 5076 89
all 5077
imp 5078 89
* 1 5075
+ 5080 127
= 17 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5079 5086
imp 5087 89
imp 5088 89
imp 5072 5089
imp 5090 89
imp 5091 89
imp 386 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 914 400
imp 1676 5101
all 5102
imp 5103 1151
imp 5103 89
imp 5105 1153
imp 5106 89
imp 5104 5107
imp 5108 89
imp 5100 5109
imp 5064 5110
all 5111
v n15
* 5113 3415
= 59 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 401
all 5119
imp 5120 421
imp 5120 89
imp 5122 435
imp 5123 89
imp 5121 5124
imp 5125 89
imp 322 5126
imp 1022 5127
all 5128
all 5129
imp 5130 1097
imp 5131 89
imp 5132 89
imp 386 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 1119 5127
all 5142
all 5143
imp 5144 1139
imp 5145 89
imp 5146 89
imp 386 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 1836 1066
all 5156
imp 5157 1151
imp 5157 89
imp 5159 1153
imp 5160 89
imp 5158 5161
imp 5162 89
imp 5155 5163
imp 5141 5164
all 5165
all 5166
* 472 255
spec 1162 5168 2388
spec 5167 142 5169
spec 5112 1 5170
spec 5016 17 5171
mp 4796 5172 2388
mp 4957 5173 2388
mp 4927 2388 2388
intro 5175
intro 5176
mp 4929 5174 5177
intro 5178
dne 5179
* 391 472
= 3317 5181
imp 5182 89
all 5183
imp 5184 89
= 4577 4917
imp 5186 89
all 5187
imp 5188 89
imp 2192 1177
all 5190
imp 914 1177
all 5192
imp 5191 5193
imp 5189 5194
* 843 1
= 5196 17
imp 5197 89
all 5198
imp 5199 89
imp 1026 1177
all 5201
imp 1179 5202
imp 5200 5203
all 5204
spec 1185 255 2388
spec 5205 5168 5206
spec 5195 142 5207
* 255 472
= 5209 5168
spec 5183 472 2388
= 1 5181
* 1 391
= 4577 5213
spec 66 472 2388
spec 5214 255 5215
refl 5168
law 5217
subst 5212 5168 5209 5216 5218
mp 5210 5211 5219
intro 5220
mp 5185 5208 5221
mp 4923 5222 2388
mp 4878 2388 5223
intro 5224
mp 4924 5180 5225
subst 1222 17 1 5226 2444
refl 13
law 5228
subst 4916 1 17 5227 5229
imp 4961 3255
all 5231
all 5232
= 444 4966
imp 5234 89
all 5235
imp 5236 89
+ 4971 127
= 17 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5237 5243
imp 5244 89
imp 5245 89
imp 5233 5246
imp 5247 89
imp 5248 89
imp 386 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 914 5006
all 5258
imp 5259 89
imp 5260 4915
imp 5257 5261
= 59 3195
imp 5263 89
all 5264
imp 5265 89
imp 5266 401
all 5267
imp 5268 421
imp 5268 89
imp 5270 435
imp 5271 89
imp 5269 5272
imp 5273 89
imp 322 5274
imp 836 5275
all 5276
all 5277
imp 5278 927
imp 5279 89
imp 5280 89
imp 386 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 946 5275
all 5290
all 5291
imp 5292 966
imp 5293 89
imp 5294 89
imp 386 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 1030 5303
imp 5289 5304
all 5305
spec 981 255 2388
spec 5306 142 5307
spec 5262 13 5308
mp 4875 5309 2388
mp 4879 5310 2388
subst 4915 13 18 5230 5311
mp 4845 2388 5312
intro 5313
s 13
s 2822
= 5316 42
mp 4926 2388 2388
intro 5318
intro 5319
mp 4929 5174 5320
intro 5321
dne 5322
imp 914 4876
all 5324
imp 5325 4879
imp 5326 89
imp 4923 5327
imp 5327 4923
imp 5329 89
imp 5328 5330
imp 5193 89
imp 5202 5332
imp 5333 89
imp 5191 5334
imp 5334 5191
imp 5336 89
imp 5335 5337
imp 5338 89
* 1671 127
= 59 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 1177
all 5345
imp 1879 1177
all 5347
imp 5348 1641
imp 5349 89
imp 5346 5350
imp 5350 5346
imp 5352 89
imp 5351 5353
imp 5354 89
all 5355
spec 1650 472 2388
spec 5356 255 5357
spec 5339 142 5358
mp 5329 2388 2388
intro 5360
intro 5361
mp 5331 5359 5362
intro 5363
dne 5364
mp 5325 2388 2388
mp 4878 5366 2388
intro 5367
mp 5327 5365 5368
mp 4923 5323 5369
subst 1222 17 208 5370 2444
= 5316 1
+ 208 5
+ 6 17
= 1 5374
= 5374 1
+ 371 5
spec 2677 5 4101
= 5374 42
refl 5373
law 5380
subst 5379 208 371 2809 5381
subst 5376 5377 2820 5378 5382
subst 5375 5373 2820 5383 5381
+ 13 51
+ 2822 51
= 5386 1
+ 1 2633
spec 4156 5 4158
+ 1 2763
+ 5 2765
= 5391 8
refl 5390
law 5393
subst 5392 2763 2633 2764 5394
+ 2822 1
= 5396 31
spec 22 5 4171
spec 5397 51 5398
subst 5387 5390 5388 5395 5399
subst 5387 5388 2820 5389 5400
= 1 5386
+ 13 0
s 5403
+ 2822 0
s 5405
= 5406 208
add0 13
law 5408
refl 5404
law 5410
subst 5407 5403 13 5409 5411
addS 13 0
law 5413
subst 5387 5404 5315 5412 5414
refl 5385
law 5416
subst 5402 5385 5315 5415 5417
subst 5372 5385 2820 5401 5418
subst 5372 2820 5373 5384 5419
subst 5317 208 17 5371 5420
= 984 4890
imp 5422 89
all 5423
imp 5424 89
+ 4895 276
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 4887 5434
imp 5435 89
imp 5436 89
imp 386 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5259 5445
imp 5257 5446
imp 5292 997
imp 5448 89
imp 5449 89
imp 386 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 1028 5458
imp 5289 5459
all 5460
spec 1012 255 2388
spec 5461 142 5462
spec 5447 13 5463
mp 4875 5464 2388
mp 4878 5465 2388
subst 4915 5315 18 5421 5466
mp 4845 2388 5467
intro 5468
mp 4879 5314 5469
intro 5470
dne 5471
intro 5472
imp 1830 2563
all 5474
all 5475
imp 5476 1864
imp 5477 89
imp 5478 89
imp 386 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 4766 3255
all 5488
all 5489
imp 5490 4785
imp 5491 89
imp 5492 89
imp 386 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
= 1723 4966
imp 5502 89
all 5503
imp 5504 89
+ 4971 1721
= 17 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5505 5511
imp 5512 89
imp 5513 89
imp 5233 5514
imp 5515 89
imp 5516 89
imp 386 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5501 5525
imp 4991 5526
imp 4961 5275
all 5528
all 5529
imp 5530 5246
imp 5531 89
imp 5532 89
imp 386 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5020 5275
all 5542
all 5543
= 1723 5039
imp 5545 89
all 5546
imp 5547 89
+ 5044 1721
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 89
imp 5544 5557
imp 5558 89
imp 5559 89
imp 386 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5541 5568
imp 5064 5569
all 5570
spec 5571 1 2388
spec 5527 5 5572
mp 4796 5573 2388
mp 5487 5574 2388
mp 4875 5473 5575
mp 4845 2388 5576
intro 5577
gen 5578
mp 4798 4818 5579
intro 5580
dne 5581
intro 5582
intro 5583
gen 5584
gen 5585
intro 5586
intro 5587
gen 5588
gen 5589
gen 5590
gen 5591
mp 2006 4762 5592
intro 5593
= 444 2998
imp 5595 89
all 5596
imp 5597 89
+ 3003 127
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 2995 5607
imp 5608 89
imp 5609 89
imp 386 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 836 2531
all 5621
all 5622
imp 5623 927
imp 5624 89
imp 5625 89
imp 386 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
spec 1017 1438 2388
spec 5637 161 5638
s 2011
= 184 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 1888
all 5645
all 5646
s 2996
* 5648 5
s 5649
= 4821 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 4819
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5647 5664
imp 5665 89
imp 5666 89
imp 386 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 4848 4785
imp 5676 89
imp 5677 89
imp 386 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 836 3255
all 5689
all 5690
imp 5691 927
imp 5692 89
imp 5693 89
imp 386 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
spec 1017 142 2388
spec 5705 127 5706
s 2919
= 184 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 2563
all 5713
all 5714
+ 472 255
s 5716
+ 5717 1
s 1752
* 5719 5
s 5720
= 5718 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 5716
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5734 89
imp 5715 5735
imp 5736 89
imp 5737 89
imp 386 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
= 184 2919
imp 5747 89
all 5748
imp 5749 89
imp 5750 2563
all 5751
all 5752
* 1752 5
s 5754
= 1723 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 1721
= 17 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
imp 5768 89
imp 5753 5769
imp 5770 89
imp 5771 89
imp 386 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
* 2517 1671
s 5781
= 184 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 3255
all 5787
all 5788
s 5640
* 5790 5
s 5791
= 444 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 127
= 17 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
imp 5805 89
imp 5789 5806
imp 5807 89
imp 5808 89
imp 386 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
+ 127 17
+ 1 127
= 18 5819
= 59 2020
imp 5821 89
all 5822
imp 5823 89
imp 5824 400
imp 4921 5825
all 5826
imp 5827 89
= 127 6
imp 5827 5829
imp 5828 1453
imp 5831 89
imp 5830 5832
imp 5712 2531
all 5834
all 5835
+ 942 1
= 5837 5721
imp 5838 89
all 5839
imp 5840 89
+ 5726 472
= 17 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5841 5847
imp 5848 89
imp 5849 89
imp 5836 5850
imp 5851 89
imp 5852 89
imp 386 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5750 2531
all 5862
all 5863
= 254 5755
imp 5865 89
all 5866
imp 5867 89
+ 5760 142
= 17 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5876 89
imp 5864 5877
imp 5878 89
imp 5879 89
imp 386 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
= 184 5781
imp 5889 89
all 5890
imp 5891 89
imp 5892 3209
all 5893
all 5894
* 5640 5
s 5896
= 4933 5897
imp 5898 89
all 5899
imp 5900 89
* 1 5897
+ 5902 255
= 17 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5901 5908
imp 5909 89
imp 5910 89
imp 5895 5911
imp 5912 89
imp 5913 89
imp 386 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5786 3209
all 5923
all 5924
imp 5925 5806
imp 5926 89
imp 5927 89
imp 386 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
= 59 1666
imp 5937 89
all 5938
imp 5939 89
imp 5940 400
imp 2192 5941
all 5942
= 1 183
imp 5943 5944
imp 5943 89
imp 5946 1242
imp 5947 89
imp 5945 5948
imp 5949 89
imp 5936 5950
imp 5922 5951
* 3195 1831
= 184 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 5034
all 5958
all 5959
* 5708 5
s 5961
= 254 5962
imp 5963 89
all 5964
imp 5965 89
* 1 5962
+ 5967 142
= 17 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5966 5973
imp 5974 89
imp 5975 89
imp 5960 5976
imp 5977 89
imp 5978 89
imp 386 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
s 5953
= 184 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 5034
all 5993
all 5994
s 5708
* 5996 5
s 5997
= 444 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 127
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
imp 6011 89
imp 5995 6012
imp 6013 89
imp 6014 89
imp 386 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
= 59 2011
imp 6024 89
all 6025
imp 6026 89
imp 6027 400
imp 1676 6028
all 6029
imp 6030 1151
imp 6030 89
imp 6032 1153
imp 6033 89
imp 6031 6034
imp 6035 89
imp 6023 6036
imp 5987 6037
all 6038
spec 5167 4232 5169
spec 6039 5 6040
spec 5952 127 6041
mp 5888 6042 2388
mp 5861 6043 2388
mp 5831 2388 2388
intro 6045
intro 6046
mp 5833 6044 6047
intro 6048
dne 6049
= 4577 1689
imp 6051 89
all 6052
imp 6053 89
= 472 51
= 51 472
= 1653 391
imp 6057 89
all 6058
imp 6059 89
= 51 1
imp 6061 89
imp 2424 6062
spec 204 51 2388
spec 6063 472 6064
= 1 391
imp 1658 6066
imp 914 6067
all 6068
imp 6069 89
imp 6060 6070
mp 6060 2388 2388
intro 6072
intro 6073
mp 6071 2388 6074
intro 6075
dne 6076
mp 6060 6065 6077
refl 472
law 6079
subst 6066 472 51 2388 6080
mp 6056 6078 6081
intro 6082
= 4577 391
imp 6084 89
all 6085
imp 6086 89
imp 914 5825
= 4577 5181
imp 6089 89
all 6090
imp 6091 89
= 5196 4917
imp 6093 89
all 6094
imp 6095 89
imp 5191 5202
imp 6096 6097
* 876 1
= 6099 17
imp 6100 89
all 6101
imp 6102 89
imp 1179 5348
imp 6103 6104
all 6105
spec 1185 472 2388
spec 6106 5168 6107
spec 6098 4232 6108
= 5168 5168
spec 6090 255 2388
mp 6110 6111 5218
intro 6112
mp 6092 6109 6113
mp 5827 6114 2388
spec 6088 472 6115
spec 92 472 2388
mp 6087 6116 6117
mp 6054 6118 2388
mp 6055 6083 6119
intro 6120
= 4232 4232
spec 6052 142 2388
refl 4232
law 6124
mp 6122 6123 6125
intro 6126
mp 6054 6121 6127
intro 6128
mp 5828 6050 6129
subst 2619 127 5 6130 2621
= 18 25
imp 4878 4925
imp 4879 1454
imp 6134 89
imp 6133 6135
imp 2566 4946
imp 6137 89
imp 6138 89
imp 386 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 5233 4980
imp 6148 89
imp 6149 89
imp 386 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 5259 1151
imp 5260 1153
imp 6160 89
imp 6159 6161
imp 6162 89
imp 4915 6163
imp 6158 6164
imp 5544 5053
imp 6166 89
imp 6167 89
imp 386 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 5069 5275
all 6177
all 6178
imp 6179 5089
imp 6180 89
imp 6181 89
imp 386 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 1026 5101
all 6191
imp 6192 1151
imp 6192 89
imp 6194 1153
imp 6195 89
imp 6193 6196
imp 6197 89
imp 6190 6198
imp 6176 6199
all 6200
= 59 3415
imp 6202 89
all 6203
imp 6204 89
imp 6205 401
all 6206
imp 6207 421
imp 6207 89
imp 6209 435
imp 6210 89
imp 6208 6211
imp 6212 89
imp 322 6213
imp 1022 6214
all 6215
all 6216
imp 6217 1097
imp 6218 89
imp 6219 89
imp 386 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 1119 6214
all 6229
all 6230
imp 6231 1139
imp 6232 89
imp 6233 89
imp 386 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 1879 1066
all 6243
imp 6244 1151
imp 6244 89
imp 6246 1153
imp 6247 89
imp 6245 6248
imp 6249 89
imp 6242 6250
imp 6228 6251
all 6252
all 6253
spec 1162 255 2388
spec 6254 142 6255
spec 6201 1 6256
spec 6165 17 6257
mp 5686 6258 2388
mp 6147 6259 2388
mp 6134 2388 2388
intro 6261
intro 6262
mp 6136 6260 6263
intro 6264
dne 6265
mp 4879 6266 2388
subst 1222 17 1 6267 2444
subst 6132 1 17 6268 2398
subst 5820 5 127 6131 6269
imp 395 5825
all 6271
imp 6272 89
imp 5892 3255
all 6274
all 6275
= 444 5897
imp 6277 89
all 6278
imp 6279 89
+ 5902 127
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 6276 6289
imp 6290 89
imp 6291 89
imp 386 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 914 5941
all 6301
imp 6302 89
imp 6303 5817
imp 6300 6304
spec 5306 4232 5307
spec 6305 8 6306
mp 5780 6307 2388
imp 476 5006
all 6309
imp 395 1177
all 6311
imp 553 5006
all 6313
imp 6312 6314
spec 1190 142 2388
spec 6315 255 6316
imp 5824 5006
all 6318
= 1311 1689
imp 6320 89
all 6321
imp 6322 89
= 3317 2020
imp 6324 89
all 6325
imp 6326 89
imp 5940 1177
all 6328
imp 6329 6312
imp 6327 6330
imp 1179 5193
imp 4581 6332
all 6333
spec 1185 142 2388
spec 6334 4232 6335
spec 6331 255 6336
* 142 472
= 6338 4232
spec 6321 472 2388
= 1 1689
spec 5214 142 5215
subst 6341 4232 6338 6342 6125
mp 6339 6340 6343
intro 6344
mp 6323 6337 6345
imp 553 5101
all 6347
imp 5193 6348
spec 1190 255 2388
spec 6349 4232 6350
mp 6272 6351 2388
mp 6319 6346 6352
mp 6310 6317 6353
mp 4878 2388 6354
intro 6355
mp 6273 6308 6356
subst 5817 8 5818 6270 6357
mp 5746 2388 6358
intro 6359
s 18
= 6361 5819
= 6361 25
mp 6133 2388 2388
intro 6364
intro 6365
mp 6136 6260 6366
intro 6367
dne 6368
mp 4878 6369 2388
subst 1222 17 208 6370 2444
= 6361 1
+ 5 208
+ 17 6
= 1 6374
= 6374 1
= 6374 25
refl 6373
law 6378
subst 6377 208 371 2809 6379
subst 6376 2852 2820 2868 6380
subst 6375 6373 2820 6381 6379
= 6361 208
refl 9
law 6384
subst 6383 8 13 2860 6385
subst 6372 5315 5385 5418 6386
subst 6372 5385 2820 5401 6387
subst 6372 2820 6373 6382 6388
subst 6363 208 17 6371 6389
subst 6362 5 127 6131 6390
= 984 5792
imp 6392 89
all 6393
imp 6394 89
+ 5797 276
= 17 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6395 6401
imp 6402 89
imp 6403 89
imp 5789 6404
imp 6405 89
imp 6406 89
imp 386 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6302 6415
imp 6300 6416
spec 5461 4232 5462
spec 6417 8 6418
mp 5780 6419 2388
imp 553 5941
all 6421
imp 6329 6422
spec 1190 4232 2388
spec 6423 255 6424
imp 6310 89
imp 5259 6426
imp 6427 89
imp 6319 6428
imp 6428 6319
imp 6430 89
imp 6429 6431
imp 6312 89
imp 5202 6433
imp 6434 89
imp 6329 6435
imp 6435 6329
imp 6437 89
imp 6436 6438
imp 6439 89
spec 5356 142 5357
spec 6440 255 6441
mp 6430 2388 2388
intro 6443
intro 6444
mp 6432 6442 6445
intro 6446
dne 6447
= 5196 391
imp 6449 89
all 6450
imp 6451 89
= 1 843
imp 1658 6453
imp 1026 6454
= 1653 843
imp 6456 89
all 6457
imp 6458 89
all 6455
imp 6460 89
imp 6459 6461
mp 6460 2388 2388
intro 6463
intro 6464
mp 6462 2388 6465
intro 6466
dne 6467
spec 6455 1 6468
mp 914 6469 2388
mp 1658 6470 2388
subst 914 1 391 6471 2388
mp 6452 2388 6472
intro 6473
dne 6474
intro 6475
intro 6476
gen 6477
mp 5259 2388 6478
spec 6349 142 6350
mp 4878 6480 2388
mp 6310 6479 6481
intro 6482
mp 6428 6448 6483
mp 6319 6425 6484
mp 6272 6420 6485
subst 5817 9 5818 6391 6486
mp 5746 2388 6487
intro 6488
mp 4879 6360 6489
intro 6490
dne 6491
intro 6492
+ 255 127
s 6494
+ 6495 1
= 6496 5897
imp 6497 89
all 6498
imp 6499 89
+ 5902 6494
= 17 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
imp 6508 89
imp 6276 6509
imp 6510 89
imp 6511 89
imp 386 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 5257 6520
imp 5922 6521
= 444 5039
imp 6523 89
all 6524
imp 6525 89
+ 5044 127
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 6534 89
imp 5544 6535
imp 6536 89
imp 6537 89
imp 386 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 5957 5275
all 6547
all 6548
= 1723 5962
imp 6550 89
all 6551
imp 6552 89
+ 5967 1721
= 17 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 89
imp 6549 6562
imp 6563 89
imp 6564 89
imp 386 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6546 6573
imp 5987 6574
all 6575
spec 6576 5 2388
spec 6522 1 6577
mp 5888 6578 2388
mp 5686 6579 2388
mp 5780 6493 6580
mp 5746 2388 6581
intro 6582
gen 6583
mp 5688 5707 6584
intro 6585
dne 6586
mp 5675 2388 6587
intro 6588
gen 6589
mp 5620 5639 6590
intro 6591
dne 6592
intro 6593
intro 6594
gen 6595
gen 6596
intro 6597
intro 6598
intro 6599
gen 6600
gen 6601
gen 6602
mp 1824 5594 6603
intro 6604
= 523 602
imp 6606 89
all 6607
imp 6608 89
= 1344 1438
imp 6610 89
all 6611
imp 6612 89
= 59 4816
imp 6614 89
all 6615
imp 6616 89
imp 6617 1177
all 6618
imp 621 1177
all 6620
imp 6619 6621
imp 6613 6622
imp 476 1177
all 6624
imp 1179 6625
imp 3908 6626
all 6627
spec 1185 17 2388
spec 6628 69 6629
spec 6623 1 6630
= 69 69
spec 6607 5 2388
refl 69
law 6634
mp 6632 6633 6635
intro 6636
mp 6609 6631 6637
mp 1640 6638 2388
mp 1181 2388 6639
= 70 602
imp 6641 89
all 6642
imp 6643 89
= 523 1438
imp 6645 89
all 6646
imp 6647 89
imp 6619 1181
imp 6648 6649
= 1344 17
imp 6651 89
all 6652
imp 6653 89
imp 1179 6621
imp 6654 6655
all 6656
spec 1185 5 2388
spec 6657 69 6658
spec 6650 1 6659
= 2640 69
spec 6642 17 2388
= 1 602
spec 3718 5 3719
subst 6663 69 2640 6664 6635
mp 6661 6662 6665
intro 6666
mp 6644 6660 6667
mp 1640 6668 2388
mp 1179 6640 6669
intro 6670
intro 6671
mp 1644 2388 6672
spec 939 1 2388
imp 1638 399
imp 399 1638
imp 6676 89
imp 6675 6677
imp 621 400
imp 553 6679
all 6680
imp 553 4876
all 6682
imp 6617 727
imp 727 6617
imp 6685 89
imp 6684 6686
imp 6687 89
imp 6683 6688
* 472 17
= 59 6690
imp 6691 89
all 6692
imp 6693 89
imp 6694 553
imp 553 6694
imp 6696 89
imp 6695 6697
imp 6698 89
imp 6314 6699
all 6700
spec 1633 127 2388
spec 6701 17 6702
spec 6689 1 6703
imp 399 6679
all 6705
= 70 127
imp 6707 89
all 6708
imp 6709 89
imp 1181 1179
imp 6710 6711
spec 1185 1 2388
spec 1184 5 6713
spec 6712 127 6714
mp 553 6715 2388
imp 6625 6683
spec 1190 127 2388
spec 6717 5 6718
mp 1826 6719 2388
mp 6706 6716 6720
mp 6681 6704 6721
mp 6675 2388 2388
intro 6723
intro 6724
mp 6678 6722 6725
intro 6726
dne 6727
mp 1638 6728 2388
mp 399 6674 6729
mp 553 6730 2388
intro 6731
intro 6732
gen 6733
intro 6734
mp 1179 2388 2388
intro 6736
intro 6737
mp 1642 2388 6738
intro 6739
dne 6740
mp 1179 6735 6741
intro 6742
mp 1181 2388 2388
intro 6744
intro 6745
mp 1642 2388 6746
intro 6747
dne 6748
mp 1181 6743 6749
intro 6750
mp 1643 6751 2388
intro 6752
mp 1645 6673 6753
intro 6754
gen 6755
gen 6756
gen 6757
mp 1651 6605 6758
intro 6759
imp 1579 553
imp 553 1579
imp 6762 89
imp 6761 6763
* 127 142
= 59 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 399
imp 399 6769
imp 6771 89
imp 6770 6772
imp 6773 89
imp 6681 6774
= 59 161
imp 6776 89
all 6777
imp 6778 89
imp 6779 727
imp 727 6779
imp 6781 89
imp 6780 6782
imp 6783 89
imp 1188 6784
all 6785
spec 1622 5 2388
spec 6786 17 6787
spec 6775 1 6788
mp 1625 6789 2388
mp 6761 2388 2388
intro 6791
intro 6792
mp 6764 6790 6793
intro 6794
dne 6795
subst 1167 69 2640 6664 2388
mp 1579 6796 6797
intro 6798
mp 1626 2388 6799
= 70 163
imp 6801 89
all 6802
imp 6803 89
imp 6710 6804
spec 534 1 2388
spec 533 5 6806
spec 6805 17 6807
mp 553 6808 2388
subst 1167 2640 69 6665 6809
intro 6810
mp 1627 6800 6811
intro 6812
intro 6813
gen 6814
gen 6815
gen 6816
mp 1634 6760 6817
intro 6818
* 17 51
spec 53 17 2388
= 59 163
imp 6822 89
all 6823
imp 6824 89
imp 399 1598
imp 553 6826
all 6827
imp 6828 89
imp 1594 6829
imp 6830 89
imp 6831 89
imp 97 6832
imp 6833 89
= 55 127
imp 6835 89
all 6836
imp 6837 89
imp 727 1598
imp 399 6839
all 6840
imp 6841 89
imp 6838 6842
imp 6843 89
imp 6844 89
imp 1594 6845
imp 6846 89
* 142 51
= 59 6848
imp 6849 89
all 6850
imp 6851 89
imp 1638 6852
imp 6779 6853
imp 6847 6854
= 55 142
imp 6856 89
all 6857
imp 6858 89
imp 621 1598
imp 727 6860
all 6861
imp 6862 89
imp 6859 6863
imp 6864 89
imp 6865 89
imp 6838 6866
imp 6867 89
= 59 6820
imp 6869 89
all 6870
imp 6871 89
imp 1574 6872
imp 1579 6873
imp 6868 6874
all 6875
imp 476 727
imp 621 6877
all 6878
imp 6879 89
imp 1551 6880
imp 6881 89
imp 6882 89
imp 1555 6883
imp 6884 89
imp 1569 1579
imp 1574 6886
imp 6885 6887
all 6888
all 6889
spec 1586 1 2388
spec 1585 5 6891
spec 6890 51 6892
spec 6876 17 6893
spec 6855 1 6894
spec 1609 1 2388
spec 1608 5 6896
mp 1188 6897 2388
mp 6834 6895 6898
= 2615 70
spec 6823 17 2388
subst 4745 70 2615 3720 4742
mp 6900 6901 6902
intro 6903
mp 6825 6899 6904
mp 1614 6905 2388
subst 1167 6820 17 6821 6906
intro 6907
mp 1615 2388 6908
= 70 142
imp 6910 89
all 6911
imp 6912 89
= 70 1342
imp 6914 89
all 6915
imp 6916 89
imp 6913 6917
spec 533 17 6806
spec 6918 5 6919
mp 399 6920 2388
intro 6921
mp 1616 6909 6922
intro 6923
intro 6924
gen 6925
gen 6926
gen 6927
mp 1623 6819 6928
intro 6929
spec 97 5 2388
mp 1594 2388 6931
spec 97 1 2388
mp 97 2388 6933
spec 1589 1 2388
spec 1588 51 6935
mp 399 6674 2388
mp 553 6937 2388
mp 400 6936 6938
intro 6939
intro 6940
gen 6941
mp 1601 6934 6942
intro 6943
mp 1604 6932 6944
intro 6945
intro 6946
gen 6947
gen 6948
mp 1610 6930 6949
intro 6950
spec 92 5 2388
subst 1171 5 1 2388 6952
intro 6953
gen 6954
gen 6955
mp 1590 6951 6956
intro 6957
imp 1241 89
* 127 472
= 59 6960
imp 6961 89
all 6962
imp 6963 89
= 59 4073
imp 6965 89
all 6966
imp 6967 89
* 142 391
= 59 6969
imp 6970 89
all 6971
imp 6972 89
= 59 6338
imp 6974 89
all 6975
imp 6976 89
imp 6977 553
imp 6973 6978
all 6979
imp 6980 89
imp 6968 6981
imp 6982 89
imp 6983 89
imp 6964 6984
imp 6985 89
imp 6986 89
all 6987
* 255 843
= 59 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 1261
all 6994
imp 6995 89
imp 553 6996
imp 6997 89
imp 6998 89
imp 6973 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
* 5 142
spec 1531 7005 2388
spec 7004 3710 7006
= 70 6765
imp 7008 89
all 7009
imp 7010 89
= 523 4073
imp 7012 89
all 7013
imp 7014 89
= 523 6960
imp 7016 89
all 7017
imp 7018 89
mp 6983 2388 2388
intro 7020
intro 7021
mp 6985 2388 7022
intro 7023
dne 7024
mp 6980 2388 2388
intro 7026
intro 7027
mp 6982 7025 7028
intro 7029
dne 7030
spec 6979 17 7031
= 1565 1565
spec 7017 255 2388
refl 1565
law 7035
mp 7033 7034 7036
intro 7037
mp 7019 7032 7038
= 1570 1570
spec 7013 142 2388
refl 1570
law 7042
mp 7040 7041 7043
intro 7044
mp 7015 7039 7045
* 142 255
= 523 7047
imp 7048 89
all 7049
imp 7050 89
= 70 7047
imp 7052 89
all 7053
imp 7054 89
= 1344 5
imp 7056 89
all 7057
imp 7058 89
imp 1171 7059
imp 1369 7060
= 1311 5
imp 7062 89
all 7063
imp 7064 89
imp 1167 7065
imp 3908 7066
all 7067
spec 1175 17 2388
spec 7068 5 7069
spec 7061 6765 7070
= 523 6338
imp 7072 89
all 7073
imp 7074 89
= 523 6969
imp 7076 89
all 7077
imp 7078 89
* 255 391
= 59 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 399
imp 6993 7085
= 70 6338
imp 7087 89
all 7088
imp 7089 89
all 7086
imp 7091 89
imp 7090 7092
= 70 6969
imp 7094 89
all 7095
imp 7096 89
imp 7093 89
imp 7098 89
imp 7097 7099
mp 7098 2388 2388
intro 7101
intro 7102
mp 7100 2388 7103
intro 7104
dne 7105
mp 7091 2388 2388
intro 7107
intro 7108
mp 7093 7106 7109
intro 7110
dne 7111
spec 7086 17 7112
mp 7079 7113 2388
mp 7075 7114 2388
mp 527 7071 7115
= 59 5209
imp 7117 89
all 7118
imp 7119 89
* 255 17
* 7121 1
= 7122 1309
imp 7123 89
all 7124
imp 7125 89
imp 1167 7126
* 6690 1
* 472 5
= 7128 7129
imp 7130 89
all 7131
imp 7132 89
imp 1167 7133
all 7134
spec 1540 127 2388
spec 7135 1 7136
spec 7127 142 7137
imp 395 476
imp 914 7139
= 1311 472
imp 7141 89
all 7142
imp 7143 89
all 7140
imp 7145 89
imp 7144 7146
= 1311 391
imp 7148 89
all 7149
imp 7150 89
imp 7147 89
imp 7152 89
imp 7151 7153
mp 7152 2388 2388
intro 7155
intro 7156
mp 7154 2388 7157
intro 7158
dne 7159
mp 7145 2388 2388
intro 7161
intro 7162
mp 7147 7160 7163
intro 7164
dne 7165
spec 7140 1 7166
* 1342 1
= 7168 6969
imp 7169 89
all 7170
imp 7171 89
imp 1491 89
= 142 0
imp 7174 89
imp 7126 1167
imp 7175 7176
= 255 0
imp 7178 89
imp 7133 1167
imp 7179 7180
all 7181
spec 1546 127 2388
spec 7182 1 7183
spec 7177 472 7184
mp 7173 7185 2388
= 1 1342
refl 523
law 7188
subst 7187 523 5 2388 7189
mp 7097 2388 2388
intro 7191
intro 7192
mp 7100 2388 7193
intro 7194
dne 7195
subst 6993 5 523 7190 7196
mp 7172 7186 7197
mp 395 7167 7198
= 7168 6338
imp 7200 89
all 7201
imp 7202 89
spec 7177 255 7184
mp 7173 7204 2388
mp 7090 2388 2388
intro 7206
intro 7207
mp 7093 7106 7208
intro 7209
dne 7210
subst 7084 5 523 7190 7211
mp 7203 7205 7212
mp 476 7199 7213
mp 621 7138 7214
subst 7120 523 5 2388 7215
mp 7055 7116 7216
mp 7051 2388 7217
intro 7218
gen 7219
mp 1170 7046 7220
intro 7221
dne 7222
mp 7011 2388 7223
intro 7224
gen 7225
mp 6988 7007 7226
intro 7227
dne 7228
mp 1579 2388 7229
intro 7230
= 1 1575
= 3717 0
subst 1242 5 0 2388 2393
spec 49 17 2388
subst 7233 0 5 7234 7235
refl 2640
law 7237
subst 7232 2640 0 7236 7238
spec 102 1 2388
subst 1167 0 2640 7239 7240
mp 1579 2388 7241
intro 7242
mp 6959 7231 7243
intro 7244
dne 7245
intro 7246
intro 7247
intro 7248
gen 7249
gen 7250
gen 7251
gen 7252
gen 7253
mp 1587 6958 7254
intro 7255
spec 525 1 2388
= 142 208
imp 7258 89
all 7259
spec 213 127 2388
mp 7173 7261 2388
= 163 17
* 163 208
= 7264 235
* 161 208
* 127 208
= 7266 7267
= 161 127
imp 7268 7269
* 4223 208
= 7271 236
= 4223 5
imp 7272 7273
all 7274
spec 244 163 2388
spec 7275 17 7276
spec 7270 1 7277
* 161 1
= 7279 523
* 161 255
= 7281 1
* 1438 5
* 4816 17
= 7284 1
* 1 255
= 1311 7286
spec 66 142 2388
spec 7287 17 7288
subst 7285 161 1570 7289 2388
* 5 6765
= 1 7284
* 6765 5
* 7047 17
= 7294 1
* 127 7005
* 142 1565
= 7297 1
* 3710 142
* 1570 1
* 17 1344
= 7300 7301
* 163 1
* 127 59
= 7303 7304
all 7305
spec 86 5 2388
spec 7306 127 7307
spec 7302 142 7308
* 163 142
= 7281 7286
refl 7310
law 7312
subst 7311 163 3710 4136 7313
= 1 7281
* 142 70
= 7279 7316
* 1309 1
* 255 59
= 7318 7319
all 7320
spec 86 127 2388
spec 7321 5 7322
spec 7317 142 7323
subst 7315 7310 7296 7324 7313
subst 7298 7310 7299 7314 7325
subst 7298 7299 7291 7309 7326
* 127 1342
* 142 7121
= 7329 1344
spec 7287 5 7288
refl 7328
law 7332
subst 7330 1342 7005 7331 7333
* 7047 1
* 142 1311
= 7335 7336
spec 7321 142 7322
spec 7337 5 7338
subst 7295 7328 7296 7334 7339
subst 7295 7296 7291 7327 7340
= 7284 2615
spec 7287 127 7288
refl 7283
law 7344
subst 7342 1438 6765 7343 7345
subst 7285 7293 7291 7341 7346
subst 7292 7283 7291 7347 7345
subst 7282 7299 7291 7309 7314
subst 7282 7291 7283 7348 7349
subst 7282 7283 1570 7290 7350
subst 7280 142 208 2388 7351
mp 7265 7278 7352
mp 7263 2388 7353
intro 7354
gen 7355
mp 7260 7262 7356
intro 7357
dne 7358
mp 1164 7257 7359
intro 7360
mp 527 2388 7361
intro 7362
gen 7363
mp 1536 2388 7364
intro 7365
dne 7366
intro 7367
intro 7368
gen 7369
gen 7370
gen 7371
mp 1547 7256 7372
intro 7373
* 1438 1
= 7375 161
imp 7376 89
all 7377
imp 7378 89
spec 7377 1 2388
= 7283 1
* 127 70
* 142 163
= 7383 1344
refl 7382
law 7385
subst 7384 70 5 2388 7386
* 1 1575
= 1 7383
= 7383 1
* 127 2615
* 142 3710
= 7392 1
* 1 602
* 5 1438
= 7395 59
spec 4134 17 4135
refl 7394
law 7398
subst 7396 602 1575 7397 7399
* 3717 17
* 7005 1
* 5 1344
= 7402 7403
spec 86 1 2388
spec 85 127 7405
spec 7404 17 7406
* 523 17
* 1342 127
= 7409 3717
spec 4134 1 4135
refl 7408
law 7412
subst 7410 523 3717 7411 7413
= 1 7409
* 142 59
= 7168 7416
spec 7321 1 7322
spec 7417 17 7418
subst 7415 7408 7391 7419 7413
subst 7393 7408 7401 7414 7420
subst 7393 7401 7394 7407 7421
subst 7393 7394 7388 7400 7422
subst 7384 70 2615 3720 7386
subst 7390 7391 7388 7423 7424
subst 7389 7382 7388 7425 7386
* 1575 1
= 7293 1
* 17 3717
= 7296 1
* 2615 127
* 3710 1
* 5 523
= 7432 7433
spec 85 17 7405
spec 7434 127 7435
* 70 127
= 7310 4133
refl 7437
law 7439
subst 7438 70 2615 3720 7440
= 1 7310
all 7417
spec 86 17 2388
spec 7443 1 7444
spec 7305 127 7445
subst 7442 7437 7429 7446 7440
subst 7430 7437 7431 7441 7447
subst 7430 7431 7388 7436 7448
* 17 523
= 7328 523
refl 7450
law 7452
subst 7451 523 3717 7411 7453
* 6765 1
* 127 1344
= 7455 7456
spec 7443 127 7444
spec 7457 1 7458
subst 7428 7450 7429 7454 7459
subst 7428 7429 7388 7449 7460
= 7283 64
refl 1533
law 7463
subst 7462 602 1575 7397 7464
subst 7381 7427 7388 7461 7465
subst 7381 7388 7382 7426 7466
subst 7381 7382 163 7387 7467
mp 1534 7380 7468
intro 7469
mp 7379 2388 7470
intro 7471
gen 7472
mp 1166 2388 7473
intro 7474
dne 7475
intro 7476
gen 7477
gen 7478
gen 7479
mp 1541 7374 7480
intro 7481
= 25 17
imp 7483 89
all 7484
imp 7485 89
= 128 127
imp 7487 89
all 7488
imp 7489 89
imp 621 1261
all 7491
imp 7492 89
imp 553 7493
imp 7494 89
imp 7495 89
imp 727 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7490 7501
= 25 142
imp 7503 89
all 7504
imp 7505 89
imp 7506 1526
all 7507
spec 1529 5 2388
spec 7508 5 7509
spec 7502 1 7510
spec 107 5 2388
mp 7486 7511 7512
gen 7513
gen 7514
mp 1532 7482 7515
intro 7516
= 25 276
imp 7518 89
all 7519
imp 7520 89
imp 7521 1526
all 7522
all 7523
imp 1529 7524
all 7525
= 25 0
imp 7527 89
all 7528
imp 7529 89
imp 7530 1526
all 7531
all 7532
ind 1529
imp 399 1197
all 7535
imp 7536 89
imp 92 7537
imp 7538 89
imp 7539 89
imp 553 7540
imp 7541 89
spec 1524 1 2388
= 70 17
imp 7544 89
all 7545
imp 7546 89
imp 399 399
imp 553 7548
all 7549
imp 7550 89
imp 7547 7551
imp 7552 89
imp 7553 89
imp 1167 7554
imp 7555 89
spec 1195 5 2388
mp 7530 7557 2388
subst 1242 5 0 7558 2393
spec 1205 1 2388
subst 7556 0 5 7559 7560
mp 7542 7543 7561
intro 7562
intro 7563
gen 7564
gen 7565
mp 7533 7534 7566
imp 1221 1153
= 1224 17
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 668 7573
imp 7574 89
imp 723 7575
imp 7576 89
imp 7568 7577
imp 7578 89
imp 7579 89
all 7580
spec 1259 1 2388
spec 1258 5 7582
imp 1517 89
all 7584
imp 7585 89
imp 1395 89
all 7587
= 25 255
imp 7589 89
all 7590
imp 7591 89
imp 7592 1526
= 25 472
imp 7594 89
all 7595
imp 7596 89
imp 7597 1526
all 7598
spec 7599 1 2388
spec 7593 17 7600
= 7 253
imp 7602 89
all 7603
imp 7604 89
spec 537 1 2388
spec 536 127 7606
= 128 253
imp 7608 89
all 7609
imp 7610 89
imp 789 201
imp 1497 7612
spec 4652 17 4653
spec 7613 276 7614
mp 7576 2388 2388
intro 7616
intro 7617
mp 7578 2388 7618
intro 7619
dne 7620
imp 2411 89
= 2 127
imp 7623 89
all 7624
imp 7625 89
spec 4718 17 4719
spec 112 17 2388
mp 7626 7627 7628
subst 206 0 17 2388 4724
mp 1221 2388 7630
intro 7631
mp 7622 7629 7632
mp 723 7621 7633
mp 668 2388 2388
intro 7635
intro 7636
mp 7574 7634 7637
intro 7638
dne 7639
mp 668 7615 7640
mp 7611 7641 2388
mp 7605 7607 7642
mp 617 7601 7643
imp 476 1379
all 7645
imp 7646 89
imp 727 7647
imp 7648 89
imp 7649 89
imp 621 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
spec 7653 1 2388
= 17 127
imp 7174 7657
= 371 255
imp 7659 89
all 7660
imp 7661 89
+ 1311 127
= 7663 142
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 1437 7668
imp 7669 89
imp 7662 7670
imp 7671 89
imp 7658 7672
imp 7673 89
imp 476 553
imp 727 7675
all 7676
imp 7677 89
imp 621 7678
imp 7679 89
imp 7680 89
imp 399 7681
imp 7682 89
imp 7683 7652
imp 7674 7684
= 5 142
imp 7178 7686
= 371 472
imp 7688 89
all 7689
imp 7690 89
+ 3317 17
= 7692 255
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 836 7697
imp 7698 89
imp 7691 7699
imp 7700 89
imp 7687 7701
imp 7702 89
imp 395 553
imp 399 7704
all 7705
imp 7706 89
imp 476 7707
imp 7708 89
imp 7709 89
imp 553 7710
imp 7711 89
imp 395 7675
all 7713
imp 7714 89
imp 621 7715
imp 7716 89
imp 7717 89
imp 476 7718
imp 7719 89
imp 7712 7720
imp 7703 7721
all 7722
= 472 0
imp 7724 1492
= 371 391
imp 7726 89
all 7727
imp 7728 89
+ 4577 17
= 7730 127
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 1022 7735
imp 7736 89
imp 7729 7737
imp 7738 89
imp 7725 7739
imp 7740 89
imp 914 553
imp 399 7742
all 7743
imp 7744 89
imp 395 7745
imp 7746 89
imp 7747 89
imp 553 7748
imp 7749 89
imp 914 1270
all 7751
imp 7752 89
imp 399 7753
imp 7754 89
imp 7755 89
imp 395 7756
imp 7757 89
imp 7750 7758
imp 7741 7759
all 7760
all 7761
spec 1522 127 2388
spec 7762 17 7763
spec 7723 5 7764
spec 7685 1 7765
mp 1509 7766 2388
mp 1395 7767 2388
mp 1517 7656 7768
intro 7769
mp 7655 2388 7770
intro 7771
gen 7772
mp 7588 7644 7773
intro 7774
dne 7775
mp 7586 2388 7776
intro 7777
gen 7778
mp 7581 7583 7779
intro 7780
dne 7781
mp 1526 2388 7782
intro 7783
subst 7556 0 5 7234 7560
mp 7542 7543 7785
intro 7786
mp 1526 2388 7787
intro 7788
mp 6959 7784 7789
intro 7790
dne 7791
intro 7792
gen 7793
gen 7794
intro 7795
gen 7796
mp 7526 7567 7797
mp 1530 7517 7798
intro 7799
imp 621 7675
all 7801
imp 7802 89
imp 621 7803
imp 7804 89
imp 7805 89
imp 727 7806
imp 7807 89
imp 7808 7652
imp 476 1261
all 7810
imp 7811 89
imp 553 7812
imp 7813 89
imp 7814 89
imp 621 7815
imp 7816 89
imp 399 7675
all 7818
imp 7819 89
imp 621 7820
imp 7821 89
imp 7822 89
imp 553 7823
imp 7824 89
imp 7817 7825
all 7826
spec 1281 17 2388
spec 7827 127 7828
spec 7809 1 7829
+ 142 1311
= 1320 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
+ 142 7129
+ 255 3317
= 7839 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7683 7808
imp 7847 7848
* 391 5
+ 255 7850
+ 127 4577
= 7851 7852
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 621 7704
all 7860
imp 7861 89
imp 476 7862
imp 7863 89
imp 7864 89
imp 727 7865
imp 7866 89
imp 7867 7712
imp 7859 7868
all 7869
* 843 5
+ 142 7871
+ 127 5196
= 7872 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 727 7742
all 7881
imp 7882 89
imp 395 7883
imp 7884 89
imp 7885 89
imp 399 7886
imp 7887 89
imp 7888 7750
imp 7880 7889
all 7890
all 7891
spec 1400 127 2388
spec 7892 5 7893
spec 7870 17 7894
spec 7849 1 7895
imp 7174 1222
+ 1311 5
= 7898 142
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 1447 7903
imp 7904 89
imp 7662 7905
imp 7906 89
imp 7897 7907
imp 7908 89
+ 17 7129
= 7910 7840
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7909 7917
imp 1241 2619
= 1244 255
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 249 7924
imp 7925 89
imp 510 7926
imp 7927 89
imp 7919 7928
imp 7929 89
+ 472 523
= 1297 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7930 7938
all 7939
spec 1489 17 2388
spec 7940 127 7941
spec 7918 5 7942
mp 1509 7943 2388
mp 7838 7896 7944
mp 1395 7945 2388
mp 1387 7830 7946
intro 7947
intro 7948
gen 7949
gen 7950
gen 7951
gen 7952
mp 1523 7800 7953
intro 7954
imp 1221 206
= 4677 142
imp 7957 89
imp 1406 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 723 7963
imp 7964 89
imp 7956 7965
imp 7966 89
imp 7967 89
all 7968
= 1207 255
imp 7970 89
imp 668 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 510 7976
imp 7977 89
imp 1424 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
spec 1432 17 2388
spec 7983 5 7984
+ 255 1344
= 1343 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
spec 7991 1 2388
+ 5 70
+ 127 2337
= 7995 7996
spec 1481 0 2388
= 1297 1
+ 163 17
= 8000 1
* 127 0
+ 142 8002
= 1 8003
= 8003 1
+ 127 0
add0 127
law 8007
= 8003 143
refl 7996
law 8010
subst 8009 2337 0 4739 8011
subst 8005 8006 127 8008 8012
subst 8004 7996 127 8013 8011
= 5 127
imp 1221 8015
+ 523 17
= 8017 142
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 893 8022
imp 8023 89
imp 723 8024
imp 8025 89
imp 8016 8026
imp 8027 89
imp 1491 1241
= 162 255
imp 8030 89
imp 1447 8031
imp 8032 89
imp 8033 89
all 8034
imp 8035 89
imp 613 8036
imp 8037 89
imp 8029 8038
imp 8039 89
imp 1491 2619
+ 1344 5
= 8042 255
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 1406 8047
imp 8048 89
imp 613 8049
imp 8050 89
imp 8041 8051
imp 8052 89
imp 8053 7957
imp 8040 8054
imp 7174 1241
+ 7121 1
= 8057 472
imp 8058 89
imp 3188 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 7662 8064
imp 8065 89
imp 8056 8066
imp 8067 89
imp 7174 3094
= 7898 472
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
imp 1447 8074
imp 8075 89
imp 7662 8076
imp 8077 89
imp 8069 8078
imp 8079 89
imp 8080 1449
imp 8068 8081
all 8082
= 1407 391
imp 8084 89
imp 1406 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 723 8090
imp 8091 89
imp 1402 8092
imp 8093 89
imp 1221 3310
= 1224 391
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 668 8100
imp 8101 89
imp 723 8102
imp 8103 89
imp 8095 8104
imp 8105 89
= 1207 472
imp 8106 8107
imp 8094 8108
all 8109
all 8110
spec 1477 127 2388
spec 8111 17 8112
spec 8083 1 8113
spec 8055 5 8114
mp 7967 8115 2388
mp 8028 8116 2388
subst 8001 127 7996 8014 8117
+ 2615 5
= 1 8000
= 8000 42
refl 1244
law 8122
subst 8121 70 2615 3720 8123
subst 8120 1244 8119 8124 8123
+ 5 2615
spec 2655 2615 2656
= 1297 25
refl 7995
law 8129
subst 8128 70 2615 3720 8130
subst 7999 8126 8119 8127 8131
subst 7999 8119 1244 8125 8132
subst 7999 1244 7996 8118 8133
mp 7997 7998 8134
intro 8135
mp 1483 7994 8136
intro 8137
mp 7993 2388 8138
intro 8139
gen 8140
mp 7969 7985 8141
intro 8142
dne 8143
intro 8144
gen 8145
gen 8146
gen 8147
mp 1490 7955 8148
intro 8149
imp 1491 1221
+ 1438 1
= 8152 255
imp 8153 89
imp 1447 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 613 8159
imp 8160 89
imp 8151 8161
imp 8162 89
imp 8053 1411
imp 8163 8164
imp 613 8165
imp 8080 1452
imp 8068 8167
imp 7662 8168
all 8169
imp 8107 89
imp 668 8171
imp 8172 89
imp 8106 8173
imp 8094 8174
imp 723 8175
all 8176
all 8177
spec 1471 127 2388
spec 8178 17 8179
spec 8170 5 8180
spec 8166 1 8181
mp 723 8182 7633
mp 1418 8183 2388
mp 1235 8184 2388
mp 1208 2388 2388
intro 8186
intro 8187
mp 1210 8185 8188
intro 8189
dne 8190
mp 1208 2388 8191
intro 8192
= 688 1
mp 1223 2388 2388
intro 8195
intro 8196
mp 1234 2388 8197
intro 8198
dne 8199
mp 1221 8200 2388
= 688 13
= 602 1
* 0 5
spec 49 5 2388
= 602 2615
subst 8206 17 0 2388 6635
subst 8203 8204 0 8205 8207
refl 1207
law 8209
subst 8202 69 0 8208 8210
subst 8194 2 1 2395 8211
subst 8194 1 127 8201 8212
mp 1208 2388 8213
intro 8214
mp 1542 8193 8215
intro 8216
dne 8217
intro 8218
intro 8219
gen 8220
gen 8221
gen 8222
gen 8223
mp 1478 8150 8224
intro 8225
mp 1415 2388 2388
intro 8227
intro 8228
mp 1417 2388 8229
intro 8230
dne 8231
mp 723 8232 2388
= 688 142
imp 8234 89
imp 1497 8235
imp 8236 89
= 1498 255
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 1497 8242
imp 8243 89
imp 1437 8239
imp 8245 89
+ 4816 1
= 8247 472
imp 8248 89
imp 3188 8249
imp 8250 89
= 127 1
imp 1492 89
imp 8252 8253
+ 1438 5
= 8255 255
imp 8256 89
imp 741 8257
imp 8258 89
= 444 472
imp 8260 89
all 8261
imp 8262 89
+ 4816 17
= 8264 472
imp 8265 89
imp 8263 8266
imp 8267 89
+ 1309 1
= 8269 472
imp 8270 89
imp 3188 8271
imp 8272 89
= 142 5
imp 8274 1455
imp 8275 89
imp 8273 8276
imp 8268 8277
= 254 391
imp 8279 89
all 8280
imp 8281 89
+ 5168 127
= 8283 391
imp 8284 89
imp 8282 8285
imp 8286 89
+ 7129 1
= 8288 391
imp 8289 89
imp 3408 8290
imp 8291 89
= 255 5
imp 8252 89
imp 8293 8294
imp 8295 89
imp 8292 8296
imp 8287 8297
all 8298
= 444 843
imp 8300 89
all 8301
imp 8302 89
+ 5181 17
= 8304 843
imp 8305 89
imp 8303 8306
imp 8307 89
= 7 843
imp 8309 89
all 8310
imp 8311 89
+ 7850 1
= 8313 843
imp 8314 89
imp 8312 8315
imp 8316 89
= 472 5
imp 8318 1455
imp 8319 89
imp 8317 8320
imp 8308 8321
all 8322
all 8323
= 444 876
imp 8325 89
all 8326
imp 8327 89
* 843 127
+ 8329 17
= 8330 876
imp 8331 89
imp 8328 8332
imp 8333 89
= 7 876
imp 8335 89
all 8336
imp 8337 89
+ 7871 1
= 8339 876
imp 8340 89
imp 8338 8341
imp 8342 89
imp 8343 1457
imp 8334 8344
all 8345
all 8346
all 8347
= 1439 1671
imp 8349 89
imp 1437 8350
imp 8351 89
= 1448 1671
imp 8353 89
imp 1447 8354
imp 8355 89
imp 8356 1457
imp 8352 8357
all 8358
all 8359
all 8360
all 8361
spec 1464 255 2388
spec 8362 142 8363
spec 8348 127 8364
spec 8324 5 8365
spec 8299 1 8366
spec 8278 17 8367
mp 8259 8368 2388
mp 8246 8369 2388
mp 1492 2388 2388
intro 8371
intro 8372
mp 8254 8370 8373
intro 8374
dne 8375
subst 8251 5 17 8376 2388
intro 8377
mp 1437 2388 2388
mp 8238 8379 2388
intro 8380
mp 8246 8378 8381
mp 1443 2388 8382
intro 8383
gen 8384
mp 8240 2388 8385
intro 8386
dne 8387
intro 8388
mp 8241 2388 2388
intro 8390
intro 8391
mp 8243 2388 8392
intro 8393
dne 8394
mp 8241 8389 8395
intro 8396
mp 1497 2388 2388
intro 8398
intro 8399
mp 8243 2388 8400
intro 8401
dne 8402
mp 1497 8397 8403
intro 8404
imp 1491 7686
imp 613 8244
imp 8407 89
imp 8406 8408
mp 8407 2388 2388
intro 8410
intro 8411
mp 8409 2388 8412
intro 8413
dne 8414
mp 613 8415 2388
mp 8244 8405 8416
intro 8417
mp 1408 2388 2388
intro 8419
intro 8420
mp 1410 2388 8421
intro 8422
dne 8423
mp 1408 8418 8424
intro 8425
mp 1406 2388 2388
intro 8427
intro 8428
mp 1410 2388 8429
intro 8430
dne 8431
mp 1406 8426 8432
intro 8433
mp 1411 8434 2388
mp 8237 2388 8435
intro 8436
gen 8437
mp 1413 8233 8438
intro 8439
dne 8440
intro 8441
intro 8442
intro 8443
gen 8444
gen 8445
gen 8446
gen 8447
mp 1472 8226 8448
intro 8449
= 255 208
imp 8451 89
all 8452
spec 591 142 2388
= 371 276
imp 8455 89
all 8456
imp 8457 89
= 371 253
imp 8459 89
all 8460
imp 8461 89
= 254 5
imp 8463 89
all 8464
imp 8465 89
imp 8466 514
imp 8462 8467
spec 2429 183 2430
spec 8468 142 8469
imp 112 505
spec 190 0 2388
spec 8471 17 8472
mp 7626 8473 7628
mp 8458 8470 8474
intro 8379
intro 8476
mp 1442 2388 8477
intro 8478
dne 8479
mp 1437 8475 8480
mp 7662 8454 8481
= 142 17
imp 1453 89
imp 8483 8484
imp 8485 89
= 254 6
imp 8487 89
all 8488
imp 8489 89
* 208 142
+ 8491 127
= 8492 472
imp 8493 89
imp 8490 8494
imp 8495 89
* 208 17
+ 8497 5
= 8498 472
imp 8499 89
imp 188 8500
imp 8501 89
= 128 255
imp 8503 89
all 8504
imp 8505 89
= 4508 127
imp 8507 89
all 8508
imp 8509 89
= 8 472
imp 8511 89
all 8512
imp 8513 89
= 255 1
imp 8514 8515
imp 4525 8516
spec 229 142 2388
spec 8517 17 8518
= 444 183
imp 8520 89
all 8521
imp 8522 89
* 6 127
+ 8524 17
= 8525 391
+ 58 142
= 8527 391
imp 8528 617
imp 8526 8529
imp 8523 8530
= 254 276
imp 8532 89
all 8533
imp 8534 89
* 183 5
+ 8536 127
= 8537 843
* 183 1
+ 8539 255
= 8540 843
imp 8541 219
imp 8538 8542
imp 8535 8543
all 8544
= 4933 253
imp 8546 89
all 8547
imp 8548 89
* 276 5
+ 8550 142
= 8551 876
= 282 876
imp 8553 219
imp 8552 8554
imp 8549 8555
all 8556
all 8557
= 262 1671
= 265 1671
imp 8560 219
imp 8559 8561
imp 260 8562
all 8563
all 8564
all 8565
= 262 1831
= 265 1831
imp 8568 219
imp 8567 8569
imp 260 8570
all 8571
all 8572
all 8573
all 8574
spec 274 472 2388
spec 8575 1 8576
spec 8566 5 8577
spec 8558 127 8578
spec 8545 17 8579
spec 8531 142 8580
mp 188 8581 2388
mp 8499 8582 2388
mp 8493 8583 2388
mp 8510 8519 8584
= 4933 183
imp 8586 89
all 8587
imp 8588 89
* 6 255
+ 8590 142
= 8591 391
+ 58 17
= 8593 391
imp 8594 8514
imp 8592 8595
imp 8589 8596
= 5837 276
imp 8598 89
all 8599
imp 8600 89
+ 8536 255
= 8602 843
+ 8539 127
= 8604 843
imp 8605 219
imp 8603 8606
imp 8601 8607
all 8608
+ 1115 1
= 8610 253
imp 8611 89
all 8612
imp 8613 89
+ 8550 472
= 8615 876
imp 8616 8554
imp 8614 8617
all 8618
all 8619
spec 8566 127 8577
spec 8620 5 8621
spec 8609 142 8622
spec 8597 17 8623
mp 8490 8624 2388
mp 8493 8625 2388
mp 8499 8626 2388
mp 8506 8585 8627
mp 8483 2388 8628
+ 8491 5
= 8492 8630
+ 1 142
= 8632 42
imp 8633 8483
+ 1 255
= 8635 13
imp 8636 8293
all 8637
spec 46 127 2388
spec 8638 5 8639
spec 8634 8491 8640
= 8591 1
= 391 1
= 8525 8593
refl 142
law 8645
subst 3094 142 17 8628 8646
refl 8498
law 8648
subst 8644 17 142 8647 8649
= 1 8525
subst 8651 8498 472 2388 8649
subst 8643 8498 8630 8650 8652
subst 8642 472 8630 8653 2388
mp 8631 8641 8654
mp 1453 8629 8655
intro 8656
intro 8657
mp 8499 2388 2388
intro 8659
intro 8660
mp 8501 2388 8661
intro 8662
dne 8663
mp 8499 8658 8664
intro 8665
mp 188 2388 2388
intro 8667
intro 8668
mp 8501 2388 8669
intro 8670
dne 8671
mp 188 8666 8672
intro 8673
+ 3717 17
= 8675 391
imp 8676 89
imp 4649 8677
imp 8678 89
subst 8679 255 208 2388 2388
mp 8502 8674 8680
intro 8681
mp 8493 2388 2388
intro 8683
intro 8684
mp 8495 2388 8685
intro 8686
dne 8687
mp 8493 8682 8688
intro 8689
mp 8490 2388 2388
intro 8691
intro 8692
mp 8495 2388 8693
intro 8694
dne 8695
mp 8490 8690 8696
intro 8697
= 4933 5
imp 8699 89
all 8700
imp 8701 89
+ 7286 142
= 8703 391
imp 8704 89
imp 8702 8705
imp 8706 89
subst 8707 255 208 2388 2388
mp 8496 8698 8708
mp 8486 2388 8709
intro 8710
gen 8711
mp 8453 8482 8712
intro 8713
dne 8714
intro 8715
intro 8716
gen 8717
gen 8718
gen 8719
gen 8720
gen 8721
gen 8722
mp 1465 8450 8723
intro 8724
= 1207 142
imp 8726 89
imp 668 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 514 8735
spec 1219 5 2388
spec 8736 1 8737
mp 514 8738 4728
imp 7969 89
imp 1491 206
imp 1452 89
all 8742
imp 8743 89
imp 613 8744
imp 8745 89
imp 8741 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
spec 8749 5 2388
imp 1411 8163
imp 1452 8068
all 8754
imp 8173 8094
all 8756
all 8757
spec 1422 127 2388
spec 8758 17 8759
spec 8755 5 8760
spec 8753 1 8761
mp 1211 8762 2388
mp 1418 8752 8763
intro 8764
mp 8751 2388 8765
intro 8766
gen 8767
mp 1213 2388 8768
intro 8769
dne 8770
mp 8740 2388 8771
intro 8772
gen 8773
mp 1216 8739 8774
intro 8775
dne 8776
mp 1431 2388 8777
intro 8778
= 0 0
imp 206 8780
+ 2336 1
= 8782 17
imp 8783 89
imp 249 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 514 8789
imp 8790 89
imp 8781 8791
imp 8792 89
spec 1429 0 2388
intro 4724
mp 8781 2388 8795
spec 2414 1 2415
mp 514 8797 2388
refl 1
law 8799
subst 1153 1 0 2388 8800
mp 2412 8798 8801
intro 8802
dne 8803
intro 8804
mp 8790 8796 8805
intro 8806
mp 8793 8794 8807
intro 8808
mp 1431 2388 8809
intro 8810
mp 207 8779 8811
intro 8812
dne 8813
gen 8814
gen 8815
mp 1433 8725 8816
intro 8817
= 371 183
imp 8819 89
all 8820
imp 8821 89
imp 201 514
imp 8822 8823
spec 2429 208 2430
spec 8824 17 8825
spec 8471 1 8472
mp 112 8827 4721
mp 505 8826 8828
mp 1210 2388 7637
intro 8830
dne 8831
mp 668 8829 8832
mp 723 2416 8833
mp 2411 8834 2445
intro 8835
dne 8836
intro 8837
mp 1402 2388 8838
spec 1412 1 2388
mp 1211 8840 2388
intro 8841
intro 8842
mp 1415 8839 8843
intro 8844
intro 8845
gen 8846
gen 8847
gen 8848
gen 8849
mp 1423 8818 8850
intro 8851
+ 127 69
+ 0 70
= 8853 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
spec 1307 1 2388
spec 1306 5 8862
+ 142 69
= 8864 8854
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
+ 142 70
= 8853 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
+ 142 163
+ 255 523
= 8880 8881
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
+ 255 163
+ 17 523
= 8889 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 8880 8890
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8897 8904
imp 8888 8905
+ 255 1342
= 8907 1354
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
= 8907 1345
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 1352 8921
imp 8914 8922
all 8923
spec 1340 1 2388
spec 1339 5 8925
spec 8924 17 8926
spec 8906 0 8927
+ 127 70
= 8864 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
= 1297 8881
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8897 8943
spec 1364 1 2388
spec 1363 17 8945
spec 8944 5 8946
= 70 255
imp 8948 89
all 8949
imp 8950 89
+ 255 7129
+ 17 3317
= 8952 8953
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 8897
imp 8951 8961
= 523 472
imp 8963 89
all 8964
imp 8965 89
+ 127 7850
+ 17 4577
= 8967 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 1352
imp 8966 8976
all 8977
spec 1374 1 2388
spec 1373 127 8979
spec 8978 17 8980
spec 8962 5 8981
mp 1384 2388 2388
intro 8983
intro 8984
mp 1386 2388 8985
intro 8986
dne 8987
mp 727 2388 2388
intro 8989
intro 8990
mp 1383 8988 8991
intro 8992
dne 8993
mp 727 8982 8994
mp 1319 8995 2388
mp 8936 8947 8996
mp 8879 8928 8997
spec 1377 1 2388
spec 1376 17 8999
mp 399 2388 2388
intro 9001
intro 9002
mp 1386 2388 9003
intro 9004
dne 9005
mp 399 9000 9006
mp 8871 8998 9007
mp 8861 8863 9008
mp 553 2388 9009
mp 727 2388 8994
imp 476 399
imp 621 9012
all 9013
imp 9014 89
imp 8951 9015
imp 9016 89
imp 9017 89
imp 6913 9018
mp 9017 2388 2388
intro 9020
intro 9021
mp 9019 2388 9022
intro 9023
dne 9024
mp 9014 2388 2388
intro 9026
intro 9027
mp 9016 9025 9028
intro 9029
dne 9030
spec 9013 1 9031
+ 255 69
= 9033 8854
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
spec 1306 127 8862
= 9033 8872
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
+ 472 163
= 9049 8881
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
= 9049 8890
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 8897 9063
imp 9056 9064
+ 391 1342
= 9066 1354
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
= 9066 1345
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 1352 9080
imp 9073 9081
all 9082
spec 1339 127 8925
spec 9083 17 9084
spec 9065 0 9085
+ 255 70
= 8864 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
spec 8944 127 8946
= 70 472
imp 9096 89
all 9097
imp 9098 89
= 7851 8968
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 8897
imp 9099 9107
= 523 391
imp 9109 89
all 9110
imp 9111 89
+ 127 7871
+ 17 5196
= 9113 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 1352
imp 9112 9122
all 9123
spec 1373 142 8979
spec 9124 17 9125
spec 9108 127 9126
mp 621 9127 2388
+ 142 3317
= 8952 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
+ 472 7850
= 9137 8968
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
+ 17 7850
+ 472 4577
= 9145 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9144 9153
+ 17 7871
= 9155 7873
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9121 9162
all 9163
spec 1364 142 2388
spec 9164 127 9165
spec 9154 17 9166
mp 9136 9167 2388
mp 7847 9128 9168
mp 9094 9095 9169
mp 9048 9086 9170
mp 399 9000 2388
mp 8871 9171 9172
mp 9040 9041 9173
mp 727 9032 9174
mp 621 9175 2388
intro 9176
intro 9177
gen 9178
mp 1389 9011 9179
intro 9180
mp 1392 9010 9181
intro 9182
intro 9183
intro 9184
gen 9185
gen 9186
gen 9187
gen 9188
mp 1401 8852 9189
intro 9190
+ 0 1344
= 1343 9192
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
+ 17 8002
= 9200 1298
imp 9201 89
all 9202
imp 9203 89
spec 9197 0 2388
+ 5 2337
= 9206 8854
spec 9202 1 2388
= 9200 1
+ 0 163
= 1 9210
= 9210 1
+ 0 2615
spec 3 2615 2388
= 9210 2
refl 8854
law 9216
subst 9215 70 2615 3720 9217
subst 9212 9213 2615 9214 9218
subst 9211 8854 2615 9219 9217
subst 4731 2615 8854 9220 3720
subst 1454 70 8854 9221 4746
= 9200 25
refl 9206
law 9224
subst 9223 2337 0 4739 9225
subst 9209 2768 5 2774 9226
subst 9209 5 8854 9222 9227
mp 9207 9208 9228
intro 9229
mp 9204 9205 9230
intro 9231
mp 9199 2388 9232
intro 9233
gen 9234
mp 1166 2388 9235
intro 9236
dne 9237
intro 9238
gen 9239
gen 9240
mp 1378 9191 9241
intro 9242
+ 127 3317
= 7839 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
+ 142 4577
= 7851 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
+ 472 7871
+ 255 5196
= 9260 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
* 391 602
+ 255 9269
= 9270 9252
imp 9271 89
all 9272
imp 9273 89
spec 9266 69 2388
* 472 69
+ 142 9276
* 472 70
+ 127 9278
= 9277 9279
spec 9272 70 2388
= 9270 1
* 6690 5
+ 142 9283
* 391 127
* 9285 17
+ 255 9286
= 9287 1
+ 255 6690
= 9289 1
= 7839 1
+ 127 7128
* 9285 5
+ 142 9293
= 9294 1
* 17 472
* 1 9296
+ 9297 127
* 391 163
+ 142 9299
= 1 9300
= 9300 1
+ 127 9297
= 143 8632
spec 15 127 2388
spec 9304 9297 9305
= 9300 143
= 9299 1
* 472 2615
* 391 3710
= 9310 1
* 1 6690
* 5 9285
= 9313 59
spec 5214 17 5215
refl 9312
law 9316
subst 9314 6690 9296 9315 9317
* 1 472
* 9319 17
* 5 391
* 9321 1
* 5 4577
= 9322 9323
spec 85 472 7405
spec 9324 17 9325
* 3317 17
* 7850 127
= 9328 3717
spec 5214 1 5215
refl 9327
law 9331
subst 9329 3317 9319 9330 9332
= 1 9328
* 7850 1
* 391 59
= 9335 9336
* 7871 1
* 843 59
= 9338 9339
all 9340
spec 86 472 2388
spec 9341 1 9342
spec 9337 17 9343
subst 9334 9327 9309 9344 9332
subst 9311 9327 9320 9333 9345
subst 9311 9320 9312 9326 9346
subst 9311 9312 9297 9318 9347
= 9299 4577
refl 9278
law 9350
subst 9349 70 2615 3720 9351
subst 9308 9309 9297 9348 9352
refl 9279
law 9354
subst 9307 9278 9297 9353 9355
subst 9302 9303 9298 9306 9356
subst 9301 9279 9298 9357 9355
= 9294 143
= 9293 1
* 9296 1
* 127 391
* 9362 5
= 9363 1
* 17 9319
* 127 9321
= 9366 1
* 2615 472
spec 7434 472 7435
* 70 472
* 163 391
= 9371 5213
refl 9370
law 9373
subst 9372 70 2615 3720 9374
= 1 9371
spec 7305 472 7445
subst 9376 9370 9365 9377 9374
subst 9367 9370 9368 9375 9378
subst 9367 9368 9297 9369 9379
* 17 3317
* 127 7850
= 9382 523
refl 9381
law 9384
subst 9383 3317 9319 9330 9385
* 9362 1
* 127 4577
= 9387 9388
spec 7443 472 7444
spec 9389 1 9390
subst 9364 9381 9365 9386 9391
subst 9364 9365 9297 9380 9392
= 9293 64
refl 7128
law 9395
subst 9394 6690 9296 9315 9396
subst 9360 9361 9297 9393 9397
refl 9292
law 9399
subst 9359 7128 9297 9398 9400
subst 9295 9303 9298 9306 9401
subst 9295 9298 9279 9358 9402
+ 142 64
= 7839 9404
= 1 9285
refl 6690
law 9407
subst 9406 6690 255 2388 9408
refl 1312
law 9410
subst 9405 255 6690 9409 9411
subst 9291 9292 9279 9403 9412
subst 9290 1312 9279 9413 2388
+ 255 2615
= 9287 9415
refl 9284
law 9417
subst 9416 6690 255 2388 9418
subst 9288 1310 9279 9414 9419
* 5 9296
+ 9421 142
= 1 9287
+ 142 9421
= 4508 8635
spec 15 142 2388
spec 9425 9421 9426
= 9287 4508
= 9286 1
* 9296 5
* 9362 17
= 9431 1
* 5 472
* 17 9433
* 17 391
* 127 9435
= 9436 1
* 2640 472
= 7427 7450
spec 7306 17 7307
spec 9439 472 9440
* 69 472
* 602 391
= 9443 5213
refl 9442
law 9445
subst 9444 69 2640 6664 9446
= 1 9443
= 1533 7382
spec 7443 5 7444
spec 9449 472 9450
subst 9448 9442 9434 9451 9446
subst 9437 9442 9438 9447 9452
subst 9437 9438 9421 9441 9453
* 17 7129
* 391 17
* 127 9456
= 9457 523
spec 5214 5 5215
refl 9455
law 9460
subst 9458 7129 9433 9459 9461
spec 9389 5 9390
subst 9432 9455 9434 9462 9463
subst 9432 9434 9421 9454 9464
= 9286 2615
refl 9283
law 9467
subst 9466 6690 9296 9315 9468
subst 9429 9430 9421 9465 9469
subst 9428 9283 9421 9470 9418
subst 9288 9424 9422 9427 9471
subst 9423 9284 9422 9472 9418
= 9270 4508
= 9269 1
* 472 2640
* 391 1575
= 9477 1
* 5 6690
* 17 9285
= 9480 70
refl 9479
law 9482
subst 9481 6690 9296 9315 9483
* 9433 17
* 9435 1
* 17 4577
= 9486 9487
spec 7306 472 7307
spec 9488 17 9489
* 7129 17
* 9456 127
= 9492 3717
refl 9491
law 9494
subst 9493 7129 9433 9459 9495
= 1 9492
* 9456 1
* 391 70
= 9498 9499
spec 9341 5 9342
spec 9500 17 9501
subst 9497 9491 9476 9502 9495
subst 9478 9491 9485 9496 9503
subst 9478 9485 9479 9490 9504
subst 9478 9479 9421 9484 9505
= 9269 4577
refl 9276
law 9508
subst 9507 69 2640 6664 9509
subst 9475 9476 9421 9506 9510
refl 9277
law 9512
subst 9474 9276 9421 9511 9513
subst 9282 9424 9422 9427 9514
subst 9282 9422 9284 9473 9515
subst 9282 9284 9279 9420 9516
mp 9280 9281 9517
intro 9518
mp 9274 9275 9519
intro 9520
mp 9268 2388 9521
intro 9522
gen 9523
mp 1315 2388 9524
intro 9525
dne 9526
mp 9259 2388 9527
intro 9528
gen 9529
mp 1318 2388 9530
intro 9531
dne 9532
mp 9251 2388 9533
intro 9534
gen 9535
mp 1368 2388 9536
intro 9537
dne 9538
intro 9539
intro 9540
gen 9541
gen 9542
gen 9543
gen 9544
mp 1375 9243 9545
intro 9546
spec 7845 1 2388
= 1345 1343
spec 7833 5 2388
+ 142 7121
= 1 9551
refl 1343
law 9553
subst 9552 1343 1345 2388 9554
mp 9549 9550 9555
intro 9556
mp 7835 9548 9557
intro 9558
mp 7847 2388 9559
intro 9560
gen 9561
mp 1348 2388 9562
intro 9563
dne 9564
mp 7838 2388 9565
intro 9566
gen 9567
mp 1351 2388 9568
intro 9569
dne 9570
intro 9571
gen 9572
gen 9573
gen 9574
mp 1365 9547 9575
intro 9576
= 8952 9244
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
= 9137 9252
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
+ 391 7871
= 9592 9261
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
* 876 5
+ 843 9600
+ 472 6099
= 9601 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
* 843 148
+ 391 9610
= 9611 9261
imp 9612 89
all 9613
imp 9614 89
spec 9607 150 2388
* 391 150
+ 472 9617
* 391 25
+ 142 9619
= 9618 9620
spec 9613 25 2388
= 9611 1
+ 472 9285
+ 9624 7850
* 843 142
+ 391 9626
* 843 17
+ 9627 9628
= 9629 1
+ 255 9456
+ 9631 7850
+ 472 8329
+ 9633 9628
= 9634 1
+ 7851 9456
+ 472 9628
+ 9637 8329
= 9638 1
+ 9252 9456
+ 255 7871
+ 9641 8329
= 9642 1
+ 9435 142
+ 5213 9644
* 843 150
+ 255 9646
= 1 9647
= 9647 1
+ 5213 9435
+ 142 9650
* 5 843
* 127 843
+ 9652 9653
+ 255 9654
= 9655 1
+ 142 9435
+ 5213 9657
+ 255 9653
+ 9652 9659
+ 9652 1
= 9660 9661
spec 9425 9435 9426
refl 9658
law 9664
subst 9662 9657 9644 9663 9665
+ 255 9661
+ 9652 4508
= 9667 9668
+ 472 8
+ 5 4521
= 9670 9671
all 9672
spec 34 142 2388
spec 9673 5213 9674
spec 9669 9435 9675
subst 9656 9658 9645 9666 9676
= 9647 4508
= 9646 1
* 391 42
+ 5 127
* 843 9681
= 9682 1
+ 4577 9456
+ 7871 8329
= 9685 1
+ 5213 9456
+ 9652 8329
= 9688 9661
* 1 843
= 5196 9690
spec 66 391 2388
spec 9691 17 9692
refl 9687
law 9694
subst 9689 9456 9435 9693 9695
+ 1 8329
= 9685 9697
spec 9691 1 9692
refl 9684
law 9700
subst 9698 4577 5213 9699 9701
subst 9686 9687 9650 9696 9702
* 843 8
+ 7871 5196
= 9704 9705
* 876 8
+ 9600 6099
= 9707 9708
all 9709
spec 74 391 2388
spec 9710 1 9711
spec 9706 17 9712
subst 9683 9684 9650 9703 9713
= 9646 5196
= 128 5819
spec 15 17 2388
spec 9716 1 9717
refl 9619
law 9719
subst 9715 25 42 9718 9720
subst 9679 9680 9650 9714 9721
refl 9620
law 9723
subst 9678 9619 9650 9722 9724
subst 9649 9651 9645 9677 9725
subst 9648 9620 9645 9726 9724
+ 5213 142
+ 9728 9435
+ 9652 255
+ 9730 9653
= 9731 1
+ 9730 1
= 9733 9668
* 17 876
+ 9735 5
+ 9736 1
+ 9735 8
= 9737 9738
all 9739
spec 23 5213 2388
spec 9740 142 9741
spec 9734 9435 9742
subst 9732 9658 9645 9666 9743
+ 9728 9456
+ 9730 8329
= 9746 9733
refl 9745
law 9748
subst 9747 9456 9435 9693 9749
= 9642 9697
= 9641 1
+ 142 5213
spec 9425 5213 9426
= 9641 4508
refl 9252
law 9756
subst 9755 4577 5213 9699 9757
subst 9752 9753 9728 9754 9758
refl 9640
law 9760
subst 9751 9252 9728 9759 9761
subst 9643 9745 9729 9750 9762
subst 9643 9729 9645 9744 9763
subst 9643 9645 9620 9727 9764
= 9638 9697
refl 9636
law 9767
subst 9766 7851 9252 2388 9768
subst 9639 9640 9620 9765 9769
+ 9435 255
+ 9321 9771
= 1 9638
+ 9321 255
+ 9774 9435
* 17 843
+ 9776 472
+ 9777 9653
= 9778 1
+ 255 9435
+ 9321 9780
+ 472 9653
+ 9776 9782
+ 9776 1
= 9783 9784
+ 1 472
= 4521 9786
spec 15 255 2388
spec 9787 9435 9788
refl 9781
law 9790
subst 9785 9780 9771 9789 9791
+ 9777 1
+ 9776 4521
= 9793 9794
* 127 876
+ 9796 5
+ 9797 1
+ 9796 8
= 9798 9799
all 9800
spec 23 9321 2388
spec 9801 255 9802
spec 9795 9435 9803
subst 9779 9781 9772 9792 9804
+ 9774 9456
+ 9777 8329
= 9807 9793
refl 9806
law 9809
subst 9808 9456 9435 9693 9810
= 9637 1
+ 255 9321
spec 9787 9321 9788
= 9637 4521
spec 9691 5 9692
refl 7851
law 9817
subst 9815 7850 9321 9816 9818
subst 9812 9813 9774 9814 9819
subst 9766 7851 9774 9820 9768
subst 9639 9806 9775 9811 9821
subst 9639 9775 9772 9805 9822
subst 9773 9636 9772 9823 9768
+ 9771 9321
+ 9653 472
+ 9826 9776
= 9827 1
+ 9435 9774
+ 9653 9784
+ 9653 1
+ 9776 9831
= 9830 9832
* 142 876
+ 9834 8
+ 9834 1
+ 5 9836
= 9835 9837
all 9838
spec 34 9435 2388
spec 9839 9321 9840
spec 9833 255 9841
+ 9435 9813
+ 472 9776
+ 9653 9844
= 9845 9831
refl 9843
law 9847
subst 9846 9813 9774 9814 9848
+ 9826 1
+ 9653 4521
= 9850 9851
+ 9834 5
+ 9853 1
= 9854 9835
all 9855
spec 23 9435 2388
spec 9856 255 9857
spec 9852 9321 9858
subst 9828 9843 9829 9849 9859
subst 9828 9829 9772 9842 9860
+ 9771 7850
+ 9826 9628
= 9863 9850
refl 9862
law 9865
subst 9864 7850 9321 9816 9866
+ 1 9628
= 9634 9868
= 9633 1
= 9633 4521
refl 9631
law 9872
subst 9871 9456 9435 9693 9873
subst 9870 9780 9771 9789 9874
refl 9632
law 9876
subst 9869 9631 9771 9875 9877
subst 9635 9862 9825 9867 9878
subst 9635 9825 9772 9861 9879
subst 9635 9772 9636 9824 9880
subst 9635 9636 9620 9770 9881
= 9629 9868
refl 9625
law 9884
subst 9883 9624 9631 2388 9885
subst 9630 9632 9620 9882 9886
+ 9362 472
+ 9321 9888
= 1 9629
+ 9888 9321
* 142 843
+ 9892 391
+ 9893 9776
= 9894 1
+ 9321 472
+ 9362 9896
+ 9892 9784
+ 9892 1
+ 9776 9899
= 9898 9900
* 255 876
+ 9902 8
+ 9902 1
+ 5 9904
= 9903 9905
all 9906
spec 34 9362 2388
spec 9907 9321 9908
spec 9901 472 9909
+ 472 9321
+ 9362 9911
+ 391 9776
+ 9892 9913
= 9914 9899
+ 391 1
+ 1 391
= 9916 9917
spec 15 472 2388
spec 9918 9321 9919
refl 9912
law 9921
subst 9915 9911 9896 9920 9922
+ 9893 1
+ 9892 9916
= 9924 9925
+ 9902 5
+ 9927 1
= 9928 9903
all 9929
spec 23 9362 2388
spec 9930 472 9931
spec 9926 9321 9932
subst 9895 9912 9897 9923 9933
subst 9895 9897 9889 9910 9934
+ 9888 7850
+ 9893 9628
= 9937 9924
refl 9936
law 9939
subst 9938 7850 9321 9816 9940
= 9627 1
+ 472 9362
spec 9918 9362 9919
= 9627 9916
spec 9691 127 9692
refl 9624
law 9947
subst 9945 9285 9362 9946 9948
subst 9942 9943 9888 9944 9949
subst 9883 9624 9888 9950 9885
subst 9630 9936 9891 9941 9951
subst 9630 9891 9889 9935 9952
subst 9890 9625 9889 9953 9885
+ 9321 9362
+ 472 9955
+ 9776 9892
+ 391 9957
= 9958 1
+ 9321 9943
+ 391 9892
+ 9776 9961
= 9962 9784
refl 9960
law 9964
subst 9963 9943 9888 9944 9965
+ 391 9784
+ 9776 9916
= 9967 9968
+ 843 8
+ 843 1
+ 5 9971
= 9970 9972
all 9973
spec 34 472 2388
spec 9974 9321 9975
spec 9969 9362 9976
subst 9959 9960 9889 9966 9977
= 9611 9916
= 9610 1
* 391 9681
+ 17 142
* 843 9982
= 9983 1
+ 7850 9285
+ 9628 9626
= 9986 1
+ 9321 9285
+ 9776 9626
= 9989 9784
refl 9988
law 9991
subst 9990 9285 9362 9946 9992
+ 1 9626
= 9986 9994
refl 9985
law 9996
subst 9995 7850 9321 9816 9997
subst 9987 9988 9955 9993 9998
* 843 25
+ 9628 5196
= 10000 10001
spec 9710 5 9711
spec 10002 127 10003
subst 9984 9985 9955 9999 10004
= 9610 5196
spec 9304 5 9305
refl 9617
law 10008
subst 10006 150 9681 10007 10009
subst 9980 9981 9955 10005 10010
refl 9618
law 10012
subst 9979 9617 9955 10011 10013
subst 9623 9956 9889 9978 10014
subst 9623 9889 9625 9954 10015
subst 9623 9625 9620 9887 10016
mp 9621 9622 10017
intro 10018
mp 9615 9616 10019
intro 10020
mp 9609 2388 10021
intro 10022
gen 10023
mp 9255 2388 10024
intro 10025
dne 10026
mp 9599 2388 10027
intro 10028
gen 10029
mp 9258 2388 10030
intro 10031
dne 10032
mp 9591 2388 10033
intro 10034
gen 10035
mp 1315 2388 10036
intro 10037
dne 10038
mp 9584 2388 10039
intro 10040
gen 10041
mp 1318 2388 10042
intro 10043
dne 10044
intro 10045
intro 10046
gen 10047
gen 10048
gen 10049
gen 10050
mp 1341 9577 10051
intro 10052
+ 127 161
= 1344 10054
imp 10055 89
all 10056
imp 10057 89
= 1344 161
imp 10059 89
all 10060
imp 10061 89
+ 142 5
= 1311 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 3104
imp 7065 10068
= 3317 18
imp 10070 89
all 10071
imp 10072 89
imp 10073 3321
imp 4557 10074
all 10075
spec 1295 127 2388
spec 10076 17 10077
spec 10069 163 10078
= 163 163
spec 10060 5 2388
refl 163
law 10082
mp 10080 10081 10083
intro 10084
mp 10062 10079 10085
= 523 1297
spec 10056 1 2388
= 1342 1
= 1 10054
refl 1297
law 10091
subst 10090 1297 1298 2388 10092
+ 0 1342
= 1 10094
= 10094 1
+ 0 3717
spec 3 3717 2388
= 10094 2
refl 1298
law 10100
subst 10099 523 3717 7411 10101
subst 10096 10097 3717 10098 10102
subst 10095 1298 3717 10103 10101
subst 10089 3717 1298 10104 7411
subst 10089 1298 1297 10093 10105
mp 10087 10088 10106
intro 10107
mp 10058 10086 10108
mp 1369 2388 10109
intro 10110
gen 10111
mp 1301 2388 10112
intro 10113
dne 10114
mp 527 2388 10115
intro 10116
gen 10117
mp 1304 2388 10118
intro 10119
dne 10120
intro 10121
gen 10122
gen 10123
mp 1308 10053 10124
intro 10125
= 523 2822
imp 10127 89
all 10128
imp 10129 89
= 1344 18
imp 10131 89
all 10132
imp 10133 89
imp 10134 7059
imp 6654 10135
= 1311 18
imp 10137 89
all 10138
imp 10139 89
imp 10140 7065
imp 3908 10141
all 10142
spec 1290 17 2388
spec 10143 1 10144
spec 10136 5 10145
mp 1171 10146 2388
subst 7059 8 13 2860 2388
mp 10130 10147 10148
intro 10149
intro 10150
gen 10151
gen 10152
gen 10153
mp 1296 10126 10154
intro 10155
= 1344 5818
imp 10157 89
all 10158
= 1311 127
imp 10160 89
all 10161
imp 10162 89
+ 1721 1
= 10164 142
imp 10165 89
all 10166
imp 10167 89
spec 102 142 2388
subst 4557 0 17 2445 10169
intro 10170
= 128 0
imp 10172 89
all 10173
imp 10174 89
spec 1195 17 2388
+ 4849 1
+ 0 142
= 10177 10178
imp 10179 89
all 10180
imp 10181 89
+ 10063 1
+ 0 5
= 10183 10184
imp 10185 89
all 10186
imp 10187 89
= 143 0
imp 10189 89
all 10190
imp 10191 89
imp 10188 10192
+ 705 1
= 10194 18
imp 10195 89
all 10196
imp 10197 89
imp 10198 4699
all 10199
spec 181 17 2388
spec 10200 0 10201
spec 10193 127 10202
= 10164 10178
imp 10204 89
all 10205
imp 10206 89
= 10177 1721
imp 10208 89
all 10209
imp 10210 89
+ 142 255
+ 10212 1
= 10213 4819
imp 10214 89
all 10215
imp 10216 89
+ 4819 1
= 10218 5
imp 10219 89
all 10220
imp 10221 89
= 10213 5
imp 10223 89
all 10224
imp 10225 89
imp 10222 10226
imp 10217 10227
+ 0 127
+ 255 472
+ 10230 1
= 10231 17
imp 10232 89
all 10233
imp 10234 89
= 10231 5
imp 10236 89
all 10237
imp 10238 89
imp 123 10239
imp 10235 10240
all 10241
+ 17 127
spec 140 10243 2388
spec 10242 5818 10244
spec 10228 10229 10245
= 10243 5818
= 4849 1
imp 10248 10226
spec 125 10243 2388
spec 10249 5818 10250
= 1 1721
spec 9304 17 9305
refl 5818
law 10254
subst 10252 5818 10243 10253 10255
mp 10247 10251 10256
mp 10211 10246 10257
= 143 10178
imp 10259 89
all 10260
imp 10261 89
= 10218 255
imp 10263 89
all 10264
imp 10265 89
imp 4703 10222
imp 10266 10267
+ 5716 1
= 10269 17
imp 10270 89
all 10271
imp 10272 89
= 10269 5
imp 10274 89
all 10275
imp 10276 89
imp 123 10277
imp 10273 10278
all 10279
spec 140 5818 2388
spec 10280 127 10281
spec 10268 10229 10282
mp 10168 10283 2388
= 127 10229
= 142 1
imp 10286 4703
spec 125 127 2388
spec 10287 10229 10288
= 1 10178
spec 3 127 2388
refl 10229
law 10292
subst 10290 10229 127 10291 10293
mp 10285 10289 10294
mp 10262 10284 10295
mp 10207 10258 10296
mp 10182 10203 10297
mp 10175 10176 10298
mp 1221 10171 10299
intro 10300
= 8269 142
imp 10302 89
all 10303
imp 10304 89
= 10164 1309
imp 10306 89
all 10307
imp 10308 89
= 10218 6690
imp 10310 89
all 10311
imp 10312 89
+ 6690 1
= 10314 5
imp 10315 89
all 10316
imp 10317 89
imp 10318 10222
imp 10313 10319
spec 10280 1344 10281
spec 10320 127 10321
= 5818 1344
= 1721 1
imp 10324 10222
spec 125 5818 2388
spec 10325 1344 10326
= 1 1309
refl 1344
law 10329
subst 10328 1344 5818 2388 10330
mp 10323 10327 10331
mp 10309 10322 10332
= 8057 142
imp 10334 89
all 10335
imp 10336 89
= 8269 7121
imp 10338 89
all 10339
imp 10340 89
* 472 127
= 10314 10342
imp 10343 89
all 10344
imp 10345 89
+ 10342 1
= 10347 5
imp 10348 89
all 10349
imp 10350 89
imp 10351 10318
imp 10346 10352
+ 9285 1
= 10354 17
imp 10355 89
all 10356
imp 10357 89
= 10354 5
imp 10359 89
all 10360
imp 10361 89
imp 123 10362
imp 10358 10363
all 10364
spec 140 1344 2388
spec 10365 1342 10366
spec 10353 127 10367
= 4508 255
imp 10369 89
all 10370
imp 10371 89
= 4521 472
imp 10373 89
all 10374
imp 10375 89
= 10314 7129
imp 10377 89
all 10378
imp 10379 89
imp 123 10380
imp 10376 10381
= 9916 391
imp 10383 89
all 10384
imp 10385 89
+ 9456 1
= 10387 7850
imp 10388 89
all 10389
imp 10390 89
imp 123 10391
imp 10386 10392
all 10393
= 9971 127
imp 10395 89
all 10396
imp 10397 89
+ 9628 1
= 10399 163
imp 10400 89
all 10401
imp 10402 89
imp 123 10403
imp 10398 10404
all 10405
all 10406
spec 172 142 2388
spec 10407 142 10408
spec 10394 1 10409
spec 10382 5 10410
spec 107 142 2388
mp 10372 10411 10412
imp 557 549
spec 221 5 2388
spec 10414 1 10415
mp 215 10416 2388
mp 219 10413 10417
mp 10341 10368 10418
= 1342 127
= 7121 1
imp 10421 10351
spec 125 1342 2388
spec 10422 127 10423
mp 10420 10424 2388
mp 10337 10419 10425
mp 10305 10333 10426
mp 10168 10301 10427
mp 10163 2388 10428
intro 10429
= 3317 142
imp 10431 89
all 10432
imp 10433 89
spec 10432 1 2388
= 7831 1721
+ 1 7129
= 10437 8632
= 7129 142
imp 10438 10439
+ 1 9456
= 10441 13
= 9456 5
imp 10442 10443
all 10444
spec 46 1311 2388
spec 10445 127 10446
spec 10440 142 10447
= 8952 1
+ 7121 1311
+ 10342 7129
= 10451 1
* 255 25
* 472 150
= 10454 1
= 10454 3317
refl 10453
law 10457
subst 10456 25 5 2388 10458
subst 10455 1309 1721 2388 10459
= 1 10454
* 472 128
+ 10342 3317
= 10462 10463
* 391 8
+ 7850 4577
= 10465 10466
all 10467
spec 74 255 2388
spec 10468 17 10469
spec 10464 1 10470
subst 10461 10453 10450 10471 10458
subst 10452 10453 1721 10460 10472
= 8952 10437
= 1 10342
refl 7121
law 10476
subst 10475 7121 142 2388 10477
refl 7831
law 10479
subst 10474 142 7121 10478 10480
subst 10449 10450 1721 10473 10481
mp 10436 10448 10482
mp 10160 10435 10483
intro 10484
mp 10434 2388 10485
intro 10486
gen 10487
mp 122 2388 10488
intro 10489
dne 10490
mp 10163 2388 10491
intro 10492
mp 215 10430 10493
intro 10494
dne 10495
mp 10163 2388 10496
intro 10497
gen 10498
mp 10159 2388 10499
intro 10500
dne 10501
mp 6654 2388 10502
intro 10503
gen 10504
mp 526 2388 10505
intro 10506
dne 10507
intro 10508
intro 10509
gen 10510
gen 10511
gen 10512
mp 1291 10156 10513
intro 10514
mp 1266 2388 2388
intro 10516
intro 10517
mp 1268 2388 10518
intro 10519
dne 10520
mp 553 2388 2388
intro 10522
intro 10523
mp 1265 10521 10524
intro 10525
dne 10526
mp 553 2388 10527
mp 1268 2388 9003
intro 10529
dne 10530
mp 399 2388 10531
imp 727 399
imp 621 10533
all 10534
imp 10535 89
imp 6710 10536
imp 10537 89
imp 10538 89
imp 6913 10539
mp 10538 2388 2388
intro 10541
intro 10542
mp 10540 2388 10543
intro 10544
dne 10545
mp 10535 2388 2388
intro 10547
intro 10548
mp 10537 10546 10549
intro 10550
dne 10551
spec 10534 1 10552
mp 727 10553 2388
mp 399 10554 2388
intro 10555
intro 10556
gen 10557
mp 1272 10532 10558
intro 10559
mp 1275 10528 10560
intro 10561
intro 10562
gen 10563
gen 10564
gen 10565
mp 1282 10515 10566
intro 10567
imp 1235 89
all 10569
imp 10570 89
imp 8053 89
all 10572
imp 10573 89
spec 10572 1 2388
imp 1411 8053
imp 1452 8080
all 10577
imp 8173 8106
all 10579
all 10580
spec 1239 127 2388
spec 10581 17 10582
spec 10578 5 10583
spec 10576 1 10584
mp 1211 10585 2388
mp 1235 10575 10586
intro 10587
mp 10574 2388 10588
intro 10589
gen 10590
mp 1213 2388 10591
intro 10592
dne 10593
mp 10571 2388 10594
intro 10595
gen 10596
mp 1216 8739 10597
intro 10598
dne 10599
mp 1258 2388 10600
intro 10601
= 5 5
imp 206 10603
+ 59 17
= 10605 17
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 201 10610
imp 10611 89
imp 514 10612
imp 10613 89
imp 10604 10614
imp 10615 89
spec 1256 5 2388
intro 2393
mp 10604 2388 10618
mp 10613 10619 8805
intro 10620
mp 10616 10617 10621
intro 10622
mp 1258 2388 10623
intro 10624
mp 207 10602 10625
intro 10626
dne 10627
gen 10628
gen 10629
mp 1260 10568 10630
intro 10631
mp 1223 2388 8838
mp 668 2388 8832
spec 1226 5 2388
mp 1210 2388 8188
intro 10636
dne 10637
mp 1208 10635 10638
intro 10639
mp 1228 10634 10640
intro 10641
intro 10642
mp 1232 10633 10643
intro 10644
intro 10645
gen 10646
gen 10647
gen 10648
gen 10649
mp 1240 10632 10650
intro 10651
spec 591 1 2388
mp 514 10653 2388
imp 7963 89
all 10655
imp 10656 89
imp 7976 89
all 10658
imp 10659 89
subst 1242 5 208 2388 2393
= 7 183
imp 10662 89
all 10663
imp 10664 89
+ 8539 5
= 10666 142
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10665 10671
imp 10672 89
imp 10673 89
all 10674
spec 578 1 2388
spec 577 17 10676
+ 8550 1
= 10678 255
imp 10679 89
imp 7605 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
= 7 256
imp 10689 89
all 10690
imp 10691 89
+ 261 1
= 10693 472
imp 10694 89
imp 10692 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
spec 10701 1 2388
imp 280 10668
imp 10705 89
spec 10683 5 2388
mp 280 2388 2388
mp 10667 10708 2388
intro 10709
mp 10706 10707 10710
intro 10711
mp 10685 10704 10712
intro 10713
mp 10703 2388 10714
intro 10715
gen 10716
mp 10669 2388 10717
intro 10718
dne 10719
intro 10720
mp 10670 2388 2388
intro 10722
intro 10723
mp 10672 2388 10724
intro 10725
dne 10726
mp 10670 10721 10727
intro 10728
mp 10665 2388 2388
intro 10730
intro 10731
mp 10672 2388 10732
intro 10733
dne 10734
mp 10665 10729 10735
intro 10736
mp 10673 10737 2388
mp 10688 2388 10738
intro 10739
gen 10740
mp 10675 10677 10741
intro 10742
dne 10743
subst 10660 208 5 10661 10744
mp 10657 2388 10745
intro 10746
gen 10747
mp 211 10654 10748
intro 10749
dne 10750
intro 10751
gen 10752
gen 10753
mp 1220 10652 10754
intro 10755
mp 102 2388 7240
spec 92 1 2388
mp 92 2388 10758
intro 2388
intro 10760
gen 10761
mp 1199 10759 10762
intro 10763
mp 1202 10757 10764
intro 10765
gen 10766
mp 1206 10756 10767
intro 10768
spec 229 1 2388
spec 228 0 10770
mp 1194 10771 2388
mp 112 10772 4721
intro 10773
gen 10774
mp 1196 10769 10775
intro 10776
intro 6938
intro 10778
gen 10779
intro 10780
gen 10781
gen 10782
mp 1191 10777 10783
intro 10784
imp 7065 1167
imp 8951 10786
spec 1175 1 2388
spec 1174 127 10788
spec 10787 17 10789
mp 727 10790 2388
mp 1369 10791 2388
mp 399 6674 10792
mp 553 10793 2388
intro 10794
intro 10795
gen 10796
intro 10797
intro 10798
gen 10799
gen 10800
gen 10801
mp 1186 10785 10802
intro 10803
= 7416 17
spec 10161 59 2388
* 255 69
= 10807 1
* 7121 5
= 10809 1
= 10809 64
refl 7168
law 10812
subst 10811 1342 127 2388 10813
subst 10810 523 17 2388 10814
= 1 10809
* 255 70
= 7122 10817
* 7129 1
* 472 59
= 10819 10820
all 10821
spec 86 142 2388
spec 10822 5 10823
spec 10818 1 10824
subst 10816 7168 7416 10825 10813
subst 10808 7168 17 10815 10826
mp 10805 10806 10827
intro 10828
mp 10163 2388 10829
intro 10830
gen 10831
mp 526 2388 10832
intro 10833
dne 10834
mp 6654 2388 10835
intro 10836
gen 10837
mp 526 2388 10838
intro 10839
dne 10840
intro 10841
intro 10842
gen 10843
gen 10844
gen 10845
mp 1176 10804 10846
intro 10847
= 4532 1125
imp 10849 89
all 10850
imp 10851 89
+ 1130 253
= 17 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10852 10858
imp 10859 89
imp 10860 89
imp 1122 10861
imp 10862 89
imp 10863 89
imp 386 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 1972 1958
imp 10873 89
imp 10874 89
imp 386 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 2073 119
imp 10883 10884
= 254 2569
imp 10886 89
all 10887
imp 10888 89
+ 2574 142
= 17 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10889 10895
imp 10896 89
imp 10897 89
imp 2566 10898
imp 10899 89
imp 10900 89
imp 386 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 2594 119
imp 10909 10910
all 10911
imp 4394 1097
imp 10913 89
imp 10914 89
imp 386 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 4405 119
imp 10923 10924
all 10925
all 10926
spec 1113 127 2388
spec 10927 183 10928
spec 10912 1 10929
spec 10885 6 10930
mp 1150 10931 2388
imp 476 6679
all 10933
= 984 1944
imp 10935 89
all 10936
imp 10937 89
+ 1949 276
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 10946 89
imp 1972 10947
imp 10948 89
imp 10949 89
imp 386 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10934 10958
imp 3047 10959
imp 836 2563
all 10961
all 10962
imp 10963 927
imp 10964 89
imp 10965 89
imp 386 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 946 2563
all 10975
all 10976
imp 10977 997
imp 10978 89
imp 10979 89
imp 386 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 403 10988
imp 10974 10989
all 10990
spec 1012 127 2388
spec 10991 17 10992
spec 10960 5 10993
mp 1108 10994 2388
mp 1068 10995 2388
mp 10872 10932 10996
intro 10997
mp 1152 2388 10998
= 254 1125
imp 11000 89
all 11001
imp 11002 89
+ 1130 142
= 17 11004
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 11003 11009
imp 11010 89
imp 11011 89
imp 1122 11012
imp 11013 89
imp 11014 89
imp 386 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
spec 10885 5 10930
mp 1150 11024 2388
imp 10934 89
imp 11026 2073
imp 3047 11027
imp 10977 966
imp 11029 89
imp 11030 89
imp 386 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 423 11039
imp 10974 11040
all 11041
spec 981 127 2388
spec 11042 17 11043
spec 11028 5 11044
mp 1108 11045 2388
mp 1070 11046 2388
mp 11023 11025 11047
intro 11048
mp 1154 10999 11049
intro 11050
intro 11051
intro 11052
gen 11053
gen 11054
gen 11055
gen 11056
mp 1163 10848 11057
intro 11058
imp 1150 119
imp 11023 11060
all 11061
all 11062
imp 1112 11063
all 11064
imp 2236 2361
imp 11066 89
imp 11067 89
imp 386 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 2247 119
imp 11076 11077
all 11078
all 11079
ind 1112
imp 2307 206
spec 470 17 2388
spec 11082 1 11083
mp 2247 11084 2388
subst 1153 1 0 11085 8800
spec 11082 5 11083
mp 11076 11087 2388
subst 1454 0 1 11086 11088
intro 11089
intro 11090
gen 11091
gen 11092
mp 11080 11081 11093
imp 10934 4925
imp 11026 1454
imp 11096 89
imp 11095 11097
imp 11098 89
imp 11099 89
imp 3047 11100
imp 11101 89
imp 11102 89
all 11103
imp 4878 209
imp 4879 119
imp 11106 89
imp 11105 11107
imp 11108 89
imp 11109 89
imp 5686 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 2073 11115
imp 914 1066
all 11117
imp 11118 209
imp 11118 89
imp 11120 119
imp 11121 89
imp 11119 11122
imp 11123 89
imp 11124 89
imp 4405 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11039 11130
all 11131
spec 1083 127 2388
spec 11132 17 11133
spec 11116 5 11134
mp 11023 11135 2388
imp 6136 89
imp 11137 89
imp 5686 11138
imp 11139 89
imp 11140 89
all 11141
imp 5259 209
imp 5260 119
imp 11144 89
imp 11143 11145
imp 11146 89
imp 11147 89
imp 5257 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 2594 11153
imp 946 3255
all 11155
all 11156
imp 11157 966
imp 11158 89
imp 11159 89
imp 386 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 1022 5275
all 11169
all 11170
imp 11171 1054
imp 11172 89
imp 11173 89
imp 386 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 1026 1066
all 11183
imp 11184 209
imp 11184 89
imp 11186 119
imp 11187 89
imp 11185 11188
imp 11189 89
imp 11190 89
imp 11182 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11168 11196
all 11197
spec 1083 142 2388
spec 11198 127 11199
spec 11154 5 11200
mp 10883 11201 2388
= 127 17
mp 6136 2388 6263
intro 11204
dne 11205
mp 4879 11206 2388
subst 1222 17 1 11207 2444
= 254 4771
imp 11209 89
all 11210
imp 11211 89
+ 4776 142
= 17 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11212 11218
imp 11219 89
imp 11220 89
imp 4848 11221
imp 11222 89
imp 11223 89
imp 386 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
= 4933 4966
imp 11233 89
all 11234
imp 11235 89
+ 4971 255
= 17 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
imp 11244 89
imp 5233 11245
imp 11246 89
imp 11247 89
imp 386 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 5257 1454
imp 11256 11257
imp 6546 119
imp 6176 11259
all 11260
spec 11261 5 2388
spec 11258 1 11262
mp 11232 11263 2388
mp 5686 11264 2388
subst 1454 1 17 11208 11265
imp 4878 5829
imp 4879 1453
imp 11268 89
imp 11267 11269
mp 11268 2388 2388
intro 11271
intro 11272
mp 11270 2388 11273
intro 11274
dne 11275
mp 4879 11276 2388
subst 10286 5 17 11266 11277
mp 11203 2388 11278
intro 11279
mp 6136 2388 6366
intro 11281
dne 11282
mp 4878 11283 2388
subst 1222 17 208 11284 2444
= 183 208
refl 6
law 11287
subst 11286 5 1 11265 11288
subst 2762 208 17 11285 11289
mp 11267 2388 2388
intro 11291
intro 11292
mp 11270 2388 11293
intro 11294
dne 11295
mp 4878 11296 2388
subst 10286 6 17 11290 11297
mp 11203 2388 11298
intro 11299
mp 4879 11280 11300
intro 11301
dne 11302
intro 11303
mp 11137 2388 2388
intro 11305
intro 11306
mp 11139 2388 11307
intro 11308
dne 11309
mp 11137 11304 11310
intro 11311
mp 5686 2388 2388
intro 11313
intro 11314
mp 11139 2388 11315
intro 11316
dne 11317
mp 5686 11312 11318
intro 11319
mp 11140 11320 2388
mp 11203 2388 11321
intro 11322
gen 11323
mp 11142 11202 11324
intro 11325
dne 11326
intro 11327
mp 11099 2388 2388
intro 11329
intro 11330
mp 11101 2388 11331
intro 11332
dne 11333
mp 11099 11328 11334
intro 11335
mp 3047 2388 2388
intro 11337
intro 11338
mp 11101 2388 11339
intro 11340
dne 11341
mp 3047 11336 11342
intro 11343
mp 11102 11344 2388
mp 37 2388 11345
intro 11346
gen 11347
mp 11104 11136 11348
intro 11349
dne 11350
intro 11351
intro 11352
gen 11353
gen 11354
intro 11355
gen 11356
mp 11065 11094 11357
gen 11358
mp 1114 11059 11359
intro 11360
imp 11104 89
imp 4878 2407
imp 4879 8252
imp 11364 89
imp 11363 11365
imp 11366 89
imp 11367 89
imp 5686 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
* 256 17
s 11374
= 7 11375
imp 11376 89
all 11377
imp 11378 89
* 1 11375
+ 11380 5
= 127 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11379 11386
imp 11387 89
imp 11388 89
all 11389
= 255 315
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 313 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
all 11400
spec 589 5 2388
spec 11401 1 11402
spec 587 127 11403
imp 5259 7258
imp 5260 10286
imp 11406 89
imp 11405 11407
imp 11408 89
imp 11409 89
imp 5257 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
spec 11413 1 2388
= 142 379
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 377 11421
imp 11422 89
= 472 315
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 313 11428
imp 11429 89
= 472 414
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 412 11435
imp 11436 89
imp 1881 11437
= 472 428
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 427 11443
imp 11444 89
imp 1883 11445
imp 11446 89
imp 11438 11447
imp 11448 89
imp 11430 11449
imp 1830 11450
all 11451
all 11452
= 184 1850
imp 11454 89
all 11455
imp 11456 89
+ 1855 17
= 142 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 11457 11463
imp 11464 89
imp 11465 89
imp 11453 11466
imp 11467 89
imp 11468 89
imp 11423 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
spec 5684 17 2388
s 2718
= 371 11476
imp 11477 89
all 11478
imp 11479 89
* 1 11476
+ 11481 0
= 127 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11480 11487
imp 11488 89
* 406 142
s 11490
= 405 11491
imp 11492 89
all 11493
imp 11494 89
* 1 11491
+ 11496 6
= 255 11497
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 11495 11502
imp 11503 89
imp 1028 11504
= 7 11491
imp 11506 89
all 11507
imp 11508 89
+ 11496 5
= 255 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 11509 11515
imp 11516 89
imp 1030 11517
imp 11518 89
imp 11505 11519
imp 11520 89
imp 900 11521
imp 1022 11522
all 11523
all 11524
imp 11525 11389
imp 11526 89
imp 11527 89
imp 11489 11528
imp 11529 89
spec 11472 5 2388
mp 11489 2388 2388
= 444 1934
imp 11533 89
all 11534
imp 11535 89
= 7 633
imp 11537 89
all 11538
imp 11539 89
* 1 633
+ 11541 5
= 472 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11540 11547
imp 11548 89
* 983 255
s 11550
= 405 11551
imp 11552 89
all 11553
imp 11554 89
* 1 11551
+ 11556 6
= 472 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11555 11562
imp 11563 89
imp 6244 11564
= 7 11551
imp 11566 89
all 11567
imp 11568 89
+ 11556 5
= 472 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11569 11575
imp 11576 89
imp 6246 11577
imp 11578 89
imp 11565 11579
imp 11580 89
imp 11549 11581
imp 11536 11582
* 406 472
s 11584
= 405 11585
imp 11586 89
all 11587
imp 11588 89
* 1 11585
+ 11590 6
= 391 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11589 11596
imp 11597 89
imp 2556 11598
= 7 11585
imp 11600 89
all 11601
imp 11602 89
+ 11590 5
= 391 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 2558 11611
imp 11612 89
imp 11599 11613
imp 11614 89
imp 756 11615
imp 2550 11616
all 11617
spec 11618 5 2388
spec 11583 1 11619
= 9916 1115
imp 11621 89
all 11622
imp 11623 89
= 9971 5
imp 11625 89
all 11626
imp 11627 89
imp 11628 4649
imp 8303 11629
= 254 17
imp 11631 89
all 11632
imp 11633 89
imp 123 8466
imp 11634 11635
all 11636
spec 140 6 2388
spec 11637 472 11638
spec 11630 942 11639
mp 1022 11640 2388
spec 117 472 2388
mp 11624 11641 11642
mp 1119 11620 11643
mp 900 11644 2388
intro 11645
intro 11646
gen 11647
gen 11648
mp 11525 2388 11649
mp 11388 11650 2388
intro 11651
mp 11527 11532 11652
intro 11653
mp 11530 11531 11654
intro 11655
mp 11474 11475 11656
intro 11657
mp 5686 2388 11658
* 1123 17
s 11660
= 405 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 6
= 127 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
= 254 11661
imp 11675 89
all 11676
imp 11677 89
+ 11666 142
= 127 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11678 11684
imp 11685 89
* 1942 127
s 11687
= 4933 11688
imp 11689 89
all 11690
imp 11691 89
* 1 11688
+ 11693 255
= 142 11694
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
= 142 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11705 11711
imp 11712 89
imp 11713 10286
imp 11701 11714
* 2567 142
s 11716
= 184 11717
imp 11718 89
all 11719
imp 11720 89
* 1 11717
+ 11722 17
= 255 11723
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
= 255 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11734 11740
imp 11741 89
imp 11742 119
imp 11730 11743
all 11744
= 184 633
imp 11746 89
all 11747
imp 11748 89
+ 11541 17
= 472 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
imp 11549 119
imp 11757 11758
all 11759
all 11760
= 391 344
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 342 11766
imp 11767 89
= 391 356
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 355 11773
imp 11774 89
imp 11775 119
imp 11768 11776
all 11777
all 11778
all 11779
spec 369 17 2388
spec 11780 5 11781
spec 11761 253 11782
spec 11745 127 11783
spec 11715 208 11784
mp 11686 11785 2388
imp 4878 11674
= 7 11661
imp 11788 89
all 11789
imp 11790 89
+ 11666 5
= 127 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
imp 4879 11799
imp 11800 89
imp 11787 11801
= 4933 256
imp 11803 89
all 11804
imp 11805 89
= 5837 942
imp 11807 89
all 11808
imp 11809 89
* 942 127
s 11811
= 7 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 5
= 142 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
= 405 11688
imp 11826 89
all 11827
imp 11828 89
+ 11693 6
= 142 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
imp 11829 11835
imp 11836 89
imp 5259 11837
imp 5260 11713
imp 11839 89
imp 11838 11840
imp 11841 89
imp 11825 11842
imp 11810 11843
imp 1119 11522
all 11845
spec 11846 142 2388
spec 11844 1 11847
spec 107 253 2388
mp 11806 11848 11849
mp 11388 11850 2388
mp 11787 2388 2388
intro 11852
intro 11853
mp 11802 11851 11854
intro 11855
dne 11856
mp 4878 11857 2388
mp 11674 11786 11858
intro 11859
mp 11363 2388 11860
spec 11715 1 11784
mp 11686 11862 2388
mp 11800 2388 2388
intro 11864
intro 11865
mp 11802 11851 11866
intro 11867
dne 11868
mp 4879 11869 2388
mp 11799 11863 11870
intro 11871
mp 11364 11861 11872
intro 11873
mp 11367 11659 11874
intro 11875
mp 11370 11416 11876
intro 11877
mp 11415 2388 11878
intro 11879
gen 11880
mp 11390 11404 11881
intro 11882
dne 11883
intro 11884
mp 965 2388 2388
intro 11886
intro 11887
mp 967 2388 11888
intro 11889
dne 11890
mp 965 11885 11891
intro 11892
mp 949 2388 2388
intro 11894
intro 11895
mp 967 2388 11896
intro 11897
dne 11898
mp 949 11893 11899
intro 11900
mp 968 2388 2388
intro 11902
intro 11903
mp 970 2388 11904
intro 11905
dne 11906
mp 968 11901 11907
intro 11908
mp 386 2388 2388
intro 11910
intro 11911
mp 970 2388 11912
intro 11913
dne 11914
mp 386 11909 11915
intro 11916
mp 971 11917 2388
mp 11373 2388 11918
intro 11919
gen 11920
mp 973 2388 11921
intro 11922
dne 11923
mp 11362 2388 11924
intro 11925
gen 11926
mp 976 2388 11927
intro 11928
dne 11929
intro 11930
gen 11931
gen 11932
gen 11933
mp 1084 11361 11934
intro 11935
imp 977 89
all 11937
imp 11938 89
imp 1016 11939
all 11940
imp 468 89
all 11942
imp 11943 89
ind 1016
spec 11942 0 2388
spec 500 1 2388
mp 500 11946 11947
intro 11948
mp 11944 11945 11949
imp 1150 89
all 11951
imp 11952 89
spec 11951 1 2388
imp 1070 1150
imp 1065 11955
imp 836 1888
all 11957
all 11958
imp 11959 927
imp 11960 89
imp 11961 89
imp 386 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 946 1888
all 11971
all 11972
imp 11973 966
imp 11974 89
imp 11975 89
imp 386 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
imp 480 11984
imp 11970 11985
all 11986
spec 981 17 2388
spec 11987 5 11988
spec 11956 1 11989
mp 938 11990 2388
mp 941 11991 2388
mp 977 11954 11992
intro 11993
mp 11953 2388 11994
intro 11995
spec 11951 208 2388
= 984 1125
imp 11998 89
all 11999
imp 12000 89
+ 1130 276
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12001 12007
imp 12008 89
imp 12009 89
imp 1122 12010
imp 12011 89
imp 12012 89
imp 386 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 1068 12021
imp 1065 12022
imp 11973 997
imp 12024 89
imp 12025 89
imp 386 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 478 12034
imp 11970 12035
all 12036
spec 1012 17 2388
spec 12037 5 12038
spec 12023 1 12039
mp 938 12040 2388
mp 940 12041 2388
mp 1008 11997 12042
intro 12043
mp 11953 2388 12044
intro 12045
mp 941 11996 12046
intro 12047
dne 12048
mp 11953 2388 12049
intro 12050
gen 12051
mp 1015 2388 12052
intro 12053
dne 12054
intro 12055
gen 12056
mp 11941 11950 12057
gen 12058
mp 1018 11936 12059
intro 12060
+ 1123 1
= 12062 1944
imp 12063 89
all 12064
imp 12065 89
+ 1949 256
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 12074 89
imp 1972 12075
imp 12076 89
imp 12077 89
imp 386 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
= 7 630
imp 12087 89
all 12088
imp 12089 89
* 1 630
+ 12091 5
= 472 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12090 12097
imp 12098 89
imp 12099 322
imp 1938 12100
all 12101
all 12102
imp 12103 89
imp 12074 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 756 322
imp 2550 12112
all 12113
all 12114
imp 12115 89
imp 2582 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
= 876 845
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 842 12129
imp 12130 89
imp 12131 322
imp 836 12132
all 12133
all 12134
imp 12135 89
imp 832 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
all 12144
all 12145
spec 868 5 2388
spec 12146 1 12147
spec 866 276 12148
spec 12124 183 12149
+ 1942 1
= 12151 2569
imp 12152 89
all 12153
imp 12154 89
+ 2574 942
= 17 12156
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12155 12161
imp 12162 89
imp 12163 89
imp 2566 12164
imp 12165 89
imp 12166 89
imp 386 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
+ 2567 1
= 12176 4890
imp 12177 89
all 12178
imp 12179 89
+ 4895 1115
= 17 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12180 12186
imp 12187 89
imp 12188 89
imp 4887 12189
imp 12190 89
imp 12191 89
imp 386 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 5259 12074
= 4933 1944
imp 12202 89
all 12203
imp 12204 89
+ 1949 255
= 17 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12205 12211
imp 12212 89
imp 5260 12213
imp 12214 89
imp 12201 12215
imp 12216 89
= 127 379
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 377 12222
imp 12223 89
= 255 414
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 412 12229
imp 12230 89
imp 2556 12231
= 255 428
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 427 12237
imp 12238 89
imp 2558 12239
imp 12240 89
imp 12232 12241
imp 12242 89
imp 11397 12243
imp 2550 12244
all 12245
all 12246
= 127 12156
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 12155 12252
imp 12253 89
imp 12254 89
imp 12247 12255
imp 12256 89
imp 12257 89
imp 12224 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
spec 12198 5 2388
spec 12261 1 2388
* 51 127
s 12266
= 371 12267
imp 12268 89
all 12269
imp 12270 89
* 1 12267
+ 12272 0
= 142 12273
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
imp 12271 12278
imp 12279 89
= 371 942
imp 12281 89
all 12282
imp 12283 89
= 371 1115
imp 12285 89
all 12286
imp 12287 89
* 51 142
s 12289
= 7 12290
imp 12291 89
all 12292
imp 12293 89
* 1 12290
+ 12295 5
= 255 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 12294 12301
imp 12302 89
= 7 11476
imp 12304 89
all 12305
imp 12306 89
+ 11481 5
= 127 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12307 12313
imp 12314 89
imp 12303 12315
imp 12288 12316
spec 12102 0 2388
spec 12317 0 12318
spec 505 255 2388
mp 12284 12319 12320
mp 12280 12321 2388
mp 386 2388 12322
= 5 391
imp 12324 89
* 406 255
s 12326
= 405 12327
imp 12328 89
all 12329
imp 12330 89
* 1 12327
+ 12332 6
= 472 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12331 12338
imp 12339 89
= 4502 1934
imp 12341 89
all 12342
imp 12343 89
= 984 2546
imp 12345 89
all 12346
imp 12347 89
* 983 472
s 12349
= 7 12350
imp 12351 89
all 12352
imp 12353 89
* 1 12350
+ 12355 5
= 391 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12354 12361
imp 12362 89
* 983 142
s 12364
= 7 12365
imp 12366 89
all 12367
imp 12368 89
* 1 12365
+ 12370 5
= 255 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12369 12376
imp 12377 89
imp 12363 12378
imp 12348 12379
imp 852 12099
imp 4884 12381
all 12382
spec 12383 6 2388
spec 12380 208 12384
= 984 6
imp 12386 89
all 12387
imp 12388 89
imp 4649 12389
spec 190 6 2388
spec 12390 391 12391
mp 1830 12392 2388
mp 12344 12385 12393
imp 1881 12340
= 7 12327
imp 12396 89
all 12397
imp 12398 89
+ 12332 5
= 472 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12399 12405
imp 12406 89
imp 1883 12407
imp 12408 89
imp 12395 12409
* 276 472
s 12411
= 7 12412
imp 12413 89
all 12414
imp 12415 89
* 1 12412
+ 12417 5
= 391 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
imp 2554 1066
all 12426
= 405 12350
imp 12428 89
all 12429
imp 12430 89
+ 12355 6
= 391 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12431 12437
imp 12438 89
imp 12427 12439
imp 12427 89
imp 12441 12363
imp 12442 89
imp 12440 12443
imp 12444 89
imp 12425 12445
imp 8328 12446
* 406 391
s 12448
= 405 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 6
= 843 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
imp 3248 12462
= 7 12449
imp 12464 89
all 12465
imp 12466 89
+ 12454 5
= 843 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
imp 3250 12475
imp 12476 89
imp 12463 12477
imp 12478 89
imp 852 12479
imp 4961 12480
all 12481
spec 12482 5 2388
spec 12447 1 12483
mp 1830 12484 2388
all 12383
imp 5069 886
all 12487
all 12488
= 444 2546
imp 12490 89
all 12491
imp 12492 89
imp 363 12425
imp 12493 12494
imp 12489 12495
s 2517
= 184 12497
imp 12498 89
all 12499
imp 12500 89
* 183 876
s 12502
= 7 12503
imp 12504 89
all 12505
imp 12506 89
* 1 12503
+ 12508 5
= 1671 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12507 12514
imp 12515 89
imp 12516 852
imp 12501 12517
all 12518
all 12519
imp 12099 852
imp 4884 12521
imp 12520 12522
all 12523
* 183 1671
s 12525
= 7 12526
imp 12527 89
all 12528
imp 12529 89
* 1 12526
+ 12531 5
= 1831 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 12530 12537
imp 12538 89
imp 12539 885
imp 741 12540
all 12541
all 12542
imp 756 885
imp 893 12544
imp 12543 12545
all 12546
all 12547
* 183 1831
s 12549
= 7 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 5
= 2517 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
= 1671 749
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 747 12568
imp 12569 89
imp 12563 12570
imp 741 12571
all 12572
all 12573
= 843 797
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 795 12579
imp 12580 89
imp 12581 12516
imp 893 12582
imp 12574 12583
all 12584
all 12585
all 12586
* 183 2517
s 12588
= 7 12589
imp 12590 89
all 12591
imp 12592 89
* 1 12589
+ 12594 5
= 3195 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12593 12600
imp 12601 89
imp 12602 756
imp 741 12603
all 12604
all 12605
imp 900 12539
imp 893 12607
imp 12606 12608
all 12609
all 12610
all 12611
all 12612
= 3415 878
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 875 12618
imp 12619 89
imp 12620 756
imp 741 12621
all 12622
all 12623
= 2517 749
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 747 12629
imp 12630 89
imp 900 12631
imp 893 12632
imp 12624 12633
all 12634
all 12635
all 12636
all 12637
all 12638
spec 909 255 2388
spec 12639 142 12640
spec 12613 127 12641
spec 12587 17 12642
spec 12548 1115 12643
spec 12524 5 12644
spec 12496 1 12645
mp 12486 12646 2388
mp 1938 12647 2388
mp 322 12648 2388
mp 12099 12485 12649
mp 12395 2388 2388
intro 12651
intro 12652
mp 12410 12650 12653
intro 12654
dne 12655
mp 1881 12656 2388
mp 12340 12394 12657
intro 12658
mp 1882 2388 12659
spec 12380 1 12384
mp 12344 12661 12393
mp 12408 2388 2388
intro 12663
intro 12664
mp 12410 12650 12665
intro 12666
dne 12667
mp 1883 12668 2388
mp 12407 12662 12669
intro 12670
mp 1884 12660 12671
intro 12672
intro 12673
= 25 843
imp 12675 89
all 12676
imp 12677 89
imp 1455 4649
imp 136 12679
spec 225 5 2388
spec 12680 391 12681
= 444 6
imp 12683 89
all 12684
imp 12685 89
imp 12686 136
spec 537 5 2388
spec 12687 391 12688
mp 1938 12689 2388
mp 12678 12682 12690
mp 12325 12691 2388
mp 1830 12674 12692
mp 1887 2388 12693
intro 12694
imp 2554 1177
all 12696
* 404 142
s 12698
= 4502 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 183
= 255 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
imp 12697 12712
imp 12697 89
= 184 12699
imp 12715 89
all 12716
imp 12717 89
+ 12704 17
= 255 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
imp 12714 12726
imp 12727 89
imp 12713 12728
imp 12729 89
subst 1242 5 391 2388 2393
imp 1879 400
imp 2554 12732
all 12733
* 5073 142
s 12735
= 405 12736
imp 12737 89
all 12738
imp 12739 89
* 1 12736
+ 12741 6
= 255 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12740 12747
imp 12748 89
imp 12734 12749
imp 12734 89
= 7 12736
imp 12752 89
all 12753
imp 12754 89
+ 12741 5
= 255 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12751 12763
imp 12764 89
imp 12750 12765
imp 12766 89
* 1934 127
s 12768
= 7 12769
imp 12770 89
all 12771
imp 12772 89
* 1 12769
+ 12774 5
= 142 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12773 12780
imp 12781 89
= 8610 12769
imp 12783 89
all 12784
imp 12785 89
+ 12774 391
= 142 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12786 12792
imp 12793 89
+ 1934 1
* 2546 142
s 12796
= 12795 12797
imp 12798 89
all 12799
imp 12800 89
* 1 12797
+ 12802 843
= 255 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12801 12808
imp 12809 89
= 7 12797
imp 12811 89
all 12812
imp 12813 89
+ 12802 5
= 255 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12814 12820
imp 12821 89
imp 12822 8643
imp 12810 12823
* 4880 255
s 12825
= 184 12826
imp 12827 89
all 12828
imp 12829 89
* 1 12826
+ 12831 17
= 472 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12830 12837
imp 12838 89
= 7 12826
imp 12840 89
all 12841
imp 12842 89
+ 12831 5
= 472 12844
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 12843 12849
imp 12850 89
imp 12851 119
imp 12839 12852
all 12853
= 184 12412
imp 12855 89
all 12856
imp 12857 89
+ 12417 17
= 391 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12858 12864
imp 12865 89
imp 12425 119
imp 12866 12867
all 12868
all 12869
= 843 344
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
imp 342 12875
imp 12876 89
= 843 356
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 355 12882
imp 12883 89
imp 12884 119
imp 12877 12885
all 12886
all 12887
all 12888
spec 369 127 2388
spec 12889 17 12890
spec 12870 391 12891
spec 12854 472 12892
spec 12824 1 12893
* 1934 255
s 12895
= 8610 12896
imp 12897 89
all 12898
imp 12899 89
* 1 12896
+ 12901 391
= 472 12902
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 12900 12907
imp 12908 89
= 12795 1934
imp 12910 89
all 12911
imp 12912 89
+ 2546 1
= 12914 2546
imp 12915 89
all 12916
imp 12917 89
* 2546 472
s 12919
= 7 12920
imp 12921 89
all 12922
imp 12923 89
* 1 12920
+ 12925 5
= 391 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12924 12931
imp 12932 89
imp 12933 12822
imp 12918 12934
spec 12383 391 2388
spec 12935 472 12936
spec 107 1115 2388
mp 12913 12937 12938
mp 12909 12939 2388
mp 12794 12894 12940
= 184 670
imp 12942 89
all 12943
imp 12944 89
* 1 670
+ 12946 17
= 255 12947
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
imp 12945 12952
imp 12953 89
subst 12954 5 391 2388 2388
mp 12782 12941 12955
subst 12767 472 1 12956 2388
subst 12730 391 5 12731 12957
mp 1887 2388 12958
intro 12959
mp 12325 12695 12960
intro 12961
dne 12962
intro 12963
intro 12964
gen 12965
gen 12966
mp 1972 2388 12967
mp 12074 12968 2388
intro 12969
mp 12077 12323 12970
intro 12971
mp 12080 12265 12972
intro 12973
mp 12263 12264 12974
intro 12975
intro 12976
mp 12201 2388 10760
mp 5259 2388 2388
intro 12979
dne 12980
intro 12981
mp 12214 12978 12982
intro 12983
mp 12217 12977 12984
intro 12985
mp 12103 2388 2388
intro 12987
intro 12988
mp 12105 2388 12989
intro 12990
dne 12991
mp 12103 12986 12992
intro 12993
mp 12074 2388 2388
intro 12995
intro 12996
mp 12105 2388 12997
intro 12998
dne 12999
mp 12074 12994 13000
intro 13001
mp 12106 13002 2388
mp 12200 2388 13003
intro 13004
gen 13005
mp 12108 2388 13006
intro 13007
dne 13008
mp 12175 2388 13009
intro 13010
gen 13011
mp 12111 12150 13012
intro 13013
dne 13014
intro 13015
mp 832 2388 2388
intro 13017
intro 13018
mp 928 2388 13019
intro 13020
dne 13021
mp 832 13016 13022
intro 13023
mp 926 2388 2388
intro 13025
intro 13026
mp 928 2388 13027
intro 13028
dne 13029
mp 926 13024 13030
intro 13031
mp 929 2388 2388
intro 13033
intro 13034
mp 931 2388 13035
intro 13036
dne 13037
mp 929 13032 13038
intro 13039
mp 931 2388 11912
intro 13041
dne 13042
mp 386 13040 13043
intro 13044
mp 932 13045 2388
mp 12086 2388 13046
intro 13047
gen 13048
mp 934 2388 13049
intro 13050
dne 13051
mp 10872 2388 13052
intro 13053
gen 13054
mp 937 2388 13055
intro 13056
dne 13057
intro 13058
intro 13059
gen 13060
gen 13061
gen 13062
mp 1013 12061 13063
intro 13064
imp 12213 89
imp 1972 13066
imp 13067 89
imp 13068 89
imp 386 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 12213 12104
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
spec 12124 17 12149
= 5837 2569
imp 13086 89
all 13087
imp 13088 89
+ 2574 472
= 17 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13089 13095
imp 13096 89
imp 13097 89
imp 2566 13098
imp 13099 89
imp 13100 89
imp 386 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
= 8610 4890
imp 13110 89
all 13111
imp 13112 89
+ 4895 391
= 17 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13113 13119
imp 13120 89
imp 13121 89
imp 4887 13122
imp 13123 89
imp 13124 89
imp 386 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
= 127 13090
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13089 13138
imp 13139 89
imp 13140 89
imp 12247 13141
imp 13142 89
imp 13143 89
imp 12224 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
spec 13131 5 2388
spec 13147 1 2388
mp 12213 12968 2388
intro 13152
mp 13068 12323 13153
intro 13154
mp 13071 13151 13155
intro 13156
mp 13149 13150 13157
intro 13158
intro 13159
mp 12201 2388 12982
mp 12214 13161 10760
intro 13162
mp 12217 13160 13163
intro 13164
mp 13078 2388 12989
intro 13166
dne 13167
mp 12103 13165 13168
intro 13169
mp 12213 2388 2388
intro 13171
intro 13172
mp 13078 2388 13173
intro 13174
dne 13175
mp 12213 13170 13176
intro 13177
mp 13079 13178 2388
mp 13133 2388 13179
intro 13180
gen 13181
mp 13081 2388 13182
intro 13183
dne 13184
mp 13109 2388 13185
intro 13186
gen 13187
mp 13084 13085 13188
intro 13189
dne 13190
intro 13191
mp 832 13192 13022
intro 13193
mp 926 13194 13030
intro 13195
mp 929 13196 13038
intro 13197
mp 386 13198 13043
intro 13199
mp 932 13200 2388
mp 13077 2388 13201
intro 13202
gen 13203
mp 934 2388 13204
intro 13205
dne 13206
mp 11023 2388 13207
intro 13208
gen 13209
mp 937 2388 13210
intro 13211
dne 13212
intro 13213
intro 13214
gen 13215
gen 13216
gen 13217
mp 982 13065 13218
intro 13219
* 276 391
s 13221
= 7 13222
imp 13223 89
all 13224
imp 13225 89
* 1 13222
+ 13227 5
= 843 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13226 13233
imp 13234 89
imp 13235 89
all 13236
imp 885 89
all 13238
imp 13239 89
= 1671 315
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 313 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
all 13250
spec 589 472 2388
spec 13251 255 13252
spec 13240 5 13253
= 184 13222
imp 13255 89
all 13256
imp 13257 89
+ 13227 17
= 843 13259
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 13258 13264
imp 13265 89
* 253 843
s 13267
= 7 13268
imp 13269 89
all 13270
imp 13271 89
* 1 13268
+ 13273 5
= 876 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
* 253 472
s 13282
= 184 13283
imp 13284 89
all 13285
imp 13286 89
* 1 13283
+ 13288 17
= 391 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13287 13294
imp 13295 89
= 7 13283
imp 13297 89
all 13298
imp 13299 89
+ 13288 5
= 391 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13300 13306
imp 13307 89
imp 13308 119
imp 13296 13309
* 256 391
s 13311
= 184 13312
imp 13313 89
all 13314
imp 13315 89
* 1 13312
+ 13317 17
= 843 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13316 13323
imp 13324 89
= 7 13312
imp 13326 89
all 13327
imp 13328 89
+ 13317 5
= 843 13330
imp 13331 89
all 13332
imp 13333 89
imp 13334 89
imp 13329 13335
imp 13336 89
imp 13337 119
imp 13325 13338
all 13339
* 276 843
s 13341
= 184 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 17
= 876 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
= 7 13342
imp 13356 89
all 13357
imp 13358 89
+ 13347 5
= 876 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13359 13365
imp 13366 89
imp 13367 119
imp 13355 13368
all 13369
all 13370
= 1671 344
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 342 13376
imp 13377 89
= 1671 356
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 355 13383
imp 13384 89
imp 13385 119
imp 13378 13386
all 13387
all 13388
all 13389
spec 369 255 2388
spec 13390 142 13391
spec 13371 17 13392
spec 13340 1 13393
spec 13310 5 13394
= 444 142
imp 13396 89
all 13397
imp 13398 89
= 254 255
imp 13400 89
all 13401
imp 13402 89
imp 13281 13308
imp 13403 13404
imp 836 12517
all 13406
spec 13407 17 2388
spec 13405 1 13408
mp 13399 13409 2388
mp 13235 13410 2388
mp 11549 13395 13411
mp 11757 13412 2388
subst 13281 1 5 13413 2388
mp 13266 2388 13414
intro 13415
gen 13416
mp 13237 13254 13417
intro 13418
dne 13419
intro 13420
intro 13421
intro 13422
gen 13423
gen 13424
gen 13425
gen 13426
gen 13427
gen 13428
gen 13429
mp 910 13220 13430
intro 13431
imp 617 553
imp 514 13433
all 13434
+ 255 17
+ 13436 1
= 13437 5
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 13435 13442
imp 13443 89
imp 13444 89
imp 514 13445
imp 13446 89
imp 13447 89
all 13448
+ 472 127
+ 13450 1
= 13451 5
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
imp 556 13456
imp 13457 89
imp 13458 89
imp 514 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
spec 566 128 2388
spec 13464 5 13465
imp 885 322
imp 1022 13467
all 13468
all 13469
imp 13470 89
imp 1096 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 852 804
imp 836 13480
all 13481
all 13482
imp 13483 89
all 13484
= 8 255
imp 13486 89
all 13487
imp 13488 89
imp 13489 553
imp 514 13490
all 13491
imp 885 804
imp 1022 13493
all 13494
all 13495
imp 13496 89
all 13497
imp 13498 89
imp 4525 13499
imp 13492 13500
imp 514 13501
= 9916 5
imp 13503 89
all 13504
imp 13505 89
imp 12516 804
imp 741 13507
all 13508
all 13509
imp 13510 89
all 13511
imp 13512 89
imp 13506 13513
imp 556 13514
imp 514 13515
all 13516
= 1831 749
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 747 13522
imp 13523 89
imp 13524 804
imp 741 13525
all 13526
all 13527
imp 13528 89
all 13529
imp 13530 89
imp 11628 13531
imp 556 13532
imp 514 13533
all 13534
all 13535
spec 817 142 2388
spec 13536 127 13537
spec 13517 17 13538
spec 13502 1 13539
mp 514 13540 2388
mp 13435 13541 2388
= 4508 13436
imp 13543 89
all 13544
imp 13545 89
= 4521 13450
imp 13547 89
all 13548
imp 13549 89
imp 13455 4525
imp 13550 13551
= 9916 17
imp 13553 89
all 13554
imp 13555 89
imp 123 13506
imp 13556 13557
all 13558
spec 140 142 2388
spec 13559 10063 13560
spec 13552 1 13561
= 10063 10063
spec 13544 5 2388
refl 10063
law 13565
mp 13563 13564 13566
intro 13567
mp 13546 13562 13568
mp 13441 13569 2388
mp 4703 13542 13570
= 4933 1850
imp 13572 89
all 13573
imp 13574 89
+ 1855 255
= 17 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13575 13581
imp 13582 89
imp 12516 322
imp 1830 13584
all 13585
all 13586
imp 13587 89
imp 13583 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
* 256 127
s 13597
= 254 13598
imp 13599 89
all 13600
imp 13601 89
* 1 13598
+ 13603 142
= 5 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13602 13609
imp 13610 89
= 142 12092
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 12090 13616
imp 13617 89
= 127 12092
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 12090 13623
imp 13624 89
imp 13618 13625
imp 1022 13626
all 13627
all 13628
imp 13629 89
imp 13611 13630
imp 13631 89
imp 13632 89
all 13633
imp 13489 399
imp 514 13635
all 13636
imp 8514 727
imp 514 13638
all 13639
* 942 142
s 13641
= 184 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 17
= 5 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
= 255 749
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 747 13660
imp 13661 89
imp 13662 763
imp 1830 13663
all 13664
all 13665
imp 13666 89
imp 13655 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 549 13672
imp 13640 13673
imp 723 13674
imp 549 621
imp 514 13676
all 13677
= 5 11750
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 11749 13683
imp 13684 89
= 472 845
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 842 13690
imp 13691 89
= 127 845
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 842 13697
imp 13698 89
imp 13692 13699
imp 741 13700
all 13701
all 13702
imp 13703 89
imp 13685 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 617 13709
imp 13678 13710
imp 613 13711
all 13712
spec 779 1 2388
spec 778 5 13714
spec 13713 127 13715
spec 13675 17 13716
mp 510 13717 2388
mp 13637 13718 2388
= 13451 17
imp 13720 89
all 13721
imp 13722 89
= 128 13450
imp 13724 89
all 13725
imp 13726 89
+ 391 142
= 143 13728
imp 13729 89
all 13730
imp 13731 89
+ 13728 1
= 13733 5
imp 13734 89
all 13735
imp 13736 89
imp 13737 789
imp 13732 13738
spec 4706 13436 4707
spec 13739 5 13740
+ 17 255
= 13742 13436
spec 13725 255 2388
spec 9716 255 9717
mp 13743 13744 13745
intro 13746
mp 13727 13741 13747
mp 13723 13748 2388
mp 132 13719 13749
= 5837 4771
imp 13751 89
all 13752
imp 13753 89
+ 4776 472
= 17 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13754 13760
imp 13761 89
imp 12539 322
imp 4766 13763
all 13764
all 13765
imp 13766 89
imp 13762 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
spec 13773 1 2388
imp 885 13625
imp 1022 13777
all 13778
all 13779
imp 13780 89
imp 13611 13781
imp 13782 89
spec 13591 17 2388
mp 13611 2388 2388
= 255 12418
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 12416 13790
imp 13791 89
= 142 12418
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 12416 13797
imp 13798 89
imp 13792 13799
imp 8303 13800
= 255 845
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 842 13806
imp 13807 89
imp 13692 13808
imp 4766 13809
all 13810
spec 13811 5 2388
spec 13801 1 13812
mp 1022 13813 2388
* 276 876
s 13815
= 7 13816
imp 13817 89
all 13818
imp 13819 89
* 1 13816
+ 13821 5
= 1671 13822
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 13820 13827
imp 13828 89
imp 13829 13792
imp 8303 13830
imp 12539 13692
imp 4766 13832
all 13833
spec 13834 5 2388
spec 13831 1 13835
mp 1022 13836 2388
mp 885 13837 2388
mp 13618 13814 13838
intro 13839
intro 13840
gen 13841
gen 13842
mp 13780 13785 13843
intro 13844
mp 13783 13784 13845
intro 13846
mp 13593 13776 13847
intro 13848
intro 13849
mp 13629 2388 2388
intro 13851
intro 13852
mp 13631 2388 13853
intro 13854
dne 13855
mp 13629 13850 13856
intro 13857
intro 13785
intro 13859
mp 13631 2388 13860
intro 13861
dne 13862
mp 13611 13858 13863
intro 13864
mp 13632 13865 2388
mp 13775 2388 13866
intro 13867
gen 13868
mp 13634 13750 13869
intro 13870
dne 13871
mp 13596 2388 13872
intro 13873
gen 13874
mp 13485 13571 13875
intro 13876
dne 13877
intro 13878
mp 13441 2388 2388
intro 13880
intro 13881
mp 13443 2388 13882
intro 13883
dne 13884
mp 13441 13879 13885
intro 13886
mp 13435 2388 2388
intro 13888
intro 13889
mp 13443 2388 13890
intro 13891
dne 13892
mp 13435 13887 13893
intro 13894
mp 13444 2388 2388
intro 13896
intro 13897
mp 13446 2388 13898
intro 13899
dne 13900
mp 13444 13895 13901
intro 13902
mp 514 2388 2388
intro 13904
intro 13905
mp 13446 2388 13906
intro 13907
dne 13908
mp 514 13903 13909
intro 13910
mp 13447 13911 2388
mp 13479 2388 13912
intro 13913
gen 13914
mp 13449 13466 13915
intro 13916
dne 13917
gen 13918
gen 13919
gen 13920
gen 13921
mp 869 13432 13922
intro 13923
imp 852 13625
imp 1497 13925
all 13926
all 13927
imp 13928 89
all 13929
imp 13930 89
imp 549 13931
all 13932
spec 13932 5 2388
mp 7486 13934 7512
intro 13935
= 184 253
imp 13937 89
all 13938
imp 13939 89
imp 13940 13925
all 13941
all 13942
imp 13943 89
all 13944
imp 13945 89
imp 668 13946
imp 13932 13947
all 13948
= 2 17
imp 13950 89
all 13951
imp 13952 89
imp 390 805
all 13954
all 13955
imp 13956 89
all 13957
imp 13958 89
imp 13953 13959
ind 13932
= 0 315
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 313 13966
imp 13967 89
imp 12099 13968
imp 390 13969
all 13970
all 13971
spec 13957 0 2388
= 184 17
imp 13974 89
all 13975
imp 13976 89
spec 196 5 2388
= 444 0
imp 13979 89
all 13980
imp 13981 89
imp 112 4649
imp 13982 13983
spec 11637 0 11638
spec 13984 5 13985
mp 390 13986 2388
spec 112 5 2388
mp 13953 13987 13988
mp 13977 13978 13989
intro 13990
dne 13991
intro 13992
intro 13993
gen 13994
gen 13995
mp 13972 13973 13996
intro 13997
intro 13998
mp 13960 13961 13999
mp 549 2388 2388
= 184 256
imp 14002 89
all 14003
imp 14004 89
imp 885 763
imp 14005 14006
all 14007
all 14008
imp 14009 89
all 14010
imp 14011 89
imp 12425 89
all 14013
imp 852 89
all 14015
imp 14016 89
= 876 315
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 313 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
all 14027
spec 589 255 2388
spec 14028 142 14029
spec 14017 5 14030
imp 12516 13699
imp 946 14032
all 14033
all 14034
imp 14035 89
all 14036
imp 14037 89
* 253 255
s 14039
= 184 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 17
= 5 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
imp 13808 13699
imp 836 14054
all 14055
all 14056
imp 14057 89
imp 14053 14058
imp 14059 89
imp 14060 89
all 14061
imp 13489 476
imp 514 14063
all 14064
* 256 472
s 14066
= 184 14067
imp 14068 89
all 14069
imp 14070 89
* 1 14067
+ 14072 17
= 5 14073
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 14071 14078
imp 14079 89
= 472 878
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 875 14085
imp 14086 89
= 127 878
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 875 14092
imp 14093 89
imp 14087 14094
imp 1022 14095
all 14096
all 14097
imp 14098 89
imp 14080 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 13489 14104
imp 14065 14105
imp 7662 14106
imp 549 395
imp 514 14108
all 14109
= 5 13259
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 13258 14115
imp 14116 89
= 391 12509
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 12507 14122
imp 14123 89
= 127 12509
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 12507 14129
imp 14130 89
imp 14124 14131
imp 741 14132
all 14133
all 14134
imp 14135 89
imp 14117 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 8514 14141
imp 14110 14142
imp 7691 14143
all 14144
= 843 749
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 747 14150
imp 14151 89
imp 14152 763
imp 741 14153
all 14154
all 14155
imp 14156 89
imp 737 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 549 14162
imp 730 14163
imp 723 14164
all 14165
all 14166
spec 779 5 2388
spec 14167 127 14168
spec 14145 17 14169
spec 14107 1 14170
mp 613 14171 2388
= 8 391
imp 14173 89
all 14174
imp 14175 89
imp 14176 476
imp 514 14177
spec 14178 1 2388
mp 514 14179 2388
= 143 472
imp 14181 89
all 14182
imp 14183 89
imp 4703 123
imp 7592 14185
spec 140 1 2388
spec 139 127 14187
spec 14186 255 14188
mp 617 14189 2388
mp 14184 14190 2388
mp 8514 14180 14191
intro 14192
intro 14193
gen 14194
mp 624 14172 14195
= 9916 142
imp 14197 89
all 14198
imp 14199 89
imp 11628 123
imp 12678 14201
spec 139 472 14187
spec 14202 127 14203
* 253 391
s 14205
= 7 14206
imp 14207 89
all 14208
imp 14209 89
* 1 14206
+ 14211 5
= 843 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14210 14217
imp 14218 89
= 8 843
imp 14220 89
all 14221
imp 14222 89
imp 14219 14223
= 8 876
imp 14225 89
all 14226
imp 14227 89
imp 885 14228
all 14229
= 8 1671
imp 14231 89
all 14232
imp 14233 89
imp 13247 14234
all 14235
all 14236
spec 784 472 2388
spec 14237 255 14238
spec 14230 17 14239
spec 14224 1 14240
mp 12425 14241 2388
mp 14176 14204 14242
mp 14200 14243 2388
mp 617 14196 14244
imp 12539 14094
imp 1119 14246
all 14247
all 14248
imp 14249 89
all 14250
imp 14251 89
spec 14250 1 2388
= 5 255
imp 14254 89
= 444 391
imp 14256 89
all 14257
imp 14258 89
= 472 13360
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 13359 14264
imp 14265 89
= 142 13360
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 13359 14271
imp 14272 89
imp 14266 14273
imp 14259 14274
= 255 12509
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 12507 14280
imp 14281 89
imp 14124 14282
imp 1830 14283
all 14284
spec 14285 5 2388
spec 14275 1 14286
mp 836 14287 2388
* 276 1671
s 14289
= 7 14290
imp 14291 89
all 14292
imp 14293 89
* 1 14290
+ 14295 5
= 1831 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14294 14301
imp 14302 89
imp 14303 14266
imp 14259 14304
imp 12563 14124
imp 1830 14306
all 14307
spec 14308 5 2388
spec 14305 1 14309
mp 836 14310 2388
mp 12516 14311 2388
mp 13808 14288 14312
intro 14313
spec 12680 255 12681
spec 12687 255 12688
mp 946 14316 2388
mp 7597 14315 14317
mp 14255 14318 2388
mp 836 14314 14319
mp 13699 2388 14320
intro 14321
* 6 843
s 14323
= 184 14324
imp 14325 89
all 14326
imp 14327 89
* 1 14324
+ 14329 17
= 142 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14328 14335
imp 14336 89
subst 1242 5 255 2388 2393
* 942 876
s 14339
= 7 14340
imp 14341 89
all 14342
imp 14343 89
* 1 14340
+ 14345 5
= 1671 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14344 14351
imp 14352 89
* 1115 843
s 14354
= 7 14355
imp 14356 89
all 14357
imp 14358 89
* 1 14355
+ 14360 5
= 142 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14359 14366
imp 14367 89
= 254 14340
imp 14369 89
all 14370
imp 14371 89
+ 14345 142
= 1671 14373
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 14372 14378
imp 14379 89
* 1115 1671
s 14381
= 4933 14382
imp 14383 89
all 14384
imp 14385 89
* 1 14382
+ 14387 255
= 1831 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14386 14393
imp 14394 89
= 7 14382
imp 14396 89
all 14397
imp 14398 89
+ 14387 5
= 1831 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14399 14405
imp 14406 89
imp 14407 10286
imp 14395 14408
* 1934 1831
s 14410
= 184 14411
imp 14412 89
all 14413
imp 14414 89
* 1 14411
+ 14416 17
= 2517 14417
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
imp 14415 14422
imp 14423 89
= 7 14411
imp 14425 89
all 14426
imp 14427 89
+ 14416 5
= 2517 14429
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 14428 14434
imp 14435 89
imp 14436 119
imp 14424 14437
all 14438
* 276 2517
s 14440
= 184 14441
imp 14442 89
all 14443
imp 14444 89
* 1 14441
+ 14446 17
= 3195 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 14445 14452
imp 14453 89
= 7 14441
imp 14455 89
all 14456
imp 14457 89
+ 14446 5
= 3195 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
imp 14466 119
imp 14454 14467
all 14468
all 14469
= 3415 344
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 342 14475
imp 14476 89
= 3415 356
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 355 14482
imp 14483 89
imp 14484 119
imp 14477 14485
all 14486
all 14487
all 14488
spec 369 876 2388
spec 14489 843 14490
spec 14470 255 14491
spec 14439 127 14492
spec 14409 1 14493
mp 14380 14494 2388
mp 14353 14495 2388
subst 14368 127 1 14496 2388
intro 14497
* 6 1671
s 14499
= 184 14500
imp 14501 89
all 14502
imp 14503 89
* 1 14500
+ 14505 17
= 1831 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14504 14511
imp 14512 89
refl 255
law 14514
subst 3310 255 5 14338 14515
subst 14513 5 255 14516 2388
mp 14353 14498 14517
subst 14337 255 5 14338 14518
mp 13699 2388 14519
intro 14520
mp 14255 14322 14521
intro 14522
dne 14523
intro 14524
intro 14525
gen 14526
gen 14527
mp 14035 14253 14528
intro 14529
intro 14530
mp 14057 2388 2388
intro 14532
intro 14533
mp 14059 2388 14534
intro 14535
dne 14536
mp 14057 14531 14537
intro 14538
mp 14053 2388 2388
intro 14540
intro 14541
mp 14059 2388 14542
intro 14543
dne 14544
mp 14053 14539 14545
intro 14546
mp 14060 14547 2388
mp 14252 2388 14548
intro 14549
gen 14550
mp 14062 14245 14551
intro 14552
dne 14553
mp 14038 2388 14554
intro 14555
gen 14556
mp 14014 14031 14557
intro 14558
dne 14559
mp 14012 2388 14560
intro 14561
gen 14562
mp 13930 14001 14563
intro 14564
dne 14565
intro 14566
= 25 183
imp 14568 89
all 14569
imp 14570 89
imp 201 123
imp 14571 14572
spec 139 208 14187
spec 14573 17 14574
mp 117 14575 4658
mp 668 14576 2388
mp 549 14567 14577
intro 14578
intro 14579
gen 14580
mp 13949 14000 14581
mp 13933 13936 14582
intro 14583
intro 14584
intro 14585
gen 14586
gen 14587
gen 14588
gen 14589
mp 818 13924 14590
intro 14591
mp 319 2388 2388
intro 14593
intro 14594
mp 321 2388 14595
intro 14596
dne 14597
+ 5 314
= 14599 142
spec 7590 314 2388
* 5 338
+ 17 14602
= 14603 1
subst 3094 142 315 2388 8646
spec 2655 314 2656
subst 14604 315 142 14605 14606
mp 14600 14601 14607
intro 14608
mp 7592 2388 14609
intro 14610
gen 14611
mp 318 14598 14612
intro 14613
dne 14614
intro 14615
gen 14616
gen 14617
gen 14618
gen 14619
mp 785 14592 14620
intro 14621
s 8590
* 14623 1
* 14040 17
s 14625
= 14624 14626
imp 14627 89
all 14628
imp 14629 89
imp 1406 14630
all 14631
imp 14632 89
all 14633
imp 219 621
imp 514 14635
all 14636
* 6 472
s 14638
* 14639 1
* 12412 17
s 14641
= 14640 14642
imp 14643 89
all 14644
imp 14645 89
imp 668 14646
all 14647
imp 14648 89
all 14649
imp 14650 89
imp 14637 14651
imp 613 14652
spec 685 17 2388
spec 14653 5 14654
mp 723 14655 2388
mp 730 14656 2388
= 444 14040
imp 14658 89
all 14659
imp 14660 89
+ 14045 127
= 5 14662
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 14661 14667
imp 14668 89
imp 852 13699
imp 836 14670
all 14671
all 14672
imp 14673 89
imp 14669 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
* 338 5
s 14680
* 337 255
+ 14682 17
* 14681 14683
+ 255 14684
= 14685 344
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 342 14690
imp 14691 89
* 14067 127
s 14693
* 14066 391
+ 14695 142
* 14694 14696
+ 391 14697
= 14698 749
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 747 14703
imp 14704 89
imp 756 14705
imp 741 14706
all 14707
all 14708
imp 14709 89
imp 14692 14710
imp 14711 89
s 323
* 308 142
+ 14714 5
* 14713 14715
+ 142 14716
spec 14677 14717 2388
= 25 337
imp 14719 89
all 14720
imp 14721 89
imp 136 12686
spec 190 5 2388
spec 14723 308 14724
= 143 337
imp 14726 89
all 14727
imp 14728 89
imp 4703 136
imp 8506 14730
= 143 17
imp 14732 89
all 14733
imp 14734 89
imp 123 789
imp 14735 14736
all 14737
spec 140 5 2388
spec 14738 127 14739
spec 14731 308 14740
mp 7506 14741 2388
+ 12289 1
= 14743 337
imp 14744 89
all 14745
imp 14746 89
= 143 12289
imp 14748 89
all 14749
imp 14750 89
* 51 255
= 4508 14752
imp 14753 89
all 14754
imp 14755 89
+ 14752 1
= 14757 5
imp 14758 89
all 14759
imp 14760 89
imp 14761 4703
imp 14756 14762
= 4521 17
imp 14764 89
all 14765
imp 14766 89
imp 123 4525
imp 14767 14768
all 14769
spec 140 127 2388
spec 14770 12266 14771
spec 14763 308 14772
= 127 12266
spec 10287 12266 10288
= 1 12289
spec 56 127 2388
refl 12266
law 14778
subst 14776 12266 127 14777 14779
mp 14774 14775 14780
mp 14751 14773 14781
= 143 142
imp 14783 89
all 14784
imp 14785 89
= 14757 261
imp 14787 89
all 14788
imp 14789 89
imp 4703 14790
imp 8462 14791
= 371 256
imp 14793 89
all 14794
imp 14795 89
+ 2718 1
= 14797 1039
imp 14798 89
all 14799
imp 14800 89
imp 123 14801
imp 14796 14802
all 14803
= 14797 163
imp 14805 89
all 14806
imp 14807 89
imp 123 14808
imp 723 14809
all 14810
all 14811
spec 172 51 2388
spec 14812 183 14813
spec 14804 127 14814
spec 14792 127 14815
spec 505 17 2388
mp 8458 14816 14817
spec 107 127 2388
mp 14786 14818 14819
mp 14747 14782 14820
mp 14729 14742 14821
mp 14722 14725 14822
mp 342 2388 14823
* 1 14715
+ 14825 142
* 14826 309
+ 14827 5
= 14717 14828
spec 14687 14826 2388
s 700
* 14831 14683
+ 255 14832
* 1 14683
+ 14834 255
* 14835 338
+ 14836 17
= 14833 14837
* 14040 1
s 14839
* 14039 472
+ 14841 5
* 14840 14842
+ 472 14843
* 1 14842
+ 14845 472
* 14846 14040
+ 14847 5
= 14844 14848
all 14849
* 14067 1
s 14851
* 14066 17
+ 14853 5
* 14852 14854
+ 17 14855
* 1 14854
+ 14857 17
* 14858 14067
+ 14859 5
= 14856 14860
all 14861
all 14862
spec 698 308 2388
spec 14863 142 14864
spec 14850 5 14865
spec 14838 1 14866
mp 14829 14830 14867
intro 14868
mp 14689 14824 14869
intro 14870
mp 14692 2388 14871
* 743 1
= 14873 14697
imp 14874 89
all 14875
imp 14876 89
* 13222 1
= 14878 5
imp 14879 89
all 14880
imp 14881 89
+ 843 5
= 14883 13259
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
imp 13258 14888
imp 14889 89
imp 14882 14890
imp 13266 14891
+ 14841 127
* 14626 14893
= 184 13268
imp 14895 89
all 14896
imp 14897 89
+ 13273 17
= 876 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
* 13268 1
= 14907 5
imp 14908 89
all 14909
imp 14910 89
+ 876 5
= 14912 14899
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
imp 14898 14917
imp 14918 89
imp 14911 14919
imp 14906 14920
all 14921
= 184 13816
imp 14923 89
all 14924
imp 14925 89
+ 13821 17
= 1671 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14926 14932
imp 14933 89
* 13816 1
= 14935 5
imp 14936 89
all 14937
imp 14938 89
+ 1671 5
= 14940 14927
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14926 14945
imp 14946 89
imp 14939 14947
imp 14934 14948
all 14949
all 14950
= 1831 344
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 342 14956
imp 14957 89
+ 1831 5
= 14959 344
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 342 14964
imp 14965 89
imp 704 14966
imp 14958 14967
all 14968
all 14969
all 14970
spec 718 472 2388
spec 14971 255 14972
spec 14951 5 14973
spec 14922 1 14974
spec 14892 14894 14975
mp 756 14976 2388
= 14873 14694
imp 14978 89
all 14979
imp 14980 89
* 942 391
s 14982
* 14983 142
s 14984
= 14878 14985
imp 14986 89
all 14987
imp 14988 89
* 14985 5
= 14878 14990
imp 14991 89
all 14992
imp 14993 89
imp 14989 14994
= 14907 17
imp 14996 89
all 14997
imp 14998 89
= 14907 69
imp 15000 89
all 15001
imp 15002 89
imp 14999 15003
all 15004
spec 534 14623 2388
spec 15005 14626 15006
spec 14995 14893 15007
* 6 391
s 15009
* 15010 1
= 15011 14985
imp 15012 89
all 15013
imp 15014 89
imp 3188 15015
spec 15016 5 2388
mp 741 15017 2388
mp 14981 15008 15018
mp 14877 14977 15019
intro 15020
intro 15021
gen 15022
gen 15023
mp 14709 14872 15024
intro 15025
mp 14712 14718 15026
intro 15027
mp 14679 2388 15028
intro 15029
gen 15030
mp 14634 14657 15031
intro 15032
dne 15033
intro 15034
intro 15035
intro 15036
gen 15037
gen 15038
gen 15039
gen 15040
mp 780 14622 15041
intro 15042
mp 342 2388 2388
intro 15044
intro 15045
mp 350 2388 15046
intro 15047
dne 15048
mp 342 2388 15049
mp 348 2388 2388
intro 15051
intro 15052
mp 350 2388 15053
intro 15054
dne 15055
+ 472 17
= 15057 14662
imp 15058 89
all 15059
imp 15060 89
= 14839 17
imp 15062 89
all 15063
+ 391 127
+ 14072 142
= 15065 15066
imp 15067 89
all 15068
imp 15069 89
* 8 14040
+ 15071 127
= 15057 15072
spec 15068 8 2388
* 18 14067
+ 15075 142
= 5819 15076
* 5 14040
+ 15078 127
subst 6066 472 15079 2388 6080
* 17 14067
+ 15081 142
+ 15082 1
= 15083 15076
* 14067 5
= 1 15085
refl 14839
law 15087
subst 15086 14839 17 2388 15088
subst 1222 17 14839 15089 2444
+ 15082 15085
= 15091 1
* 1 7047
* 5 7047
* 5 255
+ 15095 127
+ 15094 15096
+ 5 15097
+ 7286 15098
+ 15093 15099
+ 1 15100
= 1 15076
= 15076 1
+ 15094 15095
+ 5 15104
+ 7286 15105
+ 15093 15106
+ 1 15107
+ 15108 127
* 5 5209
* 17 5209
+ 15111 9296
+ 17 15112
+ 9433 15113
+ 15110 15114
+ 5 15115
+ 15116 142
= 15117 1
+ 15107 127
+ 1 15119
+ 15115 142
+ 5 15121
= 15122 8
= 15121 1
+ 15106 127
+ 15093 15125
+ 15114 142
+ 15110 15127
+ 15110 1
= 15128 15129
= 15127 1
+ 15105 127
+ 7286 15132
+ 15113 142
+ 9433 15134
+ 9433 1
= 15135 15136
= 15134 1
+ 15104 127
+ 5 15139
+ 15112 142
+ 17 15141
= 15142 25
+ 15112 1
+ 9296 1
+ 15111 15145
= 15144 15146
* 472 391
* 127 15148
+ 15149 5
+ 15150 1
+ 15149 8
= 15151 15152
all 15153
spec 23 15094 2388
spec 15154 15095 15155
spec 15147 127 15156
refl 15140
law 15158
subst 15143 15139 15097 15157 15159
+ 15113 1
+ 17 15144
= 15161 15162
= 174 2661
all 15164
spec 23 5 2388
spec 15165 15104 15166
spec 15163 127 15167
subst 15138 15140 15098 15160 15168
refl 15133
law 15170
subst 15137 15132 15098 15169 15171
+ 15114 1
+ 9433 15161
= 15173 15174
+ 9435 5
+ 15176 1
+ 9435 8
= 15177 15178
all 15179
spec 23 7286 2388
spec 15180 15105 15181
spec 15175 127 15182
subst 15131 15133 15099 15172 15183
refl 15126
law 15185
subst 15130 15125 15099 15184 15186
+ 15115 1
+ 15110 15173
= 15188 15189
* 17 15148
+ 15191 5
+ 15192 1
+ 15191 8
= 15193 15194
all 15195
spec 23 15093 2388
spec 15196 15106 15197
spec 15190 127 15198
subst 15124 15126 15100 15187 15199
refl 15120
law 15201
subst 15123 15119 15100 15200 15202
+ 15116 1
+ 5 15188
= 15204 15205
spec 22 15107 4171
spec 15206 127 15207
subst 15118 15120 15101 15203 15208
= 15076 8632
= 15075 1
+ 7047 255
+ 51 15212
* 13 15213
+ 5209 472
+ 51 15215
* 2822 15216
= 15217 1
+ 15093 7286
+ 1 15219
+ 15220 15105
+ 15110 9433
+ 5 15222
+ 15223 15113
= 15224 1
+ 15219 15105
+ 1 15226
+ 15222 15113
+ 5 15228
= 15229 8
+ 15222 1
+ 15110 15136
= 15231 15232
spec 15196 7286 15197
spec 15233 15105 15234
refl 15227
law 15236
subst 15230 15226 15107 15235 15237
+ 15223 1
+ 5 15231
= 15239 15240
spec 22 15219 4171
spec 15241 15105 15242
subst 15225 15227 15108 15238 15243
* 1 15213
* 5 15213
+ 15245 15246
* 5 15216
* 17 15216
+ 15248 15249
= 15250 1
+ 15220 15246
+ 15223 15249
= 15253 15239
= 15249 1
* 5 15212
+ 2695 15256
* 17 15215
+ 6820 15258
= 15259 1
+ 5 15256
+ 17 15258
= 15262 25
+ 5209 1
* 17 15264
+ 15111 70
= 15265 15266
* 127 8
+ 163 523
= 15268 15269
all 15270
spec 74 5 2388
spec 15271 7047 15272
spec 15267 255 15273
refl 15261
law 15275
subst 15263 15256 15104 15274 15276
+ 1 15258
= 15259 15278
spec 53 5 2388
refl 15257
law 15281
subst 15279 2695 5 15280 15282
subst 15260 15261 15105 15277 15283
* 17 371
+ 6820 70
= 15285 15286
spec 15271 51 15272
spec 15287 15212 15288
subst 15255 15257 15105 15284 15289
refl 15252
law 15291
subst 15254 15246 15105 15290 15292
+ 1 15249
= 15250 15294
= 15248 1
* 1 15212
+ 52 15297
* 5 15215
+ 2695 15299
= 15300 1
+ 1 15297
+ 5 15299
= 15303 8
* 5 15264
+ 15110 59
= 15305 15306
spec 73 7047 2706
spec 15307 255 15308
refl 15302
law 15310
subst 15304 15297 15219 15309 15311
+ 1 15299
= 15300 15313
refl 15298
law 15315
subst 15314 52 1 2699 15316
subst 15301 15302 15220 15312 15317
spec 2705 15212 2707
subst 15296 15298 15220 15318 15319
refl 15247
law 15321
subst 15295 15245 15220 15320 15322
subst 15251 15252 15221 15293 15323
* 2822 1
+ 59 70
= 15325 15326
spec 80 1 2388
spec 79 5 15328
spec 15327 15213 15329
subst 15218 15247 15221 15324 15330
subst 15218 15221 15108 15244 15331
* 13 14040
* 2822 14067
= 15334 15325
= 14067 1
+ 15212 51
+ 15215 51
= 15338 1
+ 51 255
+ 7047 15340
+ 5209 371
+ 51 15264
= 15342 15343
+ 15148 8
+ 15148 1
+ 5 15346
= 15345 15347
all 15348
spec 34 7047 2388
spec 15349 51 15350
spec 15344 255 15351
+ 255 51
+ 7047 15353
+ 472 51
+ 5209 15355
= 15356 15264
spec 9787 51 9788
refl 15354
law 15359
subst 15357 15353 15340 15358 15360
+ 15215 1
+ 5209 4521
= 15362 15363
+ 15148 5
+ 15365 1
= 15366 15345
all 15367
spec 23 7047 2388
spec 15368 255 15369
spec 15364 51 15370
subst 15339 15354 15341 15361 15371
subst 15339 15341 15213 15352 15372
s 15212
= 1 15338
+ 15212 0
s 15376
+ 15215 0
s 15378
= 15379 208
add0 15212
law 15381
refl 15377
law 15383
subst 15380 15376 15212 15382 15384
addS 15212 0
law 15386
subst 15339 15377 15374 15385 15387
refl 15337
law 15389
subst 15375 15337 15374 15388 15390
= 14067 208
= 14066 1
+ 51 142
* 15394 255
* 15340 472
= 15396 1
+ 255 7047
spec 9787 7047 9788
+ 14752 7047
* 51 472
+ 15401 5209
+ 1 5209
= 15402 15403
spec 56 255 2388
refl 15400
law 15406
subst 15404 14752 255 15405 15407
* 15340 1
+ 55 1311
= 15409 15410
spec 2753 142 2754
spec 15411 255 15412
subst 15397 15400 15398 15408 15413
subst 15397 15398 15212 15399 15414
= 14066 9319
= 256 1
+ 142 51
spec 9425 51 9426
= 1 15353
= 15353 1
+ 142 0
s 15422
+ 255 0
s 15424
= 15425 208
add0 142
law 15427
refl 15423
law 15429
subst 15426 15422 142 15428 15430
addS 142 0
law 15432
subst 15421 15423 253 15431 15433
refl 15418
law 15435
subst 15420 15418 253 15434 15436
subst 15417 15418 15394 15419 15437
refl 14039
law 15439
subst 15416 253 15394 15438 15440
subst 15393 15395 15212 15415 15441
refl 14040
law 15443
subst 15392 14039 15212 15442 15444
subst 15336 15374 15337 15391 15445
subst 15336 15337 15213 15373 15446
refl 15333
law 15448
subst 15335 14040 15213 15447 15449
= 15075 14072
refl 15071
law 15452
subst 15451 8 13 2860 15453
subst 15211 15333 15214 15450 15454
subst 15211 15214 15108 15332 15455
refl 15072
law 15457
subst 15210 15071 15108 15456 15458
subst 15103 15109 15101 15209 15459
subst 15102 15072 15101 15460 15458
+ 15098 15220
+ 9296 142
+ 15111 15463
+ 17 15464
+ 15465 15223
= 15466 1
+ 7286 15097
+ 15093 15468
+ 1 15469
+ 5 15470
+ 9433 15464
+ 15110 15472
+ 5 15473
+ 17 15474
= 15475 1
+ 5 15469
+ 1 15477
+ 17 15473
+ 5 15479
= 15480 8
= 15479 1
+ 5 15468
+ 15093 15483
+ 17 15472
+ 15110 15485
= 15486 15129
+ 17 15136
+ 9433 25
= 15488 15489
spec 2664 7286 2665
spec 15490 15097 15491
refl 15484
law 15493
subst 15487 15483 15099 15492 15494
+ 17 15129
+ 15110 25
= 15496 15497
spec 2664 15093 2665
spec 15498 15468 15499
subst 15482 15484 15100 15495 15500
refl 15478
law 15502
subst 15481 15477 15100 15501 15503
spec 32 15469 2666
subst 15476 15478 15101 15504 15505
+ 15097 15220
+ 5 15507
+ 15464 15223
+ 17 15509
= 15510 25
= 15509 1
+ 7286 15096
+ 15093 15513
+ 1 15514
+ 15094 15515
+ 9433 15463
+ 15110 15517
+ 5 15518
+ 15111 15519
= 15520 1
+ 15094 15514
+ 1 15522
+ 15111 15518
+ 5 15524
= 15525 8
= 15524 1
+ 15094 15513
+ 15093 15528
+ 15111 15517
+ 15110 15530
= 15531 15129
+ 15111 15136
+ 15111 1
+ 9433 15534
= 15533 15535
+ 15149 1
+ 5 15537
= 15152 15538
all 15539
spec 34 15094 2388
spec 15540 7286 15541
spec 15536 15096 15542
refl 15529
law 15544
subst 15532 15528 15468 15543 15545
+ 15111 15129
+ 15110 15534
= 15547 15548
spec 15540 15093 15541
spec 15549 15513 15550
subst 15527 15529 15469 15546 15551
refl 15523
law 15553
subst 15526 15522 15469 15552 15554
+ 15111 8
+ 5 15534
= 15556 15557
spec 15540 1 15541
spec 15558 15514 15559
subst 15521 15523 15470 15555 15560
+ 15096 15220
+ 15094 15562
+ 15463 15223
+ 15111 15564
= 15565 15534
= 15564 1
+ 7286 127
+ 15093 15568
+ 1 15569
+ 15095 15570
+ 9433 142
+ 15110 15572
+ 5 15573
+ 9296 15574
= 15575 1
+ 15095 15569
+ 1 15577
+ 9296 15573
+ 5 15579
= 15580 8
= 15579 1
+ 15095 15568
+ 15093 15583
+ 9296 15572
+ 15110 15585
= 15586 15129
+ 9296 15136
+ 9433 15145
= 15588 15589
+ 9362 8
+ 9362 1
+ 5 15592
= 15591 15593
all 15594
spec 34 15095 2388
spec 15595 7286 15596
spec 15590 127 15597
refl 15584
law 15599
subst 15587 15583 15513 15598 15600
+ 9296 15129
+ 15110 15145
= 15602 15603
spec 15595 15093 15596
spec 15604 15568 15605
subst 15582 15584 15514 15601 15606
refl 15578
law 15608
subst 15581 15577 15514 15607 15609
+ 9296 8
+ 5 15145
= 15611 15612
spec 15595 1 15596
spec 15613 15569 15614
subst 15576 15578 15515 15610 15615
+ 127 15220
+ 15095 15617
+ 142 15223
+ 9296 15619
= 15620 15145
= 15619 1
+ 127 15219
+ 1 15623
+ 142 15222
+ 5 15625
= 15626 8
= 15625 1
+ 127 7286
+ 15093 15629
+ 142 9433
+ 15110 15631
= 15632 15129
spec 9304 7286 9305
refl 15630
law 15635
subst 15633 15629 15568 15634 15636
+ 142 15129
+ 15110 143
= 15638 15639
+ 255 8
+ 5 4508
= 15641 15642
all 15643
spec 34 127 2388
spec 15644 15093 15645
spec 15640 7286 15646
subst 15628 15630 15569 15637 15647
refl 15624
law 15649
subst 15627 15623 15569 15648 15650
+ 142 8
+ 5 143
= 15652 15653
spec 15644 1 15645
spec 15654 15219 15655
subst 15622 15624 15570 15651 15656
refl 15618
law 15658
subst 15621 15617 15570 15657 15659
+ 15463 1
+ 9296 143
= 15661 15662
+ 9362 5
+ 15664 1
= 15665 15591
all 15666
spec 23 15095 2388
spec 15667 127 15668
spec 15663 15220 15669
subst 15567 15618 15571 15660 15670
subst 15567 15571 15515 15616 15671
refl 15563
law 15673
subst 15566 15562 15515 15672 15674
+ 15464 1
+ 15111 15661
= 15676 15677
spec 15154 15096 15155
spec 15678 15220 15679
subst 15512 15563 15516 15675 15680
subst 15512 15516 15470 15561 15681
refl 15508
law 15683
subst 15511 15507 15470 15682 15684
+ 15465 1
+ 17 15676
= 15686 15687
spec 15165 15097 15166
spec 15688 15220 15689
subst 15467 15508 15471 15685 15690
subst 15467 15471 15101 15506 15691
+ 15098 14839
+ 15465 15085
= 15694 15686
= 15085 1
* 15213 1
* 15216 5
= 15698 1
* 15212 1
+ 55 15700
* 15215 5
+ 372 15702
= 15703 1
+ 1 15700
+ 5 15702
= 15706 8
= 15702 1
+ 7335 1311
* 5209 5
+ 15710 7129
= 15711 1
+ 15093 1311
+ 15110 7129
= 15714 15129
= 3317 9319
spec 66 255 2388
spec 15716 1 15717
refl 15713
law 15719
subst 15715 1311 7286 15718 15720
= 15711 10437
= 15710 1
* 142 7286
* 255 9433
= 15725 1
* 4133 255
* 15095 1
* 5 1311
= 15728 15729
spec 85 142 7405
spec 15730 255 15731
* 1344 255
* 1309 472
= 15734 9319
spec 7287 1 7288
refl 15733
law 15737
subst 15735 1344 4133 15736 15738
= 1 15734
spec 10822 1 10823
spec 7320 255 15741
subst 15740 15733 15724 15742 15738
subst 15726 15733 15727 15739 15743
subst 15726 15727 15093 15732 15744
* 255 7129
= 15746 1311
refl 7336
law 15748
subst 15747 1311 7286 15718 15749
* 5209 1
* 255 3317
= 15751 15752
spec 10822 255 10823
spec 15753 1 15754
subst 15723 7336 15724 15750 15755
subst 15723 15724 15093 15745 15756
refl 15709
law 15758
subst 15722 7335 15093 15757 15759
subst 15712 15713 15219 15721 15760
* 15215 1
+ 15751 3317
= 15762 15763
* 15365 1
* 15148 1
+ 15766 59
= 15765 15767
all 15768
spec 80 7047 2388
spec 15769 255 15770
spec 15764 1 15771
subst 15708 15709 15219 15761 15772
refl 15705
law 15774
subst 15707 15700 15219 15773 15775
+ 1 15702
= 15703 15777
spec 56 1 2388
refl 15701
law 15780
subst 15778 55 1 15779 15781
subst 15704 15705 15220 15776 15782
* 15216 1
+ 55 15762
= 15784 15785
spec 2753 15212 2754
spec 15786 1 15787
subst 15699 15701 15220 15783 15788
= 15085 64
subst 15790 14040 15213 15447 15088
subst 15696 15697 15220 15789 15791
refl 15693
law 15793
subst 15695 14839 15220 15792 15794
+ 1 15085
= 15091 15796
= 15082 1
= 15082 8632
= 15081 1
= 15081 70
refl 15078
law 15802
subst 15801 14040 15213 15447 15803
subst 15800 15246 15105 15290 15804
refl 15079
law 15806
subst 15799 15078 15105 15805 15807
subst 15798 15132 15098 15169 15808
+ 15079 14839
refl 15810
law 15811
subst 15797 15079 15098 15809 15812
subst 15092 15693 15462 15795 15813
subst 15092 15462 15101 15692 15814
subst 15092 15101 15072 15461 15815
subst 15084 14839 17 15090 15816
subst 15077 15079 472 15080 15817
mp 15073 15074 15818
intro 15819
mp 15070 2388 15820
intro 15821
gen 15822
mp 15064 2388 15823
intro 15824
dne 15825
mp 15061 2388 15826
intro 15827
gen 15828
mp 347 15056 15829
intro 15830
dne 15831
mp 709 15050 15832
intro 15833
intro 15834
intro 15835
gen 15836
gen 15837
gen 15838
gen 15839
gen 15840
mp 719 15043 15841
intro 15842
* 819 1439
+ 127 15844
= 15845 1
* 1 3710
* 127 127
* 17 15848
* 1 15849
+ 17 1575
+ 5 15851
+ 15850 15852
+ 7388 15853
+ 15847 15854
+ 64 15855
* 5 1439
+ 15857 127
* 15858 253
+ 15859 17
= 1 15860
= 15860 1
+ 15850 15851
+ 7388 15863
+ 15847 15864
+ 64 15865
+ 15866 5
* 5 1570
* 142 142
* 127 15869
* 5 15870
+ 127 6765
+ 15871 15872
+ 7291 15873
+ 15868 15874
+ 2640 15875
+ 15876 17
= 15877 1
+ 15865 5
+ 64 15879
+ 15875 17
+ 2640 15881
= 15882 2832
= 15881 1
+ 15864 5
+ 15847 15885
+ 15874 17
+ 15868 15887
+ 15868 1
= 15888 15889
= 15887 1
+ 15863 5
+ 7388 15892
+ 15873 17
+ 7291 15894
+ 7291 1
= 15895 15896
= 15894 1
+ 15851 5
+ 15850 15899
+ 15872 17
+ 15871 15901
+ 15871 1
= 15902 15903
= 15901 1
+ 5 1575
+ 17 15906
+ 127 25
+ 17 128
= 15908 15909
all 15654
spec 34 17 2388
spec 15911 5 15912
spec 15910 1575 15913
+ 17 2875
+ 6765 17
+ 127 15916
= 15917 128
+ 6765 1
+ 1 6765
= 15919 15920
spec 15 1575 2388
spec 15921 5 15922
refl 15915
law 15924
subst 15918 2875 15906 15923 15925
+ 15872 1
+ 127 15919
= 15927 15928
= 10183 15652
all 15930
spec 23 17 2388
spec 15931 1575 15932
spec 15929 5 15933
subst 15905 15915 15907 15926 15934
subst 15905 15907 15852 15914 15935
refl 15900
law 15937
subst 15904 15899 15852 15936 15938
+ 15873 1
+ 15871 15927
= 15940 15941
* 255 255
* 142 15943
* 17 15944
+ 15945 5
+ 15946 1
+ 15945 8
= 15947 15948
all 15949
spec 23 15850 2388
spec 15950 15851 15951
spec 15942 5 15952
subst 15898 15900 15853 15939 15953
refl 15893
law 15955
subst 15897 15892 15853 15954 15956
+ 15874 1
+ 7291 15940
= 15958 15959
* 17 7047
+ 15961 5
+ 15962 1
+ 15961 8
= 15963 15964
all 15965
spec 23 7388 2388
spec 15966 15863 15967
spec 15960 5 15968
subst 15891 15893 15854 15957 15969
refl 15886
law 15971
subst 15890 15885 15854 15970 15972
+ 15875 1
+ 15868 15958
= 15974 15975
* 17 4073
+ 15977 5
+ 15978 1
+ 15977 8
= 15979 15980
all 15981
spec 23 15847 2388
spec 15982 15864 15983
spec 15976 5 15984
subst 15884 15886 15855 15973 15985
refl 15880
law 15987
subst 15883 15879 15855 15986 15988
+ 15876 1
+ 2640 15974
= 15990 15991
spec 2878 15865 2879
spec 15992 5 15993
subst 15878 15880 15856 15989 15994
= 15860 42
= 15859 1
+ 7388 17
+ 64 15998
+ 51 127
* 15999 16000
+ 7291 127
+ 2640 16002
* 16003 15394
= 16004 1
+ 64 15847
+ 16006 15864
+ 2640 15868
+ 16008 1
+ 2640 15889
= 16009 16010
spec 2878 15847 2879
spec 16011 15864 16012
* 64 16000
* 15998 16000
+ 16014 16015
* 2640 15394
* 16002 15394
+ 16017 16018
= 16019 1
+ 16006 16015
+ 16008 16018
= 16022 16009
= 16018 1
+ 7388 15850
+ 16025 15851
+ 7291 15871
+ 16027 1
+ 7291 15903
= 16028 16029
spec 15966 15850 15967
spec 16030 15851 16031
* 7388 16000
* 17 16000
+ 16033 16034
* 7291 15394
* 127 15394
+ 16036 16037
= 16038 1
+ 16025 16034
+ 16027 16037
= 16041 16028
= 16037 1
+ 6820 1575
* 127 51
+ 16045 6765
= 16046 15920
refl 16044
law 16048
subst 16047 6820 17 6821 16049
* 127 371
+ 16045 523
= 16051 16052
* 142 8
+ 1342 1344
= 16054 16055
all 16056
spec 74 17 2388
spec 16057 51 16058
spec 16053 127 16059
subst 16043 16044 15851 16050 16060
refl 16040
law 16062
subst 16042 16034 15851 16061 16063
+ 1 16037
= 16038 16065
= 16036 1
* 7388 51
* 7388 127
+ 16068 16069
* 7291 51
* 7291 142
+ 16071 16072
= 16073 1
+ 7388 16069
+ 7291 16072
= 16076 15896
= 16072 1
* 1575 127
* 1 16079
* 6765 142
* 5 16081
= 16082 59
spec 7457 127 7458
refl 16080
law 16085
subst 16083 16079 15849 16084 16086
* 7291 1
* 5 7455
= 16088 16089
spec 85 1575 7405
spec 16090 127 16091
subst 16078 16080 15850 16087 16092
refl 16075
law 16094
subst 16077 16069 15850 16093 16095
+ 1 16072
= 16073 16097
spec 53 7388 2388
refl 16070
law 16100
subst 16098 16068 7388 16099 16101
subst 16074 16075 16025 16096 16102
* 7291 371
+ 16071 16088
= 16104 16105
* 15961 8
* 15961 5
* 15961 1
+ 16108 16109
= 16107 16110
all 16111
spec 74 7388 2388
spec 16112 51 16113
spec 16106 127 16114
subst 16067 16070 16025 16103 16115
refl 16035
law 16117
subst 16066 16033 16025 16116 16118
subst 16039 16040 16026 16064 16119
* 16002 1
+ 16088 523
= 16121 16122
* 15962 1
+ 16109 59
= 16124 16125
all 16126
spec 80 7388 2388
spec 16127 17 16128
spec 16123 16000 16129
subst 16024 16035 16026 16120 16130
subst 16024 16026 15864 16032 16131
refl 16021
law 16133
subst 16023 16015 15864 16132 16134
+ 1 16018
= 16019 16136
= 16017 1
* 64 51
* 64 127
+ 16139 16140
* 2640 51
* 2640 142
+ 16142 16143
= 16144 1
+ 64 16140
+ 2640 16143
= 16147 2832
* 2640 1
* 5 70
= 16149 16150
spec 85 5 7405
spec 16151 127 16152
refl 16146
law 16154
subst 16148 16140 15847 16153 16155
+ 1 16143
= 16144 16157
spec 53 64 2388
refl 16141
law 16160
subst 16158 16139 64 16159 16161
subst 16145 16146 16006 16156 16162
* 2640 371
+ 16142 16149
= 16164 16165
* 1575 8
* 1575 5
+ 16168 7427
= 16167 16169
all 16170
spec 74 64 2388
spec 16171 51 16172
spec 16166 127 16173
subst 16138 16141 16006 16163 16174
refl 16016
law 16176
subst 16137 16014 16006 16175 16177
subst 16020 16021 16007 16135 16178
* 16003 1
+ 16149 16121
= 16180 16181
* 2875 1
+ 7427 59
= 16183 16184
all 16185
spec 80 64 2388
spec 16186 15998 16187
spec 16182 16000 16188
subst 16005 16016 16007 16179 16189
subst 16005 16007 15866 16013 16190
* 15999 276
* 16003 253
= 16193 16180
= 253 1
+ 127 51
spec 9304 51 9305
= 1 15418
= 15418 1
s 8006
= 15423 208
refl 16200
law 16202
subst 16201 8006 127 8008 16203
addS 127 0
law 16205
subst 16199 16200 276 16204 16206
refl 16196
law 16208
subst 16198 16196 276 16207 16209
subst 16195 16196 16000 16197 16210
refl 16192
law 16212
subst 16194 276 16000 16211 16213
* 1 253
= 15859 16215
= 15858 1
+ 64 7388
+ 16218 17
+ 2640 7291
+ 16220 1
+ 2640 15896
= 16221 16222
spec 2878 7388 2879
spec 16223 17 16224
= 15858 5819
= 15857 1
* 1 15906
* 5 25
+ 2640 59
= 16229 16230
spec 73 5 2706
spec 16231 1575 16232
= 15857 59
= 1439 1
= 1439 42
refl 688
law 16237
subst 16236 602 1575 7397 16238
subst 16235 2875 15906 15923 16239
refl 691
law 16241
subst 16234 688 15906 16240 16242
subst 16227 16228 16218 16233 16243
refl 692
law 16245
subst 16226 691 16218 16244 16246
subst 16217 16219 15999 16225 16247
refl 693
law 16249
subst 16216 692 15999 16248 16250
subst 15997 16192 16001 16214 16251
subst 15997 16001 15866 16191 16252
refl 694
law 16254
subst 15996 693 15866 16253 16255
subst 15862 15867 15856 15995 16256
subst 15861 694 15856 16257 16255
+ 15850 15906
+ 7388 16259
+ 15847 16260
+ 64 16261
+ 17 16262
+ 17 6765
+ 15871 16264
+ 7291 16265
+ 15868 16266
+ 2640 16267
+ 127 16268
= 16269 1
+ 17 16261
+ 64 16271
+ 127 16267
+ 2640 16273
= 16274 2832
= 16273 1
+ 17 16260
+ 15847 16277
+ 127 16266
+ 15868 16279
= 16280 15889
= 16279 1
+ 17 16259
+ 7388 16283
+ 127 16265
+ 7291 16285
= 16286 15896
= 16285 1
+ 15850 15907
+ 127 16264
+ 15871 16290
= 16291 15903
refl 16289
law 16293
subst 16292 15907 15852 15914 16294
+ 127 15903
+ 15871 128
= 16296 16297
spec 15911 15850 15912
spec 16298 15906 16299
subst 16288 16289 15853 16295 16300
refl 16284
law 16302
subst 16287 16283 15853 16301 16303
+ 127 15896
+ 7291 128
= 16305 16306
spec 15911 7388 15912
spec 16307 16259 16308
subst 16282 16284 15854 16304 16309
refl 16278
law 16311
subst 16281 16277 15854 16310 16312
+ 127 15889
+ 15868 128
= 16314 16315
spec 15911 15847 15912
spec 16316 16260 16317
subst 16276 16278 15855 16313 16318
refl 16272
law 16320
subst 16275 16271 15855 16319 16321
+ 127 2832
+ 2640 128
= 16323 16324
spec 15911 64 15912
spec 16325 16261 16326
subst 16270 16272 15856 16322 16327
= 15845 128
= 15844 1
+ 1 3717
+ 51 16331
* 16332 15906
+ 5 7005
+ 51 16334
* 16335 16264
= 16336 1
+ 15847 16025
+ 64 16338
+ 15906 16339
+ 15868 16027
+ 2640 16341
+ 16264 16342
= 16343 1
+ 15850 1575
+ 7388 16345
+ 15847 16346
+ 64 16347
+ 5 16348
+ 15871 6765
+ 7291 16350
+ 15868 16351
+ 2640 16352
+ 17 16353
= 16354 1
+ 5 16347
+ 64 16356
+ 17 16352
+ 2640 16358
= 16359 2832
= 16358 1
+ 5 16346
+ 15847 16362
+ 17 16351
+ 15868 16364
= 16365 15889
= 16364 1
+ 5 16345
+ 7388 16368
+ 17 16350
+ 7291 16370
= 16371 15896
+ 17 15903
+ 15871 25
= 16373 16374
spec 2664 15850 2665
spec 16375 1575 16376
refl 16369
law 16378
subst 16372 16368 16259 16377 16379
+ 17 15896
+ 7291 25
= 16381 16382
spec 2664 7388 2665
spec 16383 16345 16384
subst 16367 16369 16260 16380 16385
refl 16363
law 16387
subst 16366 16362 16260 16386 16388
+ 17 15889
+ 15868 25
= 16390 16391
spec 2664 15847 2665
spec 16392 16346 16393
subst 16361 16363 16261 16389 16394
refl 16357
law 16396
subst 16360 16356 16261 16395 16397
+ 17 2832
= 16399 2873
spec 2664 64 2665
spec 16400 16347 16401
subst 16355 16357 16262 16398 16402
+ 1575 16339
+ 5 16404
+ 6765 16342
+ 17 16406
= 16407 25
= 16406 1
+ 1575 16338
+ 64 16410
+ 6765 16341
+ 2640 16412
= 16413 2832
= 16412 1
+ 1575 16025
+ 15847 16416
+ 6765 16027
+ 15868 16418
= 16419 15889
= 16418 1
+ 1575 15850
+ 7388 16422
+ 6765 15871
+ 7291 16424
= 16425 15896
spec 15921 15850 15922
refl 16423
law 16428
subst 16426 16422 16345 16427 16429
+ 6765 15896
+ 7291 15919
= 16431 16432
+ 7047 8
+ 7047 1
+ 5 16435
= 16434 16436
all 16437
spec 34 1575 2388
spec 16438 7388 16439
spec 16433 15850 16440
subst 16421 16423 16346 16430 16441
refl 16417
law 16443
subst 16420 16416 16346 16442 16444
+ 6765 15889
+ 15868 15919
= 16446 16447
spec 16438 15847 16439
spec 16448 16025 16449
subst 16415 16417 16347 16445 16450
refl 16411
law 16452
subst 16414 16410 16347 16451 16453
+ 6765 2832
+ 2640 15919
= 16455 16456
spec 16438 64 16439
spec 16457 16338 16458
subst 16409 16411 16348 16454 16459
refl 16405
law 16461
subst 16408 16404 16348 16460 16462
+ 16264 1
+ 17 15919
= 16464 16465
spec 15165 1575 15166
spec 16466 16339 16467
subst 16344 16405 16349 16463 16468
subst 16344 16349 16262 16403 16469
* 51 15906
* 16331 15906
+ 16471 16472
* 51 16264
* 16334 16264
+ 16474 16475
= 16476 1
+ 15906 16472
+ 16264 16475
= 16479 16464
= 16475 1
+ 15847 15850
+ 16218 16482
+ 15868 15871
+ 16220 16484
= 16485 1
+ 7388 16482
+ 64 16487
+ 7291 16484
+ 2640 16489
= 16490 2832
+ 7291 15889
+ 15868 15896
= 16492 16493
+ 15961 1
+ 5 16495
= 15964 16496
all 16497
spec 34 7388 2388
spec 16498 15847 16499
spec 16494 15850 16500
refl 16488
law 16502
subst 16491 16487 16338 16501 16503
spec 16223 16482 16224
subst 16486 16488 16339 16504 16505
* 3717 15906
+ 16228 16507
* 5 16264
* 7005 16264
+ 16509 16510
= 16511 1
+ 16218 16507
+ 16220 16510
= 16514 16221
= 16510 1
* 3717 5
* 3717 1575
+ 16517 16518
* 7005 17
* 7005 6765
+ 16520 16521
= 16522 1
+ 15847 16518
+ 15868 16521
= 16525 15889
= 16521 1
* 127 1575
* 1 16528
* 142 6765
* 5 16530
= 16531 59
= 16530 1
* 602 127
* 1438 142
= 16535 4133
refl 16534
law 16537
subst 16536 602 1575 7397 16538
= 1 16535
* 142 523
= 7375 16541
spec 7321 17 7322
spec 16542 127 16543
subst 16540 16534 16528 16544 16538
subst 16533 16534 16079 16539 16545
subst 16533 16079 15849 16084 16546
refl 16529
law 16548
subst 16532 16528 15849 16547 16549
spec 7404 1575 7406
subst 16527 16529 15850 16550 16551
refl 16524
law 16553
subst 16526 16518 15850 16552 16554
+ 1 16521
= 16522 16556
= 16520 1
* 1 163
* 5 161
= 16560 59
refl 16559
law 16562
subst 16561 163 3710 4136 16563
spec 7404 5 7406
subst 16558 16559 15847 16564 16565
refl 16519
law 16567
subst 16557 16517 15847 16566 16568
subst 16523 16524 16482 16555 16569
* 7005 25
+ 16520 7402
= 16571 16572
* 1565 8
* 1565 5
* 1565 1
+ 16575 16576
= 16574 16577
all 16578
spec 74 3717 2388
spec 16579 5 16580
spec 16573 1575 16581
subst 16516 16519 16482 16570 16582
refl 16513
law 16584
subst 16515 16507 16482 16583 16585
+ 1 16510
= 16511 16587
refl 16508
law 16589
subst 16588 16228 16218 16233 16590
subst 16512 16513 16483 16586 16591
* 16334 1
+ 59 7402
= 16593 16594
spec 79 3717 15328
spec 16595 15906 16596
subst 16481 16508 16483 16592 16597
subst 16481 16483 16339 16506 16598
refl 16478
law 16600
subst 16480 16472 16339 16599 16601
+ 1 16475
= 16476 16603
= 16474 1
* 51 1575
+ 372 16606
* 51 6765
+ 2718 16608
= 16609 1
+ 5 16606
+ 17 16608
= 16612 25
spec 56 1575 2388
refl 16611
law 16615
subst 16613 16606 1575 16614 16616
+ 1 16608
= 16609 16618
refl 16607
law 16620
subst 16619 372 5 2724 16621
subst 16610 16611 15906 16617 16622
* 51 25
+ 2718 55
= 16624 16625
spec 2741 5 2742
spec 16626 1575 16627
subst 16605 16607 15906 16623 16628
refl 16473
law 16630
subst 16604 16471 15906 16629 16631
subst 16477 16478 16340 16602 16632
* 16335 1
+ 55 16593
= 16634 16635
spec 2753 16331 2754
spec 16636 15906 16637
subst 16337 16473 16340 16633 16638
subst 16337 16340 16262 16470 16639
* 16332 688
* 16335 1439
= 16642 16634
refl 16641
law 16644
subst 16643 688 15906 16240 16645
* 1 1439
= 15844 16647
= 819 1
+ 16331 51
+ 16334 51
= 16651 1
+ 51 3717
+ 1 16653
spec 4156 3717 4158
+ 3717 51
+ 1 16656
+ 7005 51
+ 5 16658
= 16659 8
+ 7005 1
+ 1 7005
= 16661 16662
spec 15 3717 2388
spec 16663 51 16664
refl 16657
law 16666
subst 16660 16656 16653 16665 16667
+ 16334 1
+ 5 16661
= 16669 16670
spec 22 3717 4171
spec 16671 51 16672
subst 16652 16657 16654 16668 16673
subst 16652 16654 16332 16655 16674
s 16331
= 1 16651
+ 16331 0
s 16678
+ 16334 0
s 16680
= 16681 208
add0 16331
law 16683
refl 16679
law 16685
subst 16682 16678 16331 16684 16686
addS 16331 0
law 16688
subst 16652 16679 16676 16687 16689
refl 16650
law 16691
subst 16677 16650 16676 16690 16692
= 819 208
= 261 1
* 16000 1
* 15394 5
= 16697 1
+ 55 523
+ 372 1342
= 16700 1
+ 1 523
+ 5 1342
= 16703 8
refl 16702
law 16705
subst 16704 523 3717 7411 16706
+ 1 1342
= 16700 16708
refl 16699
law 16710
subst 16709 55 1 15779 16711
subst 16701 16702 16331 16707 16712
* 15394 1
+ 55 1344
= 16714 16715
spec 2753 127 2754
spec 16716 1 16717
subst 16698 16699 16331 16713 16718
= 261 64
refl 281
law 16721
subst 16720 276 16000 16211 16722
subst 16695 16696 16331 16719 16723
refl 687
law 16725
subst 16694 281 16331 16724 16726
subst 16649 16676 16650 16693 16727
subst 16649 16650 16332 16675 16728
refl 689
law 16730
subst 16648 687 16332 16729 16731
subst 16330 16641 16333 16646 16732
subst 16330 16333 16262 16640 16733
refl 690
law 16735
subst 16329 689 16262 16734 16736
subst 15846 16263 15856 16328 16737
subst 15846 15856 694 16258 16738
gen 16739
gen 16740
gen 16741
gen 16742
mp 699 15843 16743
intro 16744
imp 668 14630
all 16746
imp 16747 89
all 16748
imp 16749 89
imp 219 16750
all 16751
spec 16751 1 2388
spec 107 1 2388
mp 107 16753 16754
intro 16755
imp 293 14630
all 16757
imp 16758 89
all 16759
imp 16760 89
imp 249 16761
imp 16751 16762
all 16763
= 7 0
imp 16765 89
all 16766
imp 16767 89
imp 16768 677
all 16769
imp 16770 89
all 16771
imp 16772 89
imp 112 16773
ind 16751
s 8524
* 16776 1
* 309 0
s 16778
= 16777 16779
imp 16780 89
all 16781
imp 16782 89
imp 16768 16783
all 16784
spec 16771 0 2388
spec 196 1 2388
imp 112 201
imp 390 16788
spec 4652 0 4653
spec 16789 1 16790
mp 16768 16791 2388
mp 112 16792 4721
mp 195 16787 16793
intro 16794
dne 16795
intro 16796
gen 16797
mp 16785 16786 16798
intro 16799
intro 16800
mp 16774 16775 16801
spec 14573 5 14574
mp 117 16803 4658
mp 249 16804 2388
mp 219 2388 16805
* 14067 17
s 16807
= 14640 16808
imp 16809 89
all 16810
imp 16811 89
imp 7605 16812
all 16813
imp 16814 89
all 16815
imp 16816 89
* 633 5
= 16818 14840
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
* 743 5
= 16825 14852
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 1406 16832
imp 14786 16833
imp 14065 16834
imp 7662 16835
imp 8514 395
imp 514 16837
all 16838
* 838 5
s 14878
= 16840 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 249 16848
imp 7592 16849
imp 16839 16850
imp 7691 16851
all 16852
imp 617 914
imp 514 16854
all 16855
* 871 5
* 13342 1
s 16858
= 16857 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 249 16866
imp 628 16867
imp 16856 16868
imp 7729 16869
all 16870
all 16871
spec 649 127 2388
spec 16872 17 16873
spec 16853 17 16874
spec 16836 5 16875
mp 613 16876 2388
mp 624 16877 2388
spec 107 17 2388
mp 7490 16878 16879
mp 893 16880 2388
* 14983 17
s 16882
= 15011 16883
imp 16884 89
all 16885
imp 16886 89
imp 10692 16887
all 16888
imp 16889 89
all 16890
imp 16891 89
= 7 942
imp 16893 89
all 16894
imp 16895 89
* 14324 1
* 14355 17
s 16898
= 16897 16899
imp 16900 89
all 16901
imp 16902 89
imp 16896 16903
all 16904
imp 16905 89
all 16906
imp 16907 89
* 142 16883
+ 16909 17
* 14983 16910
s 16911
= 15011 16912
imp 16913 89
all 16914
imp 16915 89
imp 10692 16916
all 16917
* 17 14840
+ 16919 1
spec 16906 16920 2388
* 871 1
= 16922 5
imp 16923 89
all 16924
imp 16925 89
s 15085
* 14694 16927
* 127 16927
+ 16929 5
* 14067 16930
s 16931
= 1 16912
* 14983 1
s 16934
* 142 16935
+ 16936 1
* 14983 16937
s 16938
* 14985 16935
= 16939 16940
* 14355 1
s 16942
* 5 16943
+ 16944 1
* 14355 16945
s 16946
* 14355 5
s 16948
* 16949 16943
= 16947 16950
all 16951
spec 660 14067 2388
spec 16952 127 16953
spec 16941 5 16954
refl 16932
law 16956
subst 16933 16932 16928 16955 16957
imp 2619 89
* 14985 16883
= 15011 16960
imp 16961 89
all 16962
imp 16963 89
* 14355 255
s 16965
= 16922 16966
imp 16967 89
all 16968
imp 16969 89
* 16966 5
= 16922 16971
imp 16972 89
all 16973
imp 16974 89
imp 16970 16975
= 14935 17
imp 16977 89
all 16978
imp 16979 89
= 14935 69
imp 16981 89
all 16982
imp 16983 89
imp 16980 16984
all 16985
* 208 472
s 16987
spec 534 16988 2388
spec 16986 14694 16989
spec 16976 16927 16990
= 16897 16966
imp 16992 89
all 16993
imp 16994 89
imp 3188 16995
spec 16996 1 2388
spec 225 1 2388
spec 224 142 16998
spec 536 142 7606
mp 10692 17000 2388
mp 13489 16999 17001
mp 16959 17002 2388
mp 1447 16997 17003
mp 15015 16991 17004
mp 16964 2388 17005
intro 17006
* 14355 127
s 17008
* 16966 17009
= 16897 17010
imp 17011 89
all 17012
imp 17013 89
subst 1153 1 142 2388 8800
* 942 843
s 17016
* 17017 1
= 17018 5
imp 17019 89
all 17020
imp 17021 89
* 16927 14694
= 1 16960
* 14985 1
* 1 14985
= 17025 17026
spec 66 14694 2388
spec 17027 16927 17028
refl 16928
law 17030
subst 17024 16928 17023 17029 17031
* 13312 1
= 17033 16883
imp 17034 89
all 17035
imp 17036 89
= 17018 17009
imp 17038 89
all 17039
imp 17040 89
* 17009 5
= 17018 17042
imp 17043 89
all 17044
imp 17045 89
imp 17041 17046
* 1115 876
s 17048
* 17049 1
= 17050 17
imp 17051 89
all 17052
imp 17053 89
= 17050 69
imp 17055 89
all 17056
imp 17057 89
imp 17054 17058
all 17059
spec 534 13283 2388
spec 17060 16927 17061
spec 17047 14694 17062
* 13283 17
= 17064 16927
spec 17035 17 2388
mp 17065 17066 2388
intro 17067
mp 17037 17063 17068
subst 17022 17023 16928 17032 17069
subst 17014 142 1 17015 17070
mp 16964 2388 17071
intro 17072
mp 16959 17007 17073
intro 17074
dne 17075
subst 16926 16928 16932 16958 17076
intro 17077
gen 17078
mp 16918 16921 17079
intro 17080
mp 16908 2388 17081
intro 17082
gen 17083
mp 16821 2388 17084
intro 17085
dne 17086
mp 16892 2388 17087
intro 17088
gen 17089
mp 16824 16881 17090
intro 17091
dne 17092
mp 16817 2388 17093
intro 17094
gen 17095
mp 16749 16806 17096
intro 17097
dne 17098
intro 17099
intro 17100
gen 17101
mp 16764 16802 17102
mp 16752 16756 17103
intro 17104
intro 17105
gen 17106
gen 17107
mp 686 16745 17108
intro 17109
* 17 3703
+ 17111 5
* 127 17112
s 17113
= 17114 1
* 17 17
* 5 17116
* 1 17117
+ 2615 2640
+ 17118 17119
+ 51 17120
s 602
* 17122 3703
= 1 17123
= 17123 1
+ 51 2640
* 17126 3705
+ 51 1575
* 17128 4154
= 17129 1
+ 17118 2640
+ 3705 17131
* 5 15849
+ 17133 1575
+ 4154 17134
= 17135 1
+ 2615 17131
+ 51 17137
+ 3710 17134
+ 51 17139
= 17140 371
+ 17133 1
+ 3710 17142
+ 17133 3711
= 17143 17144
+ 1570 8
= 17146 4169
all 17147
spec 34 2615 2388
spec 17148 17118 17149
spec 17145 2640 17150
refl 17138
law 17152
subst 17141 17137 17120 17151 17153
+ 4154 1
= 17155 4058
spec 2678 2615 2679
spec 17156 17131 17157
subst 17136 17138 17121 17154 17158
* 51 3705
* 2640 3705
+ 17160 17161
* 51 4154
* 1575 4154
+ 17163 17164
= 17165 1
+ 3705 17161
+ 4154 17164
= 17168 17155
= 17164 1
+ 2640 17118
+ 1 1575
= 2836 17172
spec 15 2640 2388
spec 17173 17118 17174
* 2640 2615
+ 16142 17176
* 1575 51
* 1575 3710
+ 17178 17179
= 17180 1
+ 2640 17176
+ 1575 17179
= 17183 2836
= 17179 1
* 1 17116
* 5 17186
* 5 15848
* 17 17188
= 17189 1
* 64 17116
spec 16151 17116 16152
* 59 17116
* 69 15848
* 1 15848
= 17194 17195
= 70 2615
spec 66 5 2388
spec 17197 1 17198
refl 17193
law 17200
subst 17196 59 64 17199 17201
= 1 17194
spec 7306 1 7307
spec 84 17116 17204
subst 17203 17193 17187 17205 17201
subst 17190 17193 17191 17202 17206
subst 17190 17191 17118 17192 17207
* 17 2615
* 5 17209
* 127 3710
* 17 17211
= 17212 70
= 17211 1
* 2615 17
spec 7434 17 7435
* 70 17
* 163 127
= 17218 3717
refl 17217
law 17220
subst 17219 70 2615 3720 17221
= 1 17218
spec 7305 17 7445
subst 17223 17217 17209 17224 17221
subst 17214 17217 17215 17222 17225
subst 17214 17215 17186 17216 17226
refl 17210
law 17228
subst 17213 17209 17186 17227 17229
spec 9439 2615 9440
subst 17185 17210 17187 17230 17231
subst 17185 17187 17118 17208 17232
refl 17182
law 17234
subst 17184 17176 17118 17233 17235
+ 1 17179
= 17180 17237
spec 53 2640 2388
refl 17177
law 17240
subst 17238 16142 2640 17239 17241
subst 17181 17182 17171 17236 17242
* 1575 371
+ 17178 7427
= 17244 17245
* 6765 8
+ 7293 7455
= 17247 17248
all 17249
spec 74 2640 2388
spec 17250 51 17251
spec 17246 2615 17252
subst 17170 17177 17171 17243 17253
subst 17170 17171 17131 17175 17254
refl 17167
law 17256
subst 17169 17161 17131 17255 17257
+ 1 17164
= 17165 17259
= 17163 1
* 51 2615
+ 2716 17262
* 51 3710
+ 2716 17264
= 17265 1
+ 51 17262
+ 51 17264
= 17268 371
spec 56 2615 2388
refl 17267
law 17271
subst 17269 17262 2615 17270 17272
+ 1 17264
= 17265 17274
refl 17263
law 17276
subst 17275 2716 51 2730 17277
subst 17266 17267 3705 17273 17278
spec 2737 2615 2743
subst 17261 17263 3705 17279 17280
refl 17162
law 17282
subst 17260 17160 3705 17281 17283
subst 17166 17167 17132 17258 17284
* 17128 1
+ 55 7427
= 17286 17287
spec 2753 2640 2754
spec 17288 3705 17289
subst 17130 17162 17132 17285 17290
subst 17130 17132 17121 17159 17291
* 17126 651
* 17128 3703
= 17294 17286
refl 17293
law 17296
subst 17295 651 3705 3751 17297
* 1 3703
= 17123 17299
= 17122 1
+ 2640 51
spec 17173 51 17174
s 2640
+ 1575 51
= 1 17305
= 17305 1
+ 2640 0
s 17308
+ 1575 0
s 17310
= 17311 208
add0 2640
law 17313
refl 17309
law 17315
subst 17312 17308 2640 17314 17316
addS 2640 0
law 17318
subst 17307 17309 17304 17317 17319
refl 17302
law 17321
subst 17306 17302 17304 17320 17322
= 17122 208
refl 656
law 17325
subst 17324 69 2640 6664 17326
subst 17301 17304 17302 17323 17327
subst 17301 17302 17126 17303 17328
refl 657
law 17330
subst 17300 656 17126 17329 17331
subst 17125 17293 17127 17298 17332
subst 17125 17127 17121 17292 17333
subst 17124 657 17121 17334 17331
+ 17120 51
+ 3710 1575
+ 17133 17337
+ 17338 51
= 17339 1
+ 51 17119
+ 17118 17341
+ 17133 371
+ 51 17142
= 17343 17344
* 17 15870
+ 17346 8
+ 17346 1
+ 5 17348
= 17347 17349
all 17350
spec 34 17118 2388
spec 17351 51 17352
spec 17345 17119 17353
+ 17119 51
+ 17118 17355
+ 17337 51
+ 17133 17357
= 17358 17142
= 17357 1
+ 2615 17126
= 4052 4058
spec 17148 51 17149
spec 17362 2640 17363
+ 2615 17302
+ 3710 17305
= 17366 3711
refl 17365
law 17368
subst 17367 17302 17126 17303 17369
+ 17337 1
+ 3710 2836
= 17371 17372
+ 4059 1
= 17374 17146
all 17375
spec 23 2615 2388
spec 17376 2640 17377
spec 17373 51 17378
subst 17360 17365 17361 17370 17379
subst 17360 17361 17341 17364 17380
refl 17356
law 17382
subst 17359 17355 17341 17381 17383
+ 17338 1
+ 17133 17371
= 17385 17386
+ 17346 5
+ 17388 1
= 17389 17347
all 17390
spec 23 17118 2388
spec 17391 17119 17392
spec 17387 51 17393
subst 17340 17356 17342 17384 17394
subst 17340 17342 17121 17354 17395
s 17120
= 1 17339
+ 17120 0
s 17399
+ 17338 0
s 17401
= 17402 208
add0 17120
law 17404
refl 17400
law 17406
subst 17403 17399 17120 17405 17407
addS 17120 0
law 17409
subst 17340 17400 17397 17408 17410
refl 17336
law 17412
subst 17398 17336 17397 17411 17413
= 17114 208
= 17113 1
* 1 2640
+ 17417 5
+ 1 17418
* 17 17419
* 5 1575
+ 17421 17
+ 5 17422
* 127 17423
= 17424 1
* 17 17418
+ 70 17426
* 127 17422
+ 163 17428
= 17429 1
+ 2615 17426
+ 3710 17428
= 17432 3711
= 17428 1
* 17 17417
+ 17435 69
* 127 17421
+ 17437 602
= 17438 1
+ 17118 69
+ 17133 602
= 17441 17142
refl 17440
law 17443
subst 17442 69 2640 6664 17444
+ 1 602
= 17438 17446
= 17437 1
* 17 2640
* 1 17449
* 5 16528
= 17451 59
= 16528 1
* 2640 17
spec 9439 17 9440
* 69 17
= 16534 3717
refl 17456
law 17458
subst 17457 69 2640 6664 17459
= 1 16534
spec 9449 17 9450
subst 17461 17456 17449 17462 17459
subst 17453 17456 17454 17460 17463
subst 17453 17454 17117 17455 17464
refl 17450
law 17466
subst 17452 17449 17117 17465 17467
* 2615 2640
spec 7434 2640 7435
* 70 2640
* 163 1575
= 17472 7388
refl 17471
law 17474
subst 17473 70 2615 3720 17475
= 1 17472
spec 7305 2640 7445
subst 17477 17471 17435 17478 17475
subst 17448 17471 17469 17476 17479
subst 17448 17469 17450 17470 17480
subst 17448 17450 17118 17468 17481
refl 17436
law 17483
subst 17447 17435 17118 17482 17484
subst 17439 17440 17131 17445 17485
+ 17421 1
* 127 17487
+ 17437 523
= 17488 17489
spec 16057 17417 16058
spec 17490 5 17491
subst 17434 17436 17131 17486 17492
refl 17431
law 17494
subst 17433 17426 17131 17493 17495
+ 1 17428
= 17429 17497
refl 17427
law 17499
subst 17498 70 2615 3720 17500
subst 17430 17431 17137 17496 17501
spec 16057 1 16058
spec 15270 17418 17503
subst 17425 17427 17137 17502 17504
subst 17425 17137 17120 17151 17505
= 17113 523
= 17112 1
+ 17418 1
+ 17422 5
= 17510 1
+ 17417 13
+ 17421 8
+ 5 17487
= 17513 17514
* 17 6765
+ 17516 8
+ 17516 1
+ 5 17518
= 17517 17519
all 17520
spec 34 17417 2388
spec 17521 1 17522
spec 17515 5 17523
+ 17417 8
+ 17421 18
= 17526 17487
refl 17525
law 17528
subst 17527 8 13 2860 17529
+ 17422 1
+ 17421 25
= 17531 17532
+ 17516 5
+ 17534 1
= 17535 17517
all 17536
spec 23 17417 2388
spec 17537 5 17538
spec 17533 1 17539
subst 17511 17525 17512 17530 17540
subst 17511 17512 17419 17524 17541
= 17112 13
= 17111 1
* 5 3705
* 17 4154
= 17546 1
+ 5 17417
spec 2655 17417 2656
* 5 2615
+ 2695 17550
* 17 3710
+ 6820 17552
= 17553 1
+ 5 17550
+ 17 17552
= 17556 25
= 17552 1
* 64 17
spec 16151 17 16152
* 59 17
* 69 127
= 17562 3717
refl 17561
law 17564
subst 17563 59 64 17199 17565
= 1 17562
spec 84 17 17204
subst 17567 17561 17550 17568 17565
subst 17558 17561 17559 17566 17569
subst 17558 17559 17417 17560 17570
refl 17555
law 17572
subst 17557 17550 17417 17571 17573
+ 1 17552
= 17553 17575
refl 17551
law 17577
subst 17576 2695 5 15280 17578
subst 17554 17555 17548 17574 17579
spec 15287 2615 15288
subst 17547 17551 17548 17580 17581
subst 17547 17548 17418 17549 17582
= 17111 70
refl 652
law 17585
subst 17584 651 3705 3751 17586
subst 17544 17545 17418 17583 17587
refl 653
law 17589
subst 17543 652 17418 17588 17590
subst 17508 17509 17419 17542 17591
refl 654
law 17593
subst 17507 653 17419 17592 17594
subst 17416 17420 17120 17506 17595
refl 655
law 17597
subst 17415 654 17120 17596 17598
subst 17115 17397 17336 17414 17599
subst 17115 17336 17121 17396 17600
subst 17115 17121 657 17335 17601
gen 17602
gen 17603
gen 17604
mp 661 17110 17605
intro 17606
* 12412 5
* 13283 1
s 17609
= 17608 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
= 58 255
imp 17618 89
all 17619
spec 14064 208 2388
spec 505 1 2388
mp 505 17621 17622
= 128 142
imp 17624 89
all 17625
imp 17626 89
spec 7613 127 7614
= 5373 17
spec 666 5 2388
+ 183 5
= 1 17631
= 17631 1
+ 2635 5
= 17634 1
spec 2674 1 2680
subst 17635 2676 2820 2863 17636
= 17631 13
refl 7
law 17639
subst 17638 6 2633 2784 17640
subst 17633 2675 2820 17637 17641
subst 17632 7 2820 17642 17640
subst 5376 2820 7 17643 5383
subst 5376 7 17 2388 17644
mp 17629 17630 17645
intro 17646
mp 668 17628 17647
mp 17627 17648 2388
mp 1406 17623 17649
* 14206 5
s 17033
= 17651 17652
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
* 12412 1
* 12411 12411
* 12411 17661
s 17662
= 17660 17663
imp 17664 89
all 17665
= 371 12411
imp 17667 89
all 17668
imp 17669 89
spec 600 629 2388
= 371 261
imp 17672 89
all 17673
imp 17674 89
imp 514 17675
imp 8462 17676
spec 521 183 2388
spec 17677 255 17678
mp 8458 17679 14817
mp 7691 17680 2388
mp 17670 17671 17681
* 256 843
s 17683
* 17684 5
s 17018
= 17685 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
* 253 17
* 253 14205
* 17694 17695
+ 17696 5
* 14206 17697
= 17698 17652
imp 17699 89
all 17700
imp 17701 89
* 276 12411
* 8550 17703
+ 17704 1
spec 17691 17705 2388
* 12412 17705
* 13283 17704
s 17708
= 17707 17709
spec 17700 17704 2388
= 17698 1
* 12412 17704
+ 17713 17660
* 14206 17696
+ 17715 17651
= 17716 1
+ 17713 17663
* 14205 14205
* 14205 17719
s 17720
+ 17715 17721
= 17722 1
* 742 17704
s 17724
+ 17713 17725
* 13221 17696
s 17727
+ 17715 17728
= 17729 1
+ 12412 742
* 17731 17704
s 17732
+ 14206 13221
* 17734 17696
s 17735
* 1 17696
s 17737
= 17736 17738
= 1 13312
= 13312 1
+ 276 183
* 17742 472
s 17743
+ 253 276
* 17745 391
s 17746
= 17747 1
+ 12411 742
s 17749
= 1 17734
+ 14206 1
+ 14205 1
s 17753
= 17752 17754
spec 11 12411 2388
spec 17755 742 17756
refl 17731
law 17758
subst 17751 17731 17750 17757 17759
= 17747 208
* 17745 1
+ 264 281
= 17762 17763
+ 256 5
* 17765 1
* 256 1
+ 17767 59
= 17766 17768
all 17769
spec 80 276 2388
spec 17770 183 17771
spec 17764 472 17772
refl 17744
law 17774
subst 17761 17743 17749 17773 17775
subst 17748 17750 17731 17760 17776
s 5213
= 13312 17778
+ 276 17
s 17780
= 1 17745
addS 276 17
law 17783
refl 17742
law 17785
subst 17782 17742 17781 17784 17786
= 256 208
+ 253 127
= 1 17789
refl 17780
law 17791
subst 17790 17780 142 2388 17792
refl 253
law 17794
subst 17788 142 17780 17793 17795
subst 15417 17781 17742 17787 17796
refl 13283
law 17798
subst 17779 253 17742 17797 17799
subst 17741 17744 17731 17777 17800
subst 17740 13283 17731 17801 17799
refl 17733
law 17803
subst 17739 17731 13283 17802 17804
+ 17713 17724
s 17806
+ 17715 17727
s 17808
= 17809 208
= 1 17735
* 17734 1
* 14206 1
* 13221 1
+ 17813 17814
= 17812 17815
+ 17684 5
* 17817 1
* 17684 1
+ 17819 59
= 17818 17820
all 17821
spec 80 12412 2388
spec 17822 742 17823
spec 17816 17704 17824
refl 17732
law 17826
subst 17811 17732 17806 17825 17827
refl 17807
law 17829
subst 17810 17806 17732 17828 17830
addS 17713 17724
law 17832
subst 17730 17807 17733 17831 17833
subst 17730 17733 17709 17805 17834
+ 17715 208
= 17722 17836
= 1 17727
= 17727 1
* 183 8550
* 472 17703
* 17840 17841
* 391 17695
* 1 17843
= 17844 17720
* 276 17694
= 1 17846
= 17846 1
* 276 8536
* 276 17
* 253 17850
= 17851 264
refl 17849
law 17853
subst 17852 8536 472 2388 17854
+ 17421 3710
+ 2640 17856
+ 5 17857
= 1 17851
= 17851 1
* 16000 2641
* 15394 15851
= 17862 1
+ 2641 17856
+ 15851 1
+ 17 2836
= 17865 17866
spec 15165 2640 15166
spec 17867 17856 17868
* 51 2641
* 127 2641
+ 17870 17871
* 51 15851
* 142 15851
+ 17873 17874
= 17875 1
+ 2641 17871
+ 15851 17874
= 17878 17865
= 17874 1
+ 3710 17421
spec 4064 17421 4065
* 127 2640
+ 163 17883
* 142 1575
+ 161 17885
= 17886 1
+ 3710 17883
+ 1570 17885
= 17889 4062
= 17885 1
* 5 602
* 17 1438
= 17893 70
refl 17892
law 17895
subst 17894 602 1575 7397 17896
* 3710 17
spec 7302 17 7308
* 163 17
* 161 127
= 17901 3717
refl 17900
law 17903
subst 17902 163 3710 4136 17904
= 1 17901
spec 7317 17 7323
subst 17906 17900 17883 17907 17904
subst 17891 17900 17898 17905 17908
subst 17891 17898 17892 17899 17909
subst 17891 17892 17421 17897 17910
refl 17888
law 17912
subst 17890 17883 17421 17911 17913
+ 1 17885
= 17886 17915
refl 17884
law 17917
subst 17916 163 3710 4136 17918
subst 17887 17888 17881 17914 17919
* 142 25
+ 161 1344
= 17921 17922
* 255 8
+ 1309 1311
= 17924 17925
all 17926
spec 74 127 2388
spec 17927 5 17928
spec 17923 2640 17929
subst 17880 17884 17881 17920 17930
subst 17880 17881 17856 17882 17931
refl 17877
law 17933
subst 17879 17871 17856 17932 17934
+ 1 17874
= 17875 17936
= 17873 1
* 51 2640
+ 372 17939
+ 2718 16606
= 17941 1
+ 5 17939
+ 17 16606
= 17944 25
spec 56 2640 2388
refl 17943
law 17947
subst 17945 17939 2640 17946 17948
+ 1 16606
= 17941 17950
refl 17940
law 17952
subst 17951 372 5 2724 17953
subst 17942 17943 2641 17949 17954
spec 16626 2640 16627
subst 17938 17940 2641 17955 17956
refl 17872
law 17958
subst 17937 17870 2641 17957 17959
subst 17876 17877 17864 17935 17960
spec 16716 2641 16717
subst 17863 17872 17864 17961 17962
subst 17863 17864 17858 17869 17963
* 16000 8536
* 15394 17850
= 17966 16714
= 17850 1
* 2635 5
* 16000 17
= 17970 1
+ 372 69
+ 2718 602
= 17973 1
+ 5 69
+ 17 602
= 17976 25
refl 17975
law 17978
subst 17977 69 2640 6664 17979
= 17973 17446
refl 17972
law 17982
subst 17981 372 5 2724 17983
subst 17974 17975 2641 17980 17984
= 16696 16699
spec 2753 17 2754
spec 17986 5 17987
subst 17971 17972 2641 17985 17988
= 17850 2615
= 276 1
spec 9716 51 9717
= 1 16196
= 16196 1
= 16200 208
add0 17
law 17996
refl 2771
law 17998
subst 17995 2770 17 17997 17999
addS 17 0
law 18001
subst 17994 2771 183 18000 18002
refl 2765
law 18004
subst 17993 2765 183 18003 18005
subst 17991 2765 2635 17992 18006
refl 8536
law 18008
subst 17990 183 2635 18007 18009
subst 17968 17969 2641 17989 18010
refl 17965
law 18012
subst 17967 8536 2641 18011 18013
* 1 17850
= 17851 18015
subst 18016 276 16000 16211 17854
subst 17860 17965 17861 18014 18017
subst 17860 17861 17858 17964 18018
subst 17859 17849 17858 18019 17854
+ 5 3710
* 2635 18021
+ 17 1570
* 16000 18023
= 18024 1
+ 2640 17421
+ 18021 18026
+ 1575 17516
+ 18023 18028
= 18029 1
+ 3710 18026
+ 5 18031
+ 1570 18028
+ 17 18033
= 18034 25
= 18033 1
+ 2640 17881
+ 1570 17516
+ 1575 18038
= 18039 2836
refl 18037
law 18041
subst 18040 17881 17856 17882 18042
+ 1570 2836
+ 1575 4062
= 18044 18045
spec 4078 2640 4079
spec 18046 17421 18047
subst 18036 18037 17857 18043 18048
refl 18032
law 18050
subst 18035 18031 17857 18049 18051
+ 18023 1
+ 17 4062
= 18053 18054
spec 15165 3710 15166
spec 18055 18026 18056
subst 18030 18032 17858 18052 18057
* 51 18021
* 17 18021
+ 18059 18060
* 51 18023
* 127 18023
+ 18062 18063
= 18064 1
+ 18021 18060
+ 18023 18063
= 18067 18053
= 18063 1
+ 69 17552
* 127 1570
+ 602 18071
= 18072 1
+ 2640 17552
+ 1575 18071
= 18075 2836
= 18071 1
* 2640 127
spec 9439 127 9440
* 602 142
= 18080 4133
refl 17562
law 18082
subst 18081 69 2640 6664 18083
= 1 18080
spec 9449 127 9450
subst 18085 17562 17552 18086 18083
subst 18077 17562 18078 18084 18087
subst 18077 18078 17421 18079 18088
refl 18074
law 18090
subst 18076 17552 17421 18089 18091
+ 1 18071
= 18072 18093
refl 18070
law 18095
subst 18094 69 2640 6664 18096
subst 18073 18074 18026 18092 18097
* 127 25
+ 602 523
= 18099 18100
spec 16057 5 16058
spec 18101 3710 18102
subst 18069 18070 18026 18098 18103
refl 18066
law 18105
subst 18068 18060 18026 18104 18106
+ 1 18063
= 18064 18108
= 18062 1
+ 372 17264
* 51 1570
+ 2718 18112
= 18113 1
+ 5 17264
+ 17 18112
= 18116 25
spec 56 3710 2388
refl 18115
law 18119
subst 18117 17264 3710 18118 18120
+ 1 18112
= 18113 18122
refl 18111
law 18124
subst 18123 372 5 2724 18125
subst 18114 18115 18021 18121 18126
spec 16626 3710 16627
subst 18110 18111 18021 18127 18128
refl 18061
law 18130
subst 18109 18059 18021 18129 18131
subst 18065 18066 18027 18107 18132
spec 17986 18021 17987
subst 18025 18061 18027 18133 18134
subst 18025 18027 17858 18058 18135
* 2635 8550
* 16000 17694
= 18138 16696
= 17694 1
* 16000 5
* 15394 17
= 18142 1
+ 372 163
+ 2718 161
= 18145 1
+ 5 163
+ 17 161
= 18148 25
refl 18147
law 18150
subst 18149 163 3710 4136 18151
+ 1 161
= 18145 18153
refl 18144
law 18155
subst 18154 372 5 2724 18156
subst 18146 18147 18021 18152 18157
spec 16716 5 16717
subst 18143 18144 18021 18158 18159
= 17694 2615
refl 8550
law 18162
subst 18161 276 16000 16211 18163
subst 18140 18141 18021 18160 18164
refl 18137
law 18166
subst 18139 8550 18021 18165 18167
* 1 17694
= 17846 18169
refl 17840
law 18171
subst 18170 183 2635 18007 18172
subst 17848 18137 18022 18168 18173
subst 17848 18022 17858 18136 18174
subst 17848 17858 17849 18020 18175
subst 17848 17849 12411 17855 18176
subst 17847 17840 12411 18177 18172
* 14205 1
= 18179 17720
= 1 17843
= 17843 1
* 472 276
* 18183 12411
* 391 253
* 18185 14205
* 1 14205
= 18186 18187
spec 5214 276 5215
refl 18184
law 18190
subst 18188 18183 12411 18189 18191
= 1 18186
* 18185 1
* 391 264
= 18194 18195
spec 9341 276 9342
spec 18196 12411 18197
subst 18193 18184 17841 18198 18191
subst 18182 18184 17661 18192 18199
refl 17841
law 18201
subst 18181 17841 17661 18200 18202
refl 17662
law 18204
subst 18180 17661 17841 18203 18205
subst 17845 12411 17840 18178 18206
* 17694 1
* 13221 18208
* 17846 4577
= 18209 18210
* 13267 59
* 261 5196
= 18212 18213
all 18214
* 11374 59
* 1039 70
= 18216 18217
all 18218
all 18219
spec 608 183 2388
spec 18220 472 18221
spec 18215 8550 18222
spec 18211 17703 18223
subst 17839 17842 17662 18207 18224
refl 17724
law 18226
subst 17838 17724 17662 18225 18227
refl 17718
law 18229
subst 17837 17662 17724 18228 18230
subst 17723 17726 17709 17835 18231
+ 17715 1
= 17716 18233
refl 17714
law 18235
subst 18234 17660 17663 2388 18236
subst 17717 17718 17709 18232 18237
+ 17696 1
* 14206 18239
+ 17715 17813
= 18240 18241
* 17684 8
+ 17685 17819
= 18243 18244
all 18245
spec 74 12412 2388
spec 18246 17704 18247
spec 18242 1 18248
subst 17712 17714 17709 18238 18249
mp 17710 17711 18250
intro 18251
mp 17702 17706 18252
intro 18253
mp 17693 2388 18254
intro 18255
gen 18256
mp 17666 17682 18257
intro 18258
dne 18259
mp 17659 2388 18260
intro 18261
gen 18262
mp 17620 17650 18263
intro 18264
dne 18265
mp 17617 2388 18266
intro 18267
gen 18268
mp 248 2388 18269
intro 18270
dne 18271
intro 18272
intro 18273
intro 18274
intro 18275
gen 18276
gen 18277
gen 18278
gen 18279
mp 650 17607 18280
intro 18281
* 1438 69
= 18283 1
* 127 83
* 127 69
* 142 18286
= 18287 1
* 127 16150
* 161 163
= 1 18290
spec 7317 70 7323
refl 604
law 18293
subst 18291 604 18289 18292 18294
= 18287 1344
= 18286 1
* 17 163
= 1 18298
= 18298 1
= 18298 70
refl 16150
law 18302
subst 18301 70 2615 3720 18303
subst 18300 17550 17417 17571 18304
subst 18299 16150 17417 18305 18303
* 17 64
= 17883 1
* 1 69
= 17892 59
refl 18309
law 18311
subst 18310 69 2640 6664 18312
* 2615 5
spec 7434 5 7435
* 70 5
= 17900 2615
refl 18316
law 18318
subst 18317 70 2615 3720 18319
= 1 17900
spec 7305 5 7445
subst 18321 18316 18307 18322 18319
subst 18308 18316 18314 18320 18323
subst 18308 18314 18309 18315 18324
subst 18308 18309 17417 18313 18325
= 18286 523
refl 83
law 18328
subst 18327 59 64 17199 18329
subst 18297 18307 17417 18326 18330
subst 18297 17417 16150 18306 18331
refl 18285
law 18333
subst 18296 83 16150 18332 18334
subst 18288 18289 604 18295 18335
spec 16542 59 16543
subst 18284 18285 604 18336 18337
gen 18338
gen 18339
gen 18340
gen 18341
mp 609 18282 18342
intro 18343
* 17 17116
s 18345
= 8539 18346
imp 18347 89
all 18348
imp 18349 89
s 59
* 6 18351
= 18352 595
spec 18348 18351 2388
s 64
* 208 18355
* 1 1
* 1 18357
s 18358
= 18356 18359
* 6 5
s 18361
* 404 18362
= 18363 1
+ 18357 18358
+ 18357 18365
+ 18357 18366
+ 1 18367
+ 1 18368
+ 1 18369
+ 51 18370
+ 51 18371
* 208 208
* 208 18373
s 18374
* 6 6
* 6 18376
s 18377
= 1 18378
= 18378 1
+ 18371 51
+ 593 594
+ 593 18382
+ 593 18383
+ 5 18384
+ 5 18385
+ 5 18386
+ 51 18387
+ 18388 51
= 18389 1
+ 18370 51
+ 51 18391
+ 18387 51
+ 51 18393
= 18394 371
= 18393 1
+ 51 18369
+ 1 18397
spec 4156 18369 4158
+ 18369 51
+ 1 18400
+ 18386 51
+ 5 18402
= 18403 8
= 18402 1
+ 51 18368
+ 1 18406
spec 4156 18368 4158
+ 18368 51
+ 1 18409
+ 18385 51
+ 5 18411
= 18412 8
= 18411 1
+ 51 18367
+ 1 18415
spec 4156 18367 4158
+ 18367 51
+ 1 18418
+ 18384 51
+ 5 18420
= 18421 8
= 18420 1
+ 51 18366
+ 18357 18424
+ 593 371
+ 593 1
+ 51 18427
= 18426 18428
+ 17116 8
+ 17116 1
+ 5 18431
= 18430 18432
all 18433
spec 34 18357 2388
spec 18434 51 18435
spec 18429 18366 18436
+ 18366 51
+ 18357 18438
+ 18383 51
+ 593 18440
= 18441 18427
= 18440 1
+ 51 18365
+ 18357 18444
spec 18429 18365 18436
+ 18365 51
+ 18357 18447
+ 18382 51
+ 593 18449
= 18450 18427
= 18449 1
+ 51 18358
+ 18357 18453
spec 18429 18358 18436
+ 18358 51
+ 18357 18456
+ 594 51
+ 593 18458
= 18459 18427
+ 594 1
+ 1 594
= 18461 18462
spec 15 18358 2388
spec 18463 51 18464
refl 18457
law 18466
subst 18460 18456 18453 18465 18467
+ 18382 1
+ 593 18461
= 18469 18470
+ 17116 5
+ 18472 1
= 18473 18430
all 18474
spec 23 18357 2388
spec 18475 18358 18476
spec 18471 51 18477
subst 18452 18457 18454 18468 18478
subst 18452 18454 18444 18455 18479
refl 18448
law 18481
subst 18451 18447 18444 18480 18482
+ 18383 1
+ 593 18469
= 18484 18485
spec 18475 18365 18476
spec 18486 51 18487
subst 18443 18448 18445 18483 18488
subst 18443 18445 18424 18446 18489
refl 18439
law 18491
subst 18442 18438 18424 18490 18492
+ 18384 1
+ 593 18484
= 18494 18495
spec 18475 18366 18476
spec 18496 51 18497
subst 18423 18439 18425 18493 18498
subst 18423 18425 18415 18437 18499
refl 18419
law 18501
subst 18422 18418 18415 18500 18502
+ 18385 1
+ 5 18494
= 18504 18505
spec 22 18367 4171
spec 18506 51 18507
subst 18414 18419 18416 18503 18508
subst 18414 18416 18406 18417 18509
refl 18410
law 18511
subst 18413 18409 18406 18510 18512
+ 18386 1
+ 5 18504
= 18514 18515
spec 22 18368 4171
spec 18516 51 18517
subst 18405 18410 18407 18513 18518
subst 18405 18407 18397 18408 18519
refl 18401
law 18521
subst 18404 18400 18397 18520 18522
+ 18387 1
+ 5 18514
= 18524 18525
spec 22 18369 4171
spec 18526 51 18527
subst 18396 18401 18398 18523 18528
subst 18396 18398 18371 18399 18529
refl 18392
law 18531
subst 18395 18391 18371 18530 18532
+ 18388 1
+ 51 18524
= 18534 18535
spec 2678 18370 2679
spec 18536 51 18537
subst 18390 18392 18372 18533 18538
s 18371
= 1 18389
+ 18371 0
s 18542
+ 18388 0
s 18544
= 18545 208
add0 18371
law 18547
refl 18543
law 18549
subst 18546 18542 18371 18548 18550
addS 18371 0
law 18552
subst 18390 18543 18540 18551 18553
refl 18381
law 18555
subst 18541 18381 18540 18554 18556
= 18378 208
= 18377 1
+ 1 18357
+ 1 18560
+ 51 18561
* 371 18562
+ 5 593
+ 5 18564
+ 51 18565
* 2633 18566
= 18567 1
+ 1 18366
+ 18562 18569
+ 5 18383
+ 18566 18571
= 18572 1
+ 18561 18569
+ 51 18574
+ 18565 18571
+ 51 18576
= 18577 371
= 18576 1
+ 18560 18569
+ 1 18580
+ 18564 18571
+ 5 18582
= 18583 8
= 18582 1
+ 18357 18569
+ 1 18586
+ 593 18571
+ 5 18588
= 18589 8
+ 593 8
+ 5 18427
= 18591 18592
spec 18434 1 18435
spec 18593 18366 18594
refl 18587
law 18596
subst 18590 18586 18368 18595 18597
+ 18564 1
= 18599 18592
spec 22 18357 4171
spec 18600 18569 18601
subst 18585 18587 18369 18598 18602
refl 18581
law 18604
subst 18584 18580 18369 18603 18605
+ 18565 1
+ 5 18599
= 18607 18608
spec 22 18560 4171
spec 18609 18569 18610
subst 18579 18581 18370 18606 18611
refl 18575
law 18613
subst 18578 18574 18370 18612 18614
+ 18566 1
+ 51 18607
= 18616 18617
spec 2678 18561 2679
spec 18618 18569 18619
subst 18573 18575 18371 18615 18620
* 51 18562
* 1 18562
+ 18622 18623
* 51 18566
* 5 18566
+ 18625 18626
= 18627 1
+ 18562 18623
+ 18566 18626
= 18630 18616
= 18626 1
* 1 18561
+ 52 18633
* 5 18565
+ 2695 18635
= 18636 1
+ 1 18633
+ 5 18635
= 18639 8
= 18635 1
* 1 18560
+ 18357 18642
* 5 18564
+ 593 18644
= 18645 18427
* 5 8
+ 593 59
= 18647 18648
spec 73 1 2706
spec 18649 18357 18650
refl 18643
law 18652
subst 18646 18642 18365 18651 18653
spec 18649 18560 18650
subst 18641 18643 18366 18654 18655
refl 18638
law 18657
subst 18640 18633 18366 18656 18658
+ 1 18635
= 18636 18660
refl 18634
law 18662
subst 18661 52 1 2699 18663
subst 18637 18638 18569 18659 18664
spec 2705 18561 2707
subst 18632 18634 18569 18665 18666
refl 18629
law 18668
subst 18631 18623 18569 18667 18669
+ 1 18626
= 18627 18671
= 18625 1
* 51 18561
+ 2716 18674
* 51 18565
+ 2716 18676
= 18677 1
+ 51 18674
+ 51 18676
= 18680 371
= 18676 1
* 51 18560
+ 55 18683
* 51 18564
+ 372 18685
= 18686 1
+ 1 18683
+ 5 18685
= 18689 8
= 18685 1
* 51 18357
+ 55 18692
* 51 593
+ 372 18694
= 18695 1
+ 1 18692
+ 5 18694
= 18698 8
spec 56 18357 2388
refl 18697
law 18701
subst 18699 18692 18357 18700 18702
+ 1 18694
= 18695 18704
refl 18693
law 18706
subst 18705 55 1 15779 18707
subst 18696 18697 18560 18703 18708
spec 2741 1 2742
spec 2740 18357 18710
subst 18691 18693 18560 18709 18711
refl 18688
law 18713
subst 18690 18683 18560 18712 18714
+ 1 18685
= 18686 18716
refl 18684
law 18718
subst 18717 55 1 15779 18719
subst 18687 18688 18561 18715 18720
spec 2740 18560 18710
subst 18682 18684 18561 18721 18722
refl 18679
law 18724
subst 18681 18674 18561 18723 18725
+ 1 18676
= 18677 18727
refl 18675
law 18729
subst 18728 2716 51 2730 18730
subst 18678 18679 18562 18726 18731
spec 2737 18561 2743
subst 18673 18675 18562 18732 18733
refl 18624
law 18735
subst 18672 18622 18562 18734 18736
subst 18628 18629 18570 18670 18737
spec 2752 18562 2755
subst 18568 18624 18570 18738 18739
subst 18568 18570 18371 18621 18740
* 371 18373
* 2633 18376
= 18743 2750
= 18376 1
* 371 371
* 2633 2633
= 18747 1
+ 371 18560
spec 2677 18560 4101
* 1 371
+ 2735 18751
* 5 2633
+ 2683 18753
= 18754 1
+ 371 18751
+ 2633 18753
= 18757 2675
= 18753 1
+ 52 18357
+ 2695 593
+ 1 593
= 18761 18762
refl 18760
law 18764
subst 18763 52 1 2699 18765
spec 2705 1 2707
subst 18759 18760 18560 18766 18767
refl 18756
law 18769
subst 18758 18751 18560 18768 18770
+ 1 18753
= 18754 18772
= 2683 1
= 2717 1
+ 51 55
= 2721 371
refl 18776
law 18778
subst 18777 55 1 15779 18779
+ 1 372
= 2717 18781
refl 2736
law 18783
subst 18782 2716 51 2730 18784
subst 18775 18776 371 18780 18785
spec 2737 1 2743
subst 18774 2736 371 18786 18787
refl 18752
law 18789
subst 18773 2735 371 18788 18790
subst 18755 18756 18749 18771 18791
spec 2752 371 2755
subst 18748 18752 18749 18792 18793
subst 18748 18749 18562 18750 18794
* 371 208
* 2633 6
= 18797 2750
refl 18796
law 18799
subst 18798 208 371 2809 18800
* 1 6
= 18376 18802
refl 18373
law 18804
subst 18803 208 371 2809 18805
subst 18745 18796 18746 18801 18806
subst 18745 18746 18562 18795 18807
refl 18742
law 18809
subst 18744 18373 18562 18808 18810
* 1 18376
= 18377 18812
refl 18374
law 18814
subst 18813 208 371 2809 18815
subst 18559 18742 18563 18811 18816
subst 18559 18563 18371 18741 18817
refl 18375
law 18819
subst 18558 18374 18371 18818 18820
subst 18380 18540 18381 18557 18821
subst 18380 18381 18372 18539 18822
subst 18379 18375 18372 18823 18820
+ 51 18560
* 4047 18825
+ 51 18564
* 4049 18827
= 18828 1
+ 1 18569
+ 51 18830
+ 18825 18831
+ 5 18571
+ 51 18833
+ 18827 18834
= 18835 1
+ 18560 18831
+ 51 18837
+ 18564 18834
+ 51 18839
= 18840 371
= 18839 1
+ 18357 18831
+ 1 18843
+ 593 18834
+ 5 18845
= 18846 8
= 18845 1
+ 18357 18830
+ 51 18849
+ 593 18833
+ 51 18851
= 18852 371
= 18851 1
spec 18593 18569 18594
subst 18854 18587 18369 18598 18855
refl 18850
law 18857
subst 18853 18849 18369 18856 18858
spec 18429 18830 18436
subst 18848 18850 18397 18859 18860
refl 18844
law 18862
subst 18847 18843 18397 18861 18863
spec 18600 18831 18601
subst 18842 18844 18398 18864 18865
subst 18842 18398 18371 18399 18866
refl 18838
law 18868
subst 18841 18837 18371 18867 18869
+ 18827 1
+ 51 18599
= 18871 18872
spec 2678 18560 2679
spec 18873 18831 18874
subst 18836 18838 18372 18870 18875
* 51 18825
* 371 18825
+ 18877 18878
* 51 18827
* 2633 18827
+ 18880 18881
= 18882 1
+ 18825 18878
+ 18827 18881
= 18885 18871
= 18881 1
+ 1 18365
+ 18825 18888
+ 5 18382
+ 18827 18890
= 18891 1
+ 18560 18888
+ 51 18893
+ 18564 18890
+ 51 18895
= 18896 371
= 18895 1
+ 18357 18888
+ 1 18899
+ 593 18890
+ 5 18901
= 18902 8
spec 18593 18365 18594
refl 18900
law 18905
subst 18903 18899 18569 18904 18906
spec 18600 18888 18601
subst 18898 18900 18830 18907 18908
refl 18894
law 18910
subst 18897 18893 18830 18909 18911
spec 18873 18888 18874
subst 18892 18894 18831 18912 18913
* 1 18825
+ 18877 18915
* 5 18827
+ 18880 18917
= 18918 1
+ 18825 18915
+ 18827 18917
= 18921 18871
= 18917 1
+ 52 18642
+ 2695 18644
= 18925 1
+ 1 18642
+ 5 18644
= 18928 8
refl 18927
law 18930
subst 18929 18642 18365 18651 18931
+ 1 18644
= 18925 18933
refl 18924
law 18935
subst 18934 52 1 2699 18936
subst 18926 18927 18888 18932 18937
spec 2705 18560 2707
subst 18923 18924 18888 18938 18939
refl 18920
law 18941
subst 18922 18915 18888 18940 18942
+ 1 18917
= 18918 18944
= 18880 1
+ 2716 18683
+ 2716 18685
= 18948 1
+ 51 18683
+ 51 18685
= 18951 371
refl 18950
law 18953
subst 18952 18683 18560 18712 18954
= 18948 18716
refl 18947
law 18957
subst 18956 2716 51 2730 18958
subst 18949 18950 18825 18955 18959
spec 2737 18560 2743
subst 18946 18947 18825 18960 18961
refl 18916
law 18963
subst 18945 18877 18825 18962 18964
subst 18919 18920 18889 18943 18965
spec 2752 18825 2755
subst 18887 18916 18889 18966 18967
subst 18887 18889 18831 18914 18968
refl 18884
law 18970
subst 18886 18878 18831 18969 18971
+ 1 18881
= 18882 18973
refl 18879
law 18975
subst 18974 18877 18825 18962 18976
subst 18883 18884 18832 18972 18977
* 4049 1
+ 55 2750
= 18979 18980
spec 2753 371 2754
spec 18981 18825 18982
subst 18829 18879 18832 18978 18983
subst 18829 18832 18372 18876 18984
* 208 1
s 18986
* 4047 18987
* 4049 18362
= 18989 18979
= 18362 1
+ 18560 51
+ 18564 51
= 18993 1
+ 51 18357
+ 1 18995
spec 4156 18357 4158
+ 18357 51
+ 1 18998
+ 593 51
+ 5 19000
= 19001 8
= 18427 18762
spec 15 18357 2388
spec 19003 51 19004
refl 18999
law 19006
subst 19002 18998 18995 19005 19007
spec 18600 51 18601
subst 18994 18999 18996 19008 19009
subst 18994 18996 18825 18997 19010
s 18560
= 1 18993
+ 18560 0
s 19014
+ 18564 0
s 19016
= 19017 208
add0 18560
law 19019
refl 19015
law 19021
subst 19018 19014 18560 19020 19022
addS 18560 0
law 19024
subst 18994 19015 19012 19023 19025
refl 18992
law 19027
subst 19013 18992 19012 19026 19028
= 18362 208
= 18361 1
* 371 1
* 2633 5
= 19033 1
+ 55 18357
+ 372 593
= 19036 18762
refl 19035
law 19038
subst 19037 55 1 15779 19039
spec 2752 1 2755
subst 19034 19035 18560 19040 19041
= 18361 64
refl 18986
law 19044
subst 19043 208 371 2809 19045
subst 19031 19032 18560 19042 19046
refl 18987
law 19048
subst 19030 18986 18560 19047 19049
subst 18991 19012 18992 19029 19050
subst 18991 18992 18825 19011 19051
refl 18988
law 19053
subst 18990 18987 18825 19052 19054
* 1 18362
= 18363 19056
* 4037 18987
refl 19058
law 19059
subst 19057 4037 4047 4127 19060
subst 18364 18988 18826 19055 19061
subst 18364 18826 18372 18985 19062
subst 18364 18372 18375 18824 19063
subst 18360 208 5 10661 19064
mp 18353 18354 19065
intro 19066
mp 18350 2388 19067
intro 19068
gen 19069
mp 211 10654 19070
intro 19071
dne 19072
intro 19073
gen 19074
mp 601 18344 19075
intro 19076
spec 213 1 2388
mp 207 19078 8803
intro 19079
gen 19080
mp 592 19077 19081
intro 19082
imp 331 89
all 19084
+ 700 5
= 19086 17
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
imp 355 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
spec 578 2892 2388
spec 19096 17 19097
imp 363 89
all 19099
imp 19100 89
spec 19099 1 2388
= 19086 255
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
imp 355 19107
imp 19108 89
imp 19109 363
* 630 1
+ 19111 5
= 19112 472
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
imp 12090 19117
imp 19118 89
imp 19119 12099
all 19120
= 324 391
imp 19122 89
all 19123
imp 19124 89
imp 19125 89
imp 313 19126
imp 19127 89
= 391 315
imp 19129 89
all 19130
imp 19131 89
imp 19132 89
imp 313 19133
imp 19134 89
imp 19128 19135
all 19136
all 19137
spec 583 127 2388
spec 19138 17 19139
spec 19121 5 19140
spec 19110 1 19141
mp 331 19142 2388
mp 322 19102 19143
intro 19144
mp 19101 2388 19145
intro 19146
gen 19147
mp 19085 19098 19148
intro 19149
dne 19150
gen 19151
gen 19152
gen 19153
mp 590 19083 19154
intro 19155
mp 313 2388 2388
intro 19157
intro 19158
mp 330 2388 19159
intro 19160
dne 19161
mp 313 2388 19162
mp 328 2388 2388
intro 19164
intro 19165
mp 330 2388 19166
intro 19167
dne 19168
spec 346 1 2388
+ 14680 17
= 19171 42
= 700 343
spec 66 309 2388
spec 19173 1 19174
refl 324
law 19176
subst 19172 323 314 19175 19177
= 1 19171
subst 19179 324 142 2388 19177
subst 8515 324 315 19178 19180
mp 316 19170 19181
intro 19182
mp 348 2388 19183
intro 19184
gen 19185
mp 327 19169 19186
intro 19187
dne 19188
mp 319 19163 19189
intro 19190
intro 19191
gen 19192
gen 19193
gen 19194
gen 19195
mp 584 19156 19196
intro 19197
= 294 183
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
imp 293 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 577 19208
all 19209
= 10666 0
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 10665 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
ind 577
+ 58 0
= 19222 0
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
imp 505 19227
imp 19228 89
spec 19218 0 2388
mp 505 2388 17622
* 208 0
+ 19232 0
= 19233 0
spec 19224 0 2388
* 6 0
+ 19236 0
= 19237 1
mul0 208
law 19239
add0 19232
law 19241
subst 19238 19232 0 19240 19242
mp 19234 19235 19243
intro 19244
mp 19226 19231 19245
intro 19246
mp 19229 19230 19247
intro 19248
mp 19220 19221 19249
+ 264 5
= 19251 276
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
imp 7605 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
mp 571 2388 2388
intro 19262
intro 19263
mp 573 2388 19264
intro 19265
dne 19266
+ 17767 5
= 19268 253
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
imp 10692 19273
imp 19274 89
imp 19275 89
all 19276
imp 19277 89
= 6 276
imp 19279 89
= 4502 253
imp 19281 89
all 19282
imp 19283 89
+ 264 183
= 19285 276
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 19284 19290
imp 19291 89
spec 19276 6 2388
imp 2762 89
imp 19294 4529
imp 4649 19295
spec 225 6 2388
spec 19296 276 19297
mp 13940 19298 2388
mp 19280 19299 2388
mp 19284 2388 19300
+ 281 6
= 19302 183
spec 19287 1 2388
+ 261 183
= 19305 1
s 294
+ 261 17
s 19308
= 19309 208
refl 19307
law 19311
subst 19310 294 17 2388 19312
addS 281 5
law 19314
subst 19306 19307 183 19313 19315
mp 19303 19304 19316
intro 19317
mp 19289 19301 19318
intro 19319
mp 19292 19293 19320
intro 19321
mp 19278 2388 19322
intro 19323
+ 264 0
= 19325 276
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 8462 19330
imp 19331 89
spec 19276 0 2388
spec 505 127 2388
mp 8462 2388 19334
* 276 208
+ 19336 0
= 19337 183
spec 19327 208 2388
* 253 6
+ 19340 0
= 19341 1
+ 281 276
+ 261 253
= 19344 1
+ 64 1
+ 64 183
= 19346 19347
= 1 253
subst 5944 6 276 2388 11288
refl 276
law 19351
subst 19349 276 6 19350 19352
+ 58 6
refl 19354
law 19355
subst 19348 6 276 19353 19356
subst 19345 19302 183 19316 19357
mulS 276 1
law 19359
add0 19336
law 19361
subst 19342 19336 19343 19360 19362
subst 19342 19343 183 19358 19363
mp 19338 19339 19364
intro 19365
mp 19329 19335 19366
intro 19367
mp 19332 19333 19368
intro 19369
mp 19278 2388 19370
intro 19371
mp 19280 19324 19372
intro 19373
dne 19374
mp 19278 2388 19375
intro 19376
gen 19377
mp 570 19267 19378
intro 19379
dne 19380
intro 19381
mp 293 2388 2388
intro 19383
intro 19384
mp 573 2388 19385
intro 19386
dne 19387
mp 293 19382 19388
mp 19261 2388 19389
intro 19390
gen 19391
mp 576 2388 19392
intro 19393
dne 19394
intro 19395
gen 19396
mp 19210 19250 19397
gen 19398
mp 579 19198 19399
intro 19400
= 8 276
imp 19402 89
all 19403
imp 19404 89
imp 19405 553
imp 514 19406
all 19407
imp 19408 557
imp 19409 89
imp 19410 89
imp 514 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 565 19416
all 19417
imp 1194 553
imp 514 19419
all 19420
imp 19421 215
imp 19422 89
imp 19423 89
imp 514 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
ind 565
= 59 183
imp 19431 89
all 19432
imp 19433 89
imp 1194 19434
imp 514 19435
all 19436
imp 117 89
imp 19437 19438
imp 19439 89
imp 19440 89
imp 505 19441
imp 19442 89
spec 19427 208 2388
= 371 0
imp 19445 89
all 19446
imp 19447 89
spec 196 0 2388
spec 2429 1 2430
spec 2428 0 19450
mp 514 19451 2388
mp 1194 19452 2388
mp 19448 19449 19453
intro 19454
dne 19455
intro 19456
intro 19457
gen 19458
mp 19437 2388 19459
mp 117 19460 4658
intro 19461
mp 19440 19231 19462
intro 19463
mp 19443 19444 19464
intro 19465
mp 19429 19430 19466
= 8 253
imp 19468 89
all 19469
imp 19470 89
imp 19471 553
imp 514 19472
all 19473
imp 789 89
imp 19474 19475
imp 19476 89
imp 19477 89
imp 514 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
* 5 183
= 371 19484
imp 19485 89
all 19486
imp 19487 89
* 17 276
= 59 19489
imp 19490 89
all 19491
imp 19492 89
imp 19405 19493
imp 514 19494
all 19495
= 128 19484
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
imp 19496 19501
imp 19502 89
imp 19503 89
imp 19488 19504
imp 19505 89
spec 19481 18802 2388
spec 521 1 2388
spec 520 6 19508
mp 514 19509 2388
spec 505 5 2388
mp 8822 19510 19511
mp 19488 2388 19512
imp 5944 89
spec 6805 183 6807
imp 617 399
imp 514 19516
spec 19517 1 2388
mp 514 19518 2388
spec 536 17 7606
spec 224 183 16998
mp 19405 19521 2388
mp 19514 19522 2388
mp 293 19520 19523
mp 549 19519 19524
mp 553 19515 19525
mp 19493 2388 19526
intro 19527
= 64 19484
spec 19491 5 2388
= 2615 19489
subst 1153 1 183 2388 8800
* 1 276
= 281 19533
spec 66 183 2388
spec 19534 5 19535
subst 19531 183 1 19532 19536
mp 19529 19530 19537
intro 19538
mp 19493 2388 19539
intro 19540
mp 19514 19528 19541
intro 19542
dne 19543
intro 19544
intro 19545
gen 19546
mp 19496 2388 19547
= 8 19484
imp 19549 89
all 19550
imp 19551 89
spec 4706 1 4707
spec 14737 18802 19553
mp 136 19554 2388
spec 544 1 2388
spec 543 6 19556
mp 8822 19557 19511
mp 19552 19555 19558
mp 19500 19548 19559
intro 19560
mp 19503 19513 19561
intro 19562
mp 19506 19507 19563
intro 19564
intro 19565
mp 136 2388 2388
intro 19567
intro 19568
mp 558 2388 19569
intro 19570
dne 19571
mp 136 19566 19572
intro 19573
mp 556 2388 2388
intro 19575
intro 19576
mp 558 2388 19577
intro 19578
dne 19579
mp 556 19574 19580
intro 19581
mp 559 2388 2388
intro 19583
intro 19584
mp 561 2388 19585
intro 19586
dne 19587
mp 559 19582 19588
intro 19589
mp 561 2388 13906
intro 19591
dne 19592
mp 514 19590 19593
intro 19594
mp 562 19595 2388
mp 19483 2388 19596
intro 19597
gen 19598
mp 564 2388 19599
intro 19600
dne 19601
intro 19602
gen 19603
mp 19418 19467 19604
gen 19605
mp 567 19401 19606
intro 19607
+ 6820 1
= 19609 69
imp 19610 89
all 19611
imp 19612 89
= 25 6820
imp 19614 89
all 19615
imp 19616 89
= 128 16045
imp 19618 89
all 19619
imp 19620 89
+ 16045 1
= 19622 5
imp 19623 89
all 19624
imp 19625 89
imp 19626 136
imp 19621 19627
spec 14738 2695 14739
spec 19628 59 19629
= 5 2695
imp 1454 136
spec 125 5 2388
spec 19632 2695 19633
= 1 6820
refl 2695
law 19636
subst 19635 2695 5 15280 19637
mp 19631 19634 19638
mp 19617 19630 19639
= 19622 163
imp 19641 89
all 19642
imp 19643 89
imp 514 19644
imp 7490 19645
= 162 1342
imp 19647 89
all 19648
imp 19649 89
imp 123 19650
imp 14786 19651
all 19652
= 8057 163
imp 19654 89
all 19655
imp 19656 89
imp 123 19657
imp 8510 19658
all 19659
all 19660
spec 172 5 2388
spec 19661 5 19662
spec 19653 51 19663
spec 19646 1 19664
mp 7486 19665 7512
mp 514 19666 2388
mp 19613 19640 19667
intro 19668
gen 19669
gen 19670
mp 545 19608 19671
intro 19672
+ 2765 1
= 19674 2763
imp 19675 89
all 19676
imp 19677 89
= 10183 18
imp 19679 89
all 19680
imp 19681 89
imp 19682 14735
all 19683
spec 181 5 2388
spec 19684 1 19685
spec 179 51 19686
= 184 2763
imp 19688 89
all 19689
imp 19690 89
= 19674 183
imp 19692 89
all 19693
imp 19694 89
+ 16196 1
= 19696 276
imp 19697 89
all 19698
imp 19699 89
= 19696 5
imp 19701 89
all 19702
imp 19703 89
imp 4649 19704
imp 19700 19705
+ 15418 1
= 19707 17
imp 19708 89
all 19709
imp 19710 89
= 19707 5
imp 19712 89
all 19713
imp 19714 89
imp 123 19715
imp 19711 19716
all 19717
spec 140 2763 2388
spec 19718 6 19719
spec 19706 2790 19720
= 2763 6
imp 2767 19704
spec 125 2763 2388
spec 19723 6 19724
subst 5944 6 2633 2784 11288
subst 2767 2633 6 19726 2764
mp 19722 19725 19727
mp 19695 19721 19728
= 7 2763
imp 19730 89
all 19731
imp 19732 89
imp 201 4649
imp 8523 19734
spec 11637 208 11638
spec 19735 2790 19736
mp 188 19737 2388
= 208 2790
spec 3508 2790 3509
subst 2793 2790 371 2792 2807
subst 2789 371 2790 19741 2809
mp 19739 19740 19742
mp 19733 19738 19743
mp 19691 19729 19744
mp 19678 19687 19745
intro 19746
gen 19747
gen 19748
mp 538 19673 19749
intro 19750
= 1344 602
imp 19752 89
all 19753
imp 19754 89
* 127 64
= 19756 69
spec 19753 64 2388
* 142 2640
= 19759 1
* 523 5
* 1342 17
= 19762 2615
refl 19761
law 19764
subst 19763 523 17 2388 19765
= 1 19762
spec 7417 5 7418
subst 19767 19761 19756 19768 19765
subst 19760 19761 69 19766 19769
mp 19757 19758 19770
intro 19771
mp 19755 2388 19772
intro 19773
gen 19774
mp 526 2388 19775
intro 19776
dne 19777
intro 19778
gen 19779
gen 19780
gen 19781
mp 535 19751 19782
intro 19783
+ 2716 1
= 19785 69
imp 19786 89
all 19787
imp 19788 89
= 371 2716
imp 19790 89
all 19791
imp 19792 89
= 19785 5
imp 19794 89
all 19795
imp 19796 89
imp 19797 514
imp 19793 19798
spec 2429 2716 2430
spec 19799 59 19800
= 51 2716
imp 6061 514
spec 125 51 2388
spec 19803 2716 19804
= 1 2716
refl 2716
law 19807
subst 19806 2716 51 2730 19808
mp 19802 19805 19809
mp 19793 19801 19810
= 19785 163
imp 19812 89
all 19813
imp 19814 89
imp 514 19815
imp 723 19816
= 14797 1342
imp 19818 89
all 19819
imp 19820 89
imp 123 19821
imp 613 19822
all 19823
spec 14812 5 14813
spec 19824 51 19825
spec 19817 1 19826
mp 510 19827 2388
mp 514 19828 2388
mp 19789 19811 19829
intro 19830
intro 19831
gen 19832
gen 19833
mp 522 19784 19834
intro 19835
gen 8828
mp 506 19836 19837
intro 19838
= 0 379
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 377 19844
imp 19845 89
= 0 414
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 412 19851
imp 19852 89
imp 1826 19853
imp 1826 89
= 0 428
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
imp 427 19860
imp 19861 89
imp 19855 19862
imp 19863 89
imp 19854 19864
imp 19865 89
imp 13968 19866
imp 390 19867
all 19868
all 19869
imp 19846 89
imp 19870 19871
imp 19872 89
imp 19873 89
imp 19846 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
spec 498 0 2388
* 51 0
s 19881
= 371 19882
imp 19883 89
all 19884
imp 19885 89
* 1 19882
+ 19887 0
= 0 19888
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 19886 19893
imp 19894 89
* 183 0
s 19896
= 7 19897
imp 19898 89
all 19899
imp 19900 89
* 1 19897
+ 19902 5
= 0 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19901 19908
imp 19909 89
* 406 0
s 19911
= 405 19912
imp 19913 89
all 19914
imp 19915 89
* 1 19912
+ 19917 6
= 0 19918
imp 19919 89
all 19920
imp 19921 89
imp 19922 89
imp 19916 19923
imp 19924 89
imp 940 19925
= 7 19912
imp 19927 89
all 19928
imp 19929 89
+ 19917 5
= 0 19931
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 19930 19936
imp 19937 89
imp 941 19938
imp 19939 89
imp 19926 19940
imp 19941 89
imp 19910 19942
imp 390 19943
all 19944
all 19945
imp 19895 89
imp 19946 19947
imp 19948 89
imp 19949 89
imp 19895 19950
imp 19951 89
spec 19877 0 2388
+ 51 0
= 19954 19882
spec 19884 0 2388
= 19954 1
= 1 19882
= 19882 208
mul0 51
law 19960
refl 19882
law 19962
subst 19959 19881 0 19961 19963
subst 19958 19882 51 19964 19963
add0 51
law 19966
subst 19957 51 19882 19965 19967
mp 19955 19956 19968
intro 19969
mp 19886 2388 19970
* 0 19882
+ 19972 0
= 0 19973
spec 19890 0 2388
= 1 19973
= 19973 1
+ 0 0
add0 0
law 19979
= 19973 2795
= 19972 1
* 0 51
spec 49 51 2388
= 19972 48
refl 19972
law 19986
subst 19985 19882 51 19964 19987
subst 19982 19983 0 19984 19988
refl 19973
law 19990
subst 19981 19972 0 19989 19991
subst 19977 19978 0 19980 19992
subst 19976 19973 0 19993 19991
mp 19974 19975 19994
intro 19995
mp 19892 19971 19996
intro 19997
mp 19895 2388 19998
mp 19946 2388 13996
mp 19895 20000 19998
intro 20001
mp 19949 19999 20002
intro 20003
mp 19952 19953 20004
intro 20005
mp 19879 19880 20006
intro 20007
gen 20008
mp 501 19839 20009
intro 20010
= 254 11476
imp 20012 89
all 20013
imp 20014 89
+ 11481 142
= 127 20016
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
imp 20015 20021
imp 20022 89
imp 12315 8252
imp 20023 20024
= 184 12267
imp 20026 89
all 20027
imp 20028 89
+ 12272 17
= 142 20030
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
imp 20029 20035
imp 20036 89
= 7 12267
imp 20038 89
all 20039
imp 20040 89
+ 12272 5
= 142 20042
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 20041 20047
imp 20048 89
imp 20049 119
imp 20037 20050
all 20051
= 472 344
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 342 20057
imp 20058 89
= 472 356
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
imp 355 20064
imp 20065 89
imp 20066 119
imp 20059 20067
all 20068
all 20069
all 20070
spec 369 5 2388
spec 20071 1 20072
spec 367 0 20073
spec 20052 17 20074
spec 20025 0 20075
mp 456 20076 2388
mp 386 20077 2388
intro 20078
mp 456 2388 2388
intro 20080
intro 20081
mp 458 2388 20082
intro 20083
dne 20084
mp 456 20079 20085
intro 20086
mp 443 2388 2388
intro 20088
intro 20089
mp 458 2388 20090
intro 20091
dne 20092
mp 443 20087 20093
intro 20094
mp 459 2388 2388
intro 20096
intro 20097
mp 461 2388 20098
intro 20099
dne 20100
mp 459 20095 20101
intro 20102
mp 461 2388 11912
intro 20104
dne 20105
mp 386 20103 20106
intro 20107
mp 462 20108 2388
mp 1221 2388 20109
intro 20110
gen 20111
mp 464 2388 20112
intro 20113
dne 20114
mp 1241 2388 20115
intro 20116
gen 20117
mp 467 2388 20118
intro 20119
dne 20120
intro 20121
gen 20122
gen 20123
mp 471 20011 20124
intro 20125
+ 700 17
= 20127 255
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 342 20132
imp 20133 89
+ 14839 127
= 20135 472
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 14661 20140
imp 20141 89
= 7 14040
imp 20143 89
all 20144
imp 20145 89
+ 14839 5
= 20147 472
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
imp 20146 20152
imp 20153 89
imp 20154 1454
imp 20142 20155
+ 14851 17
= 20157 391
imp 20158 89
all 20159
imp 20160 89
imp 20161 89
imp 14071 20162
imp 20163 89
= 7 14067
imp 20165 89
all 20166
imp 20167 89
+ 14851 5
= 20169 391
imp 20170 89
all 20171
imp 20172 89
imp 20173 89
imp 20168 20174
imp 20175 89
imp 20176 119
imp 20164 20177
all 20178
= 282 843
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
imp 280 20184
imp 20185 89
= 294 843
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
imp 293 20191
imp 20192 89
imp 20193 119
imp 20186 20194
all 20195
all 20196
spec 306 142 2388
spec 20197 308 20198
spec 20179 5 20199
spec 20156 1 20200
+ 14045 5
= 472 20202
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
imp 20146 20207
imp 20208 89
imp 20209 20154
+ 14873 5
= 20211 391
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
imp 747 20216
imp 20217 89
imp 756 20218
all 20219
= 843 315
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
imp 313 20225
imp 20226 89
= 324 843
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 313 20232
imp 20233 89
imp 20227 20234
all 20235
all 20236
spec 335 142 2388
spec 20237 127 20238
spec 20220 17 20239
spec 20210 5 20240
mp 351 20241 2388
mp 20134 20201 20242
spec 20210 1 20240
mp 363 20244 2388
mp 19109 20243 20245
intro 20246
intro 20247
gen 20248
gen 20249
gen 20250
gen 20251
gen 20252
mp 370 20126 20253
intro 20254
mp 321 2388 19159
intro 20256
dne 20257
mp 313 2388 20258
spec 20129 1 2388
= 19171 1
subst 20261 315 142 14605 19178
mp 325 20260 20262
intro 20263
mp 20131 2388 20264
intro 20265
gen 20266
mp 318 14598 20267
intro 20268
dne 20269
mp 328 20259 20270
intro 20271
intro 20272
gen 20273
gen 20274
gen 20275
gen 20276
mp 336 20255 20277
intro 20278
imp 266 89
all 20280
= 262 19308
= 8632 5819
= 142 127
imp 20283 20284
spec 8638 17 8639
spec 20285 261 20286
+ 11374 142
= 20288 1
= 472 1
+ 17767 127
+ 11374 127
= 20291 20292
imp 549 1454
imp 136 20294
spec 229 5 2388
spec 20295 1 20296
= 444 256
imp 20298 89
all 20299
imp 20300 89
= 254 942
imp 20302 89
all 20303
imp 20304 89
+ 1039 127
= 20306 472
+ 17767 142
= 20308 472
imp 20309 219
imp 20307 20310
imp 20305 20311
= 4933 1115
imp 20313 89
all 20314
imp 20315 89
+ 1849 142
= 20317 391
* 942 1
+ 20319 255
= 20320 391
imp 20321 219
imp 20318 20322
imp 20316 20323
all 20324
= 5837 1934
imp 20326 89
all 20327
imp 20328 89
+ 4770 255
= 20330 843
* 1115 1
+ 20332 17
= 20333 843
imp 20334 219
imp 20331 20335
imp 20329 20336
all 20337
all 20338
= 254 2546
imp 20340 89
all 20341
imp 20342 89
+ 4965 127
= 20344 876
* 1934 1
+ 20346 17
= 20347 876
imp 20348 219
imp 20345 20349
imp 20343 20350
all 20351
all 20352
all 20353
all 8566
spec 274 255 2388
spec 20355 142 20356
spec 20354 17 20357
spec 20339 127 20358
spec 20325 1 20359
spec 20312 5 20360
mp 20301 20361 2388
mp 266 20362 2388
mp 263 20363 2388
mp 123 20297 20364
= 4933 942
imp 20366 89
all 20367
imp 20368 89
= 20288 472
= 20291 472
imp 20371 549
imp 20370 20372
imp 20369 20373
= 5837 1115
imp 20375 89
all 20376
imp 20377 89
+ 1849 255
= 20379 391
+ 20319 142
= 20381 391
imp 20382 219
imp 20380 20383
imp 20378 20384
all 20385
= 8610 1934
imp 20387 89
all 20388
imp 20389 89
+ 4770 472
= 20391 843
imp 20392 20335
imp 20390 20393
all 20394
all 20395
spec 20354 127 20357
spec 20396 17 20397
spec 20386 5 20398
spec 20374 1 20399
mp 260 20400 2388
mp 263 20401 2388
mp 266 20402 2388
mp 219 20365 20403
subst 1242 5 1 20404 2393
subst 1153 1 5 20405 8800
refl 19308
law 20407
subst 20293 5 1 20406 20408
= 1 20306
refl 265
law 20411
subst 20410 265 255 2388 20412
subst 20290 265 19308 20409 20413
subst 20289 255 19308 20414 2388
mp 20282 20287 20415
mp 11203 2388 20416
intro 20417
gen 20418
mp 20281 2388 20419
intro 20420
dne 20421
mp 37 2388 20422
intro 20423
gen 20424
mp 285 2388 20425
intro 20426
dne 20427
intro 20428
mp 298 2388 2388
intro 20430
intro 20431
mp 300 2388 20432
intro 20433
dne 20434
mp 298 20429 20435
intro 20436
mp 300 2388 19385
intro 20438
dne 20439
mp 293 20437 20440
intro 20441
mp 301 20442 2388
intro 20443
mp 286 2388 2388
intro 20445
intro 20446
mp 288 2388 20447
intro 20448
dne 20449
mp 286 20444 20450
intro 20451
intro 10708
intro 20453
mp 288 2388 20454
intro 20455
dne 20456
mp 280 20452 20457
intro 20458
mp 289 20459 2388
intro 20460
intro 20461
gen 20462
gen 20463
gen 20464
gen 20465
mp 307 20279 20466
intro 20467
s 20288
+ 20469 1
= 20470 20288
imp 20471 89
all 20472
imp 20473 89
spec 196 262 2388
+ 20306 1
= 20476 20288
imp 20477 89
all 20478
imp 20479 89
= 20470 20306
imp 20481 89
all 20482
imp 20483 89
+ 11811 255
s 20485
+ 20486 1
* 942 17
+ 20488 142
= 20487 20489
imp 20490 89
all 20491
imp 20492 89
+ 20489 1
= 20494 5
imp 20495 89
all 20496
imp 20497 89
= 20487 5
imp 20499 89
all 20500
imp 20501 89
imp 20498 20502
imp 20493 20503
* 1115 142
+ 20505 472
s 20506
+ 20507 1
= 20508 17
imp 20509 89
all 20510
imp 20511 89
= 20508 5
imp 20513 89
all 20514
imp 20515 89
imp 123 20516
imp 20512 20517
all 20518
s 262
spec 140 20520 2388
spec 20519 265 20521
spec 20504 262 20522
+ 11374 256
+ 20524 1
= 20525 20306
imp 20526 89
all 20527
imp 20528 89
= 20470 20524
imp 20530 89
all 20531
imp 20532 89
+ 11811 942
= 20487 20534
imp 20535 89
all 20536
imp 20537 89
+ 20534 1
= 20539 5
imp 20540 89
all 20541
imp 20542 89
imp 20543 20502
imp 20538 20544
spec 20519 19344 20521
spec 20545 265 20546
+ 11374 253
+ 20548 1
= 20549 20524
imp 20550 89
all 20551
imp 20552 89
= 20470 20548
imp 20554 89
all 20555
imp 20556 89
+ 11811 256
= 20487 20558
imp 20559 89
all 20560
imp 20561 89
+ 20558 1
= 20563 5
imp 20564 89
all 20565
imp 20566 89
imp 20567 20502
imp 20562 20568
+ 261 276
spec 20519 20570 20521
spec 20569 19344 20571
= 20520 20570
= 20469 1
imp 20574 20502
spec 125 20520 2388
spec 20575 20570 20576
= 1 20548
addS 261 127
law 20579
refl 20570
law 20581
subst 20578 20570 20520 20580 20582
mp 20573 20577 20583
mp 20557 20572 20584
+ 11374 1
= 20586 11374
imp 20587 89
all 20588
imp 20589 89
+ 11811 1
= 20591 11811
imp 20592 89
all 20593
imp 20594 89
+ 11811 5
= 20563 20596
imp 20597 89
all 20598
imp 20599 89
imp 8702 20600
imp 20595 20601
+ 20505 1
= 20603 20505
imp 20604 89
all 20605
imp 20606 89
+ 20505 17
+ 20608 1
+ 20505 5
= 20609 20610
imp 20611 89
all 20612
imp 20613 89
imp 123 20614
imp 20607 20615
all 20616
+ 12895 1
= 20618 127
imp 20619 89
all 20620
imp 20621 89
+ 12895 17
+ 20623 1
= 20624 150
imp 20625 89
all 20626
imp 20627 89
imp 123 20628
imp 20622 20629
all 20630
all 20631
spec 159 261 2388
spec 20632 261 20633
spec 20617 276 20634
spec 20602 253 20635
spec 107 261 2388
mp 20590 20636 20637
mp 260 20638 2388
mp 20553 20585 20639
mp 20533 20547 20640
+ 1039 1
= 20642 20306
imp 20643 89
all 20644
imp 20645 89
= 20525 1039
imp 20647 89
all 20648
imp 20649 89
= 20539 20488
imp 20651 89
all 20652
imp 20653 89
+ 20488 1
= 20655 5
imp 20656 89
all 20657
imp 20658 89
imp 20659 20543
imp 20654 20660
+ 20505 1115
+ 20662 1
= 20663 17
imp 20664 89
all 20665
imp 20666 89
= 20663 5
imp 20668 89
all 20669
imp 20670 89
imp 123 20671
imp 20667 20672
all 20673
spec 140 19344 2388
spec 20674 264 20675
spec 20661 265 20676
* 256 183
+ 20678 1
= 20679 1039
imp 20680 89
all 20681
imp 20682 89
= 20525 20678
imp 20684 89
all 20685
imp 20686 89
* 942 276
= 20539 20688
imp 20689 89
all 20690
imp 20691 89
+ 20688 1
= 20693 5
imp 20694 89
all 20695
imp 20696 89
imp 20697 20543
imp 20692 20698
spec 20674 19340 20675
spec 20699 264 20700
= 19344 19340
= 20524 1
imp 20703 20543
spec 125 19344 2388
spec 20704 19340 20705
= 1 20678
mulS 253 5
law 20708
refl 19340
law 20710
subst 20707 19340 19344 20709 20711
mp 20702 20706 20712
mp 20687 20701 20713
= 20693 1849
imp 20715 89
all 20716
imp 20717 89
imp 4649 20718
imp 11810 20719
= 8610 1115
imp 20721 89
all 20722
imp 20723 89
* 1115 17
+ 20725 1
= 20726 4770
imp 20727 89
all 20728
imp 20729 89
imp 123 20730
imp 20724 20731
all 20732
= 12795 127
imp 20734 89
all 20735
imp 20736 89
* 1934 17
+ 20738 1
= 20739 163
imp 20740 89
all 20741
imp 20742 89
imp 123 20743
imp 20737 20744
all 20745
all 20746
spec 172 253 2388
spec 20747 253 20748
spec 20733 6 20749
spec 20720 1 20750
mp 11806 20751 11849
mp 201 20752 2388
mp 20683 20714 20753
mp 20650 20677 20754
= 265 265
spec 20644 17 2388
mp 20756 20757 20412
intro 20758
mp 20646 20755 20759
mp 20529 20641 20760
mp 20484 20523 20761
= 265 262
= 20306 1
imp 20764 20498
spec 125 265 2388
spec 20765 262 20766
= 1 20288
refl 262
law 20769
subst 20768 262 255 2388 20770
subst 20764 255 262 20771 2388
mp 20763 20767 20772
mp 20480 20762 20773
mp 20474 20475 20774
intro 20775
imp 219 89
spec 251 1 2388
spec 250 5 20778
mp 20777 20779 2388
mp 201 20776 20780
intro 20781
dne 20782
intro 20783
intro 20784
intro 20785
gen 20786
gen 20787
gen 20788
gen 20789
gen 20790
gen 20791
mp 275 20468 20792
intro 20793
imp 1153 89
spec 224 5 16998
mp 219 20796 10417
spec 19632 1 19633
subst 1153 1 5 2388 8800
mp 119 20798 20799
mp 123 2388 20800
intro 20801
mp 20795 20797 20802
intro 20803
gen 20804
gen 20805
mp 252 20794 20806
intro 20807
imp 132 89
= 236 235
= 235 7267
imp 20811 7657
imp 17627 20812
= 7267 236
imp 20814 1453
imp 14735 20815
all 20816
spec 241 5 2388
spec 20817 17 20818
spec 20813 1 20819
imp 19475 617
spec 221 17 2388
spec 20821 5 20822
mp 20809 20823 2388
mp 628 20820 20824
= 1 2614
refl 235
law 20827
subst 20826 235 236 2388 20828
mp 20810 20825 20829
subst 1242 5 17 20830 2393
mp 37 2388 20831
intro 20832
= 7267 235
imp 20834 11203
imp 147 20835
* 142 208
= 20837 236
imp 20838 8274
imp 4699 20839
all 20840
spec 241 17 2388
spec 20841 5 20842
spec 20836 1 20843
mp 132 20844 2388
mp 237 20845 2388
mp 37 2388 20846
intro 20847
mp 20809 20833 20848
intro 20849
dne 20850
intro 20851
gen 20852
gen 20853
gen 20854
mp 245 20808 20855
intro 20856
= 18802 0
= 142 143
= 1 15422
refl 8006
law 20861
subst 20860 8006 127 8008 20862
subst 20859 0 1 8801 20863
subst 10286 128 17 2388 20864
intro 20865
= 19346 0
= 2832 0
imp 20868 206
spec 233 64 2388
spec 20869 1 20870
+ 2640 5
= 20872 1
= 1 19484
mulS 1 5
law 20875
refl 18802
law 20877
subst 20874 18802 19346 20876 20878
subst 20873 18802 0 2388 20879
mp 20867 20871 20880
mp 206 20866 20881
intro 20882
+ 2614 18802
+ 2614 0
= 20884 20885
+ 1 19484
= 20887 2795
= 19484 0
imp 20888 20889
+ 1 19489
= 20891 13
= 19489 5
imp 20892 20893
all 20894
spec 46 18802 2388
spec 20895 0 20896
spec 20890 2614 20897
* 142 183
+ 20899 19484
= 20900 1
* 128 6
* 10063 183
= 20903 1
* 17 6
* 127 183
= 20906 1
+ 20899 0
= 1 20908
add0 2614
law 20910
refl 20885
law 20912
subst 20909 20885 2614 20911 20913
= 1 20899
refl 2614
law 20916
subst 20915 2614 20905 2388 20917
subst 20907 2614 20885 20914 20918
= 20903 2617
refl 20902
law 20921
subst 20920 128 17 2388 20922
subst 20904 20905 20885 20919 20923
+ 3710 127
+ 64 20925
+ 1 20926
= 1 20903
* 5819 2633
+ 5 142
* 20930 2635
= 20931 1
+ 2638 20925
+ 2641 1
= 20934 2833
spec 22 64 4171
spec 20935 20925 20936
* 127 2633
+ 2684 20938
* 142 2635
+ 2687 20940
= 20941 1
+ 2638 20938
+ 2641 20940
= 20944 20934
= 20940 1
+ 127 3710
spec 9304 3710 9305
+ 16045 163
+ 6848 161
= 20950 1
+ 127 163
+ 142 161
= 20953 143
refl 20952
law 20955
subst 20954 163 3710 4136 20956
= 20950 18153
spec 53 127 2388
refl 20949
law 20960
subst 20958 16045 127 20959 20961
subst 20951 20952 20947 20957 20962
* 142 371
+ 6848 1344
= 20964 20965
spec 17927 51 17928
spec 20966 5 20967
subst 20946 20949 20947 20963 20968
subst 20946 20947 20925 20948 20969
refl 20943
law 20971
subst 20945 20938 20925 20970 20972
+ 1 20940
= 20941 20974
refl 20939
law 20976
subst 20975 2684 2638 2709 20977
subst 20942 20943 20933 20973 20978
* 20930 1
+ 59 1344
= 20980 20981
spec 79 127 15328
spec 20982 2633 20983
subst 20932 20939 20933 20979 20984
subst 20932 20933 20927 20937 20985
* 5819 6
* 20930 183
= 20988 20980
refl 20987
law 20990
subst 20989 6 2633 2784 20991
spec 9304 1 9305
subst 20920 128 5819 20993 20922
subst 20904 20987 20929 20992 20994
subst 20904 20929 20927 20986 20995
subst 20928 20902 20927 20996 20922
+ 20925 2638
+ 1570 142
+ 20999 2641
= 21000 1
+ 64 127
+ 1 21002
+ 3710 21003
+ 2640 142
+ 5 21005
+ 1570 21006
= 21007 1
+ 3710 21002
+ 1 21009
+ 1570 21005
+ 5 21011
= 21012 8
+ 1570 2832
+ 2640 4062
= 21014 21015
spec 4078 64 4079
spec 21016 127 21017
refl 21010
law 21019
subst 21013 21009 20926 21018 21020
spec 4078 1 4079
spec 17147 21002 21022
subst 21008 21010 20927 21021 21023
+ 127 2638
+ 3710 21025
+ 142 2641
+ 1570 21027
= 21028 4062
= 21027 1
+ 127 64
+ 1 21031
+ 142 2640
+ 5 21033
= 21034 8
spec 9304 64 9305
refl 21032
law 21037
subst 21035 21031 21002 21036 21038
spec 15654 64 15655
subst 21030 21032 21003 21039 21040
refl 21026
law 21042
subst 21029 21025 21003 21041 21043
+ 20999 1
+ 1570 143
= 21045 21046
+ 4073 5
+ 21048 1
= 21049 4074
all 21050
spec 23 3710 2388
spec 21051 127 21052
spec 21047 2638 21053
subst 21001 21026 21004 21044 21054
subst 21001 21004 20927 21024 21055
+ 20925 18802
+ 20999 19484
= 21058 21045
= 19484 1
= 19484 59
subst 21061 6 2633 2784 20878
subst 21060 2684 2638 2709 21062
refl 21057
law 21064
subst 21059 18802 2638 21063 21065
= 20900 20887
= 20899 1
= 20899 1344
subst 21069 6 2633 2784 20917
subst 21068 20938 20925 20970 21070
refl 20884
law 21072
subst 21067 2614 20925 21071 21073
subst 20901 21057 20998 21066 21074
subst 20901 20998 20927 21056 21075
subst 20901 20927 20902 20997 21076
subst 20901 20902 20885 20924 21077
mp 20886 20898 21078
mp 20858 20883 21079
mp 11203 2388 21080
intro 21081
gen 21082
mp 131 2388 21083
intro 21084
dne 21085
intro 21086
intro 21087
gen 21088
gen 21089
gen 21090
mp 242 20857 21091
intro 21092
= 6373 0
= 208 0
imp 21094 21095
imp 232 21096
all 21097
= 2795 0
imp 21099 8780
ind 232
mp 21100 21101 8795
= 9 0
nz 8
law 21104
addS 5 1
law 21106
subst 6375 6373 9 21107 6379
subst 6372 6373 0 2388 21108
mp 21103 21105 21109
intro 21110
dne 21111
intro 21112
intro 21113
gen 21114
mp 21098 21102 21115
gen 21116
mp 234 21093 21117
intro 21118
spec 11637 1 11638
spec 4651 5 21120
spec 12680 1 12681
mp 123 21122 2388
mp 202 21123 2388
mp 201 21121 21124
mp 219 21125 2388
mp 13977 13978 21126
intro 21127
dne 21128
intro 21129
intro 21130
gen 21131
gen 21132
mp 230 21119 21133
intro 21134
mp 207 19078 2388
= 254 127
imp 21137 89
all 21138
imp 21139 89
spec 21138 1 2388
+ 253 5
= 21142 1
= 1 148
refl 150
law 21145
subst 21144 150 17 2388 21146
subst 1222 17 150 21147 2444
= 21142 143
+ 51 5819
+ 127 208
+ 142 6
= 1 21152
= 21152 1
+ 127 371
+ 142 2633
= 21156 1
+ 51 128
+ 51 10063
= 21159 371
refl 21158
law 21161
subst 21160 128 5819 20993 21162
+ 142 371
+ 51 143
= 21164 21165
spec 15644 51 15645
spec 21166 1 21167
subst 21157 21158 21150 21163 21168
= 21152 143
refl 21151
law 21171
subst 21170 208 371 2809 21172
subst 21154 21155 21150 21169 21173
subst 21153 21151 21150 21174 21172
+ 16000 1
+ 15394 5
= 21177 1
+ 15394 1
= 21179 21165
spec 2678 127 2679
spec 21180 1 21181
subst 21178 21158 21150 21163 21182
= 21142 13
refl 444
law 21185
subst 21184 276 16000 16211 21186
subst 21143 21176 21150 21183 21187
subst 21143 21150 21151 21175 21188
subst 21149 208 5 10661 21189
subst 21143 150 17 21148 21190
mp 4642 21141 21191
intro 21192
mp 21140 2388 21193
intro 21194
gen 21195
mp 211 21136 21196
intro 21197
dne 21198
mp 4645 2388 21199
intro 21200
= 127 128
= 1 8006
refl 2770
law 21204
subst 21203 2770 17 17997 21205
subst 21202 0 1 8801 21206
subst 8252 25 5 2388 21207
mp 37 2388 21208
intro 21209
dne 21210
mp 4645 2388 21211
intro 21212
mp 207 21201 21213
intro 21214
dne 21215
mp 4645 2388 21216
intro 21217
gen 21218
mp 122 2388 21219
intro 21220
dne 21221
intro 21222
intro 21223
gen 21224
gen 21225
mp 226 21135 21226
intro 21227
imp 201 89
= 8 183
imp 21230 89
all 21231
imp 21232 89
imp 21229 21233
all 21234
imp 221 21235
all 21236
imp 112 89
imp 21238 1194
all 21239
ind 221
mp 112 2388 4721
intro 21242
dne 21243
intro 21244
gen 21245
mp 21240 21241 21246
spec 189 17 4656
spec 20821 1 2388
imp 789 8490
spec 190 17 2388
spec 21250 1 21251
mp 136 21252 2388
subst 8466 208 5 10661 21253
mp 4645 2388 21254
intro 21255
mp 557 21249 21256
mp 549 21248 21257
subst 19471 208 5 10661 21258
mp 7521 2388 21259
intro 21260
gen 21261
mp 211 21136 21262
intro 21263
dne 21264
mp 21233 2388 21265
intro 21266
spec 112 6 2388
subst 19405 0 1 8801 21268
mp 21233 2388 21269
intro 21270
mp 207 21267 21271
intro 21272
dne 21273
intro 21274
gen 21275
intro 21276
gen 21277
mp 21237 21247 21278
mp 222 21228 21279
intro 21280
imp 21095 89
= 6 208
imp 21283 89
all 21284
imp 21285 89
imp 21282 21286
imp 213 21287
all 21288
imp 8780 89
= 0 208
imp 21291 89
all 21292
imp 21293 89
imp 21290 21294
ind 213
mp 8780 2388 4724
intro 21297
dne 21298
intro 21299
mp 21295 21296 21300
= 208 208
spec 21284 1 2388
refl 208
law 21304
mp 21302 21303 21305
intro 21306
intro 21307
intro 21308
gen 21309
mp 21289 21301 21310
mp 214 21281 21311
intro 21312
mp 201 21121 2388
spec 125 1 2388
spec 124 5 21315
subst 1242 5 1 2388 2393
mp 1153 21316 21317
mp 219 21314 21318
mp 13977 13978 21319
intro 21320
intro 21321
gen 21322
gen 21323
mp 205 21313 21324
intro 21325
nz 1
law 21327
= 6373 2768
= 2890 2795
imp 21330 4548
+ 1 183
= 21332 13
= 183 5
imp 21333 21334
all 21335
spec 46 208 2388
spec 21336 0 21337
spec 21331 5 21338
= 1 2770
refl 2768
law 21341
subst 21340 2768 5 2774 21342
subst 17633 5 2768 21343 2388
subst 6376 2820 7 17643 6381
subst 6376 7 2768 21344 21345
mp 21329 21339 21346
mp 21095 21328 21347
mp 89 2388 21348
intro 21349
gen 21350
mp 194 2388 21351
intro 21352
dne 21353
intro 21354
gen 21355
mp 197 21326 21356
intro 21357
spec 8521 1 2388
+ 276 5
= 21360 208
= 1 150
refl 25
law 21363
subst 21362 25 5 2388 21364
subst 1242 5 25 21365 2393
= 21360 1
+ 51 42
s 25
s 150
= 1 21370
= 21370 1
+ 42 51
+ 9681 51
= 21374 1
+ 1 2635
spec 4156 17 4158
+ 1 2765
+ 5 16196
= 21379 8
refl 21378
law 21381
subst 21380 2765 2635 17992 21382
+ 9681 1
= 21384 2662
spec 22 17 4171
spec 21385 51 21386
subst 21375 21378 21376 21383 21387
subst 21375 21376 21368 21377 21388
s 42
= 1 21374
+ 42 0
s 21392
+ 9681 0
s 21394
= 21395 208
add0 42
law 21397
refl 21393
law 21399
subst 21396 21392 42 21398 21400
addS 42 0
law 21402
subst 21375 21393 21390 21401 21403
refl 21373
law 21405
subst 21391 21373 21390 21404 21406
= 21370 208
refl 21369
law 21409
subst 21408 25 42 9718 21410
subst 21372 21390 21373 21407 21411
subst 21372 21373 21368 21389 21412
subst 21371 21369 21368 21413 21410
+ 16000 5
= 21415 1
+ 51 150
= 21417 371
refl 2673
law 21419
subst 21418 25 42 9718 21420
= 21176 21158
spec 2678 17 2679
spec 21422 1 21423
subst 21416 2673 21368 21421 21424
= 21360 13
refl 184
law 21427
subst 21426 183 2635 18007 21428
subst 21367 2672 21368 21425 21429
subst 21367 21368 21369 21414 21430
subst 21361 25 5 21366 21431
mp 185 21359 21432
intro 21433
mp 8523 2388 21434
intro 21435
gen 21436
mp 122 2388 21437
intro 21438
dne 21439
intro 21440
gen 21441
gen 21442
mp 191 21358 21443
intro 21444
spec 145 1 2388
+ 128 5
= 21447 18
= 10183 128
= 10063 127
imp 21449 21450
= 13437 8
= 13436 5
imp 21452 21453
all 21454
spec 40 128 2388
spec 21455 17 21456
spec 21451 5 21457
+ 10063 17
= 21459 1
+ 1 9681
+ 148 5
= 1 21462
= 21462 1
+ 9982 5
= 21465 1
+ 5 5819
spec 32 127 2666
+ 17 10063
= 21469 25
refl 2662
law 21471
subst 21470 128 5819 20993 21472
+ 9982 1
+ 17 143
= 21474 21475
spec 15165 127 15166
spec 21476 1 21477
subst 21466 2662 21467 21473 21478
subst 21466 21467 21461 21468 21479
= 21462 13
refl 174
law 21482
subst 21481 150 9681 10007 21483
subst 21464 21384 21461 21480 21484
subst 21463 174 21461 21485 21483
+ 5819 5
+ 20930 17
= 21488 1
+ 1 150
+ 5 148
= 21491 8
refl 21490
law 21493
subst 21492 150 9681 10007 21494
+ 20930 1
= 21496 15653
spec 22 127 4171
spec 21497 5 21498
subst 21489 21490 21461 21495 21499
= 21459 42
refl 21447
law 21502
subst 21501 128 5819 20993 21503
subst 21460 21487 21461 21500 21504
subst 21460 21461 174 21486 21505
subst 21460 174 18 2388 21506
mp 21448 21458 21507
mp 129 21446 21508
intro 21509
mp 147 2388 21510
intro 21511
gen 21512
mp 177 2388 21513
intro 21514
dne 21515
intro 21516
gen 21517
gen 21518
gen 21519
mp 182 21445 21520
intro 21521
+ 4223 1
= 21523 161
imp 21524 89
all 21525
imp 21526 89
+ 4232 1
= 21528 4223
imp 21529 89
all 21530
imp 21531 89
+ 3710 1344
+ 4223 21533
= 21534 161
spec 21530 21533 2388
+ 1570 64
+ 4232 21537
= 21538 3717
= 1 15057
refl 705
law 21541
subst 21540 705 142 2388 21542
subst 3094 142 705 21543 8646
* 15057 5
+ 1570 21545
+ 4232 21546
* 15057 1
= 21547 21548
= 1 10063
refl 128
law 21551
subst 21550 128 17 2388 21552
subst 1222 17 128 21553 2444
= 21547 1
+ 3710 4073
+ 7286 21556
+ 64 21557
* 705 128
* 15057 10063
= 1 21560
= 21560 1
+ 5 255
* 21563 5819
+ 17 472
* 21565 20930
= 21566 1
+ 64 3710
+ 7286 4073
+ 21568 21569
+ 2640 1570
+ 9433 6338
+ 21571 21572
= 21573 1
+ 3710 21569
+ 64 21575
+ 1570 21572
+ 2640 21577
= 21578 2832
+ 1570 15136
+ 9433 4062
= 21580 21581
spec 4078 7286 4079
spec 21582 4073 21583
refl 21576
law 21585
subst 21579 21575 21557 21584 21586
+ 21571 1
= 21588 21015
spec 2878 3710 2879
spec 21589 21569 21590
subst 21574 21576 21558 21587 21591
* 5 5819
* 255 5819
+ 21593 21594
* 17 20930
* 472 20930
+ 21596 21597
= 21598 1
+ 21568 21594
+ 21571 21597
= 21601 21588
= 21597 1
+ 1311 4223
+ 7129 4232
= 21605 1
+ 7286 4223
+ 9433 4232
= 21608 15136
spec 15716 127 15717
refl 21607
law 21611
subst 21609 4223 4073 21610 21612
+ 1 4232
= 21605 21614
refl 21604
law 21616
subst 21615 1311 7286 15718 21617
subst 21606 21607 21569 21613 21618
* 472 8
+ 7129 3317
= 21620 21621
spec 10468 1 10469
spec 21622 127 21623
subst 21603 21604 21569 21619 21624
refl 21600
law 21626
subst 21602 21594 21569 21625 21627
+ 1 21597
= 21598 21629
= 21596 1
+ 59 3710
+ 69 1570
= 21633 4063
refl 21632
law 21635
subst 21634 59 64 17199 21636
spec 15271 1 15272
spec 72 127 21638
subst 21631 21632 21568 21637 21639
refl 21595
law 21641
subst 21630 21593 21568 21640 21642
subst 21599 21600 21570 21628 21643
* 21565 1
+ 70 3317
= 21645 21646
* 150 1
+ 523 59
= 21648 21649
all 21650
spec 80 5 2388
spec 21651 255 21652
spec 21647 5819 21653
subst 21567 21595 21570 21644 21654
subst 21567 21570 21558 21592 21655
* 21563 128
* 21565 10063
= 21658 21645
refl 21657
law 21660
subst 21659 128 5819 20993 21661
* 1 10063
= 21560 21663
spec 9787 5 9788
refl 21559
law 21666
subst 21664 705 21563 21665 21667
subst 21562 21657 21564 21662 21668
subst 21562 21564 21558 21656 21669
subst 21561 21559 21558 21670 21667
+ 7286 3710
+ 64 21672
+ 4073 21673
+ 9433 1570
+ 2640 21675
+ 6338 21676
= 21677 1
+ 4073 21672
+ 64 21679
+ 6338 21675
+ 2640 21681
= 21682 2832
= 21681 1
+ 4073 3710
+ 7286 21685
+ 6338 1570
+ 9433 21687
= 21688 15136
+ 6338 1
+ 1 6338
= 21690 21691
spec 15 4073 2388
spec 21692 3710 21693
refl 21686
law 21695
subst 21689 21685 21556 21694 21696
+ 6338 15136
+ 9433 21690
= 21698 21699
+ 7080 8
+ 7080 1
+ 5 21702
= 21701 21703
all 21704
spec 34 4073 2388
spec 21705 7286 21706
spec 21700 3710 21707
subst 21684 21686 21557 21697 21708
refl 21680
law 21710
subst 21683 21679 21557 21709 21711
+ 6338 2832
+ 2640 21690
= 21713 21714
spec 21705 64 21706
spec 21715 21672 21716
subst 21678 21680 21558 21712 21717
* 705 1
+ 3710 21719
+ 4073 21720
+ 6338 21546
= 21722 21690
= 21546 1
+ 64 7286
+ 3710 21725
+ 2640 9433
+ 1570 21727
= 21728 1
+ 3710 7286
+ 64 21730
+ 1570 9433
+ 2640 21732
= 21733 2832
spec 4064 7286 4065
refl 21731
law 21736
subst 21734 21730 21672 21735 21737
spec 21016 7286 21017
subst 21729 21731 21673 21738 21739
= 21546 4062
= 21545 1
* 21563 1
* 21565 5
= 21744 1
+ 59 1311
+ 69 7129
= 21747 1
+ 64 1311
+ 2640 7129
= 21750 2832
refl 21749
law 21752
subst 21751 1311 7286 15718 21753
= 21747 10437
refl 21746
law 21756
subst 21755 59 64 17199 21757
subst 21748 21749 21725 21754 21758
spec 21647 1 21653
subst 21745 21746 21725 21759 21760
= 21545 64
refl 21719
law 21763
subst 21762 705 21563 21665 21764
subst 21742 21743 21725 21761 21765
refl 21720
law 21767
subst 21741 21719 21725 21766 21768
subst 21724 21726 21673 21740 21769
refl 21721
law 21771
subst 21723 21720 21673 21770 21772
+ 1 21546
= 21547 21774
+ 4223 21720
refl 21776
law 21777
subst 21775 4223 4073 21610 21778
subst 21555 21721 21674 21773 21779
subst 21555 21674 21558 21718 21780
subst 21555 21558 21559 21671 21781
subst 21549 128 17 21554 21782
subst 21539 705 142 21544 21783
mp 21535 21536 21784
intro 21785
mp 21532 2388 21786
intro 21787
gen 21788
mp 131 2388 21789
intro 21790
dne 21791
mp 21527 2388 21792
intro 21793
gen 21794
mp 146 2388 21795
intro 21796
dne 21797
intro 21798
intro 21799
gen 21800
gen 21801
gen 21802
gen 21803
mp 173 21522 21804
intro 21805
+ 6494 1
= 21807 148
imp 21808 89
all 21809
imp 21810 89
+ 472 142
+ 21812 1
= 21813 6494
imp 21814 89
all 21815
imp 21816 89
+ 6494 8
= 21818 148
spec 21815 8 2388
+ 21812 18
= 21821 5819
+ 15057 1
= 21821 21823
= 21821 1
+ 127 255
+ 5 21826
+ 1 21827
+ 705 128
+ 15057 10063
= 1 21830
= 21830 1
+ 21563 5819
+ 21565 20930
= 21834 1
+ 1 21826
+ 5 21836
spec 32 21826 2666
+ 255 5819
+ 5 21839
+ 472 20930
+ 17 21841
= 21842 25
= 21841 1
+ 1 6494
+ 5 21812
= 21846 8
spec 9787 127 9788
refl 21845
law 21849
subst 21847 6494 21826 21848 21850
+ 391 8
+ 5 9916
= 21852 21853
all 21854
spec 34 255 2388
spec 21855 1 21856
spec 9672 127 21857
subst 21844 21845 21836 21851 21858
refl 21840
law 21860
subst 21843 21839 21836 21859 21861
+ 21565 1
+ 17 4521
= 21863 21864
spec 15165 255 15166
spec 21865 5819 21866
subst 21835 21840 21837 21862 21867
subst 21835 21837 21828 21838 21868
+ 21563 128
+ 21565 10063
= 21871 21863
refl 21870
law 21873
subst 21872 128 5819 20993 21874
+ 1 10063
= 21830 21876
refl 21829
law 21878
subst 21877 705 21563 21665 21879
subst 21832 21870 21833 21875 21880
subst 21832 21833 21828 21869 21881
subst 21831 21829 21828 21882 21879
+ 21826 13
+ 142 472
+ 21885 2822
= 21886 1
+ 1 21563
+ 127 21888
+ 5 21565
+ 142 21890
= 21891 1
+ 127 21563
+ 1 21893
+ 142 21565
+ 5 21895
= 21896 8
+ 142 25
= 21898 21475
spec 15644 5 15645
spec 21899 255 21900
refl 21894
law 21902
subst 21897 21893 21827 21901 21903
spec 15654 21563 15655
subst 21892 21894 21828 21904 21905
+ 255 13
+ 127 21907
+ 472 2822
+ 142 21909
= 21910 143
= 21909 1
+ 1 705
+ 5 15057
= 21914 8
refl 21913
law 21916
subst 21915 705 21563 21665 21917
spec 9672 5 21857
subst 21912 21913 21888 21918 21919
refl 21908
law 21921
subst 21911 21907 21888 21920 21922
+ 21885 1
+ 142 4521
= 21924 21925
= 10194 15641
all 21927
spec 23 127 2388
spec 21928 255 21929
spec 21926 13 21930
subst 21887 21908 21889 21923 21931
subst 21887 21889 21828 21906 21932
+ 21826 8
+ 21885 18
= 21935 21924
refl 21934
law 21937
subst 21936 8 13 2860 21938
+ 1 18
= 21821 21940
refl 21818
law 21942
subst 21941 6494 21826 21848 21943
subst 21825 21934 21884 21939 21944
subst 21825 21884 21828 21933 21945
subst 21825 21828 21829 21883 21946
subst 21824 128 17 21554 21947
subst 21822 705 142 21544 21948
mp 21819 21820 21949
intro 21950
mp 21817 2388 21951
intro 21952
gen 21953
mp 131 2388 21954
intro 21955
dne 21956
mp 21811 2388 21957
intro 21958
gen 21959
mp 146 2388 21960
intro 21961
dne 21962
intro 21963
intro 21964
gen 21965
gen 21966
gen 21967
gen 21968
mp 160 21806 21969
intro 21970
= 15652 17
spec 8508 8 2388
+ 255 18
= 21974 1
= 21974 13
= 1 13436
subst 21977 10063 127 2388 13566
subst 2619 127 10063 21978 2621
+ 1 20930
+ 13436 5
= 1 21981
= 21981 1
+ 13742 5
= 21984 1
+ 5 8632
spec 32 142 2666
+ 17 705
= 21988 25
spec 9425 1 9426
refl 15653
law 21991
subst 21989 143 8632 21990 21992
+ 13742 1
+ 17 4508
= 21994 21995
spec 15165 142 15166
spec 21996 1 21997
subst 21985 15653 21986 21993 21998
subst 21985 21986 21980 21987 21999
= 21981 13
spec 9425 5 9426
refl 10183
law 22003
subst 22001 10063 20930 22002 22004
subst 21983 21496 21980 22000 22005
subst 21982 10183 21980 22006 22004
+ 142 13
+ 255 2822
= 22009 1
+ 5 13436
= 22011 8
refl 21876
law 22013
subst 22012 10063 20930 22002 22014
spec 9673 1 9674
spec 15643 5 22016
subst 22010 21876 21980 22015 22017
= 21974 4508
refl 15652
law 22020
subst 22019 8 13 2860 22021
subst 21975 22008 21980 22018 22022
subst 21975 21980 10183 22007 22023
subst 21976 10063 127 21979 22024
subst 21975 128 17 21554 22025
mp 21972 21973 22026
intro 22027
mp 8510 2388 22028
intro 22029
gen 22030
mp 131 2388 22031
intro 22032
dne 22033
mp 14735 2388 22034
intro 22035
gen 22036
mp 131 2388 22037
intro 22038
dne 22039
intro 22040
intro 22041
gen 22042
gen 22043
gen 22044
mp 141 21971 22045
intro 22046
= 2768 1
spec 121 0 2388
= 2770 1
subst 22050 5 1 2388 2774
mp 22048 22049 22051
intro 22052
intro 22053
gen 22054
gen 22055
mp 126 22047 22056
intro 22057
= 2790 208
spec 115 51 2388
subst 1151 208 371 2809 21305
subst 2794 371 208 22061 2792
mp 22059 22060 22062
intro 22063
gen 22064
mp 118 22058 22065
intro 22066
spec 110 1 2388
mp 3 22068 2395
intro 22069
gen 22070
mp 113 22067 22071
intro 22072
= 2795 1
spec 105 0 2388
mp 22074 22075 2799
intro 22076
gen 22077
mp 108 22073 22078
intro 22079
* 1 0
= 22081 0
spec 100 0 2388
mul0 1
law 22084
mp 22082 22083 22085
intro 22086
gen 22087
mp 103 22080 22088
intro 22089
spec 95 1 2388
mp 56 22091 15779
intro 22092
gen 22093
mp 98 22090 22094
intro 22095
spec 90 51 2388
mp 53 22097 2699
intro 22098
gen 22099
mp 93 22096 22100
intro 22101
* 69 208
* 17 236
= 22103 22104
imp 84 22105
all 22106
* 59 0
* 5 22081
= 22108 22109
ind 84
* 69 0
= 22112 1
= 2337 70
= 1 2336
refl 22081
law 22116
subst 22115 22081 0 22085 22117
subst 22114 0 22081 22118 2342
subst 2412 2336 22109 22119 2343
mul0 59
law 22121
subst 22113 0 22109 22120 22122
mp 22110 22111 22123
* 602 6
= 22125 1
+ 82 69
* 602 5
+ 22128 602
= 22129 1
+ 83 69
+ 18286 602
= 22132 1
+ 59 5
* 17 22134
+ 69 17
* 127 22136
= 22137 523
= 1 20905
mulS 5 1
law 22140
refl 236
law 22142
subst 22139 236 22134 22141 22143
refl 22135
law 22145
subst 22138 22134 236 22144 22146
= 1 22137
* 127 1207
+ 18286 523
= 22149 22150
spec 16057 59 16058
spec 22151 5 22152
subst 22148 22135 22131 22153 22146
subst 22133 22135 22104 22147 22154
= 22129 17446
refl 22127
law 22157
subst 22156 82 83 2388 22158
subst 22130 22131 22104 22155 22159
mulS 69 1
law 22161
subst 22126 22127 22104 22160 22162
intro 22163
gen 22164
mp 22107 22124 22165
gen 22166
gen 22167
mp 87 22102 22168
intro 22169
* 5818 5
= 22171 1
* 1 18
* 5 5818
= 22174 1
+ 2615 64
+ 3710 2640
= 22177 1
+ 70 64
+ 163 2640
= 22180 4677
spec 66 1 2388
spec 65 5 22182
refl 22179
law 22184
subst 22181 64 59 22183 22185
= 22177 2697
spec 65 17 22182
refl 22176
law 22189
subst 22187 2615 70 22188 22190
subst 22178 22179 77 22186 22191
* 5 128
+ 3710 59
= 22193 22194
spec 73 17 2706
spec 22195 5 22196
subst 22175 22176 77 22192 22197
* 5818 1
* 1 5818
= 22199 22200
spec 66 18 2388
spec 22201 1 22202
subst 22172 22173 77 22198 22203
gen 22204
gen 22205
gen 22206
mp 81 22170 22207
intro 22208
* 17 6373
+ 69 235
= 22210 22211
imp 72 22212
all 22213
* 5 2795
+ 59 2336
= 22215 22216
ind 72
* 17 2768
= 22219 1
= 69 1
+ 59 0
+ 69 0
= 22223 1207
refl 22222
law 22225
subst 22224 0 2336 2343 22226
= 1 22223
add0 59
law 22229
subst 22228 22222 59 22230 22226
subst 22221 22222 22216 22227 22231
= 22219 70
refl 22215
law 22234
subst 22233 2795 1 2799 22235
subst 22220 59 22216 22232 22236
mp 22217 22218 22237
* 127 6374
= 22239 1
* 17 9
* 127 6361
= 22242 1
+ 68 17
* 127 18
+ 22245 127
= 22246 1
+ 71 17
+ 602 163
+ 22249 127
= 22250 1
+ 70 17
+ 69 22252
+ 163 127
+ 602 22254
= 22255 1407
mulS 17 1
law 22257
subst 20826 235 22252 22258 20828
refl 22253
law 22260
subst 22256 22252 235 22259 22261
+ 22249 1
+ 602 4677
= 22263 22264
+ 8255 1
+ 1438 8
= 22266 22267
all 22268
spec 23 69 2388
spec 22269 70 22270
spec 22265 17 22271
subst 22251 22253 22211 22262 22272
= 22246 5819
refl 22244
law 22275
subst 22274 68 71 2388 22276
subst 22247 22248 22211 22273 22277
mulS 17 8
law 22279
subst 22243 22244 22211 22278 22280
= 22239 523
refl 22210
law 22283
subst 22282 6373 9 21107 22284
subst 22240 22241 22211 22281 22285
intro 22286
gen 22287
mp 22214 22238 22288
gen 22289
gen 22290
mp 75 22209 22291
intro 22292
= 236 2892
imp 65 22294
all 22295
= 22081 48
ind 65
= 2336 1
= 1 8204
spec 49 1 2388
refl 48
law 22302
subst 22300 48 0 22301 22303
subst 22299 0 48 22304 22085
mp 22297 22298 22305
= 20905 1
= 22136 1
= 1 2623
spec 62 1 2388
spec 61 5 22310
subst 22309 2892 2626 22311 2908
= 22136 42
refl 22134
law 22314
subst 22313 59 64 2388 22315
subst 22308 2626 2892 22312 22316
subst 22307 22134 2892 22317 22141
intro 22318
gen 22319
mp 22296 22306 22320
gen 22321
mp 67 22293 22322
intro 22323
* 6 208
+ 236 208
= 22325 22326
imp 61 22327
all 22328
+ 22081 0
= 19232 22330
ind 61
= 19236 1
+ 2336 0
= 1 22334
add0 22081
law 22336
refl 22330
law 22338
subst 22335 22330 22081 22337 22339
subst 2412 22081 22330 22340 22118
subst 22333 0 22330 22341 19240
mp 22331 22332 22342
* 183 6
= 22344 1
+ 8536 183
= 22346 1
+ 60 6
+ 69 5
+ 22349 183
= 22350 1
+ 60 5
s 22352
+ 22349 17
s 22354
= 22355 1
+ 22134 1
s 22357
+ 22136 5
s 22359
= 22360 1
+ 22134 208
+ 22136 6
= 22363 2890
refl 22362
law 22365
subst 22364 22134 236 22144 22366
= 1 22363
addS 22134 1
law 22369
subst 22368 22362 22358 22370 22366
subst 22361 22362 22326 22367 22371
= 22355 208
+ 22349 1
+ 1207 5
= 22374 22375
+ 688 1
+ 1407 5
= 22377 22378
all 22379
spec 29 59 2388
spec 22380 1 22381
spec 22376 5 22382
refl 22353
law 22384
subst 22373 22352 22357 22383 22385
subst 22356 22358 22326 22372 22386
addS 60 5
law 22388
subst 22351 22353 22326 22387 22389
= 22346 21332
subst 22391 58 60 2388 19356
subst 22347 22348 22326 22390 22392
mulS 6 1
law 22394
subst 22345 19354 22326 22393 22395
intro 22396
gen 22397
mp 22329 22343 22398
gen 22399
mp 63 22324 22400
intro 22401
* 51 208
= 22403 208
imp 56 22404
all 22405
= 19881 0
ind 56
mp 22407 22408 19961
* 51 6
= 22410 1
+ 55 51
+ 372 51
= 22413 1
+ 55 0
s 22415
+ 372 0
s 22417
= 22418 1
s 55
= 373 208
refl 22420
law 22422
subst 22421 55 1 2388 22423
= 22418 208
add0 55
law 22426
refl 22416
law 22428
subst 22425 22415 55 22427 22429
subst 22419 22420 208 22424 22430
addS 55 0
law 22432
subst 22414 22416 208 22431 22433
mulS 51 1
law 22435
subst 22411 22412 208 22434 22436
intro 22437
gen 22438
mp 22406 22409 22439
mp 57 22402 22440
intro 22441
= 2695 1
+ 22081 1
+ 2336 5
= 22445 1
= 22445 13
refl 22444
law 22448
subst 22447 22081 0 22085 22449
subst 22446 2 1 2395 22450
mulS 1 0
law 22452
subst 22443 22444 1 22451 22453
gen 22454
mp 54 22442 22455
intro 22456
* 0 208
= 22458 0
imp 49 22459
all 22460
* 0 0
= 22462 0
ind 49
mul0 0
law 22465
mp 22463 22464 22466
* 0 6
= 22468 1
+ 48 0
+ 8204 0
= 22471 1
add0 48
law 22473
subst 22472 48 0 2388 22474
mulS 0 1
law 22476
subst 22469 22470 0 22475 22477
intro 22478
gen 22479
mp 22461 22467 22480
mp 50 22457 22481
intro 22482
= 128 25
imp 22484 11203
= 143 8
imp 22486 8274
all 22487
spec 40 17 2388
spec 22488 5 22489
spec 22485 1 22490
= 150 1
= 9681 1
spec 14 5 2791
subst 22493 13 8 22494 2388
subst 22492 42 8 22495 9718
mp 36 22491 22496
intro 22497
gen 22498
gen 22499
gen 22500
mp 47 22483 22501
intro 22502
+ 17 208
= 22504 6373
imp 22505 37
imp 38 22506
all 22507
= 2768 2795
imp 22509 119
ind 38
subst 22050 2795 1 2799 2388
subst 1454 2768 1 22512 21343
intro 22513
mp 22510 22511 22514
= 21369 9
inj 25 8
law 22517
+ 127 6
= 22519 1
subst 22520 6373 9 21107 2388
= 1 22519
addS 17 1
law 22523
refl 22504
law 22525
subst 22522 22504 21369 22524 22526
subst 21372 22504 9 22521 22527
mp 22516 22518 22528
mp 36 2388 22529
intro 22530
intro 22531
gen 22532
mp 22508 22515 22533
gen 22534
gen 22535
mp 41 22503 22536
intro 22537
+ 127 18
= 22539 1
+ 5818 5
= 22541 1
+ 10243 1
= 22543 15909
spec 15165 17 15166
spec 22544 1 22545
= 22541 13
spec 9716 5 9717
refl 19
law 22549
subst 22547 18 2822 22548 22550
subst 22542 5396 31 22546 22551
= 1 22541
+ 5818 1
= 22554 15908
spec 15931 5 15932
spec 22555 1 22556
subst 22553 19 20 22557 22550
subst 22540 19 31 22552 22558
gen 22559
gen 22560
gen 22561
mp 35 22538 22562
intro 22563
+ 17 13
+ 150 17
= 1 22566
spec 15931 1 15932
spec 15164 5 22568
refl 26
law 22570
subst 22567 26 22565 22569 22571
= 22539 128
refl 20
law 22574
subst 22573 8 13 2860 22575
subst 22540 22565 26 22572 22576
subst 22542 20 26 22577 22557
gen 22578
gen 22579
gen 22580
mp 30 22564 22581
intro 22582
+ 18 208
+ 17 6373
= 22584 22585
imp 21 22586
all 22587
+ 8 0
+ 5 2795
= 22589 22590
ind 21
+ 18 0
= 22593 1
= 1 2768
refl 2795
law 22596
subst 22595 2795 1 2799 22597
subst 6132 1 2795 22598 2398
add0 8
law 22600
subst 22594 8 22590 22599 22601
mp 22591 22592 22602
+ 5818 6
= 22604 1
s 19
s 22541
= 22607 1
s 20
s 22539
= 22610 1
+ 17 9
+ 127 6361
= 22613 128
refl 22612
law 22615
subst 22614 9 6373 21108 22616
= 1 22613
addS 17 8
law 22619
subst 22618 22612 22609 22620 22616
subst 22611 22612 22585 22617 22621
= 22607 208
refl 22606
law 22624
subst 22623 19 20 2388 22625
subst 22608 22609 22585 22622 22626
addS 18 1
law 22628
subst 22605 22606 22585 22627 22629
intro 22630
gen 22631
mp 22588 22603 22632
gen 22633
gen 22634
mp 24 22583 22635
intro 22636
= 6373 5373
imp 14 22638
all 22639
= 2795 2
ind 14
= 1 10184
refl 2
law 22644
subst 22643 2 1 2395 22645
subst 22048 1 2 22646 2799
mp 22641 22642 22647
spec 11 1 2388
spec 10 5 22649
subst 5375 5373 5315 22650 5381
subst 6383 8 13 2388 6385
subst 6372 5315 5373 22651 22652
subst 6376 9 5373 22653 21107
intro 22654
gen 22655
mp 22640 22648 22656
gen 22657
mp 16 22637 22658
intro 22659
+ 6 208
s 6373
= 22661 22662
imp 10 22663
all 22664
+ 208 0
= 22666 2796
ind 10
+ 6 0
= 22669 1
subst 21283 1 2795 22598 21305
add0 208
law 22672
subst 22670 208 2796 22671 22673
mp 22667 22668 22674
+ 183 6
= 22676 1
s 7
s 17631
= 22679 1
s 9
s 6361
= 22682 208
refl 22681
law 22684
subst 22683 9 6373 21108 22685
= 22679 208
refl 22678
law 22688
subst 22687 7 9 2388 22689
subst 22680 22681 22662 22686 22690
addS 6 1
law 22692
subst 22677 22678 22662 22691 22693
intro 22694
gen 22695
mp 22665 22675 22696
gen 22697
mp 12 22660 22698
intro 22699
+ 0 208
= 22701 208
imp 3 22702
all 22703
= 19978 0
ind 3
mp 22705 22706 19980
+ 0 6
= 22708 1
s 2
s 10184
= 22711 208
refl 22710
law 22713
subst 22712 2 1 2388 22714
addS 0 1
law 22716
subst 22709 22710 208 22715 22717
intro 22718
gen 22719
mp 22704 22707 22720
mp 4 22700 22721"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 1 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = (n0 * n1)) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n0 * n2)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n1) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + (n3 + n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = (n0 * n1))) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n0 * n2))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n1)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (n0 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 * n2)) * n6))) + (n3 + n4)))))))))))))))))) :=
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
