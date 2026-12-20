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
s 24
= 23 25
imp 26 8
all 27
imp 28 8
s 4
+ 30 2
v n3
* 22 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n4
* 2 34
+ 40 4
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
* 4 2
v n8
= 49 50
imp 51 8
all 52
imp 53 8
= 49 32
imp 55 8
all 56
imp 57 8
= 2 1
imp 58 59
imp 54 60
all 61
s 30
+ 63 2
s 22
* 65 32
s 66
= 64 67
imp 68 8
all 69
imp 70 8
* 2 67
+ 72 30
= 39 73
imp 74 8
all 75
imp 76 8
imp 77 8
imp 71 78
imp 79 8
imp 62 80
imp 62 8
= 31 67
imp 83 8
all 84
imp 85 8
+ 72 4
= 39 87
imp 88 8
all 89
imp 90 8
imp 91 8
imp 86 92
imp 93 8
imp 82 94
imp 95 8
imp 81 96
imp 97 8
imp 48 98
imp 29 99
all 100
all 101
s 32
+ 103 2
s 39
s 105
* 106 4
s 107
= 104 108
imp 109 8
all 110
imp 111 8
* 2 108
+ 113 32
= 12 114
imp 115 8
all 116
imp 117 8
imp 118 8
imp 112 119
imp 120 8
imp 121 8
imp 102 122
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
v n9
= 49 139
imp 140 8
all 141
imp 142 8
imp 143 60
all 144
imp 145 80
imp 145 8
imp 147 94
imp 148 8
imp 146 149
imp 150 8
imp 48 151
imp 138 152
all 153
all 154
v n5
s 156
* 157 4
s 158
= 104 159
imp 160 8
all 161
imp 162 8
* 2 159
+ 164 32
= 12 165
imp 166 8
all 167
imp 168 8
imp 169 8
imp 163 170
imp 171 8
imp 172 8
imp 155 173
imp 174 8
imp 175 8
imp 21 176
imp 177 8
imp 178 8
all 179
imp 180 8
imp 181 8
all 182
imp 183 8
= 49 156
imp 185 8
all 186
imp 187 8
= 49 39
imp 189 8
all 190
imp 191 8
imp 192 59
imp 188 193
all 194
s 2
= 4 196
imp 195 197
imp 195 8
= 4 2
imp 199 200
imp 201 8
imp 198 202
imp 203 8
imp 204 8
imp 184 205
imp 206 8
imp 207 8
all 208
imp 209 8
imp 133 210
all 211
all 212
all 213"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
+ 51 1
= 204 6
imp 205 89
all 206
imp 207 89
all 208
s 112
= 7 210
imp 211 89
all 212
imp 213 89
* 210 1
+ 215 5
= 216 17
imp 217 89
all 218
imp 219 89
imp 220 89
imp 214 221
imp 222 89
imp 223 89
all 224
imp 225 89
all 226
all 227
* 159 112
s 229
= 7 230
imp 231 89
all 232
imp 233 89
* 230 1
+ 235 5
= 236 127
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
* 1 230
+ 244 5
= 127 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 234 250
imp 251 89
imp 243 252
all 253
all 254
all 255
all 256
imp 252 89
all 258
imp 259 89
all 260
all 261
all 262
= 7 17
imp 264 89
all 265
imp 266 89
imp 183 267
all 268
all 269
s 127
+ 271 1
v n5
s 273
= 272 274
imp 275 89
all 276
imp 277 89
* 271 5
+ 279 112
= 280 273
* 271 1
+ 282 17
= 283 273
imp 284 187
imp 281 285
imp 278 286
all 287
all 288
all 289
all 290
all 291
all 292
= 160 210
imp 294 89
all 295
imp 296 89
+ 215 17
= 298 127
imp 299 89
all 300
imp 301 89
imp 302 89
imp 297 303
imp 304 89
= 216 127
imp 306 89
all 307
imp 308 89
imp 309 89
imp 214 310
imp 311 89
imp 312 104
imp 305 313
all 314
all 315
all 316
all 317
imp 252 243
all 319
all 320
all 321
all 322
* 210 127
s 324
= 160 325
imp 326 89
all 327
imp 328 89
* 1 325
+ 330 17
= 273 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 329 336
imp 337 89
= 7 325
imp 339 89
all 340
imp 341 89
+ 330 5
= 273 343
imp 344 89
all 345
imp 346 89
imp 347 89
imp 342 348
imp 349 89
imp 350 104
imp 338 351
all 352
all 353
all 354
all 355
all 356
* 51 5
s 358
= 204 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 0
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
v n6
s 373
= 160 374
imp 375 89
all 376
imp 377 89
v n8
= 59 379
imp 380 89
all 381
imp 382 89
= 59 112
imp 384 89
all 385
imp 386 89
= 1 51
imp 387 388
imp 383 389
all 390
s 6
+ 392 1
s 159
* 394 112
s 395
= 393 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 6
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
imp 391 409
imp 391 89
= 7 396
imp 412 89
all 413
imp 414 89
+ 401 5
= 127 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 415 421
imp 422 89
imp 411 423
imp 424 89
imp 410 425
imp 426 89
imp 252 427
imp 378 428
all 429
all 430
+ 210 1
s 271
* 433 5
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 112
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
imp 431 449
imp 450 89
imp 451 89
imp 372 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
hyp
= 160 379
imp 461 89
all 462
imp 463 89
v n10
= 59 465
imp 466 89
all 467
imp 468 89
imp 469 389
all 470
imp 471 409
imp 471 89
imp 473 423
imp 474 89
imp 472 475
imp 476 89
imp 252 477
imp 464 478
all 479
all 480
* 374 5
s 482
= 432 483
imp 484 89
all 485
imp 486 89
* 1 483
+ 488 112
= 17 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 487 494
imp 495 89
imp 496 89
imp 481 497
imp 498 89
imp 499 89
imp 372 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
= 59 373
imp 509 89
all 510
imp 511 89
= 59 273
imp 513 89
all 514
imp 515 89
imp 516 388
imp 512 517
all 518
= 17 176
imp 519 520
imp 519 89
= 17 1
imp 522 523
imp 524 89
imp 521 525
imp 526 89
imp 527 89
imp 508 528
imp 529 89
imp 530 89
all 531
imp 532 89
v n9
= 160 534
imp 535 89
all 536
imp 537 89
v n11
= 59 539
imp 540 89
all 541
imp 542 89
imp 543 389
all 544
imp 545 409
imp 545 89
imp 547 423
imp 548 89
imp 546 549
imp 550 89
imp 252 551
imp 538 552
all 553
all 554
v n7
s 556
* 557 5
s 558
= 432 559
imp 560 89
all 561
imp 562 89
* 1 559
+ 564 112
= 17 565
imp 566 89
all 567
imp 568 89
imp 569 89
imp 563 570
imp 571 89
imp 572 89
imp 555 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 59 556
imp 585 89
all 586
imp 587 89
imp 512 388
imp 588 589
all 590
= 112 176
imp 591 592
imp 591 89
= 112 1
imp 594 595
imp 596 89
imp 593 597
imp 598 89
imp 599 89
imp 584 600
imp 601 89
imp 602 89
all 603
imp 604 89
* 274 17
s 606
= 7 607
imp 608 89
all 609
imp 610 89
* 1 607
+ 612 5
= 112 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 611 618
imp 619 89
imp 620 89
all 621
= 273 245
imp 623 89
all 624
imp 625 89
imp 626 89
imp 234 627
imp 628 89
imp 629 89
all 630
imp 631 89
all 632
spec 262 5 460
spec 633 1 634
spec 260 112 635
= 160 465
imp 637 89
all 638
imp 639 89
v n12
= 59 641
imp 642 89
all 643
imp 644 89
imp 645 389
all 646
imp 647 409
imp 647 89
imp 649 423
imp 650 89
imp 648 651
imp 652 89
imp 252 653
imp 640 654
all 655
all 656
s 379
* 658 5
s 659
= 432 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 112
= 17 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
imp 673 89
imp 657 674
imp 675 89
imp 676 89
imp 372 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
imp 588 388
imp 383 686
all 687
= 127 176
imp 688 689
imp 688 89
= 127 1
imp 691 692
imp 693 89
imp 690 694
imp 695 89
imp 696 89
imp 685 697
imp 698 89
imp 699 89
all 700
imp 701 89
spec 700 1 460
= 127 365
imp 704 89
all 705
imp 706 89
imp 707 89
imp 363 708
imp 709 89
= 373 245
imp 711 89
all 712
imp 713 89
imp 714 89
imp 234 715
imp 716 89
= 373 402
imp 718 89
all 719
imp 720 89
imp 721 89
imp 400 722
imp 723 89
imp 471 724
= 373 416
imp 726 89
all 727
imp 728 89
imp 729 89
imp 415 730
imp 731 89
imp 473 732
imp 733 89
imp 725 734
imp 735 89
imp 717 736
imp 464 737
all 738
all 739
= 160 483
imp 741 89
all 742
imp 743 89
+ 488 17
= 127 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 744 750
imp 751 89
imp 752 89
imp 740 753
imp 754 89
imp 755 89
imp 710 756
imp 757 89
imp 758 89
all 759
imp 760 89
spec 582 17 460
* 51 17
s 763
= 204 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 0
= 112 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
= 160 556
imp 778 89
all 779
imp 780 89
* 159 127
s 782
= 7 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 5
= 273 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
= 59 534
imp 797 89
all 798
imp 799 89
imp 800 389
all 801
* 394 127
s 803
= 393 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 6
= 273 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
imp 802 817
imp 802 89
= 7 804
imp 820 89
all 821
imp 822 89
+ 809 5
= 273 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 823 829
imp 830 89
imp 819 831
imp 832 89
imp 818 833
imp 834 89
imp 796 835
imp 781 836
all 837
all 838
imp 839 621
imp 840 89
imp 841 89
imp 777 842
imp 843 89
spec 759 5 460
mp 777 460 460
= 160 557
imp 847 89
all 848
imp 849 89
= 432 658
imp 851 89
all 852
imp 853 89
* 210 273
s 855
= 7 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 5
= 373 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
= 59 127
imp 870 89
all 871
imp 872 89
imp 873 388
imp 469 874
all 875
s 210
* 877 273
s 878
= 393 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 6
= 373 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 876 892
imp 876 89
= 7 879
imp 895 89
all 896
imp 897 89
+ 884 5
= 373 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 898 904
imp 905 89
imp 894 906
imp 907 89
imp 893 908
imp 909 89
imp 869 910
imp 854 911
s 534
= 160 913
imp 914 89
all 915
imp 916 89
* 159 373
s 918
= 7 919
imp 920 89
all 921
imp 922 89
* 1 919
+ 924 5
= 556 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 923 930
imp 931 89
* 394 373
s 933
= 393 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 6
= 556 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 545 947
= 7 934
imp 949 89
all 950
imp 951 89
+ 939 5
= 556 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 952 958
imp 959 89
imp 547 960
imp 961 89
imp 948 962
imp 963 89
imp 932 964
imp 917 965
all 966
spec 967 5 460
spec 912 1 968
+ 556 1
= 970 557
imp 971 89
all 972
imp 973 89
= 432 379
imp 975 89
all 976
imp 977 89
+ 379 1
= 979 5
imp 980 89
all 981
imp 982 89
= 432 5
imp 984 89
all 985
imp 986 89
imp 983 987
imp 978 988
= 272 17
imp 990 89
all 991
imp 992 89
= 272 5
imp 994 89
all 995
imp 996 89
imp 108 997
imp 993 998
all 999
spec 125 6 460
spec 1000 373 1001
spec 989 374 1002
mp 781 1003 460
spec 102 373 460
mp 974 1004 1005
mp 850 969 1006
mp 796 1007 460
intro 1008
intro 1009
gen 1010
gen 1011
mp 839 460 1012
mp 620 1013 460
intro 1014
mp 841 846 1015
intro 1016
mp 844 845 1017
intro 1018
mp 761 762 1019
intro 1020
mp 584 460 1021
s 274
* 1023 17
s 1024
= 393 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 6
= 112 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
= 272 1025
imp 1039 89
all 1040
imp 1041 89
+ 1030 127
= 112 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
+ 274 1
s 374
* 1052 112
s 1053
= 1051 1054
imp 1055 89
all 1056
imp 1057 89
* 1 1054
+ 1059 273
= 127 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1058 1065
imp 1066 89
= 7 1054
imp 1068 89
all 1069
imp 1070 89
+ 1059 5
= 127 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 692
imp 1067 1080
s 557
* 1082 127
s 1083
= 160 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 17
= 273 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
= 7 1084
imp 1098 89
all 1099
imp 1100 89
+ 1089 5
= 273 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 104
imp 1097 1110
all 1111
= 160 856
imp 1113 89
all 1114
imp 1115 89
+ 861 17
= 373 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 869 104
imp 1124 1125
all 1126
all 1127
= 556 331
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 329 1133
imp 1134 89
= 556 343
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 342 1140
imp 1141 89
imp 1142 104
imp 1135 1143
all 1144
all 1145
all 1146
spec 356 17 460
spec 1147 5 1148
spec 1128 271 1149
spec 1112 112 1150
spec 1081 176 1151
mp 1050 1152 460
imp 591 1038
= 7 1025
imp 1155 89
all 1156
imp 1157 89
+ 1030 5
= 112 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 594 1166
imp 1167 89
imp 1154 1168
= 1051 274
imp 1170 89
all 1171
imp 1172 89
+ 374 1
= 1174 374
imp 1175 89
all 1176
imp 1177 89
* 374 112
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 127 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
= 393 1054
imp 1194 89
all 1195
imp 1196 89
+ 1059 6
= 127 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1197 1203
imp 1204 89
imp 688 1205
imp 691 1079
imp 1207 89
imp 1206 1208
imp 1209 89
imp 1193 1210
imp 1178 1211
imp 850 836
all 1213
spec 1214 127 460
spec 1212 1 1215
spec 92 271 460
mp 1173 1216 1217
mp 620 1218 460
mp 1154 460 460
intro 1220
intro 1221
mp 1169 1219 1222
intro 1223
dne 1224
mp 591 1225 460
mp 1038 1153 1226
intro 1227
mp 593 460 1228
spec 1081 1 1151
mp 1050 1230 460
mp 1167 460 460
intro 1232
intro 1233
mp 1169 1219 1234
intro 1235
dne 1236
mp 594 1237 460
mp 1166 1231 1238
intro 1239
mp 596 1229 1240
intro 1241
mp 599 1022 1242
intro 1243
mp 602 703 1244
intro 1245
mp 702 460 1246
intro 1247
gen 1248
mp 622 636 1249
intro 1250
dne 1251
intro 1252
mp 448 460 460
intro 1254
intro 1255
mp 450 460 1256
intro 1257
dne 1258
mp 448 1253 1259
intro 1260
mp 431 460 460
intro 1262
intro 1263
mp 450 460 1264
intro 1265
dne 1266
mp 431 1261 1267
intro 1268
mp 451 460 460
intro 1270
intro 1271
mp 453 460 1272
intro 1273
dne 1274
mp 451 1269 1275
intro 1276
mp 372 460 460
intro 1278
intro 1279
mp 453 460 1280
intro 1281
dne 1282
mp 372 1277 1283
intro 1284
mp 454 1285 460
mp 605 460 1286
intro 1287
gen 1288
mp 456 460 1289
intro 1290
dne 1291
mp 533 460 1292
intro 1293
gen 1294
mp 459 460 1295
intro 1296
dne 1297
intro 1298
gen 1299
gen 1300
gen 1301
intro 1302
* 325 1
+ 1304 5
= 1305 273
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 342 1310
imp 1311 89
+ 1304 17
= 1313 273
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 329 1318
imp 1319 89
* 271 273
s 1321
= 432 1322
imp 1323 89
all 1324
imp 1325 89
* 1322 1
+ 1327 112
= 1328 373
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
= 7 1322
imp 1336 89
all 1337
imp 1338 89
+ 1327 5
= 1340 373
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 523
imp 1335 1348
* 274 373
s 1350
= 160 1351
imp 1352 89
all 1353
imp 1354 89
* 1351 1
+ 1356 17
= 1357 556
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
= 7 1351
imp 1365 89
all 1366
imp 1367 89
+ 1356 5
= 1369 556
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1368 1374
imp 1375 89
imp 1376 104
imp 1364 1377
all 1378
= 298 379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 297 1384
imp 1385 89
= 216 379
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 214 1391
imp 1392 89
imp 1393 104
imp 1386 1394
all 1395
all 1396
spec 317 127 460
spec 1397 229 1398
spec 1379 5 1399
spec 1349 1 1400
* 1 1322
+ 1402 5
= 373 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1339 1408
imp 1409 89
imp 1410 1347
* 919 1
+ 1412 5
= 1413 556
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 923 1418
imp 1419 89
imp 932 1420
all 1421
= 379 245
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 234 1427
imp 1428 89
= 236 379
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 234 1434
imp 1435 89
imp 1429 1436
all 1437
all 1438
spec 322 127 460
spec 1439 112 1440
spec 1422 17 1441
spec 1411 5 1442
mp 338 1443 460
mp 1320 1401 1444
spec 1411 1 1442
mp 350 1446 460
mp 1312 1445 1447
intro 1448
intro 1449
gen 1450
gen 1451
gen 1452
gen 1453
gen 1454
mp 357 1303 1455
intro 1456
mp 234 460 460
intro 1458
intro 1459
mp 251 460 1460
intro 1461
dne 1462
mp 234 460 1463
mp 249 460 460
intro 1465
intro 1466
mp 251 460 1467
intro 1468
dne 1469
spec 1315 1 460
* 325 5
+ 1472 17
= 1473 1
= 1 273
refl 127
law 1476
subst 1475 127 245 460 1477
= 1473 42
= 1304 330
spec 66 230 460
spec 1480 1 1481
refl 236
law 1483
subst 1479 235 244 1482 1484
subst 1474 245 127 1478 1485
mp 237 1471 1486
intro 1487
mp 1317 460 1488
intro 1489
gen 1490
mp 248 1470 1491
intro 1492
dne 1493
mp 240 1464 1494
intro 1495
intro 1496
gen 1497
gen 1498
gen 1499
gen 1500
mp 323 1457 1501
intro 1502
imp 284 89
all 1504
= 112 17
+ 279 17
= 280 1507
+ 1 127
+ 1 112
= 1509 1510
= 127 112
imp 1511 1512
+ 1 273
= 1514 13
= 273 5
imp 1515 1516
all 1517
spec 46 112 460
spec 1518 17 1519
spec 1513 279 1520
+ 606 127
= 1522 1
= 373 1
* 274 1
+ 1525 112
+ 606 112
= 1526 1527
= 1 5
= 1 17
= 8 112
imp 1531 89
all 1532
imp 1533 89
imp 1534 523
imp 121 1535
spec 202 5 460
spec 1536 1 1537
= 432 274
imp 1539 89
all 1540
imp 1541 89
= 272 374
imp 1543 89
all 1544
imp 1545 89
* 274 5
+ 1547 112
= 1548 373
+ 1525 127
= 1550 373
imp 1551 187
imp 1549 1552
imp 1546 1553
= 1051 557
imp 1555 89
all 1556
imp 1557 89
+ 482 127
= 1559 556
* 374 1
+ 1561 273
= 1562 556
imp 1563 187
imp 1560 1564
imp 1558 1565
all 1566
= 1174 658
imp 1568 89
all 1569
imp 1570 89
+ 558 273
= 1572 379
* 557 1
+ 1574 17
= 1575 379
imp 1576 187
imp 1573 1577
imp 1571 1578
all 1579
all 1580
= 272 913
imp 1582 89
all 1583
imp 1584 89
+ 659 112
= 1586 534
* 658 1
+ 1588 17
= 1589 534
imp 1590 187
imp 1587 1591
imp 1585 1592
all 1593
all 1594
all 1595
= 280 465
= 283 465
imp 1598 187
imp 1597 1599
imp 278 1600
all 1601
all 1602
all 1603
all 1604
spec 292 273 460
spec 1605 127 1606
spec 1596 17 1607
spec 1581 112 1608
spec 1567 1 1609
spec 1554 5 1610
mp 1542 1611 460
mp 284 1612 460
mp 281 1613 460
mp 108 1538 1614
= 1051 374
imp 1616 89
all 1617
imp 1618 89
= 1522 373
= 1526 373
imp 1621 1534
imp 1620 1622
imp 1619 1623
= 1174 557
imp 1625 89
all 1626
imp 1627 89
+ 482 273
= 1629 556
+ 1561 127
= 1631 556
imp 1632 187
imp 1630 1633
imp 1628 1634
all 1635
+ 557 1
= 1637 658
imp 1638 89
all 1639
imp 1640 89
+ 558 373
= 1642 379
imp 1643 1577
imp 1641 1644
all 1645
all 1646
spec 1596 112 1607
spec 1647 17 1648
spec 1636 5 1649
spec 1624 1 1650
mp 278 1651 460
mp 281 1652 460
mp 284 1653 460
mp 187 1615 1654
refl 5
law 1656
subst 1530 5 1 1655 1657
refl 1
law 1659
subst 1529 1 5 1658 1660
refl 1507
law 1662
subst 1528 5 1 1661 1663
= 1 1548
refl 283
law 1666
subst 1665 283 273 460 1667
subst 1524 283 1507 1664 1668
subst 1523 273 1507 1669 460
mp 1508 1521 1670
mp 1506 460 1671
intro 1672
gen 1673
mp 1505 460 1674
intro 1675
dne 1676
mp 37 460 1677
intro 1678
gen 1679
mp 301 460 1680
intro 1681
dne 1682
intro 1683
mp 309 460 460
intro 1685
intro 1686
mp 311 460 1687
intro 1688
dne 1689
mp 309 1684 1690
intro 1691
mp 214 460 460
intro 1693
intro 1694
mp 311 460 1695
intro 1696
dne 1697
mp 214 1692 1698
intro 1699
mp 312 1700 460
intro 1701
mp 302 460 460
intro 1703
intro 1704
mp 304 460 1705
intro 1706
dne 1707
mp 302 1702 1708
intro 1709
mp 297 460 460
intro 1711
intro 1712
mp 304 460 1713
intro 1714
dne 1715
mp 297 1710 1716
intro 1717
mp 305 1718 460
intro 1719
intro 1720
gen 1721
gen 1722
gen 1723
gen 1724
mp 318 1503 1725
intro 1726
s 1522
+ 1728 1
= 1729 1522
imp 1730 89
all 1731
imp 1732 89
spec 172 280 460
+ 1548 1
= 1735 1522
imp 1736 89
all 1737
imp 1738 89
= 1729 1548
imp 1740 89
all 1741
imp 1742 89
+ 1179 273
s 1744
+ 1745 1
* 374 17
+ 1747 127
= 1746 1748
imp 1749 89
all 1750
imp 1751 89
+ 1748 1
= 1753 5
imp 1754 89
all 1755
imp 1756 89
= 1746 5
imp 1758 89
all 1759
imp 1760 89
imp 1757 1761
imp 1752 1762
* 557 127
+ 1764 373
s 1765
+ 1766 1
= 1767 17
imp 1768 89
all 1769
imp 1770 89
= 1767 5
imp 1772 89
all 1773
imp 1774 89
imp 108 1775
imp 1771 1776
all 1777
s 280
spec 125 1779 460
spec 1778 283 1780
spec 1763 280 1781
+ 606 274
+ 1783 1
= 1784 1548
imp 1785 89
all 1786
imp 1787 89
= 1729 1783
imp 1789 89
all 1790
imp 1791 89
+ 1179 374
= 1746 1793
imp 1794 89
all 1795
imp 1796 89
+ 1793 1
= 1798 5
imp 1799 89
all 1800
imp 1801 89
imp 1802 1761
imp 1797 1803
+ 279 271
spec 1778 1805 1780
spec 1804 283 1806
+ 606 271
+ 1808 1
= 1809 1783
imp 1810 89
all 1811
imp 1812 89
= 1729 1808
imp 1814 89
all 1815
imp 1816 89
+ 1179 274
= 1746 1818
imp 1819 89
all 1820
imp 1821 89
+ 1818 1
= 1823 5
imp 1824 89
all 1825
imp 1826 89
imp 1827 1761
imp 1822 1828
+ 279 210
spec 1778 1830 1780
spec 1829 1805 1831
= 1779 1830
= 1728 1
imp 1834 1761
spec 110 1779 460
spec 1835 1830 1836
= 1 1808
addS 279 112
law 1839
refl 1830
law 1841
subst 1838 1830 1779 1840 1842
mp 1833 1837 1843
mp 1817 1832 1844
+ 606 1
= 1846 606
imp 1847 89
all 1848
imp 1849 89
+ 1179 1
= 1851 1179
imp 1852 89
all 1853
imp 1854 89
= 1051 5
imp 1856 89
all 1857
imp 1858 89
+ 1179 5
= 1823 1860
imp 1861 89
all 1862
imp 1863 89
imp 1859 1864
imp 1855 1865
+ 1764 1
= 1867 1764
imp 1868 89
all 1869
imp 1870 89
+ 1764 17
+ 1872 1
+ 1764 5
= 1873 1874
imp 1875 89
all 1876
imp 1877 89
imp 108 1878
imp 1871 1879
all 1880
* 658 273
+ 1882 1
= 1883 112
imp 1884 89
all 1885
imp 1886 89
+ 1882 17
+ 1888 1
= 1889 135
imp 1890 89
all 1891
imp 1892 89
imp 108 1893
imp 1887 1894
all 1895
all 1896
spec 144 279 460
spec 1897 279 1898
spec 1881 210 1899
spec 1866 271 1900
spec 92 279 460
mp 1850 1901 1902
mp 278 1903 460
mp 1813 1845 1904
mp 1792 1807 1905
+ 1547 1
= 1907 1548
imp 1908 89
all 1909
imp 1910 89
= 1784 1547
imp 1912 89
all 1913
imp 1914 89
= 1798 1747
imp 1916 89
all 1917
imp 1918 89
+ 1747 1
= 1920 5
imp 1921 89
all 1922
imp 1923 89
imp 1924 1802
imp 1919 1925
+ 1764 557
+ 1927 1
= 1928 17
imp 1929 89
all 1930
imp 1931 89
= 1928 5
imp 1933 89
all 1934
imp 1935 89
imp 108 1936
imp 1932 1937
all 1938
spec 125 1805 460
spec 1939 282 1940
spec 1926 283 1941
* 274 159
+ 1943 1
= 1944 1547
imp 1945 89
all 1946
imp 1947 89
= 1784 1943
imp 1949 89
all 1950
imp 1951 89
* 374 210
= 1798 1953
imp 1954 89
all 1955
imp 1956 89
+ 1953 1
= 1958 5
imp 1959 89
all 1960
imp 1961 89
imp 1962 1802
imp 1957 1963
* 271 6
spec 1939 1965 1940
spec 1964 282 1966
= 1805 1965
= 1783 1
imp 1969 1802
spec 110 1805 460
spec 1970 1965 1971
= 1 1943
mulS 271 5
law 1974
refl 1965
law 1976
subst 1973 1965 1805 1975 1977
mp 1968 1972 1978
mp 1952 1967 1979
= 1958 482
imp 1981 89
all 1982
imp 1983 89
imp 987 1984
imp 1178 1985
= 1637 557
imp 1987 89
all 1988
imp 1989 89
* 557 17
+ 1991 1
= 1992 558
imp 1993 89
all 1994
imp 1995 89
imp 108 1996
imp 1990 1997
all 1998
+ 658 1
= 2000 112
imp 2001 89
all 2002
imp 2003 89
* 658 17
+ 2005 1
= 2006 148
imp 2007 89
all 2008
imp 2009 89
imp 108 2010
imp 2004 2011
all 2012
all 2013
spec 157 271 460
spec 2014 271 2015
spec 1999 6 2016
spec 1986 1 2017
mp 1173 2018 1217
mp 195 2019 460
mp 1948 1980 2020
mp 1915 1942 2021
= 283 283
spec 1909 17 460
mp 2023 2024 1667
intro 2025
mp 1911 2022 2026
mp 1788 1906 2027
mp 1743 1782 2028
= 283 280
= 1548 1
imp 2031 1757
spec 110 283 460
spec 2032 280 2033
= 1 1522
refl 280
law 2036
subst 2035 280 273 460 2037
subst 2031 273 280 2038 460
mp 2030 2034 2039
mp 1739 2029 2040
mp 1733 1734 2041
intro 2042
imp 187 89
spec 269 1 460
spec 268 5 2045
mp 2044 2046 460
mp 195 2043 2047
intro 2048
dne 2049
intro 2050
intro 2051
intro 2052
gen 2053
gen 2054
gen 2055
gen 2056
gen 2057
gen 2058
mp 293 1727 2059
intro 2060
imp 1529 89
spec 198 1 460
spec 197 5 2063
imp 121 89
imp 2065 1534
spec 189 5 460
spec 2066 1 2067
mp 183 2068 460
mp 187 2064 2069
imp 523 121
spec 110 5 460
spec 2071 1 2072
subst 1529 1 5 460 1660
mp 104 2073 2074
mp 108 460 2075
intro 2076
mp 2062 2070 2077
intro 2078
gen 2079
gen 2080
mp 270 2061 2081
intro 2082
imp 243 89
all 2084
= 1305 17
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 342 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
* 176 5
spec 227 2096 460
spec 2095 17 2097
imp 350 89
all 2099
imp 2100 89
spec 2099 1 460
imp 1312 350
* 159 273
s 2104
= 7 2105
imp 2106 89
all 2107
imp 2108 89
* 2105 1
+ 2110 5
= 2111 373
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
* 1 2105
+ 2119 5
= 373 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2109 2125
imp 2126 89
imp 2118 2127
all 2128
= 236 556
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 234 2134
imp 2135 89
= 556 245
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 234 2141
imp 2142 89
imp 2136 2143
all 2144
all 2145
spec 256 112 460
spec 2146 17 2147
spec 2129 5 2148
spec 2103 1 2149
mp 243 2150 460
mp 252 2102 2151
intro 2152
mp 2101 460 2153
intro 2154
gen 2155
mp 2085 2098 2156
intro 2157
dne 2158
gen 2159
gen 2160
gen 2161
mp 263 2083 2162
intro 2163
mp 242 460 1460
intro 2165
dne 2166
mp 234 460 2167
mp 240 460 460
intro 2169
intro 2170
mp 242 460 2171
intro 2172
dne 2173
spec 333 1 460
= 273 1
= 1 1473
subst 2177 236 127 460 1484
subst 2176 236 245 1485 2178
mp 246 2175 2179
intro 2180
mp 335 460 2181
intro 2182
gen 2183
mp 239 2174 2184
intro 2185
dne 2186
mp 249 2168 2187
intro 2188
intro 2189
gen 2190
gen 2191
gen 2192
gen 2193
mp 257 2164 2194
intro 2195
= 216 159
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 214 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 226 2206
all 2207
= 7 159
imp 2209 89
all 2210
imp 2211 89
* 159 1
+ 2213 5
= 2214 0
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2212 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
ind 226
+ 58 0
= 2226 0
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 208 2231
imp 2232 89
spec 2222 0 460
spec 208 1 460
mp 208 460 2235
* 176 0
+ 2237 0
= 2238 0
spec 2228 0 460
* 6 0
+ 2241 0
= 2242 1
mul0 176
law 2244
add0 2237
law 2246
subst 2243 2237 0 2245 2247
mp 2239 2240 2248
intro 2249
mp 2230 2236 2250
intro 2251
mp 2233 2234 2252
intro 2253
mp 2224 2225 2254
= 7 271
imp 2256 89
all 2257
imp 2258 89
+ 282 5
= 2260 210
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2259 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
mp 220 460 460
intro 2271
intro 2272
mp 222 460 2273
intro 2274
dne 2275
= 7 274
imp 2277 89
all 2278
imp 2279 89
+ 1525 5
= 2281 271
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
= 6 210
imp 2292 89
+ 394 1
= 2294 271
imp 2295 89
all 2296
imp 2297 89
+ 282 159
= 2299 210
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
spec 2289 6 460
= 160 271
imp 2308 89
all 2309
imp 2310 89
= 159 1
imp 2312 89
+ 877 1
= 2314 5
imp 2315 89
all 2316
imp 2317 89
imp 2313 2318
imp 987 2319
spec 198 6 460
spec 2320 210 2321
mp 2311 2322 460
mp 2293 2323 460
mp 2298 460 2324
+ 215 6
= 2326 159
spec 2301 1 460
+ 279 159
= 2329 1
s 216
s 1507
= 2332 176
refl 2331
law 2334
subst 2333 216 17 460 2335
addS 215 5
law 2337
subst 2330 2331 159 2336 2338
mp 2327 2328 2339
intro 2340
mp 2303 2325 2341
intro 2342
mp 2306 2307 2343
intro 2344
mp 2291 460 2345
intro 2346
= 204 271
imp 2348 89
all 2349
imp 2350 89
+ 282 0
= 2352 210
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
spec 2289 0 460
spec 208 112 460
mp 2351 460 2361
* 210 176
+ 2363 0
= 2364 159
spec 2354 176 460
+ 1965 0
= 2367 1
+ 215 210
= 1805 1
+ 64 1
+ 64 159
= 2371 2372
= 1 271
= 1 159
refl 6
law 2376
subst 2375 6 210 460 2377
refl 210
law 2379
subst 2374 210 6 2378 2380
+ 58 6
refl 2382
law 2383
subst 2373 6 210 2381 2384
subst 2370 2326 159 2339 2385
mulS 210 1
law 2387
add0 2363
law 2389
subst 2368 2363 2369 2388 2390
subst 2368 2369 159 2386 2391
mp 2365 2366 2392
intro 2393
mp 2356 2362 2394
intro 2395
mp 2359 2360 2396
intro 2397
mp 2291 460 2398
intro 2399
mp 2293 2347 2400
intro 2401
dne 2402
mp 2291 460 2403
intro 2404
gen 2405
mp 219 2276 2406
intro 2407
dne 2408
intro 2409
mp 222 460 1695
intro 2411
dne 2412
mp 214 2410 2413
mp 2270 460 2414
intro 2415
gen 2416
mp 225 460 2417
intro 2418
dne 2419
intro 2420
gen 2421
mp 2208 2255 2422
gen 2423
mp 228 2196 2424
intro 2425
imp 97 208
spec 166 0 460
spec 2427 1 2428
spec 97 1 460
mp 97 2429 2430
gen 2431
mp 209 2426 2432
intro 2433
= 160 17
imp 2435 89
all 2436
imp 2437 89
spec 172 5 460
= 432 17
imp 2440 89
all 2441
imp 2442 89
imp 108 987
imp 2443 2444
spec 1000 1 1001
spec 2445 5 2446
imp 523 89
imp 2448 987
imp 121 2449
spec 198 5 460
spec 2450 1 2451
mp 108 2452 460
mp 191 2453 460
mp 195 2447 2454
mp 187 2455 460
mp 2438 2439 2456
intro 2457
dne 2458
intro 2459
intro 2460
gen 2461
gen 2462
mp 203 2434 2463
intro 2464
spec 181 1 460
mp 175 2466 460
= 272 112
imp 2468 89
all 2469
imp 2470 89
spec 2469 1 460
+ 271 5
= 2473 1
= 1 112
= 1 133
refl 135
law 2477
subst 2476 135 17 460 2478
refl 17
law 2480
subst 2475 17 135 2479 2481
= 2473 128
subst 1530 5 176 460 1657
+ 51 1510
+ 112 176
+ 127 6
= 1 2487
= 2487 1
+ 112 204
+ 51 5
+ 127 2491
= 2492 1
+ 51 113
+ 127 5
+ 51 2495
= 2496 204
= 128 1509
spec 15 112 460
spec 2498 1 2499
refl 2494
law 2501
subst 2497 113 1510 2500 2502
+ 127 204
+ 51 128
= 2504 2505
+ 273 8
+ 273 1
+ 5 2508
= 2507 2509
all 2510
spec 34 112 460
spec 2511 51 2512
spec 2506 1 2513
subst 2493 2494 2485 2503 2514
= 2487 128
= 6 1
+ 1 51
spec 15 1 460
spec 14 51 2519
+ 5 51
= 1 2521
= 2521 1
+ 1 0
s 2524
+ 5 0
s 2526
= 2527 176
add0 1
law 2529
refl 2525
law 2531
subst 2528 2524 1 2530 2532
addS 1 0
law 2534
subst 2523 2525 176 2533 2535
refl 2518
law 2537
subst 2522 2518 176 2536 2538
subst 2517 2518 204 2520 2539
refl 2486
law 2541
subst 2516 176 204 2540 2542
subst 2489 2490 2485 2515 2543
subst 2488 2486 2485 2544 2542
+ 51 112
+ 2546 1
+ 51 127
+ 2548 5
= 2549 1
+ 2548 1
= 2551 2505
+ 2491 1
+ 51 8
= 2553 2554
all 2555
spec 23 51 460
spec 2556 112 2557
spec 2552 1 2558
subst 2550 2494 2485 2503 2559
= 2473 13
= 271 1
+ 112 51
spec 2498 51 2499
+ 127 51
= 1 2565
= 2565 1
+ 112 0
s 2568
+ 127 0
s 2570
= 2571 176
add0 112
law 2573
refl 2569
law 2575
subst 2572 2568 112 2574 2576
addS 112 0
law 2578
subst 2567 2569 210 2577 2579
refl 2563
law 2581
subst 2566 2563 210 2580 2582
subst 2562 2563 2546 2564 2583
refl 432
law 2585
subst 2561 210 2546 2584 2586
subst 2474 2547 2485 2560 2587
subst 2474 2485 2486 2545 2588
subst 2483 176 5 2484 2589
subst 2474 135 17 2482 2590
mp 2440 2472 2591
intro 2592
mp 2471 460 2593
intro 2594
gen 2595
mp 179 2467 2596
intro 2597
dne 2598
mp 2443 460 2599
intro 2600
= 112 113
subst 1529 1 0 460 1660
= 1 2568
+ 17 0
add0 17
law 2606
refl 2605
law 2608
subst 2604 2605 17 2607 2609
subst 2602 0 1 2603 2610
subst 595 25 5 460 2611
mp 37 460 2612
intro 2613
dne 2614
mp 2443 460 2615
intro 2616
mp 175 2601 2617
intro 2618
dne 2619
mp 2443 460 2620
intro 2621
gen 2622
mp 107 460 2623
intro 2624
dne 2625
intro 2626
intro 2627
gen 2628
gen 2629
mp 199 2465 2630
intro 2631
imp 195 89
= 8 159
imp 2634 89
all 2635
imp 2636 89
imp 2633 2637
all 2638
imp 189 2639
all 2640
imp 97 89
= 8 0
imp 2643 89
all 2644
imp 2645 89
imp 2642 2646
all 2647
ind 189
mp 97 460 2430
intro 2650
dne 2651
intro 2652
gen 2653
mp 2648 2649 2654
= 25 210
imp 2656 89
all 2657
imp 2658 89
= 8 271
imp 2660 89
all 2661
imp 2662 89
spec 166 1 460
spec 165 17 2664
= 128 5
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
= 8 127
imp 2671 89
all 2672
imp 2673 89
imp 2670 2674
spec 2675 1 460
= 272 6
imp 2677 89
all 2678
imp 2679 89
imp 2669 2680
spec 166 17 460
spec 2681 1 2682
mp 121 2683 460
subst 997 176 5 2484 2684
mp 2443 460 2685
intro 2686
mp 2065 2676 2687
mp 1534 2665 2688
subst 2663 176 5 2484 2689
mp 2659 460 2690
intro 2691
gen 2692
mp 179 2467 2693
intro 2694
dne 2695
mp 2637 460 2696
intro 2697
= 8 210
imp 2699 89
all 2700
imp 2701 89
spec 97 6 460
subst 2702 0 1 2603 2703
mp 2637 460 2704
intro 2705
mp 175 2698 2706
intro 2707
dne 2708
intro 2709
gen 2710
intro 2711
gen 2712
mp 2641 2655 2713
mp 190 2632 2714
intro 2715
= 176 0
imp 2717 89
= 6 176
imp 2719 89
all 2720
imp 2721 89
imp 2718 2722
imp 181 2723
all 2724
= 0 0
imp 2726 89
= 0 176
imp 2728 89
all 2729
imp 2730 89
imp 2727 2731
ind 181
refl 0
law 2734
mp 2726 460 2735
intro 2736
dne 2737
intro 2738
mp 2732 2733 2739
= 176 176
spec 2720 1 460
refl 176
law 2743
mp 2741 2742 2744
intro 2745
intro 2746
intro 2747
gen 2748
mp 2725 2740 2749
mp 182 2716 2750
intro 2751
nz 1
law 2753
+ 5 176
= 2755 2526
+ 1 6
= 2757 2524
= 6 0
imp 2758 2759
+ 1 159
= 2761 13
= 159 5
imp 2762 2763
all 2764
spec 46 176 460
spec 2765 0 2766
spec 2760 5 2767
+ 17 6
= 2769 1
+ 159 5
= 2771 1
= 1 2605
add0 5
law 2774
refl 2526
law 2776
subst 2773 2526 5 2775 2777
subst 2772 5 2526 2778 460
+ 51 13
= 1 2771
+ 51 17
+ 2782 5
= 2783 1
+ 51 18
= 2785 204
= 25 42
spec 15 5 460
spec 2787 1 2788
refl 2554
law 2790
subst 2786 8 13 2789 2791
+ 2782 1
+ 51 25
= 2793 2794
spec 2556 5 2557
spec 2795 1 2796
subst 2784 2554 2780 2792 2797
= 2771 13
spec 2787 51 2788
+ 17 51
= 1 2801
= 2801 1
s 2605
= 2804 176
refl 2527
law 2806
subst 2805 2526 5 2775 2807
addS 5 0
law 2809
subst 2803 2527 6 2808 2810
refl 2521
law 2812
subst 2802 2521 6 2811 2813
subst 2312 2521 2491 2800 2814
refl 7
law 2816
subst 2799 6 2491 2815 2817
subst 2772 2553 2780 2798 2818
subst 2781 7 2780 2819 2817
+ 5 204
+ 17 2491
= 2822 1
+ 17 204
= 2824 2794
+ 112 8
+ 5 113
= 2826 2827
all 2828
spec 34 5 460
spec 2829 51 2830
spec 2825 1 2831
subst 2823 2554 2780 2792 2832
= 2769 25
refl 2755
law 2835
subst 2834 176 204 2540 2836
subst 2770 2821 2780 2833 2837
subst 2770 2780 7 2820 2838
subst 2770 7 2526 2779 2839
mp 2756 2768 2840
mp 2717 2754 2841
mp 89 460 2842
intro 2843
gen 2844
mp 170 460 2845
intro 2846
dne 2847
intro 2848
gen 2849
mp 173 2752 2850
intro 2851
= 432 159
imp 2853 89
all 2854
imp 2855 89
spec 2854 1 460
+ 210 5
= 2858 176
= 1 135
refl 25
law 2861
subst 2860 25 5 460 2862
subst 1530 5 25 2863 1657
= 2858 1
+ 51 42
s 25
s 135
= 1 2868
= 2868 1
+ 42 51
+ 5 112
+ 2872 51
= 2873 1
+ 1 2782
= 2821 2554
spec 34 1 460
spec 33 51 2877
spec 2876 17 2878
+ 1 2801
+ 5 2563
= 2881 8
= 113 1510
spec 15 17 460
spec 2883 51 2884
refl 2880
law 2886
subst 2882 2801 2782 2885 2887
+ 2872 1
= 2889 2827
spec 23 1 460
spec 22 17 2891
spec 2890 51 2892
subst 2874 2880 2875 2888 2893
subst 2874 2875 2866 2879 2894
s 42
= 1 2873
+ 42 0
s 2898
+ 2872 0
s 2900
= 2901 176
add0 42
law 2903
refl 2899
law 2905
subst 2902 2898 42 2904 2906
addS 42 0
law 2908
subst 2874 2899 2896 2907 2909
refl 2871
law 2911
subst 2897 2871 2896 2910 2912
= 2868 176
spec 2883 1 2884
refl 2867
law 2916
subst 2914 25 42 2915 2917
subst 2870 2896 2871 2913 2918
subst 2870 2871 2866 2895 2919
subst 2869 2867 2866 2920 2917
+ 2546 5
= 2922 1
+ 51 135
= 2924 204
refl 2794
law 2926
subst 2925 25 42 2915 2927
= 2547 2494
spec 2556 17 2557
spec 2929 1 2930
subst 2923 2794 2866 2928 2931
= 2858 13
= 210 1
= 1 2563
= 2563 1
= 2569 176
refl 2804
law 2938
subst 2937 2605 17 2607 2939
addS 17 0
law 2941
subst 2936 2804 159 2940 2942
refl 2801
law 2944
subst 2935 2801 159 2943 2945
subst 2934 2801 2782 2885 2946
refl 160
law 2948
subst 2933 159 2782 2947 2949
subst 2865 2793 2866 2932 2950
subst 2865 2866 2867 2921 2951
subst 2859 25 5 2864 2952
mp 161 2857 2953
intro 2954
mp 2856 460 2955
intro 2956
gen 2957
mp 107 460 2958
intro 2959
dne 2960
intro 2961
gen 2962
gen 2963
mp 167 2852 2964
intro 2965
* 273 112
+ 2967 1
= 2968 146
imp 2969 89
all 2970
imp 2971 89
* 373 127
+ 2973 1
= 2974 2967
imp 2975 89
all 2976
imp 2977 89
* 5 112
* 127 1
+ 2979 2980
+ 2967 2981
= 2982 146
spec 2976 2981 460
* 17 127
+ 2985 64
+ 2973 2986
* 1 112
= 2987 2988
+ 273 5
+ 373 17
= 1 2991
refl 2990
law 2993
subst 2992 2990 127 460 2994
subst 1475 127 2990 2995 1477
* 2991 5
+ 2985 2997
+ 2973 2998
* 2991 1
= 2999 3000
= 1 2495
refl 113
law 3003
subst 3002 113 17 460 3004
subst 2475 17 113 3005 2481
= 2999 1
* 1 273
* 112 273
+ 2979 3009
+ 3008 3010
+ 64 3011
* 2990 113
* 2991 2495
= 1 3014
= 3014 1
+ 5 273
* 3017 1510
+ 17 373
+ 5 127
* 3019 3020
= 3021 1
+ 64 2979
+ 3008 3009
+ 3023 3024
* 5 17
+ 3026 2985
* 5 373
* 127 373
+ 3028 3029
+ 3027 3030
= 3031 1
+ 2979 3024
+ 64 3033
+ 2985 3030
+ 3026 3035
+ 3026 1
= 3036 3037
+ 3028 1
+ 2985 3039
+ 2985 1
+ 3028 3041
= 3040 3042
+ 3009 8
+ 3009 1
+ 5 3045
= 3044 3046
all 3047
spec 34 2979 460
spec 3048 3008 3049
spec 3043 3009 3050
refl 3034
law 3052
subst 3038 3033 3011 3051 3053
+ 3027 1
+ 3026 3041
= 3055 3056
* 17 112
+ 3058 5
+ 3059 1
+ 3058 8
= 3060 3061
all 3062
spec 23 64 460
spec 3063 2979 3064
spec 3057 3024 3065
subst 3032 3034 3012 3054 3066
* 5 1510
* 273 1510
+ 3068 3069
* 17 3020
* 373 3020
+ 3071 3072
= 3073 1
+ 3023 3069
+ 3027 3072
= 3076 3055
= 3072 1
* 273 1
+ 3079 2967
* 373 5
+ 3081 2973
= 3082 1
+ 3008 2967
+ 3028 2973
= 3085 3039
* 373 1
* 1 373
= 3087 3088
spec 66 273 460
spec 3089 112 3090
refl 3084
law 3092
subst 3086 2967 3009 3091 3093
+ 1 2973
= 3082 3095
spec 3089 1 3090
refl 3080
law 3098
subst 3096 3079 3008 3097 3099
subst 3083 3084 3024 3094 3100
* 373 8
+ 3081 3087
= 3102 3103
* 556 8
* 556 5
* 556 1
+ 3106 3107
= 3105 3108
all 3109
spec 74 273 460
spec 3110 1 3111
spec 3104 112 3112
subst 3078 3080 3024 3101 3113
refl 3075
law 3115
subst 3077 3069 3024 3114 3116
+ 1 3072
= 3073 3118
= 3071 1
+ 59 2979
+ 69 2985
+ 1 2985
= 3122 3123
* 1 17
= 70 3125
spec 66 5 460
spec 3126 1 3127
refl 3121
law 3129
subst 3124 59 64 3128 3130
* 112 8
* 112 1
+ 148 3133
= 3132 3134
all 3135
spec 74 5 460
spec 3136 1 3137
spec 72 112 3138
subst 3120 3121 3023 3131 3139
refl 3070
law 3141
subst 3119 3068 3023 3140 3142
subst 3074 3075 3025 3117 3143
* 3019 1
+ 70 3087
= 3145 3146
* 135 1
+ 3133 59
= 3148 3149
all 3150
spec 80 5 460
spec 3151 273 3152
spec 3147 1510 3153
subst 3022 3070 3025 3144 3154
subst 3022 3025 3012 3067 3155
* 3017 113
* 3019 2495
= 3158 3145
refl 3157
law 3160
subst 3159 113 1510 2500 3161
* 1 2495
= 3014 3163
+ 373 1
+ 1 373
= 3165 3166
spec 15 273 460
spec 3167 5 3168
refl 3013
law 3170
subst 3164 2990 3017 3169 3171
subst 3016 3157 3018 3162 3172
subst 3016 3018 3012 3156 3173
subst 3015 3013 3012 3174 3171
+ 3008 2979
+ 64 3176
+ 3009 3177
+ 3028 2985
+ 3026 3179
+ 3029 3180
= 3181 1
+ 3009 3176
+ 64 3183
+ 3029 3179
+ 3026 3185
= 3186 3037
= 3185 1
+ 3009 2979
+ 3008 3189
+ 3029 2985
+ 3028 3191
= 3192 3039
+ 3029 1
+ 1 3029
= 3194 3195
spec 15 3009 460
spec 3196 2979 3197
refl 3190
law 3199
subst 3193 3189 3010 3198 3200
+ 3029 3039
+ 3028 3194
= 3202 3203
* 273 556
+ 3205 8
+ 3205 1
+ 5 3207
= 3206 3208
all 3209
spec 34 3009 460
spec 3210 3008 3211
spec 3204 2979 3212
subst 3188 3190 3011 3201 3213
refl 3184
law 3215
subst 3187 3183 3011 3214 3216
+ 3029 3037
+ 3026 3194
= 3218 3219
spec 3210 64 3211
spec 3220 3176 3221
subst 3182 3184 3012 3217 3222
* 2990 1
+ 2979 3224
+ 3009 3225
+ 3029 2998
= 3227 3194
= 2998 1
+ 64 3008
+ 2979 3230
+ 3026 3028
+ 2985 3232
= 3233 1
+ 2979 3008
+ 64 3235
+ 2985 3028
+ 3026 3237
= 3238 3037
= 3041 3123
spec 15 2979 460
spec 3240 3008 3241
refl 3236
law 3243
subst 3239 3235 3176 3242 3244
+ 2985 3037
= 3246 3056
spec 3048 64 3049
spec 3247 3008 3248
subst 3234 3236 3177 3245 3249
= 2998 3041
= 2997 1
* 3017 1
* 3019 5
= 3254 1
+ 59 3079
+ 69 3081
= 3257 1
+ 64 3079
+ 3026 3081
= 3260 3037
refl 3259
law 3262
subst 3261 3079 3008 3097 3263
+ 1 3081
= 3257 3265
refl 3256
law 3267
subst 3266 59 64 3128 3268
subst 3258 3259 3230 3264 3269
spec 3147 1 3153
subst 3255 3256 3230 3270 3271
= 2997 64
refl 3224
law 3274
subst 3273 2990 3017 3169 3275
subst 3252 3253 3230 3272 3276
refl 3225
law 3278
subst 3251 3224 3230 3277 3279
subst 3229 3231 3177 3250 3280
refl 3226
law 3282
subst 3228 3225 3177 3281 3283
+ 1 2998
= 2999 3285
+ 2967 3225
refl 3287
law 3288
subst 3286 2967 3009 3091 3289
subst 3007 3226 3178 3284 3290
subst 3007 3178 3012 3223 3291
subst 3007 3012 3013 3175 3292
subst 3001 113 17 3006 3293
subst 2989 2990 127 2996 3294
mp 2983 2984 3295
intro 3296
mp 2978 460 3297
intro 3298
gen 3299
mp 116 460 3300
intro 3301
dne 3302
mp 2972 460 3303
intro 3304
gen 3305
mp 131 460 3306
intro 3307
dne 3308
intro 3309
intro 3310
gen 3311
gen 3312
gen 3313
gen 3314
mp 158 2966 3315
intro 3316
+ 273 112
+ 3318 1
= 3319 133
imp 3320 89
all 3321
imp 3322 89
+ 373 127
+ 3324 1
= 3325 3318
imp 3326 89
all 3327
imp 3328 89
+ 3318 8
= 3330 133
spec 3327 8 460
+ 3324 18
= 3333 1510
+ 2991 1
= 3333 3335
= 3333 1
+ 112 273
+ 5 3338
+ 1 3339
+ 2990 113
+ 2991 2495
= 1 3342
= 3342 1
+ 3017 1510
+ 3019 3020
= 3346 1
+ 1 3338
+ 5 3348
spec 2829 1 2830
spec 32 3338 3350
+ 273 1510
+ 5 3352
+ 373 3020
+ 17 3354
= 3355 25
= 3354 1
+ 1 3318
+ 5 3324
= 3359 8
spec 3167 112 3168
refl 3358
law 3362
subst 3360 3318 3338 3361 3363
+ 373 8
+ 5 3165
= 3365 3366
+ 556 8
+ 5 970
= 3368 3369
all 3370
spec 34 273 460
spec 3371 1 3372
spec 3367 112 3373
subst 3357 3358 3348 3364 3374
refl 3353
law 3376
subst 3356 3352 3348 3375 3377
+ 3019 1
+ 17 3165
= 3379 3380
+ 135 1
= 3382 2826
all 3383
spec 23 5 460
spec 3384 273 3385
spec 3381 1510 3386
subst 3347 3353 3349 3378 3387
subst 3347 3349 3340 3351 3388
+ 3017 113
+ 3019 2495
= 3391 3379
refl 3390
law 3393
subst 3392 113 1510 2500 3394
+ 1 2495
= 3342 3396
refl 3341
law 3398
subst 3397 2990 3017 3169 3399
subst 3344 3390 3345 3395 3400
subst 3344 3345 3340 3389 3401
subst 3343 3341 3340 3402 3399
+ 3338 13
+ 127 373
+ 5 17
+ 3405 3406
= 3407 1
+ 1 3017
+ 112 3409
+ 5 3019
+ 127 3411
= 3412 1
+ 112 3017
+ 1 3414
+ 127 3019
+ 5 3416
= 3417 8
+ 127 25
+ 17 128
= 3419 3420
spec 2511 5 2512
spec 3421 273 3422
refl 3415
law 3424
subst 3418 3414 3339 3423 3425
+ 127 8
+ 5 128
= 3427 3428
spec 2511 1 2512
spec 3429 3017 3430
subst 3413 3415 3340 3426 3431
+ 273 13
+ 112 3433
+ 373 3406
+ 127 3435
= 3436 128
= 3435 1
+ 1 2990
+ 5 2991
= 3440 8
refl 3439
law 3442
subst 3441 2990 3017 3169 3443
spec 3367 5 3373
subst 3438 3439 3409 3444 3445
refl 3434
law 3447
subst 3437 3433 3409 3446 3448
+ 3405 1
+ 127 3165
= 3450 3451
+ 2990 1
= 3453 2507
all 3454
spec 23 112 460
spec 3455 273 3456
spec 3452 13 3457
subst 3408 3434 3410 3449 3458
subst 3408 3410 3340 3432 3459
+ 3338 8
+ 3405 18
= 3462 3450
refl 3461
law 3464
subst 3463 8 13 2789 3465
+ 1 18
= 3333 3467
refl 3330
law 3469
subst 3468 3318 3338 3361 3470
subst 3337 3461 3404 3466 3471
subst 3337 3404 3340 3460 3472
subst 3337 3340 3341 3403 3473
subst 3336 113 17 3006 3474
subst 3334 2990 127 2996 3475
mp 3331 3332 3476
intro 3477
mp 3329 460 3478
intro 3479
gen 3480
mp 116 460 3481
intro 3482
dne 3483
mp 3323 460 3484
intro 3485
gen 3486
mp 131 460 3487
intro 3488
dne 3489
intro 3490
intro 3491
gen 3492
gen 3493
gen 3494
gen 3495
mp 145 3317 3496
intro 3497
= 128 17
imp 3499 89
all 3500
imp 3501 89
= 2508 112
imp 3503 89
all 3504
imp 3505 89
= 3427 17
spec 3504 8 460
+ 273 18
= 3509 1
= 3509 13
= 1 127
+ 273 17
= 1 3513
refl 2495
law 3515
subst 3514 2495 112 460 3516
refl 112
law 3518
subst 3512 112 2495 3517 3519
+ 1 3020
+ 2495 1
+ 3513 5
= 1 3523
= 3523 1
+ 3020 1
+ 17 273
+ 3527 5
= 3528 1
+ 5 1509
spec 32 127 3350
+ 17 2990
= 3532 25
= 2508 1514
spec 15 127 460
spec 3534 1 3535
refl 3428
law 3537
subst 3533 128 1509 3536 3538
+ 3527 1
+ 17 2508
= 3540 3541
spec 3384 127 3385
spec 3542 1 3543
subst 3529 3428 3530 3539 3544
subst 3529 3530 3521 3531 3545
= 3523 13
spec 3534 5 3535
refl 3522
law 3549
subst 3547 2495 3020 3548 3550
subst 3525 3526 3521 3546 3551
subst 3524 3522 3521 3552 3550
+ 127 13
+ 273 3406
= 3555 1
+ 5 3513
= 3557 8
refl 3396
law 3559
subst 3558 2495 3020 3548 3560
all 3367
spec 34 127 460
spec 3562 1 3563
spec 2510 5 3564
subst 3556 3396 3521 3561 3565
= 3509 2508
refl 3427
law 3568
subst 3567 8 13 2789 3569
subst 3510 3554 3521 3566 3570
subst 3510 3521 3522 3553 3571
subst 3511 2495 112 3520 3572
subst 3510 113 17 3006 3573
mp 3507 3508 3574
intro 3575
mp 3506 460 3576
intro 3577
gen 3578
mp 116 460 3579
intro 3580
dne 3581
mp 3502 460 3582
intro 3583
gen 3584
mp 116 460 3585
intro 3586
dne 3587
intro 3588
intro 3589
gen 3590
gen 3591
gen 3592
mp 126 3498 3593
intro 3594
= 2526 1
spec 106 0 460
= 2605 1
subst 3598 5 1 460 2775
mp 3596 3597 3599
intro 3600
intro 3601
gen 3602
gen 3603
mp 111 3595 3604
intro 3605
= 2518 176
spec 100 51 460
= 1 6
subst 3609 176 204 2540 2744
subst 2523 204 176 3610 2520
mp 3607 3608 3611
intro 3612
gen 3613
mp 103 3606 3614
intro 3615
spec 95 1 460
spec 3 1 460
mp 3 3617 3618
intro 3619
gen 3620
mp 98 3616 3621
intro 3622
= 2524 1
spec 90 0 460
mp 3624 3625 2530
intro 3626
gen 3627
mp 93 3623 3628
intro 3629
* 69 176
* 5 176
* 17 3632
= 3631 3633
imp 84 3634
all 3635
* 59 0
* 1 0
* 5 3638
= 3637 3639
ind 84
* 69 0
= 3642 1
= 0 1
* 5 0
* 17 0
= 3646 70
= 1 3645
mul0 1
law 3649
refl 3638
law 3651
subst 3648 3638 0 3650 3652
refl 3645
law 3654
subst 3647 0 3638 3653 3655
= 1 3646
mul0 5
law 3658
subst 3657 3645 0 3659 3655
subst 3644 3645 3639 3656 3660
mul0 59
law 3662
subst 3643 0 3639 3661 3663
mp 3640 3641 3664
* 112 17
* 3666 6
= 3667 1
+ 82 69
* 3666 5
+ 3670 3666
= 3671 1
+ 83 69
* 112 69
+ 3674 3666
= 3675 1
+ 59 5
* 17 3677
+ 69 17
* 112 3679
= 3680 3133
* 17 6
= 1 3682
mulS 5 1
law 3684
refl 3632
law 3686
subst 3683 3632 3677 3685 3687
refl 3678
law 3689
subst 3681 3677 3632 3688 3690
= 1 3680
+ 69 1
* 112 3693
+ 3674 3133
= 3694 3695
* 127 8
* 127 5
+ 3698 2980
= 3697 3699
all 3700
spec 74 17 460
spec 3701 59 3702
spec 3696 5 3703
subst 3692 3678 3673 3704 3690
subst 3676 3678 3633 3691 3705
+ 1 3666
= 3671 3707
refl 3669
law 3709
subst 3708 82 83 460 3710
subst 3672 3673 3633 3706 3711
mulS 69 1
law 3713
subst 3668 3669 3633 3712 3714
intro 3715
gen 3716
mp 3636 3665 3717
gen 3718
gen 3719
mp 87 3630 3720
intro 3721
+ 112 17
* 3723 5
= 3724 1
* 1 18
* 5 3723
= 3727 1
+ 3125 64
+ 2979 3026
= 3730 1
+ 70 64
+ 148 3026
+ 148 1
= 3733 3734
spec 66 1 460
spec 65 5 3736
refl 3732
law 3738
subst 3735 64 59 3737 3739
+ 1 3026
= 3730 3741
spec 65 17 3736
refl 3729
law 3744
subst 3742 3125 70 3743 3745
subst 3731 3732 77 3740 3746
* 5 113
+ 2979 59
= 3748 3749
spec 74 1 460
spec 73 17 3751
spec 3750 5 3752
subst 3728 3729 77 3747 3753
* 3723 1
* 1 3723
= 3755 3756
spec 66 18 460
spec 3757 1 3758
subst 3725 3726 77 3754 3759
gen 3760
gen 3761
gen 3762
mp 81 3722 3763
intro 3764
* 17 2755
* 17 176
+ 69 3767
= 3766 3768
imp 72 3769
all 3770
* 5 2524
+ 59 3645
= 3772 3773
ind 72
* 17 2526
= 3776 1
= 69 1
+ 59 0
+ 69 0
= 3780 3693
refl 3779
law 3782
subst 3781 0 3645 3660 3783
= 1 3780
add0 59
law 3786
subst 3785 3779 59 3787 3783
subst 3778 3779 3773 3784 3788
= 3776 70
refl 3772
law 3791
subst 3790 2524 1 2530 3792
subst 3777 59 3773 3789 3793
mp 3774 3775 3794
* 112 2769
= 3796 1
* 17 9
s 18
* 112 3799
= 3800 1
+ 68 17
* 112 18
+ 3803 112
= 3804 1
+ 71 17
+ 3666 148
+ 3807 112
= 3808 1
+ 70 17
+ 69 3810
+ 148 112
+ 3666 3812
+ 3666 1
= 3813 3814
* 112 6
= 1 3816
mulS 17 1
law 3818
refl 3767
law 3820
subst 3817 3767 3810 3819 3821
refl 3811
law 3823
subst 3815 3810 3767 3822 3824
+ 3807 1
+ 3666 3734
= 3826 3827
* 127 112
+ 3829 5
+ 3830 1
+ 3829 8
= 3831 3832
all 3833
spec 23 69 460
spec 3834 70 3835
spec 3828 17 3836
subst 3809 3811 3768 3825 3837
= 3804 1510
refl 3802
law 3840
subst 3839 68 71 460 3841
subst 3805 3806 3768 3838 3842
mulS 17 8
law 3844
subst 3801 3802 3768 3843 3845
= 3796 3133
addS 5 1
law 3848
refl 3766
law 3850
subst 3847 2755 9 3849 3851
subst 3797 3798 3768 3846 3852
intro 3853
gen 3854
mp 3771 3795 3855
gen 3856
gen 3857
mp 75 3765 3858
intro 3859
= 3632 2096
imp 65 3861
all 3862
= 3638 48
ind 65
= 3645 1
* 0 5
= 1 3867
spec 49 1 460
refl 48
law 3870
subst 3868 48 0 3869 3871
subst 3866 0 48 3872 3650
mp 3864 3865 3873
= 3682 1
= 3679 1
+ 64 5
* 6 17
= 1 3878
spec 62 1 460
spec 61 5 3880
refl 2096
law 3882
subst 3879 2096 3877 3881 3883
= 3679 42
refl 3677
law 3886
subst 3885 59 64 460 3887
subst 3876 3877 2096 3884 3888
subst 3875 3677 2096 3889 3685
intro 3890
gen 3891
mp 3863 3874 3892
gen 3893
mp 67 3860 3894
intro 3895
* 6 176
+ 3632 176
= 3897 3898
imp 61 3899
all 3900
+ 3638 0
= 2237 3902
ind 61
= 2241 1
+ 3645 0
= 1 3906
add0 3638
law 3908
refl 3902
law 3910
subst 3907 3902 3638 3909 3911
subst 3644 3638 3902 3912 3653
subst 3905 0 3902 3913 2245
mp 3903 3904 3914
* 159 6
= 3916 1
* 159 5
+ 3918 159
= 3919 1
+ 60 6
+ 69 5
+ 3922 159
= 3923 1
+ 60 5
s 3925
+ 3922 17
s 3927
= 3928 1
+ 3677 1
s 3930
+ 3679 5
s 3932
= 3933 1
+ 3677 176
+ 3679 6
= 3936 2757
refl 3935
law 3938
subst 3937 3677 3632 3688 3939
= 1 3936
addS 3677 1
law 3942
subst 3941 3935 3931 3943 3939
subst 3934 3935 3898 3940 3944
= 3928 176
+ 3922 1
+ 3693 5
= 3947 3948
+ 3666 5
+ 3950 1
+ 3814 5
= 3951 3952
all 3953
spec 29 59 460
spec 3954 1 3955
spec 3949 5 3956
refl 3926
law 3958
subst 3946 3925 3930 3957 3959
subst 3929 3931 3898 3945 3960
addS 60 5
law 3962
subst 3924 3926 3898 3961 3963
= 3919 2761
subst 3965 58 60 460 2384
subst 3920 3921 3898 3964 3966
mulS 6 1
law 3968
subst 3917 2382 3898 3967 3969
intro 3970
gen 3971
mp 3901 3915 3972
gen 3973
mp 63 3896 3974
intro 3975
* 51 176
= 3977 176
imp 56 3978
all 3979
* 51 0
= 3981 0
ind 56
mul0 51
law 3984
mp 3982 3983 3985
* 51 6
= 3987 1
+ 55 51
+ 358 51
= 3990 1
+ 55 0
s 3992
+ 358 0
s 3994
= 3995 1
s 55
= 359 176
refl 3997
law 3999
subst 3998 55 1 460 4000
= 3995 176
add0 55
law 4003
refl 3993
law 4005
subst 4002 3992 55 4004 4006
subst 3996 3997 176 4001 4007
addS 55 0
law 4009
subst 3991 3993 176 4008 4010
mulS 51 1
law 4012
subst 3988 3989 176 4011 4013
intro 4014
gen 4015
mp 3980 3986 4016
mp 57 3976 4017
intro 4018
* 5 51
= 4020 1
+ 3638 1
+ 3645 5
= 4023 1
= 4023 13
refl 4022
law 4026
subst 4025 3638 0 3650 4027
subst 4024 2 1 3618 4028
mulS 1 0
law 4030
subst 4021 4022 1 4029 4031
gen 4032
mp 54 4019 4033
intro 4034
* 0 176
= 4036 0
imp 49 4037
all 4038
* 0 0
= 4040 0
ind 49
mul0 0
law 4043
mp 4041 4042 4044
* 0 6
= 4046 1
+ 48 0
+ 3867 0
= 4049 1
add0 48
law 4051
subst 4050 48 0 460 4052
mulS 0 1
law 4054
subst 4047 4048 0 4053 4055
intro 4056
gen 4057
mp 4039 4045 4058
mp 50 4035 4059
intro 4060
= 113 25
imp 4062 1506
= 128 8
= 127 5
imp 4064 4065
all 4066
spec 40 17 460
spec 4067 5 4068
spec 4063 1 4069
= 135 1
= 2872 1
spec 14 5 2519
subst 4072 13 8 4073 460
subst 4071 42 8 4074 2915
mp 36 4070 4075
intro 4076
gen 4077
gen 4078
gen 4079
mp 47 4061 4080
intro 4081
+ 17 176
= 4083 2755
imp 4084 37
imp 38 4085
all 4086
= 2526 2524
imp 4088 104
ind 38
subst 3598 2524 1 2530 460
subst 523 2526 1 4091 2778
intro 4092
mp 4089 4090 4093
= 2867 9
inj 25 8
law 4096
+ 112 6
= 4098 1
subst 4099 2755 9 3849 460
= 1 4098
addS 17 1
law 4102
refl 4083
law 4104
subst 4101 4083 2867 4103 4105
subst 2870 4083 9 4100 4106
mp 4095 4097 4107
mp 36 460 4108
intro 4109
intro 4110
gen 4111
mp 4087 4094 4112
gen 4113
gen 4114
mp 41 4082 4115
intro 4116
+ 112 18
= 4118 1
+ 3723 5
= 4120 1
+ 3406 1
+ 17 112
+ 4123 1
+ 17 113
= 4124 4125
spec 3384 17 3385
spec 4126 1 4127
= 4120 13
spec 2883 5 2884
refl 19
law 4131
subst 4129 18 3406 4130 4132
subst 4121 4122 31 4128 4133
= 1 4120
+ 3723 1
+ 112 25
= 4136 4137
= 3522 3427
all 4139
spec 23 17 460
spec 4140 5 4141
spec 4138 1 4142
subst 4135 19 20 4143 4132
subst 4119 19 31 4134 4144
gen 4145
gen 4146
gen 4147
mp 35 4117 4148
intro 4149
+ 17 13
+ 135 17
= 1 4152
spec 4140 1 4141
spec 3383 5 4154
refl 26
law 4156
subst 4153 26 4151 4155 4157
= 4118 113
refl 20
law 4160
subst 4159 8 13 2789 4161
subst 4119 4151 26 4158 4162
subst 4121 20 26 4163 4143
gen 4164
gen 4165
gen 4166
mp 30 4150 4167
intro 4168
+ 18 176
+ 17 2755
= 4170 4171
imp 21 4172
all 4173
+ 8 0
+ 5 2524
= 4175 4176
ind 21
+ 18 0
= 4179 1
= 18 25
= 1 2526
refl 2524
law 4183
subst 4182 2524 1 2530 4184
refl 8
law 4186
subst 4181 1 2524 4185 4187
add0 8
law 4189
subst 4180 8 4176 4188 4190
mp 4177 4178 4191
+ 3723 6
= 4193 1
s 19
s 4120
= 4196 1
s 20
s 4118
= 4199 1
+ 17 9
+ 112 3799
= 4202 113
= 1 2769
subst 4204 2755 9 3849 2836
refl 4201
law 4206
subst 4203 9 2755 4205 4207
= 1 4202
addS 17 8
law 4210
subst 4209 4201 4198 4211 4207
subst 4200 4201 4171 4208 4212
= 4196 176
refl 4195
law 4215
subst 4214 19 20 460 4216
subst 4197 4198 4171 4213 4217
addS 18 1
law 4219
subst 4194 4195 4171 4218 4220
intro 4221
gen 4222
mp 4174 4192 4223
gen 4224
gen 4225
mp 24 4169 4226
intro 4227
+ 176 5
= 2755 4229
imp 14 4230
all 4231
= 2524 2
ind 14
+ 0 5
= 1 4235
refl 2
law 4237
subst 4236 2 1 3618 4238
subst 3596 1 2 4239 2530
mp 4233 4234 4240
= 3799 1
s 13
+ 6 17
= 1 4244
spec 11 1 460
spec 10 5 4246
refl 4229
law 4248
subst 4245 4229 4243 4247 4249
= 3799 176
refl 9
law 4252
subst 4251 8 13 460 4253
subst 4242 4243 4229 4250 4254
subst 2770 9 4229 4255 3849
intro 4256
gen 4257
mp 4232 4241 4258
gen 4259
mp 16 4228 4260
intro 4261
+ 6 176
s 2755
= 4263 4264
imp 10 4265
all 4266
+ 176 0
= 4268 2525
ind 10
+ 6 0
= 4271 1
subst 2719 1 2524 4185 2744
add0 176
law 4274
subst 4272 176 2525 4273 4275
mp 4269 4270 4276
+ 159 6
= 4278 1
s 7
s 2771
= 4281 1
s 9
s 3799
= 4284 176
refl 4283
law 4286
subst 4285 9 2755 4205 4287
= 4281 176
refl 4280
law 4290
subst 4289 7 9 460 4291
subst 4282 4283 4264 4288 4292
addS 6 1
law 4294
subst 4279 4280 4264 4293 4295
intro 4296
gen 4297
mp 4267 4277 4298
gen 4299
mp 12 4262 4300
intro 4301
+ 0 176
= 4303 176
imp 3 4304
all 4305
+ 0 0
= 4307 0
ind 3
add0 0
law 4310
mp 4308 4309 4311
+ 0 6
= 4313 1
s 2
s 4235
= 4316 176
refl 4315
law 4318
subst 4317 2 1 460 4319
addS 0 1
law 4321
subst 4314 4315 176 4320 4322
intro 4323
gen 4324
mp 4306 4312 4325
mp 4 4302 4326"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (n2 = (Nat.succ n3))) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → False) → (n2 = n3)) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ (((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → (n2 = (Nat.succ n3))) ∧ (((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → False) → (n2 = n3))))))))) :=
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
