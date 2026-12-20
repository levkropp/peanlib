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
v n9
= 48 132
imp 133 8
all 134
imp 135 8
imp 136 59
all 137
imp 138 79
imp 138 8
imp 140 93
imp 141 8
imp 139 142
imp 143 8
imp 47 144
imp 28 145
all 146
all 147
imp 148 120
imp 149 8
imp 150 8
imp 21 151
imp 152 8
imp 153 8
all 154
imp 155 8
imp 156 8
all 157
imp 158 8
v n8
+ 160 24
= 23 161
imp 162 8
all 163
imp 164 8
imp 165 145
all 166
all 167
v n5
+ 169 31
s 170
+ 171 2
+ 24 38
s 173
* 174 4
s 175
= 172 176
imp 177 8
all 178
imp 179 8
* 2 176
+ 181 170
= 12 182
imp 183 8
all 184
imp 185 8
imp 186 8
imp 180 187
imp 188 8
imp 189 8
imp 168 190
imp 191 8
imp 192 8
imp 21 193
imp 194 8
imp 195 8
all 196
imp 197 8
imp 198 8
all 199
imp 200 8
imp 159 201
all 202
all 203
imp 131 204
all 205
all 206"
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
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
+ 51 1
* 51 5
s 347
= 346 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 0
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 174 0
imp 362 89
all 363
imp 364 89
v n7
= 59 366
imp 367 89
all 368
imp 369 89
= 59 117
imp 371 89
all 372
imp 373 89
= 1 51
imp 374 375
imp 370 376
all 377
s 6
+ 379 1
s 173
* 381 117
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 6
= 132 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 378 396
imp 378 89
= 7 383
imp 399 89
all 400
imp 401 89
+ 388 5
= 132 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 402 408
imp 409 89
imp 398 410
imp 411 89
imp 397 412
imp 413 89
imp 297 414
imp 365 415
all 416
all 417
+ 251 1
= 419 348
imp 420 89
all 421
imp 422 89
+ 353 117
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 361 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 196
all 444
all 445
= 346 6
imp 447 89
all 448
imp 449 89
all 450
= 269 17
imp 452 89
all 453
imp 454 89
imp 455 89
imp 268 456
imp 457 89
imp 458 89
all 459
imp 460 89
all 461
all 462
imp 306 297
all 464
all 465
all 466
all 467
imp 297 89
all 469
imp 470 89
all 471
all 472
all 473
v n6
s 475
= 174 476
imp 477 89
all 478
imp 479 89
v n8
= 59 481
imp 482 89
all 483
imp 484 89
imp 485 376
all 486
imp 487 396
imp 487 89
imp 489 410
imp 490 89
imp 488 491
imp 492 89
imp 297 493
imp 480 494
all 495
all 496
s 228
* 498 5
s 499
= 419 500
imp 501 89
all 502
imp 503 89
* 1 500
+ 505 117
= 17 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
imp 513 89
imp 497 514
imp 515 89
imp 516 89
imp 361 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
= 174 366
imp 526 89
all 527
imp 528 89
v n9
= 59 530
imp 531 89
all 532
imp 533 89
imp 534 376
all 535
imp 536 396
imp 536 89
imp 538 410
imp 539 89
imp 537 540
imp 541 89
imp 297 542
imp 529 543
all 544
all 545
* 231 5
s 547
= 419 548
imp 549 89
all 550
imp 551 89
* 1 548
+ 553 117
= 17 554
imp 555 89
all 556
imp 557 89
imp 558 89
imp 552 559
imp 560 89
imp 561 89
imp 546 562
imp 563 89
imp 564 89
imp 361 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
= 59 230
imp 574 89
all 575
imp 576 89
= 59 132
imp 578 89
all 579
imp 580 89
imp 581 375
imp 577 582
all 583
imp 584 199
imp 584 89
imp 586 109
imp 587 89
imp 585 588
imp 589 89
imp 590 89
imp 573 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 525 596
all 597
all 598
all 599
= 229 548
imp 601 89
all 602
imp 603 89
+ 553 132
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
imp 612 89
imp 546 613
imp 614 89
imp 615 89
imp 361 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 573 109
imp 624 625
all 626
all 627
all 628
all 629
= 59 475
imp 631 89
all 632
imp 633 89
imp 634 376
all 635
imp 636 396
imp 636 89
imp 638 410
imp 639 89
imp 637 640
imp 641 89
imp 297 642
imp 365 643
all 644
all 645
imp 361 89
imp 646 647
imp 648 89
imp 649 89
imp 361 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
all 658
= 346 17
imp 660 89
all 661
imp 662 89
= 346 5
imp 664 89
all 665
imp 666 89
= 346 69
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
= 346 132
imp 740 89
all 741
imp 742 89
= 8 132
imp 744 89
all 745
imp 746 89
imp 747 577
imp 667 748
all 749
= 25 117
imp 751 89
all 752
imp 753 89
* 173 230
s 755
* 756 5
* 251 230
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
imp 224 768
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
imp 209 374
imp 667 788
all 789
= 7 117
imp 791 89
all 792
imp 793 89
* 6 132
s 795
* 796 1
* 313 17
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
s 256
+ 732 5
* 813 814
+ 17 815
* 1 814
+ 817 17
* 818 251
+ 819 5
= 816 820
all 821
all 822
all 823
all 824
* 313 1
= 826 5
imp 827 89
all 828
imp 829 89
+ 230 5
= 831 319
imp 832 89
all 833
imp 834 89
imp 835 89
imp 317 836
imp 837 89
imp 830 838
imp 326 839
all 840
all 841
all 842
all 843
all 844
= 346 117
imp 846 89
all 847
imp 848 89
imp 702 581
imp 667 850
all 851
= 5 319
imp 853 89
all 854
imp 855 89
imp 856 89
imp 317 857
imp 858 89
= 174 230
imp 860 89
all 861
imp 862 89
* 173 475
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 366 871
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
imp 297 747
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
s 236
= 419 941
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
= 174 475
imp 955 89
all 956
imp 957 89
* 173 366
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 481 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 297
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
* 173 481
s 991
= 7 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 5
= 530 998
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
= 230 919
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
imp 958 494
all 1031
all 1032
imp 954 89
imp 1033 1034
imp 1035 89
imp 1036 89
imp 361 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 581 376
all 1046
imp 1047 89
imp 1048 525
imp 1045 1049
all 1050
all 1051
all 1052
s 251
+ 1054 1
= 1055 500
imp 1056 89
all 1057
imp 1058 89
+ 505 251
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 497 1068
imp 1069 89
imp 1070 89
imp 361 1071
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
s 366
= 174 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 543
all 1095
all 1096
s 231
* 1098 5
s 1099
= 419 1100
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
imp 361 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 1 6
imp 584 1126
= 1 5
imp 586 1128
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1125 1132
imp 624 1133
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
imp 1167 375
imp 374 1168
all 1169
imp 706 375
imp 374 1171
all 1172
imp 1170 1173
imp 1173 1170
imp 1175 89
imp 1174 1176
imp 1177 89
all 1178
all 1179
imp 958 543
all 1181
all 1182
imp 1183 1034
imp 1184 89
imp 1185 89
imp 361 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
+ 481 475
= 174 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 543
all 1200
all 1201
+ 230 117
s 1203
+ 1204 1
+ 475 132
s 1206
* 1207 5
s 1208
= 1205 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 1203
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
imp 1202 1223
imp 1224 89
imp 1225 89
imp 361 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1194 1234
all 1235
imp 480 543
all 1237
all 1238
imp 1239 514
imp 1240 89
imp 1241 89
imp 361 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
+ 481 476
= 174 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 543
all 1256
all 1257
+ 475 228
s 1259
* 1260 5
s 1261
= 1205 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 1203
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1258 1276
imp 1277 89
imp 1278 89
imp 361 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1250 1287
all 1288
imp 1236 1289
all 1290
imp 365 494
all 1292
all 1293
imp 1294 432
imp 1295 89
imp 1296 89
imp 361 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
+ 366 0
= 174 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 494
all 1311
all 1312
+ 132 117
s 1314
+ 1315 1
+ 230 0
s 1317
* 1318 5
s 1319
= 1316 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 1314
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1313 1334
imp 1335 89
imp 1336 89
imp 361 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1305 1345
all 1346
ind 1236
+ 481 0
= 174 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 543
all 1354
all 1355
+ 475 0
s 1357
* 1358 5
s 1359
= 1205 1360
imp 1361 89
all 1362
imp 1363 89
* 1 1360
+ 1365 1203
= 17 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
imp 1373 89
imp 1356 1374
imp 1375 89
imp 1376 89
imp 361 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1294 647
imp 1386 89
imp 1387 89
imp 361 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 365 543
all 1397
all 1398
imp 1399 647
imp 1400 89
imp 1401 89
imp 361 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1399 432
imp 1411 89
imp 1412 89
imp 361 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
= 0 1
imp 1421 1422
imp 1410 1423
v n10
= 59 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 376
all 1430
imp 1431 396
imp 1431 89
imp 1433 410
imp 1434 89
imp 1432 1435
imp 1436 89
imp 297 1437
imp 365 1438
all 1439
all 1440
= 229 348
imp 1442 89
all 1443
imp 1444 89
+ 353 132
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1445 1451
imp 1452 89
imp 1453 89
imp 1441 1454
imp 1455 89
imp 1456 89
imp 361 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1441 432
imp 1466 89
imp 1467 89
imp 361 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 109
imp 1465 1477
all 1478
v n11
= 59 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 376
all 1485
imp 1486 396
imp 1486 89
imp 1488 410
imp 1489 89
imp 1487 1490
imp 1491 89
imp 297 1492
imp 529 1493
all 1494
all 1495
imp 1496 613
imp 1497 89
imp 1498 89
imp 361 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1496 562
imp 1508 89
imp 1509 89
imp 361 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 109
imp 1507 1519
all 1520
all 1521
hyp
spec 629 17 1523
spec 1522 0 1524
spec 1479 0 1525
spec 1424 1 1526
spec 658 17 1523
mp 1396 1527 1528
mp 1305 1529 1523
imp 863 543
all 1531
all 1532
+ 1318 1
* 251 5
s 1535
= 1534 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 1317
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 89
imp 1533 1550
imp 1551 89
imp 1552 89
imp 361 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
+ 17 0
+ 117 0
= 1 1563
add0 17
law 1565
refl 1562
law 1567
subst 1564 1562 17 1566 1568
= 174 481
imp 1570 89
all 1571
imp 1572 89
imp 1573 543
all 1574
all 1575
* 476 5
s 1577
= 419 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 117
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1576 1592
imp 1593 89
imp 1594 89
imp 361 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
+ 5 0
= 1 1562
add0 5
law 1606
refl 1604
law 1608
subst 1605 1604 5 1607 1609
subst 1603 5 1604 1610 1523
subst 1561 17 1562 1569 1611
subst 1385 0 1 1530 1612
intro 1613
gen 1614
mp 1347 1348 1615
imp 529 1438
all 1617
all 1618
imp 1619 562
imp 1620 89
imp 1621 89
imp 361 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 958 1493
all 1633
all 1634
imp 1635 1034
imp 1636 89
imp 1637 89
imp 361 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
spec 1088 117 1523
spec 1649 5 1650
+ 530 1090
= 174 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 1438
all 1657
all 1658
+ 1207 1
+ 366 231
s 1661
* 1662 5
s 1663
= 1660 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 1206
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
imp 1677 89
imp 1659 1678
imp 1679 89
imp 1680 89
imp 361 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
+ 530 366
= 174 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 1438
all 1695
all 1696
+ 475 117
s 1698
+ 1699 1
+ 366 230
s 1701
* 1702 5
s 1703
= 1700 1704
imp 1705 89
all 1706
imp 1707 89
* 1 1704
+ 1709 1698
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1708 1715
imp 1716 89
imp 1717 89
imp 1697 1718
imp 1719 89
imp 1720 89
imp 361 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 634 582
all 1730
imp 1731 89
s 481
+ 1425 1733
= 174 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 1493
all 1739
all 1740
+ 366 117
s 1742
+ 1743 1
s 1251
* 1745 5
s 1746
= 1744 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 1742
= 17 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
imp 1760 89
imp 1741 1761
imp 1762 89
imp 1763 89
imp 361 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
= 1 17
imp 1731 199
imp 1732 109
imp 1775 89
imp 1774 1776
imp 1094 1438
all 1778
all 1779
= 229 1100
imp 1781 89
all 1782
imp 1783 89
+ 1105 132
= 17 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1792 89
imp 1780 1793
imp 1794 89
imp 1795 89
imp 361 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1573 1493
all 1805
all 1806
= 229 1578
imp 1808 89
all 1809
imp 1810 89
+ 1583 132
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1807 1820
imp 1821 89
imp 1822 89
imp 361 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 174 1733
imp 1832 89
all 1833
imp 1834 89
imp 1835 1493
all 1836
all 1837
s 476
* 1839 5
s 1840
= 419 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 117
= 17 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 89
imp 1838 1855
imp 1856 89
imp 1857 89
imp 361 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 577 375
imp 370 1867
all 1868
imp 1869 1126
imp 1869 89
imp 1871 1128
imp 1872 89
imp 1870 1873
imp 1874 89
imp 1866 1875
imp 1831 1876
= 174 530
imp 1878 89
all 1879
imp 1880 89
v n12
= 59 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 376
all 1887
imp 1888 396
imp 1888 89
imp 1890 410
imp 1891 89
imp 1889 1892
imp 1893 89
imp 297 1894
imp 1881 1895
all 1896
all 1897
* 1090 5
s 1899
= 229 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 132
= 17 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1898 1914
imp 1915 89
imp 1916 89
imp 361 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
s 530
= 174 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 1895
all 1931
all 1932
s 1090
* 1934 5
s 1935
= 419 1936
imp 1937 89
all 1938
imp 1939 89
* 1 1936
+ 1941 117
= 17 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
imp 1940 1947
imp 1948 89
imp 1949 89
imp 1933 1950
imp 1951 89
imp 1952 89
imp 361 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 634 375
imp 485 1962
all 1963
imp 1964 1126
imp 1964 89
imp 1966 1128
imp 1967 89
imp 1965 1968
imp 1969 89
imp 1961 1970
imp 1925 1971
all 1972
v n13
= 59 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 376
all 1979
imp 1980 396
imp 1980 89
imp 1982 410
imp 1983 89
imp 1981 1984
imp 1985 89
imp 297 1986
imp 529 1987
all 1988
all 1989
imp 1990 613
imp 1991 89
imp 1992 89
imp 361 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1094 1987
all 2002
all 2003
imp 2004 1114
imp 2005 89
imp 2006 89
imp 361 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 534 582
all 2016
imp 2017 1126
imp 2017 89
imp 2019 1128
imp 2020 89
imp 2018 2021
imp 2022 89
imp 2015 2023
imp 2001 2024
all 2025
all 2026
spec 1137 132 1523
spec 2027 17 2028
spec 1973 1 2029
spec 1877 5 2030
mp 1630 2031 1523
mp 1804 2032 1523
mp 1775 1523 1523
intro 2034
intro 2035
mp 1777 2033 2036
intro 2037
dne 2038
mp 1732 2039 1523
refl 5
law 2041
subst 1773 5 1 2040 2042
imp 863 1493
all 2044
all 2045
+ 366 132
s 2047
+ 2048 1
= 2049 1536
imp 2050 89
all 2051
imp 2052 89
+ 1541 2047
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 2046 2062
imp 2063 89
imp 2064 89
imp 361 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
s 138
+ 132 173
= 1204 1
+ 17 132
+ 51 2077
+ 230 251
= 1 2079
= 2079 1
+ 51 17
+ 132 2082
+ 51 117
+ 230 2084
= 2085 1
+ 51 138
+ 51 1203
= 2088 346
+ 230 1
+ 1 230
= 2090 2091
spec 15 132 1523
spec 2092 17 2093
refl 2087
law 2095
subst 2089 138 2077 2094 2096
+ 230 346
+ 51 2090
= 2098 2099
+ 475 8
+ 475 1
+ 5 2102
= 2101 2103
all 2104
spec 34 132 1523
spec 2105 51 2106
spec 2100 17 2107
subst 2086 2087 2078 2097 2108
= 2079 2090
= 251 1
+ 17 51
+ 1 117
= 118 2113
spec 15 17 1523
spec 2114 51 2115
+ 117 51
= 1 2117
= 2117 1
s 1562
s 1563
= 2121 198
refl 2120
law 2123
subst 2122 1562 17 1566 2124
addS 17 0
law 2126
subst 2119 2120 173 2125 2127
refl 2112
law 2129
subst 2118 2112 173 2128 2130
subst 2111 2112 2082 2116 2131
refl 2075
law 2133
subst 2110 173 2082 2132 2134
subst 2081 2083 2078 2109 2135
subst 2080 2075 2078 2136 2134
+ 2077 51
+ 117 230
+ 2139 51
= 2140 1
+ 51 132
+ 17 2142
+ 117 346
+ 51 118
= 2144 2145
+ 132 8
+ 5 133
= 2147 2148
all 2149
spec 34 17 1523
spec 2150 51 2151
spec 2146 132 2152
+ 132 51
+ 17 2154
+ 230 51
+ 117 2156
= 2157 118
spec 2092 51 2093
refl 2155
law 2160
subst 2158 2154 2142 2159 2161
+ 2139 1
+ 117 2090
= 2163 2164
+ 132 5
+ 2166 1
= 2167 2147
all 2168
spec 23 17 1523
spec 2169 132 2170
spec 2165 51 2171
subst 2141 2155 2143 2162 2172
subst 2141 2143 2078 2153 2173
s 2077
= 1 2140
+ 2077 0
s 2177
+ 2139 0
s 2179
= 2180 198
add0 2077
law 2182
refl 2178
law 2184
subst 2181 2177 2077 2183 2185
addS 2077 0
law 2187
subst 2141 2178 2175 2186 2188
refl 2138
law 2190
subst 2176 2138 2175 2189 2191
= 1204 198
refl 2074
law 2194
subst 2193 138 2077 2094 2195
subst 2076 2175 2138 2192 2196
subst 2076 2138 2078 2174 2197
subst 2076 2078 2075 2137 2198
+ 1425 481
s 2200
= 174 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 1493
all 2206
all 2207
s 1195
s 2209
* 2210 5
s 2211
= 419 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 117
= 17 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
imp 2225 89
imp 2208 2226
imp 2227 89
imp 2228 89
imp 361 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
refl 118
law 2238
= 59 1206
imp 2240 89
all 2241
imp 2242 89
imp 2243 375
imp 634 2244
all 2245
imp 2246 89
= 174 2200
imp 2248 89
all 2249
imp 2250 89
imp 2251 1493
all 2252
all 2253
* 2209 5
s 2255
= 419 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 117
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2254 2270
imp 2271 89
imp 2272 89
imp 361 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
= 59 1701
imp 2282 89
all 2283
imp 2284 89
imp 2285 375
imp 370 2286
all 2287
imp 2288 89
imp 2289 2237
imp 2281 2290
imp 958 1895
all 2292
all 2293
imp 2294 1034
imp 2295 89
imp 2296 89
imp 361 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 480 1895
all 2306
all 2307
imp 2308 514
imp 2309 89
imp 2310 89
imp 361 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 489 2319
imp 2305 2320
all 2321
spec 1052 132 1523
spec 2322 138 2323
spec 2291 118 2324
mp 1729 2325 1523
imp 2246 1731
imp 1731 2246
imp 2328 89
imp 2327 2329
+ 366 17
= 59 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 375
imp 370 2336
all 2337
imp 370 1171
all 2339
imp 2338 2340
imp 2340 2338
imp 2342 89
imp 2341 2343
imp 2344 89
spec 1179 132 1523
spec 2345 17 2346
mp 2327 1523 1523
intro 2348
intro 2349
mp 2330 2347 2350
intro 2351
dne 2352
mp 2246 2353 1523
mp 1731 1523 2354
intro 2355
mp 2247 2326 2356
subst 2237 118 118 2239 2357
subst 2073 2074 2075 2199 2358
subst 1772 1 5 2043 2359
mp 1689 1523 2360
intro 2361
mp 1774 1523 1523
intro 2363
intro 2364
mp 1777 2033 2365
intro 2366
dne 2367
mp 1731 2368 1523
subst 1773 5 198 2369 2042
+ 366 228
s 2371
+ 2372 1
= 2373 1536
imp 2374 89
all 2375
imp 2376 89
+ 1541 2371
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 2046 2386
imp 2387 89
imp 2388 89
imp 361 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
s 118
+ 117 198
s 2166
= 2400 1
+ 51 2113
+ 132 6
= 1 2403
= 2403 1
+ 51 5
+ 132 2406
= 2407 1
+ 51 2166
= 2409 346
+ 1 132
= 133 2411
spec 15 117 1523
spec 2412 1 2413
refl 2145
law 2415
subst 2410 118 2113 2414 2416
+ 132 346
+ 51 133
= 2418 2419
+ 230 8
+ 5 2090
= 2421 2422
all 2423
spec 34 117 1523
spec 2424 51 2425
spec 2420 1 2426
subst 2408 2145 2402 2417 2427
= 2403 133
= 6 1
+ 1 51
spec 15 1 1523
spec 14 51 2432
+ 5 51
= 1 2434
= 2434 1
+ 1 0
s 2437
s 1604
= 2439 198
add0 1
law 2441
refl 2438
law 2443
subst 2440 2437 1 2442 2444
addS 1 0
law 2446
subst 2436 2438 198 2445 2447
refl 2431
law 2449
subst 2435 2431 198 2448 2450
subst 2430 2431 346 2433 2451
refl 2399
law 2453
subst 2429 198 346 2452 2454
subst 2405 2144 2402 2428 2455
subst 2404 2399 2402 2456 2454
+ 2113 51
+ 5 132
+ 2459 51
= 2460 1
+ 1 2084
+ 5 346
+ 51 8
= 2463 2464
spec 34 1 1523
spec 33 51 2466
spec 2465 117 2467
+ 1 2117
+ 5 2154
= 2470 8
spec 2412 51 2413
refl 2469
law 2473
subst 2471 2117 2084 2472 2474
+ 2459 1
= 2476 2148
spec 23 1 1523
spec 22 117 2478
spec 2477 51 2479
subst 2461 2469 2462 2475 2480
subst 2461 2462 2402 2468 2481
s 2113
= 1 2460
+ 2113 0
s 2485
+ 2459 0
s 2487
= 2488 198
add0 2113
law 2490
refl 2486
law 2492
subst 2489 2485 2113 2491 2493
addS 2113 0
law 2495
subst 2461 2486 2483 2494 2496
refl 2458
law 2498
subst 2484 2458 2483 2497 2499
= 2400 198
refl 2398
law 2502
subst 2501 118 2113 2414 2503
subst 2401 2483 2458 2500 2504
subst 2401 2458 2402 2482 2505
subst 2401 2402 2399 2457 2506
= 1055 2212
imp 2508 89
all 2509
imp 2510 89
+ 2217 251
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2511 2517
imp 2518 89
imp 2519 89
imp 2208 2520
imp 2521 89
imp 2522 89
imp 361 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2288 2531
imp 2281 2532
imp 2308 1068
imp 2534 89
imp 2535 89
imp 361 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 487 2544
imp 2305 2545
all 2546
spec 1083 132 1523
spec 2547 138 2548
spec 2533 118 2549
mp 1729 2550 1523
mp 2328 1523 1523
intro 2552
intro 2553
mp 2330 2347 2554
intro 2555
dne 2556
mp 1731 2557 1523
mp 2246 2551 2558
subst 2237 2398 2399 2507 2559
subst 2397 2074 2075 2199 2560
subst 1772 198 5 2370 2561
mp 1689 1523 2562
intro 2563
mp 1732 2362 2564
intro 2565
dne 2566
intro 2567
imp 1807 1592
imp 2569 89
imp 2570 89
imp 361 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
= 1744 2256
imp 2580 89
all 2581
imp 2582 89
+ 2261 1742
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 2254 2592
imp 2593 89
imp 2594 89
imp 361 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2579 2603
spec 2604 1 1523
mp 1630 2605 1523
mp 1729 2568 2606
mp 1689 1523 2607
intro 2608
gen 2609
mp 1632 1651 2610
intro 2611
dne 2612
intro 2613
gen 2614
intro 2615
gen 2616
mp 1291 1616 2617
intro 2618
gen 2619
gen 2620
intro 2621
= 59 1314
imp 2623 89
all 2624
imp 2625 89
imp 2626 375
imp 581 2627
spec 2628 1 1523
mp 374 2629 1523
= 70 132
imp 2631 89
all 2632
imp 2633 89
= 70 5
imp 2635 89
all 2636
imp 2637 89
= 70 2166
imp 2639 89
all 2640
imp 2641 89
imp 2638 2642
imp 2634 2643
spec 1150 1 1523
spec 1149 17 2645
spec 2644 5 2646
mp 374 2647 1523
mp 706 2648 1523
mp 1167 2630 2649
intro 2650
intro 2651
gen 2652
intro 2653
mp 1174 1523 2654
spec 1046 1 1523
mp 374 2656 1523
imp 2642 2638
imp 2634 2658
spec 1161 1 1523
spec 1160 17 2660
spec 2659 5 2661
mp 374 2662 1523
mp 1167 2663 1523
mp 706 2657 2664
intro 2665
intro 2666
gen 2667
intro 2668
mp 1175 2655 2669
intro 2670
gen 2671
gen 2672
mp 1180 2622 2673
intro 2674
* 132 1
= 2676 17
imp 2677 89
all 2678
imp 2679 89
= 2676 1163
imp 2681 89
all 2682
* 230 1
= 2684 117
imp 2685 89
all 2686
imp 2687 89
+ 1314 1
= 2689 132
imp 2690 89
all 2691
imp 2692 89
= 17 0
* 475 1
= 2695 5
imp 2696 89
all 2697
imp 2698 89
= 1 117
refl 17
law 2701
subst 2700 17 0 1523 2702
spec 92 132 1523
subst 2699 0 17 2703 2704
intro 2705
= 118 0
imp 2707 89
all 2708
imp 2709 89
spec 1156 17 1523
+ 117 132
+ 2712 1
+ 0 132
= 2713 2714
imp 2715 89
all 2716
imp 2717 89
+ 0 5
= 2167 2719
imp 2720 89
all 2721
imp 2722 89
= 133 0
imp 2724 89
all 2725
imp 2726 89
imp 2723 2727
+ 831 1
= 2729 18
imp 2730 89
all 2731
imp 2732 89
= 2090 17
imp 2734 89
all 2735
imp 2736 89
imp 2733 2737
all 2738
spec 171 17 1523
spec 2739 0 2740
spec 2728 117 2741
= 2689 2714
imp 2743 89
all 2744
imp 2745 89
= 2713 1314
imp 2747 89
all 2748
imp 2749 89
+ 132 230
+ 2751 1
+ 230 132
= 2752 2753
imp 2754 89
all 2755
imp 2756 89
+ 2753 1
= 2758 5
imp 2759 89
all 2760
imp 2761 89
= 2752 5
imp 2763 89
all 2764
imp 2765 89
imp 2762 2766
imp 2757 2767
+ 0 117
+ 230 475
+ 2770 1
= 2771 17
imp 2772 89
all 2773
imp 2774 89
= 2771 5
imp 2776 89
all 2777
imp 2778 89
imp 113 2779
imp 2775 2780
all 2781
+ 17 117
spec 130 2783 1523
spec 2782 1163 2784
spec 2768 2769 2785
= 2783 1163
= 2712 1
imp 2788 2766
spec 115 2783 1523
spec 2789 1163 2790
= 1 1314
spec 2412 17 2413
refl 1163
law 2794
subst 2792 1163 2783 2793 2795
mp 2787 2791 2796
mp 2750 2786 2797
= 133 2714
imp 2799 89
all 2800
imp 2801 89
= 2758 230
imp 2803 89
all 2804
imp 2805 89
= 2090 5
imp 2807 89
all 2808
imp 2809 89
imp 2810 2762
imp 2806 2811
+ 475 230
+ 2813 1
= 2814 17
imp 2815 89
all 2816
imp 2817 89
= 2814 5
imp 2819 89
all 2820
imp 2821 89
imp 113 2822
imp 2818 2823
all 2824
spec 130 1163 1523
spec 2825 117 2826
spec 2812 2769 2827
mp 2693 2828 1523
= 117 2769
= 132 1
imp 2831 2810
spec 115 117 1523
spec 2832 2769 2833
= 1 2714
spec 3 117 1523
refl 2769
law 2837
subst 2835 2769 117 2836 2838
mp 2830 2834 2839
mp 2802 2829 2840
mp 2746 2798 2841
mp 2718 2742 2842
mp 2710 2711 2843
mp 2694 2706 2844
intro 2845
* 230 5
+ 2847 1
= 2848 132
imp 2849 89
all 2850
imp 2851 89
= 2689 2847
imp 2853 89
all 2854
imp 2855 89
* 475 17
= 2758 2857
imp 2858 89
all 2859
imp 2860 89
+ 2857 1
= 2862 5
imp 2863 89
all 2864
imp 2865 89
imp 2866 2762
imp 2861 2867
spec 2825 2676 2826
spec 2868 117 2869
= 1163 2676
= 1314 1
imp 2872 2762
spec 115 1163 1523
spec 2873 2676 2874
= 1 2847
refl 2676
law 2877
subst 2876 2676 1163 1523 2878
mp 2871 2875 2879
mp 2856 2870 2880
* 230 17
+ 2882 1
= 2883 132
imp 2884 89
all 2885
imp 2886 89
= 2848 2882
imp 2888 89
all 2889
imp 2890 89
* 475 117
= 2862 2892
imp 2893 89
all 2894
imp 2895 89
+ 2892 1
= 2897 5
imp 2898 89
all 2899
imp 2900 89
imp 2901 2866
imp 2896 2902
* 366 117
+ 2904 1
= 2905 17
imp 2906 89
all 2907
imp 2908 89
= 2905 5
imp 2910 89
all 2911
imp 2912 89
imp 113 2913
imp 2909 2914
all 2915
* 132 5
spec 130 2676 1523
spec 2916 2917 2918
spec 2903 117 2919
= 2090 230
imp 2921 89
all 2922
imp 2923 89
= 2102 475
imp 2925 89
all 2926
imp 2927 89
* 475 5
= 2862 2929
imp 2930 89
all 2931
imp 2932 89
imp 113 2933
imp 2928 2934
+ 366 1
= 2936 366
imp 2937 89
all 2938
imp 2939 89
* 366 17
+ 2941 1
* 366 5
= 2942 2943
imp 2944 89
all 2945
imp 2946 89
imp 113 2947
imp 2940 2948
all 2949
+ 481 1
= 2951 117
imp 2952 89
all 2953
imp 2954 89
* 481 17
+ 2956 1
= 2957 153
imp 2958 89
all 2959
imp 2960 89
imp 113 2961
imp 2955 2962
all 2963
all 2964
spec 162 132 1523
spec 2965 132 2966
spec 2950 1 2967
spec 2935 5 2968
spec 97 132 1523
mp 2924 2969 2970
imp 710 702
spec 211 5 1523
spec 2972 1 2973
mp 205 2974 1523
mp 209 2971 2975
mp 2891 2920 2976
= 2917 117
= 2882 1
imp 2979 2901
spec 115 2917 1523
spec 2980 117 2981
mp 2978 2982 1523
mp 2887 2977 2983
mp 2852 2881 2984
mp 2693 2846 2985
mp 2688 1523 2986
intro 2987
= 2695 132
imp 2989 89
all 2990
imp 2991 89
spec 2990 1 1523
+ 132 2684
= 2994 1314
+ 1 2929
= 2996 2411
= 2929 132
imp 2997 2998
+ 1 2941
= 3000 13
= 2941 5
imp 3001 3002
all 3003
spec 46 2684 1523
spec 3004 117 3005
spec 2999 132 3006
+ 230 2929
= 3008 1
+ 2882 2684
+ 2892 2929
= 3011 1
* 230 25
* 475 140
= 3014 1
= 3014 2695
refl 3013
law 3017
subst 3016 25 5 1523 3018
subst 3015 2847 1314 1523 3019
= 1 3014
* 475 118
+ 2892 2695
= 3022 3023
* 366 8
* 366 1
+ 2943 3026
= 3025 3027
all 3028
spec 74 230 1523
spec 3029 17 3030
spec 3024 1 3031
subst 3021 3013 3010 3032 3018
subst 3012 3013 1314 3020 3033
= 3008 2996
= 1 2892
refl 2882
law 3037
subst 3036 2882 132 1523 3038
refl 2994
law 3040
subst 3035 132 2882 3039 3041
subst 3009 3010 1314 3034 3042
mp 2995 3007 3043
mp 2685 2993 3044
intro 3045
mp 2992 1523 3046
intro 3047
gen 3048
mp 112 1523 3049
intro 3050
dne 3051
mp 2688 1523 3052
intro 3053
mp 205 2988 3054
intro 3055
dne 3056
mp 2688 1523 3057
intro 3058
gen 3059
mp 2683 1523 3060
intro 3061
dne 3062
mp 2680 1523 3063
intro 3064
gen 3065
mp 679 1523 3066
intro 3067
dne 3068
intro 3069
intro 3070
gen 3071
gen 3072
gen 3073
mp 1162 2675 3074
intro 3075
spec 219 1 1523
spec 218 0 3077
mp 1155 3078 1523
spec 102 1 1523
mp 102 3079 3080
intro 3081
gen 3082
mp 1157 3076 3083
intro 3084
imp 2683 89
= 2684 1314
imp 3087 89
all 3088
imp 3089 89
* 132 8
= 3091 1163
spec 3088 8 1523
* 230 18
= 3094 1
+ 2917 2676
+ 2882 2847
= 3097 1
+ 117 2676
+ 132 2847
= 3100 133
refl 3099
law 3102
subst 3101 2676 17 1523 3103
+ 1 2847
= 3097 3105
refl 3096
law 3107
subst 3106 2917 117 1523 3108
subst 3098 3099 1163 3104 3109
= 3013 3010
* 475 8
+ 2929 2695
= 3112 3113
all 3114
spec 74 132 1523
spec 3115 5 3116
spec 3111 1 3117
subst 3095 3096 1163 3110 3118
mp 3092 3093 3119
intro 3120
mp 3090 1523 3121
intro 3122
gen 3123
mp 2679 1523 3124
intro 3125
dne 3126
mp 3086 1523 3127
intro 3128
gen 3129
mp 679 1523 3130
intro 3131
dne 3132
intro 3133
intro 3134
gen 3135
gen 3136
gen 3137
mp 1151 3085 3138
intro 3139
+ 498 1
= 3141 1100
imp 3142 89
all 3143
imp 3144 89
+ 1105 228
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 1097 3154
imp 3155 89
imp 3156 89
imp 361 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 1835 1438
all 3166
all 3167
= 229 1841
imp 3169 89
all 3170
imp 3171 89
+ 1846 132
= 17 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
imp 3180 89
imp 3168 3181
imp 3182 89
imp 3183 89
imp 361 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3168 1855
imp 3193 89
imp 3194 89
imp 361 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 109
imp 3192 3204
imp 1930 1493
all 3206
all 3207
= 229 1936
imp 3209 89
all 3210
imp 3211 89
+ 1941 132
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 3220 89
imp 3208 3221
imp 3222 89
imp 3223 89
imp 361 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3208 1950
imp 3233 89
imp 3234 89
imp 361 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 109
imp 3232 3244
all 3245
imp 529 1895
all 3247
all 3248
imp 3249 613
imp 3250 89
imp 3251 89
imp 361 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3249 562
imp 3261 89
imp 3262 89
imp 361 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 109
imp 3260 3272
all 3273
all 3274
spec 629 117 1523
spec 3275 173 3276
spec 3246 1 3277
spec 3205 6 3278
mp 1125 3279 1523
imp 1573 1438
all 3281
all 3282
imp 3283 1592
imp 3284 89
imp 3285 89
imp 361 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 634 1867
all 3295
= 1055 1841
imp 3297 89
all 3298
imp 3299 89
+ 1846 251
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3300 3306
imp 3307 89
imp 3308 89
imp 3168 3309
imp 3310 89
imp 3311 89
imp 361 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3296 3320
imp 3294 3321
imp 480 1493
all 3323
all 3324
imp 3325 1068
imp 3326 89
imp 3327 89
imp 361 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 378 3336
imp 1646 3337
all 3338
spec 1083 117 1523
spec 3339 17 3340
spec 3322 5 3341
mp 624 3342 1523
mp 584 3343 1523
mp 3165 3280 3344
intro 3345
mp 1127 1523 3346
imp 1097 1793
imp 3348 89
imp 3349 89
imp 361 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
spec 3205 5 3278
mp 1125 3359 1523
imp 3296 89
imp 3361 3203
imp 3294 3362
imp 3325 514
imp 3364 89
imp 3365 89
imp 361 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 398 3374
imp 1646 3375
all 3376
spec 1052 117 1523
spec 3377 17 3378
spec 3363 5 3379
mp 624 3380 1523
mp 586 3381 1523
mp 3358 3360 3382
intro 3383
mp 1129 3347 3384
intro 3385
intro 3386
intro 3387
gen 3388
gen 3389
gen 3390
gen 3391
mp 1138 3140 3392
intro 3393
imp 525 89
all 3395
imp 3396 89
imp 1087 3397
all 3398
imp 443 89
all 3400
imp 3401 89
ind 1087
spec 3400 0 1523
spec 658 1 1523
mp 658 3404 3405
intro 3406
mp 3402 3403 3407
imp 1125 89
all 3409
imp 3410 89
spec 3409 1 1523
imp 586 1125
imp 573 3413
imp 958 1438
all 3415
all 3416
imp 3417 1034
imp 3418 89
imp 3419 89
imp 361 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 480 1438
all 3429
all 3430
imp 3431 514
imp 3432 89
imp 3433 89
imp 361 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 638 3442
imp 3428 3443
all 3444
spec 1052 17 1523
spec 3445 5 3446
spec 3414 1 3447
mp 1045 3448 1523
mp 1048 3449 1523
mp 525 3412 3450
intro 3451
mp 3411 1523 3452
intro 3453
spec 3409 198 1523
= 1055 1100
imp 3456 89
all 3457
imp 3458 89
+ 1105 251
= 17 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3467 89
imp 1097 3468
imp 3469 89
imp 3470 89
imp 361 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 584 3479
imp 573 3480
imp 3431 1068
imp 3482 89
imp 3483 89
imp 361 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 636 3492
imp 3428 3493
all 3494
spec 1083 17 1523
spec 3495 5 3496
spec 3481 1 3497
mp 1045 3498 1523
mp 1047 3499 1523
mp 1079 3455 3500
intro 3501
mp 3411 1523 3502
intro 3503
mp 1048 3454 3504
intro 3505
dne 3506
mp 3411 1523 3507
intro 3508
gen 3509
mp 1086 1523 3510
intro 3511
dne 3512
intro 3513
gen 3514
mp 3399 3408 3515
gen 3516
mp 1089 3394 3517
intro 3518
+ 1098 1
= 3520 1841
imp 3521 89
all 3522
imp 3523 89
+ 1846 231
= 17 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
imp 3532 89
imp 3168 3533
imp 3534 89
imp 3535 89
imp 361 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
= 7 756
imp 3545 89
all 3546
imp 3547 89
* 1 756
+ 3549 5
= 475 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3548 3555
imp 3556 89
imp 3557 297
imp 1835 3558
all 3559
all 3560
imp 3561 89
imp 3532 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 878 297
imp 1930 3570
all 3571
all 3572
imp 3573 89
imp 1949 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
= 530 966
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 964 3587
imp 3588 89
imp 3589 297
imp 958 3590
all 3591
all 3592
imp 3593 89
imp 954 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
all 3602
all 3603
spec 989 5 1523
spec 3604 1 3605
spec 987 251 3606
spec 3582 173 3607
+ 1839 1
= 3609 1936
imp 3610 89
all 3611
imp 3612 89
+ 1941 476
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 3208 3622
imp 3623 89
imp 3624 89
imp 361 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
s 1425
= 174 3634
imp 3635 89
all 3636
imp 3637 89
imp 3638 1895
all 3639
all 3640
+ 1934 1
s 1733
* 3643 5
s 3644
= 3642 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 1090
= 17 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
imp 3658 89
imp 3641 3659
imp 3660 89
imp 3661 89
imp 361 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 370 375
imp 485 3671
all 3672
imp 3673 3532
imp 3673 89
+ 231 1
= 3676 1841
imp 3677 89
all 3678
imp 3679 89
+ 1846 230
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3675 3688
imp 3689 89
imp 3674 3690
imp 3691 89
= 117 354
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 352 3697
imp 3698 89
= 230 290
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 288 3704
imp 3705 89
= 230 389
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 387 3711
imp 3712 89
imp 1486 3713
= 230 403
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 402 3719
imp 3720 89
imp 1488 3721
imp 3722 89
imp 3714 3723
imp 3724 89
imp 3706 3725
imp 1930 3726
all 3727
all 3728
= 117 3614
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3613 3734
imp 3735 89
imp 3736 89
imp 3729 3737
imp 3738 89
imp 3739 89
imp 3699 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
spec 3668 5 1523
spec 3743 1 1523
* 51 117
s 3748
= 346 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 0
= 132 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
= 346 476
imp 3763 89
all 3764
imp 3765 89
= 346 1090
imp 3767 89
all 3768
imp 3769 89
* 51 132
s 3771
= 7 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 5
= 230 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
* 51 17
s 3786
= 7 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 5
= 117 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
imp 3785 3800
imp 3770 3801
spec 3560 0 1523
spec 3802 0 3803
spec 450 230 1523
mp 3766 3804 3805
mp 3762 3806 1523
mp 361 1523 3807
= 5 366
imp 3809 89
* 381 230
s 3811
= 380 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 6
= 475 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
+ 381 1
= 3826 1733
imp 3827 89
all 3828
imp 3829 89
= 1055 1926
imp 3831 89
all 3832
imp 3833 89
* 1054 475
s 3835
= 7 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 5
= 366 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
* 1054 132
s 3850
= 7 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 5
= 230 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
imp 3849 3864
imp 3834 3865
imp 973 3557
imp 3638 3867
all 3868
spec 3869 6 1523
spec 3866 198 3870
= 419 5
imp 3872 89
all 3873
imp 3874 89
= 1055 6
imp 3876 89
all 3877
imp 3878 89
imp 3875 3879
spec 180 6 1523
spec 3880 366 3881
mp 1573 3882 1523
mp 3830 3871 3883
imp 1431 3825
= 7 3812
imp 3886 89
all 3887
imp 3888 89
+ 3817 5
= 475 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
imp 3889 3895
imp 3896 89
imp 1433 3897
imp 3898 89
imp 3885 3899
= 419 530
imp 3901 89
all 3902
imp 3903 89
* 251 475
s 3905
= 7 3906
imp 3907 89
all 3908
imp 3909 89
* 1 3906
+ 3911 5
= 366 3912
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
imp 3910 3917
imp 3918 89
imp 1484 582
all 3920
= 380 3836
imp 3922 89
all 3923
imp 3924 89
+ 3841 6
= 366 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
imp 3921 3933
imp 3921 89
imp 3935 3849
imp 3936 89
imp 3934 3937
imp 3938 89
imp 3919 3939
imp 3904 3940
= 174 1425
imp 3942 89
all 3943
imp 3944 89
* 381 366
s 3946
= 380 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 6
= 481 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 1888 3960
= 7 3947
imp 3962 89
all 3963
imp 3964 89
+ 3952 5
= 481 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 1890 3973
imp 3974 89
imp 3961 3975
imp 3976 89
imp 973 3977
imp 3945 3978
all 3979
spec 3980 5 1523
spec 3941 1 3981
mp 1573 3982 1523
all 3869
s 1480
= 174 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 1006
all 3990
all 3991
= 419 1926
imp 3993 89
all 3994
imp 3995 89
imp 338 3919
imp 3996 3997
imp 3992 3998
s 1882
= 174 4000
imp 4001 89
all 4002
imp 4003 89
* 173 530
s 4005
= 7 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 5
= 1425 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 973
imp 4004 4020
all 4021
all 4022
imp 3557 973
imp 3638 4024
imp 4023 4025
all 4026
* 173 1425
s 4028
= 7 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 5
= 1480 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 1005
imp 863 4043
all 4044
all 4045
imp 878 1005
imp 1013 4047
imp 4046 4048
all 4049
all 4050
* 173 1480
s 4052
= 7 4053
imp 4054 89
all 4055
imp 4056 89
* 1 4053
+ 4058 5
= 1882 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4057 4064
imp 4065 89
= 1425 871
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 869 4071
imp 4072 89
imp 4066 4073
imp 863 4074
all 4075
all 4076
= 481 919
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 917 4082
imp 4083 89
imp 4084 4019
imp 1013 4085
imp 4077 4086
all 4087
all 4088
all 4089
* 173 1882
s 4091
= 7 4092
imp 4093 89
all 4094
imp 4095 89
* 1 4092
+ 4097 5
= 1974 4098
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4096 4103
imp 4104 89
imp 4105 878
imp 863 4106
all 4107
all 4108
imp 1020 4042
imp 1013 4110
imp 4109 4111
all 4112
all 4113
all 4114
all 4115
v n14
= 4117 998
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 996 4122
imp 4123 89
imp 4124 878
imp 863 4125
all 4126
all 4127
= 1882 871
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 869 4133
imp 4134 89
imp 1020 4135
imp 1013 4136
imp 4128 4137
all 4138
all 4139
all 4140
all 4141
all 4142
spec 1029 230 1523
spec 4143 132 4144
spec 4116 117 4145
spec 4090 17 4146
spec 4051 1090 4147
spec 4027 5 4148
spec 3999 1 4149
mp 3984 4150 1523
mp 1835 4151 1523
mp 297 4152 1523
mp 3557 3983 4153
mp 3885 1523 1523
intro 4155
intro 4156
mp 3900 4154 4157
intro 4158
dne 4159
mp 1431 4160 1523
mp 3825 3884 4161
intro 4162
mp 1432 1523 4163
spec 3866 1 3870
mp 3830 4165 3883
mp 3898 1523 1523
intro 4167
intro 4168
mp 3900 4154 4169
intro 4170
dne 4171
mp 1433 4172 1523
mp 3897 4166 4173
intro 4174
mp 1434 4164 4175
intro 4176
intro 4177
= 25 481
imp 4179 89
all 4180
imp 4181 89
= 17 1
imp 4183 89
imp 4184 3875
imp 126 4185
spec 215 5 1523
spec 4186 366 4187
= 419 6
imp 4189 89
all 4190
imp 4191 89
imp 4192 126
spec 690 5 1523
spec 4193 366 4194
mp 1835 4195 1523
mp 4182 4188 4196
mp 3810 4197 1523
mp 1573 4178 4198
mp 1437 1523 4199
intro 4200
imp 1484 1171
all 4202
* 379 132
s 4204
= 3826 4205
imp 4206 89
all 4207
imp 4208 89
* 1 4205
+ 4210 173
= 230 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4209 4216
imp 4217 89
imp 4203 4218
imp 4203 89
= 174 4205
imp 4221 89
all 4222
imp 4223 89
+ 4210 17
= 230 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4220 4232
imp 4233 89
imp 4219 4234
imp 4235 89
subst 1773 5 366 1523 2042
imp 1429 375
imp 1484 4238
all 4239
s 1926
* 4241 132
s 4242
= 380 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 6
= 230 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
imp 4240 4256
imp 4240 89
= 7 4243
imp 4259 89
all 4260
imp 4261 89
+ 4248 5
= 230 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4258 4270
imp 4271 89
imp 4257 4272
imp 4273 89
* 1733 117
s 4275
= 7 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 5
= 132 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
+ 1090 1
= 4290 4276
imp 4291 89
all 4292
imp 4293 89
+ 4281 366
= 132 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
+ 1733 1
* 1926 132
s 4304
= 4303 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 481
= 230 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
= 7 4305
imp 4319 89
all 4320
imp 4321 89
+ 4310 5
= 230 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
= 366 1
imp 4330 4331
imp 4318 4332
* 3634 230
s 4334
= 174 4335
imp 4336 89
all 4337
imp 4338 89
* 1 4335
+ 4340 17
= 475 4341
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
imp 4339 4346
imp 4347 89
= 7 4335
imp 4349 89
all 4350
imp 4351 89
+ 4340 5
= 475 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
imp 4360 109
imp 4348 4361
all 4362
= 174 3906
imp 4364 89
all 4365
imp 4366 89
+ 3911 17
= 366 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4367 4373
imp 4374 89
imp 3919 109
imp 4375 4376
all 4377
all 4378
= 481 319
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 317 4384
imp 4385 89
= 481 331
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 330 4391
imp 4392 89
imp 4393 109
imp 4386 4394
all 4395
all 4396
all 4397
spec 344 117 1523
spec 4398 17 4399
spec 4379 366 4400
spec 4363 475 4401
spec 4333 1 4402
* 1733 230
s 4404
= 4290 4405
imp 4406 89
all 4407
imp 4408 89
* 1 4405
+ 4410 366
= 475 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4409 4416
imp 4417 89
= 4303 1733
imp 4419 89
all 4420
imp 4421 89
+ 1926 1
= 4423 1926
imp 4424 89
all 4425
imp 4426 89
* 1926 475
s 4428
= 7 4429
imp 4430 89
all 4431
imp 4432 89
* 1 4429
+ 4434 5
= 366 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4433 4440
imp 4441 89
imp 4442 4330
imp 4427 4443
spec 3869 366 1523
spec 4444 475 4445
spec 97 1090 1523
mp 4422 4446 4447
mp 4418 4448 1523
mp 4302 4403 4449
= 174 796
imp 4451 89
all 4452
imp 4453 89
* 1 796
+ 4455 17
= 230 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
subst 4463 5 366 1523 1523
mp 4289 4450 4464
subst 4274 475 1 4465 1523
subst 4236 366 5 4237 4466
mp 1437 1523 4467
intro 4468
mp 3810 4201 4469
intro 4470
dne 4471
intro 4472
intro 4473
gen 4474
gen 4475
mp 3168 1523 4476
mp 3532 4477 1523
intro 4478
mp 3535 3808 4479
intro 4480
mp 3538 3747 4481
intro 4482
mp 3745 3746 4483
intro 4484
intro 4485
intro 1523
mp 3674 1523 4487
mp 3673 1523 1523
intro 4489
dne 4490
intro 4491
mp 3689 4488 4492
intro 4493
mp 3692 4486 4494
intro 4495
mp 3561 1523 1523
intro 4497
intro 4498
mp 3563 1523 4499
intro 4500
dne 4501
mp 3561 4496 4502
intro 4503
mp 3532 1523 1523
intro 4505
intro 4506
mp 3563 1523 4507
intro 4508
dne 4509
mp 3532 4504 4510
intro 4511
mp 3564 4512 1523
mp 3670 1523 4513
intro 4514
gen 4515
mp 3566 1523 4516
intro 4517
dne 4518
mp 3633 1523 4519
intro 4520
gen 4521
mp 3569 3608 4522
intro 4523
dne 4524
intro 4525
mp 954 1523 1523
intro 4527
intro 4528
mp 1035 1523 4529
intro 4530
dne 4531
mp 954 4526 4532
intro 4533
mp 1033 1523 1523
intro 4535
intro 4536
mp 1035 1523 4537
intro 4538
dne 4539
mp 1033 4534 4540
intro 4541
mp 1036 1523 1523
intro 4543
intro 4544
mp 1038 1523 4545
intro 4546
dne 4547
mp 1036 4542 4548
intro 4549
mp 361 1523 1523
intro 4551
intro 4552
mp 1038 1523 4553
intro 4554
dne 4555
mp 361 4550 4556
intro 4557
mp 1039 4558 1523
mp 3544 1523 4559
intro 4560
gen 4561
mp 1041 1523 4562
intro 4563
dne 4564
mp 3165 1523 4565
intro 4566
gen 4567
mp 1044 1523 4568
intro 4569
dne 4570
intro 4571
intro 4572
gen 4573
gen 4574
gen 4575
mp 1084 3519 4576
intro 4577
imp 3688 89
imp 3168 4579
imp 4580 89
imp 4581 89
imp 361 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 3688 3562
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
spec 3582 17 3607
+ 476 1
= 4599 1936
imp 4600 89
all 4601
imp 4602 89
+ 1941 475
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 3208 4612
imp 4613 89
imp 4614 89
imp 361 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
= 4290 3645
imp 4624 89
all 4625
imp 4626 89
+ 3650 366
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4635 89
imp 3641 4636
imp 4637 89
imp 4638 89
imp 361 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
= 117 4604
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4603 4652
imp 4653 89
imp 4654 89
imp 3729 4655
imp 4656 89
imp 4657 89
imp 3699 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
spec 4645 5 1523
spec 4661 1 1523
mp 3688 4477 1523
intro 4666
mp 4581 3808 4667
intro 4668
mp 4584 4665 4669
intro 4670
mp 4663 4664 4671
intro 4672
intro 4673
mp 3674 1523 4492
mp 3689 4675 4487
intro 4676
mp 3692 4674 4677
intro 4678
mp 4591 1523 4499
intro 4680
dne 4681
mp 3561 4679 4682
intro 4683
mp 3688 1523 1523
intro 4685
intro 4686
mp 4591 1523 4687
intro 4688
dne 4689
mp 3688 4684 4690
intro 4691
mp 4592 4692 1523
mp 4647 1523 4693
intro 4694
gen 4695
mp 4594 1523 4696
intro 4697
dne 4698
mp 4623 1523 4699
intro 4700
gen 4701
mp 4597 4598 4702
intro 4703
dne 4704
intro 4705
mp 954 4706 4532
intro 4707
mp 1033 4708 4540
intro 4709
mp 1036 4710 4548
intro 4711
mp 361 4712 4556
intro 4713
mp 1039 4714 1523
mp 4590 1523 4715
intro 4716
gen 4717
mp 1041 1523 4718
intro 4719
dne 4720
mp 3358 1523 4721
intro 4722
gen 4723
mp 1044 1523 4724
intro 4725
dne 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
mp 1053 4578 4732
intro 4733
* 251 366
s 4735
= 7 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 5
= 481 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
imp 4749 89
all 4750
imp 1005 89
all 4752
imp 4753 89
= 1425 290
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 288 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
all 4764
spec 473 475 1523
spec 4765 230 4766
spec 4754 5 4767
= 174 4736
imp 4769 89
all 4770
imp 4771 89
+ 4741 17
= 481 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
* 228 481
s 4781
= 7 4782
imp 4783 89
all 4784
imp 4785 89
* 1 4782
+ 4787 5
= 530 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 4786 4793
imp 4794 89
= 174 759
imp 4796 89
all 4797
imp 4798 89
* 1 759
+ 4800 17
= 475 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
= 7 759
imp 4809 89
all 4810
imp 4811 89
+ 4800 5
= 475 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
* 228 475
s 4821
= 174 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 17
= 366 4828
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
= 366 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
imp 4847 109
imp 4835 4848
* 231 366
s 4850
= 174 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 17
= 481 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
= 7 4851
imp 4865 89
all 4866
imp 4867 89
+ 4856 5
= 481 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4868 4874
imp 4875 89
imp 4876 109
imp 4864 4877
all 4878
* 251 481
s 4880
= 174 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 17
= 530 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
= 7 4881
imp 4895 89
all 4896
imp 4897 89
+ 4886 5
= 530 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
imp 4898 4904
imp 4905 89
imp 4906 109
imp 4894 4907
all 4908
all 4909
= 1425 319
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 317 4915
imp 4916 89
= 1425 331
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 330 4922
imp 4923 89
imp 4924 109
imp 4917 4925
all 4926
all 4927
all 4928
spec 344 230 1523
spec 4929 132 4930
spec 4910 17 4931
spec 4879 1 4932
spec 4849 5 4933
= 419 132
imp 4935 89
all 4936
imp 4937 89
= 229 230
imp 4939 89
all 4940
imp 4941 89
imp 4795 4847
imp 4942 4943
imp 958 4020
all 4945
spec 4946 17 1523
spec 4944 1 4947
mp 4938 4948 1523
mp 4749 4949 1523
mp 4820 4934 4950
mp 4808 4951 1523
subst 4795 1 5 4952 1523
mp 4780 1523 4953
intro 4954
gen 4955
mp 4751 4768 4956
intro 4957
dne 4958
intro 4959
intro 4960
intro 4961
gen 4962
gen 4963
gen 4964
gen 4965
gen 4966
gen 4967
gen 4968
mp 1030 4734 4969
intro 4970
imp 747 706
imp 667 4972
all 4973
+ 230 17
+ 4975 1
= 4976 5
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4974 4981
imp 4982 89
imp 4983 89
imp 667 4984
imp 4985 89
imp 4986 89
all 4987
+ 1698 1
= 4989 5
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 709 4994
imp 4995 89
imp 4996 89
imp 667 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
spec 719 118 1523
spec 5002 5 5003
imp 1005 297
imp 529 5005
all 5006
all 5007
imp 5008 89
imp 612 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 973 926
imp 958 5018
all 5019
all 5020
imp 5021 89
all 5022
= 8 230
imp 5024 89
all 5025
imp 5026 89
imp 5027 706
imp 667 5028
all 5029
= 2102 5
imp 5031 89
all 5032
imp 5033 89
imp 1005 926
imp 529 5035
all 5036
all 5037
imp 5038 89
all 5039
imp 5040 89
imp 5034 5041
imp 5030 5042
imp 667 5043
= 2936 5
imp 5045 89
all 5046
imp 5047 89
imp 4019 926
imp 863 5049
all 5050
all 5051
imp 5052 89
all 5053
imp 5054 89
imp 5048 5055
imp 709 5056
imp 667 5057
all 5058
= 2951 5
imp 5060 89
all 5061
imp 5062 89
= 1480 871
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 869 5068
imp 5069 89
imp 5070 926
imp 863 5071
all 5072
all 5073
imp 5074 89
all 5075
imp 5076 89
imp 5063 5077
imp 709 5078
imp 667 5079
all 5080
all 5081
spec 939 132 1523
spec 5082 117 5083
spec 5059 17 5084
spec 5044 1 5085
mp 667 5086 1523
mp 4974 5087 1523
= 2090 4975
imp 5089 89
all 5090
imp 5091 89
= 2102 1698
imp 5093 89
all 5094
imp 5095 89
imp 4993 5034
imp 5096 5097
= 2936 17
imp 5099 89
all 5100
imp 5101 89
imp 113 5048
imp 5102 5103
all 5104
spec 130 132 1523
spec 5105 2166 5106
spec 5098 1 5107
= 2166 2166
spec 5090 5 1523
refl 2166
law 5111
mp 5109 5110 5112
intro 5113
mp 5092 5108 5114
mp 4980 5115 1523
mp 2810 5088 5116
= 3676 1578
imp 5118 89
all 5119
imp 5120 89
+ 1583 230
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 4019 297
imp 1573 5130
all 5131
all 5132
imp 5133 89
imp 5129 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
* 231 117
s 5143
= 229 5144
imp 5145 89
all 5146
imp 5147 89
* 1 5144
+ 5149 132
= 5 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5148 5155
imp 5156 89
= 132 3550
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 3548 5162
imp 5163 89
= 117 3550
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 3548 5169
imp 5170 89
imp 5164 5171
imp 529 5172
all 5173
all 5174
imp 5175 89
imp 5157 5176
imp 5177 89
imp 5178 89
all 5179
imp 5027 374
imp 667 5181
all 5182
= 8 475
imp 5184 89
all 5185
imp 5186 89
imp 5187 581
imp 667 5188
all 5189
* 476 132
s 5191
= 174 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 17
= 5 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 230 871
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 869 5210
imp 5211 89
imp 5212 885
imp 1573 5213
all 5214
all 5215
imp 5216 89
imp 5205 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 702 5222
imp 5190 5223
imp 849 5224
imp 702 577
imp 667 5226
all 5227
= 5 4801
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 4799 5233
imp 5234 89
= 475 966
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 964 5240
imp 5241 89
= 117 966
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 964 5247
imp 5248 89
imp 5242 5249
imp 863 5250
all 5251
all 5252
imp 5253 89
imp 5235 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 747 5259
imp 5228 5260
imp 743 5261
all 5262
spec 901 1 1523
spec 900 5 5264
spec 5263 117 5265
spec 5225 17 5266
mp 663 5267 1523
mp 5183 5268 1523
= 4989 17
imp 5270 89
all 5271
imp 5272 89
= 118 1698
imp 5274 89
all 5275
imp 5276 89
= 133 2047
imp 5278 89
all 5279
imp 5280 89
+ 2047 1
= 5282 5
imp 5283 89
all 5284
imp 5285 89
imp 5286 911
imp 5281 5287
imp 113 2810
imp 2737 5289
all 5290
spec 130 17 1523
spec 5291 4975 5292
spec 5288 5 5293
+ 17 230
= 5295 4975
spec 5275 230 1523
spec 2114 230 2115
mp 5296 5297 5298
intro 5299
mp 5277 5294 5300
mp 5273 5301 1523
mp 122 5269 5302
= 4599 1900
imp 5304 89
all 5305
imp 5306 89
+ 1905 475
= 17 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 4042 297
imp 1881 5316
all 5317
all 5318
imp 5319 89
imp 5315 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
spec 5326 1 1523
imp 1005 5171
imp 529 5330
all 5331
all 5332
imp 5333 89
imp 5157 5334
imp 5335 89
spec 5137 17 1523
mp 5157 1523 1523
= 419 481
imp 5339 89
all 5340
imp 5341 89
= 230 3912
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 3910 5347
imp 5348 89
= 132 3912
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 3910 5354
imp 5355 89
imp 5349 5356
imp 5342 5357
= 230 966
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 964 5363
imp 5364 89
imp 5242 5365
imp 1881 5366
all 5367
spec 5368 5 1523
spec 5358 1 5369
mp 529 5370 1523
* 251 530
s 5372
= 7 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 5
= 1425 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 5386 5349
imp 5342 5387
imp 4042 5242
imp 1881 5389
all 5390
spec 5391 5 1523
spec 5388 1 5392
mp 529 5393 1523
mp 1005 5394 1523
mp 5164 5371 5395
intro 5396
intro 5397
gen 5398
gen 5399
mp 5333 5338 5400
intro 5401
mp 5336 5337 5402
intro 5403
mp 5139 5329 5404
intro 5405
intro 5406
mp 5175 1523 1523
intro 5408
intro 5409
mp 5177 1523 5410
intro 5411
dne 5412
mp 5175 5407 5413
intro 5414
intro 5338
intro 5416
mp 5177 1523 5417
intro 5418
dne 5419
mp 5157 5415 5420
intro 5421
mp 5178 5422 1523
mp 5328 1523 5423
intro 5424
gen 5425
mp 5180 5303 5426
intro 5427
dne 5428
mp 5142 1523 5429
intro 5430
gen 5431
mp 5023 5117 5432
intro 5433
dne 5434
intro 5435
mp 4980 1523 1523
intro 5437
intro 5438
mp 4982 1523 5439
intro 5440
dne 5441
mp 4980 5436 5442
intro 5443
mp 4974 1523 1523
intro 5445
intro 5446
mp 4982 1523 5447
intro 5448
dne 5449
mp 4974 5444 5450
intro 5451
mp 4983 1523 1523
intro 5453
intro 5454
mp 4985 1523 5455
intro 5456
dne 5457
mp 4983 5452 5458
intro 5459
mp 667 1523 1523
intro 5461
intro 5462
mp 4985 1523 5463
intro 5464
dne 5465
mp 667 5460 5466
intro 5467
mp 4986 5468 1523
mp 5017 1523 5469
intro 5470
gen 5471
mp 4988 5004 5472
intro 5473
dne 5474
gen 5475
gen 5476
gen 5477
gen 5478
mp 990 4971 5479
intro 5480
= 174 132
imp 5482 89
all 5483
imp 5484 89
imp 973 5171
imp 5485 5486
all 5487
all 5488
imp 5489 89
all 5490
imp 5491 89
imp 702 5492
all 5493
= 25 17
imp 5495 89
all 5496
imp 5497 89
spec 5493 5 1523
spec 97 5 1523
mp 5498 5499 5500
intro 5501
= 174 228
imp 5503 89
all 5504
imp 5505 89
imp 5506 5486
all 5507
all 5508
imp 5509 89
all 5510
imp 5511 89
imp 794 5512
imp 5493 5513
all 5514
= 2 17
imp 5516 89
all 5517
imp 5518 89
imp 365 927
all 5520
all 5521
imp 5522 89
all 5523
imp 5524 89
imp 5519 5525
ind 5493
= 0 290
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 288 5532
imp 5533 89
imp 3557 5534
imp 365 5535
all 5536
all 5537
spec 5523 0 1523
= 174 17
imp 5540 89
all 5541
imp 5542 89
spec 186 5 1523
= 419 0
imp 5545 89
all 5546
imp 5547 89
imp 102 3875
imp 5548 5549
= 229 17
imp 5551 89
all 5552
imp 5553 89
= 229 5
imp 5555 89
all 5556
imp 5557 89
imp 113 5558
imp 5554 5559
all 5560
spec 130 6 1523
spec 5561 0 5562
spec 5550 5 5563
mp 365 5564 1523
spec 102 5 1523
mp 5519 5565 5566
mp 5543 5544 5567
intro 5568
dne 5569
intro 5570
intro 5571
gen 5572
gen 5573
mp 5538 5539 5574
intro 5575
intro 5576
mp 5526 5527 5577
mp 702 1523 1523
= 174 231
imp 5580 89
all 5581
imp 5582 89
imp 1005 885
imp 5583 5584
all 5585
all 5586
imp 5587 89
all 5588
imp 5589 89
imp 3919 89
all 5591
imp 973 89
all 5593
imp 5594 89
= 530 290
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 288 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
all 5605
spec 473 230 1523
spec 5606 132 5607
spec 5595 5 5608
imp 4019 5249
imp 480 5610
all 5611
all 5612
imp 5613 89
all 5614
imp 5615 89
* 228 230
s 5617
= 174 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 17
= 5 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 5365 5249
imp 958 5632
all 5633
all 5634
imp 5635 89
imp 5631 5636
imp 5637 89
imp 5638 89
all 5639
= 346 230
imp 5641 89
all 5642
imp 5643 89
imp 5027 634
imp 667 5645
all 5646
* 231 475
s 5648
= 174 5649
imp 5650 89
all 5651
imp 5652 89
* 1 5649
+ 5654 17
= 5 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5653 5660
imp 5661 89
= 475 998
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 996 5667
imp 5668 89
= 117 998
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 996 5674
imp 5675 89
imp 5669 5676
imp 529 5677
all 5678
all 5679
imp 5680 89
imp 5662 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5027 5686
imp 5647 5687
imp 5644 5688
= 346 475
imp 5690 89
all 5691
imp 5692 89
imp 702 370
imp 667 5694
all 5695
= 5 4773
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 4772 5701
imp 5702 89
= 366 4012
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 4010 5708
imp 5709 89
= 117 4012
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 4010 5715
imp 5716 89
imp 5710 5717
imp 863 5718
all 5719
all 5720
imp 5721 89
imp 5703 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5187 5727
imp 5696 5728
imp 5693 5729
all 5730
= 481 871
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 869 5736
imp 5737 89
imp 5738 885
imp 863 5739
all 5740
all 5741
imp 5742 89
imp 859 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 702 5748
imp 852 5749
imp 849 5750
all 5751
all 5752
spec 901 5 1523
spec 5753 117 5754
spec 5731 17 5755
spec 5689 1 5756
mp 743 5757 1523
= 8 366
imp 5759 89
all 5760
imp 5761 89
imp 5762 634
imp 667 5763
spec 5764 1 1523
mp 667 5765 1523
= 133 475
imp 5767 89
all 5768
imp 5769 89
= 25 230
imp 5771 89
all 5772
imp 5773 89
imp 2810 113
imp 5774 5775
spec 130 1 1523
spec 129 117 5777
spec 5776 230 5778
mp 747 5779 1523
mp 5770 5780 1523
mp 5187 5766 5781
intro 5782
intro 5783
gen 5784
mp 750 5758 5785
= 2936 132
imp 5787 89
all 5788
imp 5789 89
imp 5063 113
imp 4182 5791
spec 129 475 5777
spec 5792 117 5793
* 228 366
s 5795
= 7 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 5
= 481 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
= 8 481
imp 5810 89
all 5811
imp 5812 89
imp 5809 5813
= 8 530
imp 5815 89
all 5816
imp 5817 89
imp 1005 5818
all 5819
= 8 1425
imp 5821 89
all 5822
imp 5823 89
imp 4761 5824
all 5825
all 5826
spec 906 475 1523
spec 5827 230 5828
spec 5820 17 5829
spec 5814 1 5830
mp 3919 5831 1523
mp 5762 5794 5832
mp 5790 5833 1523
mp 747 5786 5834
imp 4042 5676
imp 1094 5836
all 5837
all 5838
imp 5839 89
all 5840
imp 5841 89
spec 5840 1 1523
= 5 230
imp 5844 89
= 419 366
imp 5846 89
all 5847
imp 5848 89
= 475 4899
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 4898 5854
imp 5855 89
= 132 4899
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 4898 5861
imp 5862 89
imp 5856 5863
imp 5849 5864
= 230 4012
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 4010 5870
imp 5871 89
imp 5710 5872
imp 1573 5873
all 5874
spec 5875 5 1523
spec 5865 1 5876
mp 958 5877 1523
* 251 1425
s 5879
= 7 5880
imp 5881 89
all 5882
imp 5883 89
* 1 5880
+ 5885 5
= 1480 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5884 5891
imp 5892 89
imp 5893 5856
imp 5849 5894
imp 4066 5710
imp 1573 5896
all 5897
spec 5898 5 1523
spec 5895 1 5899
mp 958 5900 1523
mp 4019 5901 1523
mp 5365 5878 5902
intro 5903
= 25 475
imp 5905 89
all 5906
imp 5907 89
spec 4186 230 4187
spec 4193 230 4194
mp 480 5910 1523
mp 5908 5909 5911
mp 5845 5912 1523
mp 958 5904 5913
mp 5249 1523 5914
intro 5915
* 6 481
s 5917
= 174 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 17
= 132 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
subst 1773 5 230 1523 2042
* 476 530
s 5933
= 7 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 5
= 1425 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
* 1090 481
s 5948
= 7 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5
= 132 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
= 229 5934
imp 5963 89
all 5964
imp 5965 89
+ 5939 132
= 1425 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
* 1090 1425
s 5975
= 3676 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 230
= 1480 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
= 7 5976
imp 5990 89
all 5991
imp 5992 89
+ 5981 5
= 1480 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 6001 2831
imp 5989 6002
* 1733 1480
s 6004
= 174 6005
imp 6006 89
all 6007
imp 6008 89
* 1 6005
+ 6010 17
= 1882 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6009 6016
imp 6017 89
= 7 6005
imp 6019 89
all 6020
imp 6021 89
+ 6010 5
= 1882 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6022 6028
imp 6029 89
imp 6030 109
imp 6018 6031
all 6032
* 251 1882
s 6034
= 174 6035
imp 6036 89
all 6037
imp 6038 89
* 1 6035
+ 6040 17
= 1974 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6039 6046
imp 6047 89
= 7 6035
imp 6049 89
all 6050
imp 6051 89
+ 6040 5
= 1974 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6052 6058
imp 6059 89
imp 6060 109
imp 6048 6061
all 6062
all 6063
= 4117 319
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 317 6069
imp 6070 89
= 4117 331
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 330 6076
imp 6077 89
imp 6078 109
imp 6071 6079
all 6080
all 6081
all 6082
spec 344 530 1523
spec 6083 481 6084
spec 6064 230 6085
spec 6033 117 6086
spec 6003 1 6087
mp 5974 6088 1523
mp 5947 6089 1523
subst 5962 117 1 6090 1523
intro 6091
* 6 1425
s 6093
= 174 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 17
= 1480 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
= 1 475
refl 230
law 6109
subst 6108 230 5 5932 6110
subst 6107 5 230 6111 1523
mp 5947 6092 6112
subst 5931 230 5 5932 6113
mp 5249 1523 6114
intro 6115
mp 5845 5916 6116
intro 6117
dne 6118
intro 6119
intro 6120
gen 6121
gen 6122
mp 5613 5843 6123
intro 6124
intro 6125
mp 5635 1523 1523
intro 6127
intro 6128
mp 5637 1523 6129
intro 6130
dne 6131
mp 5635 6126 6132
intro 6133
mp 5631 1523 1523
intro 6135
intro 6136
mp 5637 1523 6137
intro 6138
dne 6139
mp 5631 6134 6140
intro 6141
mp 5638 6142 1523
mp 5842 1523 6143
intro 6144
gen 6145
mp 5640 5835 6146
intro 6147
dne 6148
mp 5616 1523 6149
intro 6150
gen 6151
mp 5592 5609 6152
intro 6153
dne 6154
mp 5590 1523 6155
intro 6156
gen 6157
mp 5491 5579 6158
intro 6159
dne 6160
intro 6161
= 25 173
imp 6163 89
all 6164
imp 6165 89
imp 191 113
imp 6166 6167
spec 129 198 5777
spec 6168 17 6169
spec 107 1 1523
mp 107 6170 6171
mp 794 6172 1523
mp 702 6162 6173
intro 6174
intro 6175
gen 6176
mp 5515 5578 6177
mp 5494 5502 6178
intro 6179
intro 6180
intro 6181
gen 6182
gen 6183
gen 6184
gen 6185
mp 940 5481 6186
intro 6187
mp 294 1523 1523
intro 6189
intro 6190
mp 296 1523 6191
intro 6192
dne 6193
+ 5 289
= 6195 132
spec 5772 289 1523
* 5 313
+ 17 6198
= 6199 1
= 1 230
refl 132
law 6202
subst 6201 132 290 1523 6203
= 25 42
spec 15 5 1523
spec 6205 289 6206
subst 6200 290 132 6204 6207
mp 6196 6197 6208
intro 6209
mp 5774 1523 6210
intro 6211
gen 6212
mp 293 6194 6213
intro 6214
dne 6215
intro 6216
gen 6217
gen 6218
gen 6219
gen 6220
mp 907 6188 6221
intro 6222
= 7 132
imp 6224 89
all 6225
imp 6226 89
* 6 230
s 6228
* 6229 1
* 5618 17
s 6231
= 6230 6232
imp 6233 89
all 6234
imp 6235 89
imp 6227 6236
all 6237
imp 6238 89
all 6239
imp 209 577
imp 667 6241
all 6242
* 6 475
s 6244
* 6245 1
* 3906 17
s 6247
= 6246 6248
imp 6249 89
all 6250
imp 6251 89
imp 794 6252
all 6253
imp 6254 89
all 6255
imp 6256 89
imp 6243 6257
imp 743 6258
spec 811 17 1523
spec 6259 5 6260
mp 849 6261 1523
mp 852 6262 1523
= 419 5618
imp 6264 89
all 6265
imp 6266 89
+ 5623 117
= 5 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
imp 973 5249
imp 958 6276
all 6277
all 6278
imp 6279 89
imp 6275 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
* 313 5
s 6286
* 312 230
+ 6288 17
* 6287 6289
+ 230 6290
= 6291 319
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 317 6296
imp 6297 89
* 5649 117
s 6299
* 5648 366
+ 6301 132
* 6300 6302
+ 366 6303
= 6304 871
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 869 6309
imp 6310 89
imp 878 6311
imp 863 6312
all 6313
all 6314
imp 6315 89
imp 6298 6316
imp 6317 89
s 298
* 283 132
+ 6320 5
* 6319 6321
+ 132 6322
spec 6283 6323 1523
= 25 312
imp 6325 89
all 6326
imp 6327 89
imp 126 4192
spec 180 5 1523
spec 6329 283 6330
= 133 312
imp 6332 89
all 6333
imp 6334 89
= 25 132
imp 6336 89
all 6337
imp 6338 89
= 118 230
imp 6340 89
all 6341
imp 6342 89
imp 2810 126
imp 6343 6344
= 133 17
imp 6346 89
all 6347
imp 6348 89
imp 113 911
imp 6349 6350
all 6351
spec 130 5 1523
spec 6352 117 6353
spec 6345 283 6354
mp 6339 6355 1523
+ 3771 1
= 6357 312
imp 6358 89
all 6359
imp 6360 89
= 133 3771
imp 6362 89
all 6363
imp 6364 89
* 51 230
= 2090 6366
imp 6367 89
all 6368
imp 6369 89
+ 6366 1
= 6371 5
imp 6372 89
all 6373
imp 6374 89
imp 6375 2810
imp 6370 6376
= 2102 17
imp 6378 89
all 6379
imp 6380 89
imp 113 5034
imp 6381 6382
all 6383
spec 130 117 1523
spec 6384 3748 6385
spec 6377 283 6386
= 117 3748
spec 2832 3748 2833
= 1 3771
spec 56 117 1523
refl 3748
law 6392
subst 6390 3748 117 6391 6393
mp 6388 6389 6394
mp 6365 6387 6395
= 133 132
imp 6397 89
all 6398
imp 6399 89
= 346 251
imp 6401 89
all 6402
imp 6403 89
= 346 228
imp 6405 89
all 6406
imp 6407 89
= 6371 236
imp 6409 89
all 6410
imp 6411 89
imp 2810 6412
imp 6408 6413
= 346 231
imp 6415 89
all 6416
imp 6417 89
+ 3786 1
= 6419 547
imp 6420 89
all 6421
imp 6422 89
imp 113 6423
imp 6418 6424
all 6425
= 6419 153
imp 6427 89
all 6428
imp 6429 89
imp 113 6430
imp 849 6431
all 6432
all 6433
spec 162 51 1523
spec 6434 173 6435
spec 6426 117 6436
spec 6414 117 6437
spec 450 17 1523
mp 6404 6438 6439
spec 97 117 1523
mp 6400 6440 6441
mp 6361 6396 6442
mp 6335 6356 6443
mp 6328 6331 6444
mp 317 1523 6445
* 1 6321
+ 6447 132
* 6448 284
+ 6449 5
= 6323 6450
spec 6293 6448 1523
s 826
* 6453 6289
+ 230 6454
* 1 6289
+ 6456 230
* 6457 313
+ 6458 17
= 6455 6459
* 5618 1
s 6461
* 5617 475
+ 6463 5
* 6462 6464
+ 475 6465
* 1 6464
+ 6467 475
* 6468 5618
+ 6469 5
= 6466 6470
all 6471
* 5649 1
s 6473
* 5648 17
+ 6475 5
* 6474 6476
+ 17 6477
* 1 6476
+ 6479 17
* 6480 5649
+ 6481 5
= 6478 6482
all 6483
all 6484
spec 824 283 1523
spec 6485 132 6486
spec 6472 5 6487
spec 6460 1 6488
mp 6451 6452 6489
intro 6490
mp 6295 6446 6491
intro 6492
mp 6298 1523 6493
* 865 1
= 6495 6303
imp 6496 89
all 6497
imp 6498 89
* 4736 1
= 6500 5
imp 6501 89
all 6502
imp 6503 89
+ 481 5
= 6505 4773
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 4772 6510
imp 6511 89
imp 6504 6512
imp 4780 6513
+ 6463 117
* 6232 6515
= 174 4782
imp 6517 89
all 6518
imp 6519 89
+ 4787 17
= 530 6521
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6520 6526
imp 6527 89
* 4782 1
= 6529 5
imp 6530 89
all 6531
imp 6532 89
+ 530 5
= 6534 6521
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6520 6539
imp 6540 89
imp 6533 6541
imp 6528 6542
all 6543
= 174 5373
imp 6545 89
all 6546
imp 6547 89
+ 5378 17
= 1425 6549
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
imp 6548 6554
imp 6555 89
* 5373 1
= 6557 5
imp 6558 89
all 6559
imp 6560 89
+ 1425 5
= 6562 6549
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6548 6567
imp 6568 89
imp 6561 6569
imp 6556 6570
all 6571
all 6572
= 1480 319
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 317 6578
imp 6579 89
+ 1480 5
= 6581 319
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 317 6586
imp 6587 89
imp 830 6588
imp 6580 6589
all 6590
all 6591
all 6592
spec 844 475 1523
spec 6593 230 6594
spec 6573 5 6595
spec 6544 1 6596
spec 6514 6516 6597
mp 878 6598 1523
= 6495 6300
imp 6600 89
all 6601
imp 6602 89
* 476 366
s 6604
* 6605 132
s 6606
= 6500 6607
imp 6608 89
all 6609
imp 6610 89
* 6607 5
= 6500 6612
imp 6613 89
all 6614
imp 6615 89
imp 6611 6616
= 6529 17
imp 6618 89
all 6619
imp 6620 89
= 6529 69
imp 6622 89
all 6623
imp 6624 89
imp 6621 6625
all 6626
spec 687 6229 1523
spec 6627 6232 6628
spec 6617 6515 6629
= 7 475
imp 6631 89
all 6632
imp 6633 89
* 6 366
s 6635
* 6636 1
= 6637 6607
imp 6638 89
all 6639
imp 6640 89
imp 6634 6641
spec 6642 5 1523
mp 863 6643 1523
mp 6603 6630 6644
mp 6499 6599 6645
intro 6646
intro 6647
gen 6648
gen 6649
mp 6315 6494 6650
intro 6651
mp 6318 6324 6652
intro 6653
mp 6285 1523 6654
intro 6655
gen 6656
mp 6240 6263 6657
intro 6658
dne 6659
intro 6660
intro 6661
intro 6662
gen 6663
gen 6664
gen 6665
gen 6666
mp 902 6223 6667
intro 6668
mp 317 1523 1523
intro 6670
intro 6671
mp 325 1523 6672
intro 6673
dne 6674
mp 317 1523 6675
mp 323 1523 1523
intro 6677
intro 6678
mp 325 1523 6679
intro 6680
dne 6681
+ 475 17
= 6683 6268
imp 6684 89
all 6685
imp 6686 89
= 6461 17
imp 6688 89
all 6689
+ 5654 132
= 1742 6691
imp 6692 89
all 6693
imp 6694 89
* 8 5618
+ 6696 117
= 6683 6697
spec 6693 8 1523
* 18 5649
+ 6700 132
= 2113 6701
* 5 5618
+ 6703 117
= 1 366
refl 475
law 6706
subst 6705 475 6704 1523 6707
* 17 5649
+ 6709 132
+ 6710 1
= 6711 6701
* 5649 5
= 1 6713
refl 6461
law 6715
subst 6714 6461 17 1523 6716
subst 2700 17 6461 6717 2702
+ 6710 6713
= 6719 1
* 132 230
* 1 6721
* 1 230
* 5 6721
* 5 230
+ 6725 117
+ 6724 6726
+ 5 6727
+ 6723 6728
+ 6722 6729
+ 1 6730
= 1 6701
= 6701 1
+ 6724 6725
+ 5 6734
+ 6723 6735
+ 6722 6736
+ 1 6737
+ 6738 117
* 230 475
* 5 6740
* 5 475
* 17 6740
* 17 475
+ 6743 6744
+ 17 6745
+ 6742 6746
+ 6741 6747
+ 5 6748
+ 6749 132
= 6750 1
+ 6737 117
+ 1 6752
+ 6748 132
+ 5 6754
= 6755 8
= 6754 1
+ 6736 117
+ 6722 6758
+ 6747 132
+ 6741 6760
+ 6741 1
= 6761 6762
= 6760 1
+ 6735 117
+ 6723 6765
+ 6746 132
+ 6742 6767
+ 6742 1
= 6768 6769
= 6767 1
+ 6734 117
+ 5 6772
+ 6745 132
+ 17 6774
= 6775 25
+ 6745 1
+ 6744 1
+ 6743 6778
= 6777 6779
* 475 366
* 117 6781
+ 6782 5
+ 6783 1
+ 6782 8
= 6784 6785
all 6786
spec 23 6724 1523
spec 6787 6725 6788
spec 6780 117 6789
refl 6773
law 6791
subst 6776 6772 6727 6790 6792
+ 6746 1
+ 17 6777
= 6794 6795
+ 117 8
= 164 6797
all 6798
spec 23 5 1523
spec 6799 6734 6800
spec 6796 117 6801
subst 6771 6773 6728 6793 6802
refl 6766
law 6804
subst 6770 6765 6728 6803 6805
+ 6747 1
+ 6742 6794
= 6807 6808
* 17 366
+ 6810 5
+ 6811 1
+ 6810 8
= 6812 6813
all 6814
spec 23 6723 1523
spec 6815 6735 6816
spec 6809 117 6817
subst 6764 6766 6729 6806 6818
refl 6759
law 6820
subst 6763 6758 6729 6819 6821
+ 6748 1
+ 6741 6807
= 6823 6824
* 17 6781
+ 6826 5
+ 6827 1
+ 6826 8
= 6828 6829
all 6830
spec 23 6722 1523
spec 6831 6736 6832
spec 6825 117 6833
subst 6757 6759 6730 6822 6834
refl 6753
law 6836
subst 6756 6752 6730 6835 6837
+ 6749 1
+ 5 6823
= 6839 6840
spec 22 6737 2478
spec 6841 117 6842
subst 6751 6753 6731 6838 6843
= 6701 2411
= 6700 1
+ 6721 230
+ 51 6847
* 13 6848
+ 5 17
+ 6740 475
+ 51 6851
* 6850 6852
= 6853 1
+ 6722 6723
+ 1 6855
+ 6856 6735
+ 6741 6742
+ 5 6858
+ 6859 6746
= 6860 1
+ 6855 6735
+ 1 6862
+ 6858 6746
+ 5 6864
= 6865 8
+ 6858 1
+ 6741 6769
= 6867 6868
spec 6831 6723 6832
spec 6869 6735 6870
refl 6863
law 6872
subst 6866 6862 6737 6871 6873
+ 6859 1
+ 5 6867
= 6875 6876
spec 22 6855 2478
spec 6877 6735 6878
subst 6861 6863 6738 6874 6879
* 1 6848
* 5 6848
+ 6881 6882
* 5 6852
* 17 6852
+ 6884 6885
= 6886 1
+ 6856 6882
+ 6859 6885
= 6889 6875
= 6885 1
* 5 51
* 5 6847
+ 6892 6893
* 17 51
* 17 6851
+ 6895 6896
= 6897 1
+ 5 6893
+ 17 6896
= 6900 25
+ 6740 1
* 17 6902
+ 6743 70
= 6903 6904
* 117 8
+ 153 676
= 6906 6907
all 6908
spec 74 5 1523
spec 6909 6721 6910
spec 6905 230 6911
refl 6899
law 6913
subst 6901 6893 6734 6912 6914
+ 1 6896
= 6897 6916
spec 53 5 1523
refl 6894
law 6919
subst 6917 6892 5 6918 6920
subst 6898 6899 6735 6915 6921
* 17 346
+ 6895 70
= 6923 6924
spec 6909 51 6910
spec 6925 6847 6926
subst 6891 6894 6735 6922 6927
refl 6888
law 6929
subst 6890 6882 6735 6928 6930
+ 1 6885
= 6886 6932
= 6884 1
* 1 6847
+ 52 6935
* 5 6851
+ 6892 6937
= 6938 1
+ 1 6935
+ 5 6937
= 6941 8
* 5 6902
+ 6741 59
= 6943 6944
spec 74 1 1523
spec 73 6721 6946
spec 6945 230 6947
refl 6940
law 6949
subst 6942 6935 6855 6948 6950
+ 1 6937
= 6938 6952
spec 53 1 1523
refl 6936
law 6955
subst 6953 52 1 6954 6956
subst 6939 6940 6856 6951 6957
* 5 346
+ 6892 59
= 6959 6960
spec 73 51 6946
spec 6961 6847 6962
subst 6934 6936 6856 6958 6963
refl 6883
law 6965
subst 6933 6881 6856 6964 6966
subst 6887 6888 6857 6931 6967
* 6850 1
+ 59 70
= 6969 6970
spec 80 1 1523
spec 79 5 6972
spec 6971 6848 6973
subst 6854 6883 6857 6968 6974
subst 6854 6857 6738 6880 6975
* 13 5618
* 6850 5649
= 6978 6969
= 5649 1
+ 6847 51
+ 6851 51
= 6982 1
+ 51 230
+ 6721 6984
+ 6740 346
+ 51 6902
= 6986 6987
+ 6781 8
+ 6781 1
+ 5 6990
= 6989 6991
all 6992
spec 34 6721 1523
spec 6993 51 6994
spec 6988 230 6995
+ 6721 2156
+ 475 51
+ 6740 6998
= 6999 6902
+ 1 475
= 2102 7001
spec 15 230 1523
spec 7002 51 7003
refl 6997
law 7005
subst 7000 2156 6984 7004 7006
+ 6851 1
+ 6740 2102
= 7008 7009
+ 6781 5
+ 7011 1
= 7012 6989
all 7013
spec 23 6721 1523
spec 7014 230 7015
spec 7010 51 7016
subst 6983 6997 6985 7007 7017
subst 6983 6985 6848 6996 7018
s 6847
= 1 6982
+ 6847 0
s 7022
+ 6851 0
s 7024
= 7025 198
add0 6847
law 7027
refl 7023
law 7029
subst 7026 7022 6847 7028 7030
addS 6847 0
law 7032
subst 6983 7023 7020 7031 7033
refl 6981
law 7035
subst 7021 6981 7020 7034 7036
= 5649 198
= 5648 1
* 2142 230
* 6984 475
= 7041 1
+ 230 6721
spec 7002 6721 7003
+ 6366 6721
* 51 475
+ 7046 6740
+ 1 6740
= 7047 7048
spec 56 230 1523
refl 7045
law 7051
subst 7049 6366 230 7050 7052
* 6984 1
+ 55 2684
= 7054 7055
* 2406 1
+ 55 59
= 7057 7058
all 7059
spec 80 51 1523
spec 7060 132 7061
spec 7056 230 7062
subst 7042 7045 7043 7053 7063
subst 7042 7043 6847 7044 7064
* 1 475
= 5648 7066
= 231 1
= 1 2156
= 2156 1
+ 132 0
s 7071
= 1318 198
add0 132
law 7074
refl 7072
law 7076
subst 7073 7071 132 7075 7077
addS 132 0
law 7079
subst 7070 7072 228 7078 7080
refl 2154
law 7082
subst 7069 2154 228 7081 7083
subst 7068 2154 2142 2159 7084
refl 5617
law 7086
subst 7067 228 2142 7085 7087
subst 7039 7040 6847 7065 7088
refl 5618
law 7090
subst 7038 5617 6847 7089 7091
subst 6980 7020 6981 7037 7092
subst 6980 6981 6848 7019 7093
refl 6977
law 7095
subst 6979 5618 6848 7094 7096
= 6700 5654
spec 6205 1 6206
refl 6696
law 7100
subst 7098 8 13 7099 7101
subst 6846 6977 6849 7097 7102
subst 6846 6849 6738 6976 7103
refl 6697
law 7105
subst 6845 6696 6738 7104 7106
subst 6733 6739 6731 6844 7107
subst 6732 6697 6731 7108 7106
+ 6728 6856
+ 6744 132
+ 6743 7111
+ 17 7112
+ 7113 6859
= 7114 1
+ 6723 6727
+ 6722 7116
+ 1 7117
+ 5 7118
+ 6742 7112
+ 6741 7120
+ 5 7121
+ 17 7122
= 7123 1
+ 5 7117
+ 1 7125
+ 17 7121
+ 5 7127
= 7128 8
= 7127 1
+ 5 7116
+ 6722 7131
+ 17 7120
+ 6741 7133
= 7134 6762
+ 17 6769
+ 6742 25
= 7136 7137
+ 5 118
= 6797 7139
all 7140
spec 34 5 1523
spec 7141 6723 7142
spec 7138 6727 7143
refl 7132
law 7145
subst 7135 7131 6729 7144 7146
+ 17 6762
+ 6741 25
= 7148 7149
spec 7141 6722 7142
spec 7150 7116 7151
subst 7130 7132 6730 7147 7152
refl 7126
law 7154
subst 7129 7125 6730 7153 7155
spec 7141 1 7142
spec 32 7117 7157
subst 7124 7126 6731 7156 7158
+ 6727 6856
+ 5 7160
+ 7112 6859
+ 17 7162
= 7163 25
= 7162 1
+ 6723 6726
+ 6722 7166
+ 1 7167
+ 6724 7168
+ 6742 7111
+ 6741 7170
+ 5 7171
+ 6743 7172
= 7173 1
+ 6724 7167
+ 1 7175
+ 6743 7171
+ 5 7177
= 7178 8
= 7177 1
+ 6724 7166
+ 6722 7181
+ 6743 7170
+ 6741 7183
= 7184 6762
+ 6743 6769
+ 6743 1
+ 6742 7187
= 7186 7188
+ 6782 1
+ 5 7190
= 6785 7191
all 7192
spec 34 6724 1523
spec 7193 6723 7194
spec 7189 6726 7195
refl 7182
law 7197
subst 7185 7181 7116 7196 7198
+ 6743 6762
+ 6741 7187
= 7200 7201
spec 7193 6722 7194
spec 7202 7166 7203
subst 7180 7182 7117 7199 7204
refl 7176
law 7206
subst 7179 7175 7117 7205 7207
+ 6743 8
+ 5 7187
= 7209 7210
spec 7193 1 7194
spec 7211 7167 7212
subst 7174 7176 7118 7208 7213
+ 6726 6856
+ 6724 7215
+ 7111 6859
+ 6743 7217
= 7218 7187
= 7217 1
+ 6723 117
+ 6722 7221
+ 1 7222
+ 6725 7223
+ 6742 132
+ 6741 7225
+ 5 7226
+ 6744 7227
= 7228 1
+ 6725 7222
+ 1 7230
+ 6744 7226
+ 5 7232
= 7233 8
= 7232 1
+ 6725 7221
+ 6722 7236
+ 6744 7225
+ 6741 7238
= 7239 6762
+ 6744 6769
+ 6742 6778
= 7241 7242
* 117 366
+ 7244 8
+ 7244 1
+ 5 7246
= 7245 7247
all 7248
spec 34 6725 1523
spec 7249 6723 7250
spec 7243 117 7251
refl 7237
law 7253
subst 7240 7236 7166 7252 7254
+ 6744 6762
+ 6741 6778
= 7256 7257
spec 7249 6722 7250
spec 7258 7221 7259
subst 7235 7237 7167 7255 7260
refl 7231
law 7262
subst 7234 7230 7167 7261 7263
+ 6744 8
+ 5 6778
= 7265 7266
spec 7249 1 7250
spec 7267 7222 7268
subst 7229 7231 7168 7264 7269
+ 117 6856
+ 6725 7271
+ 132 6859
+ 6744 7273
= 7274 6778
= 7273 1
+ 117 6855
+ 1 7277
+ 132 6858
+ 5 7279
= 7280 8
= 7279 1
+ 117 6723
+ 6722 7283
+ 132 6742
+ 6741 7285
= 7286 6762
spec 2412 6723 2413
refl 7284
law 7289
subst 7287 7283 7221 7288 7290
+ 132 6762
+ 6741 133
= 7292 7293
spec 2424 6722 2425
spec 7294 6723 7295
subst 7282 7284 7222 7291 7296
refl 7278
law 7298
subst 7281 7277 7222 7297 7299
spec 2424 1 2425
spec 2149 6855 7301
subst 7276 7278 7223 7300 7302
refl 7272
law 7304
subst 7275 7271 7223 7303 7305
+ 7111 1
+ 6744 133
= 7307 7308
+ 7244 5
+ 7310 1
= 7311 7245
all 7312
spec 23 6725 1523
spec 7313 117 7314
spec 7309 6856 7315
subst 7220 7272 7224 7306 7316
subst 7220 7224 7168 7270 7317
refl 7216
law 7319
subst 7219 7215 7168 7318 7320
+ 7112 1
+ 6743 7307
= 7322 7323
spec 6787 6726 6788
spec 7324 6856 7325
subst 7165 7216 7169 7321 7326
subst 7165 7169 7118 7214 7327
refl 7161
law 7329
subst 7164 7160 7118 7328 7330
+ 7113 1
+ 17 7322
= 7332 7333
spec 6799 6727 6800
spec 7334 6856 7335
subst 7115 7161 7119 7331 7336
subst 7115 7119 6731 7159 7337
+ 6728 6461
+ 7113 6713
= 7340 7332
= 6713 1
* 6848 1
* 6852 5
= 7344 1
* 6847 1
+ 55 7346
* 6851 5
+ 347 7348
= 7349 1
+ 1 7346
+ 5 7348
= 7352 8
= 7348 1
* 6721 1
+ 7355 2684
* 6740 5
+ 7357 2929
= 7358 1
+ 6722 2684
+ 6741 2929
= 7361 6762
= 2695 7066
spec 66 230 1523
spec 7363 1 7364
refl 7360
law 7366
subst 7362 2684 6723 7365 7367
= 7358 2996
= 7357 1
* 132 6723
* 230 6742
= 7372 1
* 1 132
* 7374 230
* 6725 1
* 5 2684
= 7376 7377
spec 86 1 1523
spec 85 132 7379
spec 7378 230 7380
* 2676 230
* 2847 475
= 7383 7066
= 2684 6723
spec 66 132 1523
spec 7385 1 7386
refl 7382
law 7388
subst 7384 2676 7374 7387 7389
= 1 7383
* 2847 1
* 230 59
= 7392 7393
* 2929 1
* 475 59
= 7395 7396
all 7397
spec 86 132 1523
spec 7398 1 7399
spec 7394 230 7400
subst 7391 7382 7371 7401 7389
subst 7373 7382 7375 7390 7402
subst 7373 7375 6722 7381 7403
* 132 2684
* 230 2929
= 7406 2684
refl 7405
law 7408
subst 7407 2684 6723 7365 7409
* 6740 1
* 230 2695
= 7411 7412
spec 7398 230 7399
spec 7413 1 7414
subst 7370 7405 7371 7410 7415
subst 7370 7371 6722 7404 7416
refl 7356
law 7418
subst 7369 7355 6722 7417 7419
subst 7359 7360 6855 7368 7420
* 6851 1
+ 7411 2695
= 7422 7423
* 7011 1
* 6781 1
+ 7426 59
= 7425 7427
all 7428
spec 80 6721 1523
spec 7429 230 7430
spec 7424 1 7431
subst 7354 7356 6855 7421 7432
refl 7351
law 7434
subst 7353 7346 6855 7433 7435
+ 1 7348
= 7349 7437
spec 56 1 1523
refl 7347
law 7440
subst 7438 55 1 7439 7441
subst 7350 7351 6856 7436 7442
* 6852 1
+ 55 7422
= 7444 7445
spec 7060 6847 7061
spec 7446 1 7447
subst 7345 7347 6856 7443 7448
= 6713 64
subst 7450 5618 6848 7094 6716
subst 7342 7343 6856 7449 7451
refl 7339
law 7453
subst 7341 6461 6856 7452 7454
+ 1 6713
= 6719 7456
= 6710 1
= 6710 2411
= 6709 1
= 6709 70
refl 6703
law 7462
subst 7461 5618 6848 7094 7463
subst 7460 6882 6735 6928 7464
refl 6704
law 7466
subst 7459 6703 6735 7465 7467
subst 7458 6765 6728 6803 7468
+ 6704 6461
refl 7470
law 7471
subst 7457 6704 6728 7469 7472
subst 6720 7339 7110 7455 7473
subst 6720 7110 6731 7338 7474
subst 6720 6731 6697 7109 7475
subst 6712 6461 17 6718 7476
subst 6702 6704 475 6708 7477
mp 6698 6699 7478
intro 7479
mp 6695 1523 7480
intro 7481
gen 7482
mp 6690 1523 7483
intro 7484
dne 7485
mp 6687 1523 7486
intro 7487
gen 7488
mp 322 6682 7489
intro 7490
dne 7491
mp 835 6676 7492
intro 7493
intro 7494
intro 7495
gen 7496
gen 7497
gen 7498
gen 7499
gen 7500
mp 845 6669 7501
intro 7502
* 132 117
+ 7504 17
* 941 7505
+ 117 7506
= 7507 1
* 5 117
* 1 7509
* 17 117
* 1 7511
* 117 117
* 17 7513
* 1 7514
+ 17 7511
+ 5 7516
+ 7515 7517
+ 7512 7518
+ 7510 7519
+ 64 7520
* 5 7505
+ 7522 117
* 7523 228
+ 7524 17
= 1 7525
= 7525 1
+ 7515 7516
+ 7512 7528
+ 7510 7529
+ 64 7530
+ 7531 5
* 5 17
* 17 132
* 5 7534
* 117 132
* 5 7536
* 132 132
* 117 7538
* 5 7539
+ 117 7536
+ 7540 7541
+ 7537 7542
+ 7535 7543
+ 7533 7544
+ 7545 17
= 7546 1
+ 7530 5
+ 64 7548
+ 7544 17
+ 7533 7550
+ 7533 1
= 7551 7552
= 7550 1
+ 7529 5
+ 7510 7555
+ 7543 17
+ 7535 7557
+ 7535 1
= 7558 7559
= 7557 1
+ 7528 5
+ 7512 7562
+ 7542 17
+ 7537 7564
+ 7537 1
= 7565 7566
= 7564 1
+ 7516 5
+ 7515 7569
+ 7541 17
+ 7540 7571
+ 7540 1
= 7572 7573
= 7571 1
+ 5 7511
+ 17 7576
+ 117 25
+ 17 118
= 7578 7579
spec 2150 5 2151
spec 7580 7511 7581
+ 7511 5
+ 17 7583
+ 7536 17
+ 117 7585
= 7586 118
+ 7536 1
+ 1 7536
= 7588 7589
spec 15 7511 1523
spec 7590 5 7591
refl 7584
law 7593
subst 7587 7583 7576 7592 7594
+ 7541 1
+ 117 7588
= 7596 7597
spec 2169 7511 2170
spec 7598 5 7599
subst 7575 7584 7577 7595 7600
subst 7575 7577 7517 7582 7601
refl 7570
law 7603
subst 7574 7569 7517 7602 7604
+ 7542 1
+ 7540 7596
= 7606 7607
* 230 230
* 132 7609
* 17 7610
+ 7611 5
+ 7612 1
+ 7611 8
= 7613 7614
all 7615
spec 23 7515 1523
spec 7616 7516 7617
spec 7608 5 7618
subst 7568 7570 7518 7605 7619
refl 7563
law 7621
subst 7567 7562 7518 7620 7622
+ 7543 1
+ 7537 7606
= 7624 7625
* 17 6721
+ 7627 5
+ 7628 1
+ 7627 8
= 7629 7630
all 7631
spec 23 7512 1523
spec 7632 7528 7633
spec 7626 5 7634
subst 7561 7563 7519 7623 7635
refl 7556
law 7637
subst 7560 7555 7519 7636 7638
+ 7544 1
+ 7535 7624
= 7640 7641
* 117 230
* 17 7643
+ 7644 5
+ 7645 1
+ 7644 8
= 7646 7647
all 7648
spec 23 7510 1523
spec 7649 7529 7650
spec 7642 5 7651
subst 7554 7556 7520 7639 7652
refl 7549
law 7654
subst 7553 7548 7520 7653 7655
+ 7545 1
+ 7533 7640
= 7657 7658
+ 7583 1
+ 7511 8
= 7660 7661
all 7662
spec 23 64 1523
spec 7663 7530 7664
spec 7659 5 7665
subst 7547 7549 7521 7656 7666
= 7525 42
= 7524 1
+ 7512 17
+ 64 7670
* 7671 2084
+ 7537 117
+ 7533 7673
* 7674 2142
= 7675 1
+ 64 7510
+ 7677 7529
+ 7533 7535
+ 7679 1
+ 7533 7559
= 7680 7681
spec 7663 7510 7664
spec 7682 7529 7683
* 64 2084
* 7670 2084
+ 7685 7686
* 7533 2142
* 7673 2142
+ 7688 7689
= 7690 1
+ 7677 7686
+ 7679 7689
= 7693 7680
= 7689 1
+ 7512 7515
+ 7696 7516
+ 7537 7540
+ 7698 1
+ 7537 7573
= 7699 7700
spec 7632 7515 7633
spec 7701 7516 7702
* 7512 2084
* 17 2084
+ 7704 7705
* 7537 2142
* 117 2142
+ 7707 7708
= 7709 1
+ 7696 7705
+ 7698 7708
= 7712 7699
= 7708 1
+ 6895 7511
* 117 51
+ 7716 7536
= 7717 7589
spec 53 17 1523
refl 7715
law 7720
subst 7718 6895 17 7719 7721
* 117 346
+ 7716 676
= 7723 7724
= 3091 3096
all 7726
spec 74 17 1523
spec 7727 51 7728
spec 7725 117 7729
subst 7714 7715 7516 7722 7730
refl 7711
law 7732
subst 7713 7705 7516 7731 7733
+ 1 7708
= 7709 7735
= 7707 1
* 7512 51
* 7512 117
+ 7738 7739
* 7537 51
* 7537 132
+ 7741 7742
= 7743 1
+ 7512 7739
+ 7537 7742
= 7746 7566
= 7742 1
* 7511 117
* 1 7749
* 7536 132
* 5 7751
= 7752 59
* 7536 1
* 117 2676
= 7754 7755
* 2917 1
* 132 59
= 7757 7758
all 7759
spec 86 17 1523
spec 7760 117 7761
spec 7756 117 7762
refl 7750
law 7764
subst 7753 7749 7514 7763 7765
* 7537 1
* 5 7754
= 7767 7768
spec 85 7511 7379
spec 7769 117 7770
subst 7748 7750 7515 7766 7771
refl 7745
law 7773
subst 7747 7739 7515 7772 7774
+ 1 7742
= 7743 7776
spec 53 7512 1523
refl 7740
law 7779
subst 7777 7738 7512 7778 7780
subst 7744 7745 7696 7775 7781
* 7537 346
+ 7741 7767
= 7783 7784
* 7627 8
* 7627 5
* 7627 1
+ 7787 7788
= 7786 7789
all 7790
spec 74 7512 1523
spec 7791 51 7792
spec 7785 117 7793
subst 7737 7740 7696 7782 7794
refl 7706
law 7796
subst 7736 7704 7696 7795 7797
subst 7710 7711 7697 7734 7798
* 7673 1
+ 7767 676
= 7800 7801
* 7628 1
+ 7788 59
= 7803 7804
all 7805
spec 80 7512 1523
spec 7806 17 7807
spec 7802 2084 7808
subst 7695 7706 7697 7799 7809
subst 7695 7697 7529 7703 7810
refl 7692
law 7812
subst 7694 7686 7529 7811 7813
+ 1 7689
= 7690 7815
= 7688 1
* 64 51
* 64 117
+ 7818 7819
* 7533 51
* 7533 132
+ 7821 7822
= 7823 1
+ 64 7819
+ 7533 7822
= 7826 7552
* 7533 1
* 5 70
= 7828 7829
spec 85 5 7379
spec 7830 117 7831
refl 7825
law 7833
subst 7827 7819 7510 7832 7834
+ 1 7822
= 7823 7836
spec 53 64 1523
refl 7820
law 7839
subst 7837 7818 64 7838 7840
subst 7824 7825 7677 7835 7841
* 7533 346
+ 7821 7828
= 7843 7844
* 7511 8
* 7511 5
* 7511 1
+ 7847 7848
= 7846 7849
all 7850
spec 74 64 1523
spec 7851 51 7852
spec 7845 117 7853
subst 7817 7820 7677 7842 7854
refl 7687
law 7856
subst 7816 7685 7677 7855 7857
subst 7691 7692 7678 7814 7858
* 7674 1
+ 7828 7800
= 7860 7861
* 7583 1
+ 7848 59
= 7863 7864
all 7865
spec 80 64 1523
spec 7866 7670 7867
spec 7862 2084 7868
subst 7676 7687 7678 7859 7869
subst 7676 7678 7531 7684 7870
* 7671 251
* 7674 228
= 7873 7860
= 228 1
= 1 2154
= 2154 1
= 7072 198
add0 117
law 7879
refl 2121
law 7881
subst 7878 1563 117 7880 7882
addS 117 0
law 7884
subst 7877 2121 251 7883 7885
refl 2117
law 7887
subst 7876 2117 251 7886 7888
subst 7875 2117 2084 2472 7889
refl 7872
law 7891
subst 7874 251 2084 7890 7892
* 1 228
= 7524 7894
= 7523 1
+ 64 7512
+ 7897 17
+ 7533 7537
+ 7899 1
+ 7533 7566
= 7900 7901
spec 7663 7512 7664
spec 7902 17 7903
= 7523 2113
= 7522 1
* 1 7576
* 5 25
+ 7533 59
= 7908 7909
spec 73 5 6946
spec 7910 7511 7911
= 7522 59
= 7505 1
= 7505 42
= 2676 7374
spec 66 117 1523
spec 7916 17 7917
refl 814
law 7919
subst 7915 732 7511 7918 7920
subst 7914 7583 7576 7592 7921
refl 817
law 7923
subst 7913 814 7576 7922 7924
subst 7906 7907 7897 7912 7925
refl 818
law 7927
subst 7905 817 7897 7926 7928
subst 7896 7898 7671 7904 7929
refl 819
law 7931
subst 7895 818 7671 7930 7932
subst 7669 7872 7672 7893 7933
subst 7669 7672 7531 7871 7934
refl 820
law 7936
subst 7668 819 7531 7935 7937
subst 7527 7532 7521 7667 7938
subst 7526 820 7521 7939 7937
+ 7515 7576
+ 7512 7941
+ 7510 7942
+ 64 7943
+ 17 7944
+ 17 7536
+ 7540 7946
+ 7537 7947
+ 7535 7948
+ 7533 7949
+ 117 7950
= 7951 1
+ 17 7943
+ 64 7953
+ 117 7949
+ 7533 7955
= 7956 7552
= 7955 1
+ 17 7942
+ 7510 7959
+ 117 7948
+ 7535 7961
= 7962 7559
= 7961 1
+ 17 7941
+ 7512 7965
+ 117 7947
+ 7537 7967
= 7968 7566
= 7967 1
+ 7515 7577
+ 117 7946
+ 7540 7972
= 7973 7573
refl 7971
law 7975
subst 7974 7577 7517 7582 7976
+ 117 7573
+ 7540 118
= 7978 7979
spec 2150 7515 2151
spec 7980 7576 7981
subst 7970 7971 7518 7977 7982
refl 7966
law 7984
subst 7969 7965 7518 7983 7985
+ 117 7566
+ 7537 118
= 7987 7988
spec 2150 7512 2151
spec 7989 7941 7990
subst 7964 7966 7519 7986 7991
refl 7960
law 7993
subst 7963 7959 7519 7992 7994
+ 117 7559
+ 7535 118
= 7996 7997
spec 2150 7510 2151
spec 7998 7942 7999
subst 7958 7960 7520 7995 8000
refl 7954
law 8002
subst 7957 7953 7520 8001 8003
+ 117 7552
+ 7533 118
= 8005 8006
spec 2150 64 2151
spec 8007 7943 8008
subst 7952 7954 7521 8004 8009
= 7507 118
= 7506 1
* 1 117
+ 1 8013
+ 51 8014
* 8015 7576
* 5 132
+ 5 8017
+ 51 8018
* 8019 7946
= 8020 1
+ 7510 7696
+ 64 8022
+ 7576 8023
+ 7535 7698
+ 7533 8025
+ 7946 8026
= 8027 1
+ 7515 7511
+ 7512 8029
+ 7510 8030
+ 64 8031
+ 5 8032
+ 7540 7536
+ 7537 8034
+ 7535 8035
+ 7533 8036
+ 17 8037
= 8038 1
+ 5 8031
+ 64 8040
+ 17 8036
+ 7533 8042
= 8043 7552
= 8042 1
+ 5 8030
+ 7510 8046
+ 17 8035
+ 7535 8048
= 8049 7559
= 8048 1
+ 5 8029
+ 7512 8052
+ 17 8034
+ 7537 8054
= 8055 7566
+ 17 7573
+ 7540 25
= 8057 8058
spec 7141 7515 7142
spec 8059 7511 8060
refl 8053
law 8062
subst 8056 8052 7941 8061 8063
+ 17 7566
+ 7537 25
= 8065 8066
spec 7141 7512 7142
spec 8067 8029 8068
subst 8051 8053 7942 8064 8069
refl 8047
law 8071
subst 8050 8046 7942 8070 8072
+ 17 7559
+ 7535 25
= 8074 8075
spec 7141 7510 7142
spec 8076 8030 8077
subst 8045 8047 7943 8073 8078
refl 8041
law 8080
subst 8044 8040 7943 8079 8081
+ 17 7552
+ 7533 25
= 8083 8084
spec 7141 64 7142
spec 8085 8031 8086
subst 8039 8041 7944 8082 8087
+ 7511 8023
+ 5 8089
+ 7536 8026
+ 17 8091
= 8092 25
= 8091 1
+ 7511 8022
+ 64 8095
+ 7536 8025
+ 7533 8097
= 8098 7552
= 8097 1
+ 7511 7696
+ 7510 8101
+ 7536 7698
+ 7535 8103
= 8104 7559
= 8103 1
+ 7511 7515
+ 7512 8107
+ 7536 7540
+ 7537 8109
= 8110 7566
spec 7590 7515 7591
refl 8108
law 8113
subst 8111 8107 8029 8112 8114
+ 7536 7566
+ 7537 7588
= 8116 8117
+ 6721 8
+ 6721 1
+ 5 8120
= 8119 8121
all 8122
spec 34 7511 1523
spec 8123 7512 8124
spec 8118 7515 8125
subst 8106 8108 8030 8115 8126
refl 8102
law 8128
subst 8105 8101 8030 8127 8129
+ 7536 7559
+ 7535 7588
= 8131 8132
spec 8123 7510 8124
spec 8133 7696 8134
subst 8100 8102 8031 8130 8135
refl 8096
law 8137
subst 8099 8095 8031 8136 8138
+ 7536 7552
+ 7533 7588
= 8140 8141
spec 8123 64 8124
spec 8142 8022 8143
subst 8094 8096 8032 8139 8144
refl 8090
law 8146
subst 8093 8089 8032 8145 8147
+ 7946 1
+ 17 7588
= 8149 8150
spec 6799 7511 6800
spec 8151 8023 8152
subst 8028 8090 8033 8148 8153
subst 8028 8033 7944 8088 8154
* 51 7576
* 8014 7576
+ 8156 8157
* 51 7946
* 8018 7946
+ 8159 8160
= 8161 1
+ 7576 8157
+ 7946 8160
= 8164 8149
= 8160 1
+ 7510 7515
+ 7897 8167
+ 7535 7540
+ 7899 8169
= 8170 1
+ 7512 8167
+ 64 8172
+ 7537 8169
+ 7533 8174
= 8175 7552
+ 7537 7559
+ 7535 7566
= 8177 8178
+ 7627 1
+ 5 8180
= 7630 8181
all 8182
spec 34 7512 1523
spec 8183 7510 8184
spec 8179 7515 8185
refl 8173
law 8187
subst 8176 8172 8022 8186 8188
spec 7902 8167 7903
subst 8171 8173 8023 8189 8190
* 8013 7576
+ 7907 8192
* 5 7946
* 8017 7946
+ 8194 8195
= 8196 1
+ 7897 8192
+ 7899 8195
= 8199 7900
= 8195 1
* 8013 5
* 8013 7511
+ 8202 8203
* 8017 17
* 8017 7536
+ 8205 8206
= 8207 1
+ 7510 8203
+ 7535 8206
= 8210 7559
= 8206 1
* 117 7511
* 1 8213
* 132 7536
* 5 8215
= 8216 59
= 8215 1
* 732 117
* 7504 132
= 8220 7374
refl 8219
law 8222
subst 8221 732 7511 7918 8223
= 1 8220
* 7504 1
* 132 676
= 8226 8227
all 7394
spec 86 117 1523
spec 8229 17 8230
spec 8228 117 8231
subst 8225 8219 8213 8232 8223
subst 8218 8219 7749 8224 8233
subst 8218 7749 7514 7763 8234
refl 8214
law 8236
subst 8217 8213 7514 8235 8237
* 8017 1
* 5 2676
= 8239 8240
spec 85 117 7379
spec 8241 7511 8242
subst 8212 8214 7515 8238 8243
refl 8209
law 8245
subst 8211 8203 7515 8244 8246
+ 1 8206
= 8207 8248
= 8205 1
* 1 153
* 5 151
= 8252 59
spec 7916 5 7917
refl 8251
law 8255
subst 8253 153 7509 8254 8256
spec 8241 5 8242
subst 8250 8251 7510 8257 8258
refl 8204
law 8260
subst 8249 8202 7510 8259 8261
subst 8208 8209 8167 8247 8262
* 8017 25
+ 8205 8239
= 8264 8265
* 17 230
* 8267 8
* 8267 5
* 8267 1
+ 8269 8270
= 8268 8271
all 8272
spec 74 8013 1523
spec 8273 5 8274
spec 8266 7511 8275
subst 8201 8204 8167 8263 8276
refl 8198
law 8278
subst 8200 8192 8167 8277 8279
+ 1 8195
= 8196 8281
refl 8193
law 8283
subst 8282 7907 7897 7912 8284
subst 8197 8198 8168 8280 8285
* 8018 1
+ 59 8239
= 8287 8288
spec 79 8013 6972
spec 8289 7576 8290
subst 8166 8193 8168 8286 8291
subst 8166 8168 8023 8191 8292
refl 8163
law 8294
subst 8165 8157 8023 8293 8295
+ 1 8160
= 8161 8297
= 8159 1
* 51 7511
+ 347 8300
* 51 7536
+ 3786 8302
= 8303 1
+ 5 8300
+ 17 8302
= 8306 25
spec 56 7511 1523
refl 8305
law 8309
subst 8307 8300 7511 8308 8310
+ 1 8302
= 8303 8312
spec 56 5 1523
refl 8301
law 8315
subst 8313 347 5 8314 8316
subst 8304 8305 7576 8311 8317
* 51 25
+ 3786 55
= 8319 8320
* 51 8
+ 347 55
= 8322 8323
all 8324
spec 74 51 1523
spec 8325 5 8326
spec 8321 7511 8327
subst 8299 8301 7576 8318 8328
refl 8158
law 8330
subst 8298 8156 7576 8329 8331
subst 8162 8163 8024 8296 8332
* 8019 1
+ 55 8287
= 8334 8335
spec 7060 8014 7061
spec 8336 7576 8337
subst 8021 8158 8024 8333 8338
subst 8021 8024 7944 8155 8339
* 8015 814
* 8019 7505
= 8342 8334
refl 8341
law 8344
subst 8343 814 7576 7922 8345
* 1 7505
= 7506 8347
= 941 1
+ 8014 51
+ 8018 51
= 8351 1
+ 51 8013
+ 1 8353
spec 2465 8013 2467
+ 8013 51
+ 1 8356
+ 8017 51
+ 5 8358
= 8359 8
+ 8017 1
+ 1 8017
= 8361 8362
spec 15 8013 1523
spec 8363 51 8364
refl 8357
law 8366
subst 8360 8356 8353 8365 8367
+ 8018 1
+ 5 8361
= 8369 8370
spec 22 8013 2478
spec 8371 51 8372
subst 8352 8357 8354 8368 8373
subst 8352 8354 8015 8355 8374
s 8014
= 1 8351
+ 8014 0
s 8378
+ 8018 0
s 8380
= 8381 198
add0 8014
law 8383
refl 8379
law 8385
subst 8382 8378 8014 8384 8386
addS 8014 0
law 8388
subst 8352 8379 8376 8387 8389
refl 8350
law 8391
subst 8377 8350 8376 8390 8392
= 941 198
= 236 1
* 2084 1
* 2142 5
= 8397 1
+ 55 676
+ 347 2917
= 8400 1
+ 1 676
+ 5 2917
= 8403 8
spec 7916 1 7917
refl 8402
law 8406
subst 8404 676 8013 8405 8407
+ 1 2917
= 8400 8409
refl 8399
law 8411
subst 8410 55 1 7439 8412
subst 8401 8402 8014 8408 8413
* 2142 1
+ 55 2676
= 8415 8416
spec 7060 117 7061
spec 8417 1 8418
subst 8398 8399 8014 8414 8419
= 236 64
refl 256
law 8422
subst 8421 251 2084 7890 8423
subst 8395 8396 8014 8420 8424
refl 813
law 8426
subst 8394 256 8014 8425 8427
subst 8349 8376 8350 8393 8428
subst 8349 8350 8015 8375 8429
refl 815
law 8431
subst 8348 813 8015 8430 8432
subst 8012 8341 8016 8346 8433
subst 8012 8016 7944 8340 8434
refl 816
law 8436
subst 8011 815 7944 8435 8437
subst 7508 7945 7521 8010 8438
subst 7508 7521 820 7940 8439
gen 8440
gen 8441
gen 8442
gen 8443
mp 825 7503 8444
intro 8445
imp 794 6236
all 8447
imp 8448 89
all 8449
imp 8450 89
imp 209 8451
all 8452
spec 8452 1 1523
spec 97 1 1523
mp 97 8454 8455
intro 8456
imp 268 6236
all 8458
imp 8459 89
all 8460
imp 8461 89
imp 224 8462
imp 8452 8463
all 8464
= 7 0
imp 8466 89
all 8467
imp 8468 89
imp 8469 803
all 8470
imp 8471 89
all 8472
imp 8473 89
imp 102 8474
ind 8452
* 6 117
s 8477
* 8478 1
* 284 0
s 8480
= 8479 8481
imp 8482 89
all 8483
imp 8484 89
imp 8469 8485
all 8486
spec 8472 0 1523
spec 186 1 1523
imp 102 191
imp 365 8490
= 419 17
imp 8492 89
all 8493
imp 8494 89
imp 113 3875
imp 8495 8496
all 8497
spec 130 198 1523
spec 8498 0 8499
spec 8491 1 8500
mp 8469 8501 1523
mp 102 8502 3080
mp 185 8489 8503
intro 8504
dne 8505
intro 8506
gen 8507
mp 8487 8488 8508
intro 8509
intro 8510
mp 8475 8476 8511
spec 6168 5 6169
mp 107 8513 6171
mp 224 8514 1523
mp 209 1523 8515
= 7 228
imp 8517 89
all 8518
imp 8519 89
* 5649 17
s 8521
= 6246 8522
imp 8523 89
all 8524
imp 8525 89
imp 8520 8526
all 8527
imp 8528 89
all 8529
imp 8530 89
* 759 5
= 8532 6462
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
= 118 117
imp 8539 89
all 8540
imp 8541 89
* 865 5
= 8543 6474
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 6227 8550
imp 6400 8551
imp 5647 8552
imp 5644 8553
imp 5187 370
imp 667 8555
all 8556
* 960 5
s 6500
= 8558 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 224 8566
imp 5774 8567
imp 8557 8568
imp 5693 8569
all 8570
= 346 366
imp 8572 89
all 8573
imp 8574 89
imp 747 485
imp 667 8576
all 8577
* 992 5
* 4881 1
s 8580
= 8579 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 224 8588
imp 754 8589
imp 8578 8590
imp 8575 8591
all 8592
all 8593
spec 775 117 1523
spec 8594 17 8595
spec 8571 17 8596
spec 8554 5 8597
mp 743 8598 1523
mp 750 8599 1523
spec 97 17 1523
mp 8542 8600 8601
mp 1013 8602 1523
= 7 231
imp 8604 89
all 8605
imp 8606 89
* 6605 17
s 8608
= 6637 8609
imp 8610 89
all 8611
imp 8612 89
imp 8607 8613
all 8614
imp 8615 89
all 8616
imp 8617 89
= 7 476
imp 8619 89
all 8620
imp 8621 89
* 5918 1
* 5949 17
s 8624
= 8623 8625
imp 8626 89
all 8627
imp 8628 89
imp 8622 8629
all 8630
imp 8631 89
all 8632
imp 8633 89
* 132 8609
+ 8635 17
* 6605 8636
s 8637
= 6637 8638
imp 8639 89
all 8640
imp 8641 89
imp 8607 8642
all 8643
* 17 6462
+ 8645 1
spec 8632 8646 1523
* 992 1
= 8648 5
imp 8649 89
all 8650
imp 8651 89
s 6713
* 6300 8653
* 117 8653
+ 8655 5
* 5649 8656
s 8657
= 1 8638
* 6605 1
s 8660
* 132 8661
+ 8662 1
* 6605 8663
s 8664
* 6607 8661
= 8665 8666
* 5949 1
s 8668
* 5 8669
+ 8670 1
* 5949 8671
s 8672
* 5949 5
s 8674
* 8675 8669
= 8673 8676
all 8677
spec 786 5649 1523
spec 8678 117 8679
spec 8667 5 8680
refl 8658
law 8682
subst 8659 8658 8654 8681 8683
= 1 132
imp 8685 89
* 6607 8609
= 6637 8687
imp 8688 89
all 8689
imp 8690 89
* 5949 230
s 8692
= 8648 8693
imp 8694 89
all 8695
imp 8696 89
* 8693 5
= 8648 8698
imp 8699 89
all 8700
imp 8701 89
imp 8697 8702
= 6557 17
imp 8704 89
all 8705
imp 8706 89
= 6557 69
imp 8708 89
all 8709
imp 8710 89
imp 8707 8711
all 8712
* 198 475
s 8714
spec 687 8715 1523
spec 8713 6300 8716
spec 8703 8653 8717
= 7 230
imp 8719 89
all 8720
imp 8721 89
= 8623 8693
imp 8723 89
all 8724
imp 8725 89
imp 6634 8726
spec 8727 1 1523
spec 215 1 1523
spec 214 132 8729
spec 690 1 1523
spec 689 132 8731
mp 8607 8732 1523
mp 5027 8730 8733
mp 8686 8734 1523
mp 8722 8728 8735
mp 6641 8718 8736
mp 8691 1523 8737
intro 8738
* 5949 117
s 8740
* 8693 8741
= 8623 8742
imp 8743 89
all 8744
imp 8745 89
refl 1
law 8747
subst 1128 1 132 1523 8748
* 476 481
s 8750
* 8751 1
= 8752 5
imp 8753 89
all 8754
imp 8755 89
* 8653 6300
= 1 8687
* 6607 1
* 1 6607
= 8759 8760
spec 66 6300 1523
spec 8761 8653 8762
refl 8654
law 8764
subst 8758 8654 8757 8763 8765
* 4851 1
= 8767 8609
imp 8768 89
all 8769
imp 8770 89
= 8752 8741
imp 8772 89
all 8773
imp 8774 89
* 8741 5
= 8752 8776
imp 8777 89
all 8778
imp 8779 89
imp 8775 8780
* 1090 530
s 8782
* 8783 1
= 8784 17
imp 8785 89
all 8786
imp 8787 89
= 8784 69
imp 8789 89
all 8790
imp 8791 89
imp 8788 8792
all 8793
spec 687 4822 1523
spec 8794 8653 8795
spec 8781 6300 8796
* 4822 17
= 8798 8653
spec 8769 17 1523
mp 8799 8800 1523
intro 8801
mp 8771 8797 8802
subst 8756 8757 8654 8766 8803
subst 8746 132 1 8749 8804
mp 8691 1523 8805
intro 8806
mp 8686 8739 8807
intro 8808
dne 8809
subst 8652 8654 8658 8684 8810
intro 8811
gen 8812
mp 8644 8647 8813
intro 8814
mp 8634 1523 8815
intro 8816
gen 8817
mp 8535 1523 8818
intro 8819
dne 8820
mp 8618 1523 8821
intro 8822
gen 8823
mp 8538 8603 8824
intro 8825
dne 8826
mp 8531 1523 8827
intro 8828
gen 8829
mp 8450 8516 8830
intro 8831
dne 8832
intro 8833
intro 8834
gen 8835
mp 8465 8512 8836
mp 8453 8457 8837
intro 8838
intro 8839
gen 8840
gen 8841
mp 812 8446 8842
intro 8843
s 153
* 17 8845
+ 8846 5
* 117 8847
s 8848
= 8849 1
* 17 17
* 5 8851
* 1 8852
* 1 17
+ 8854 7533
+ 8853 8855
+ 51 8856
s 732
* 8858 8845
= 1 8859
= 8859 1
+ 51 7533
+ 51 8854
* 8862 8863
+ 51 7511
+ 51 7509
* 8865 8866
= 8867 1
+ 8853 7533
+ 8863 8869
* 5 7514
+ 8871 7511
+ 8866 8872
= 8873 1
+ 8854 8869
+ 51 8875
+ 7509 8872
+ 51 8877
= 8878 346
+ 8871 1
+ 7509 8880
+ 7509 1
+ 8871 8882
= 8881 8883
+ 7534 8
+ 7534 1
+ 5 8886
= 8885 8887
all 8888
spec 34 8854 1523
spec 8889 8853 8890
spec 8884 7533 8891
refl 8876
law 8893
subst 8879 8875 8856 8892 8894
+ 8866 1
+ 51 8882
= 8896 8897
+ 2406 1
= 8899 2464
all 8900
spec 23 51 1523
spec 8901 8854 8902
spec 8898 8869 8903
subst 8874 8876 8857 8895 8904
* 51 8863
* 7533 8863
+ 8906 8907
* 51 8866
* 7511 8866
+ 8909 8910
= 8911 1
+ 8863 8907
+ 8866 8910
= 8914 8896
= 8910 1
+ 7533 8853
+ 7511 1
+ 1 7511
= 8918 8919
spec 15 7533 1523
spec 8920 8853 8921
* 7533 8854
+ 7821 8923
* 7511 51
* 7511 7509
+ 8925 8926
= 8927 1
+ 7533 8923
+ 7511 8926
= 8930 8918
= 8926 1
* 1 8851
* 5 8933
* 5 7513
* 17 8935
= 8936 1
* 64 8851
spec 7830 8851 7831
* 59 8851
* 69 7513
* 1 7513
= 8941 8942
= 70 8854
spec 66 5 1523
spec 8944 1 8945
refl 8940
law 8947
subst 8943 59 64 8946 8948
= 1 8941
* 153 1
* 117 59
= 8951 8952
all 8953
spec 86 5 1523
spec 8954 1 8955
spec 84 8851 8956
subst 8950 8940 8934 8957 8948
subst 8937 8940 8938 8949 8958
subst 8937 8938 8853 8939 8959
* 17 8854
* 5 8961
* 117 7509
* 17 8963
= 8964 70
= 8963 1
* 8854 17
* 7509 1
* 5 676
= 8968 8969
spec 85 17 7379
spec 8970 17 8971
* 70 17
* 153 117
= 8974 8013
= 676 8013
spec 66 17 1523
spec 8976 1 8977
refl 8973
law 8979
subst 8975 70 8854 8978 8980
= 1 8974
spec 7760 1 7761
spec 8953 17 8983
subst 8982 8973 8961 8984 8980
subst 8966 8973 8967 8981 8985
subst 8966 8967 8933 8972 8986
refl 8962
law 8988
subst 8965 8961 8933 8987 8989
* 17 676
= 7848 8991
spec 8954 17 8955
spec 8992 8854 8993
subst 8932 8962 8934 8990 8994
subst 8932 8934 8853 8960 8995
refl 8929
law 8997
subst 8931 8923 8853 8996 8998
+ 1 8926
= 8927 9000
spec 53 7533 1523
refl 8924
law 9003
subst 9001 7821 7533 9002 9004
subst 8928 8929 8917 8999 9005
* 7511 346
+ 8925 7848
= 9007 9008
* 7536 8
* 7536 5
+ 9011 7754
= 9010 9012
all 9013
spec 74 7533 1523
spec 9014 51 9015
spec 9009 8854 9016
subst 8916 8924 8917 9006 9017
subst 8916 8917 8869 8922 9018
refl 8913
law 9020
subst 8915 8907 8869 9019 9021
+ 1 8910
= 8911 9023
= 8909 1
* 51 51
* 51 8854
+ 9026 9027
* 51 7509
+ 9026 9029
= 9030 1
+ 51 9027
+ 51 9029
= 9033 346
spec 56 8854 1523
refl 9032
law 9036
subst 9034 9027 8854 9035 9037
+ 1 9029
= 9030 9039
spec 56 51 1523
refl 9028
law 9042
subst 9040 9026 51 9041 9043
subst 9031 9032 8863 9038 9044
* 51 346
+ 9026 55
= 9046 9047
spec 8325 51 8326
spec 9048 8854 9049
subst 9025 9028 8863 9045 9050
refl 8908
law 9052
subst 9024 8906 8863 9051 9053
subst 8912 8913 8870 9022 9054
* 8865 1
+ 55 7848
= 9056 9057
spec 7060 7533 7061
spec 9058 8863 9059
subst 8868 8908 8870 9055 9060
subst 8868 8870 8857 8905 9061
* 8862 777
* 8865 8845
= 9064 9056
= 8845 1
+ 8854 51
+ 1 7509
= 8882 9068
spec 15 8854 1523
spec 9069 51 9070
s 8854
+ 7509 51
= 1 9073
= 9073 1
+ 8854 0
s 9076
+ 7509 0
s 9078
= 9079 198
add0 8854
law 9081
refl 9077
law 9083
subst 9080 9076 8854 9082 9084
addS 8854 0
law 9086
subst 9075 9077 9072 9085 9087
refl 9067
law 9089
subst 9074 9067 9072 9088 9090
= 8845 198
refl 777
law 9093
subst 9092 70 8854 8978 9094
subst 9066 9072 9067 9091 9095
subst 9066 9067 8863 9071 9096
refl 9063
law 9098
subst 9065 777 8863 9097 9099
* 1 8845
= 8859 9101
= 8858 1
+ 7533 51
spec 8920 51 8921
s 7533
+ 7511 51
= 1 9107
= 9107 1
+ 7533 0
s 9110
+ 7511 0
s 9112
= 9113 198
add0 7533
law 9115
refl 9111
law 9117
subst 9114 9110 7533 9116 9118
addS 7533 0
law 9120
subst 9109 9111 9106 9119 9121
refl 9104
law 9123
subst 9108 9104 9106 9122 9124
= 8858 198
spec 8976 5 8977
refl 782
law 9128
subst 9126 69 7533 9127 9129
subst 9103 9106 9104 9125 9130
subst 9103 9104 8862 9105 9131
refl 783
law 9133
subst 9102 782 8862 9132 9134
subst 8861 9063 8864 9100 9135
subst 8861 8864 8857 9062 9136
subst 8860 783 8857 9137 9134
+ 8856 51
+ 7509 7511
+ 8871 9140
+ 9141 51
= 9142 1
+ 51 8855
+ 8853 9144
+ 8871 346
+ 51 8880
= 9146 9147
* 17 7539
+ 9149 8
+ 9149 1
+ 5 9151
= 9150 9152
all 9153
spec 34 8853 1523
spec 9154 51 9155
spec 9148 8855 9156
+ 8855 51
+ 8853 9158
+ 9140 51
+ 8871 9160
= 9161 8880
= 9160 1
+ 8854 8862
+ 7509 346
= 9165 8897
spec 8889 51 8890
spec 9166 7533 9167
+ 8854 9104
+ 7509 9107
= 9170 8882
refl 9169
law 9172
subst 9171 9104 8862 9105 9173
+ 9140 1
+ 7509 8918
= 9175 9176
+ 7534 5
+ 9178 1
= 9179 8885
all 9180
spec 23 8854 1523
spec 9181 7533 9182
spec 9177 51 9183
subst 9163 9169 9164 9174 9184
subst 9163 9164 9144 9168 9185
refl 9159
law 9187
subst 9162 9158 9144 9186 9188
+ 9141 1
+ 8871 9175
= 9190 9191
+ 9149 5
+ 9193 1
= 9194 9150
all 9195
spec 23 8853 1523
spec 9196 8855 9197
spec 9192 51 9198
subst 9143 9159 9145 9189 9199
subst 9143 9145 8857 9157 9200
s 8856
= 1 9142
+ 8856 0
s 9204
+ 9141 0
s 9206
= 9207 198
add0 8856
law 9209
refl 9205
law 9211
subst 9208 9204 8856 9210 9212
addS 8856 0
law 9214
subst 9143 9205 9202 9213 9215
refl 9139
law 9217
subst 9203 9139 9202 9216 9218
= 8849 198
= 8848 1
* 1 7533
+ 9222 5
+ 1 9223
* 17 9224
* 5 7511
+ 9226 17
+ 5 9227
* 117 9228
= 9229 1
* 17 9223
+ 70 9231
* 117 9227
+ 153 9233
= 9234 1
+ 8854 9231
+ 7509 9233
= 9237 8882
= 9233 1
* 17 9222
+ 9240 69
* 117 9226
+ 9242 732
= 9243 1
+ 8853 69
+ 8871 732
= 9246 8880
refl 9245
law 9248
subst 9247 69 7533 9127 9249
+ 1 732
= 9243 9251
= 9242 1
* 17 7533
* 1 9254
* 5 8213
= 9256 59
= 8213 1
* 7533 17
spec 8992 17 8993
* 69 17
= 8219 8013
refl 9261
law 9263
subst 9262 69 7533 9127 9264
= 1 8219
* 732 1
* 117 70
= 9267 9268
spec 7760 5 7761
spec 9269 17 9270
subst 9266 9261 9254 9271 9264
subst 9258 9261 9259 9265 9272
subst 9258 9259 8852 9260 9273
refl 9255
law 9275
subst 9257 9254 8852 9274 9276
* 8854 7533
spec 8970 7533 8971
* 70 7533
* 153 7511
= 9281 7512
refl 9280
law 9283
subst 9282 70 8854 8978 9284
= 1 9281
spec 8953 7533 8983
subst 9286 9280 9240 9287 9284
subst 9253 9280 9278 9285 9288
subst 9253 9278 9255 9279 9289
subst 9253 9255 8853 9277 9290
refl 9241
law 9292
subst 9252 9240 8853 9291 9293
subst 9244 9245 8869 9250 9294
+ 9226 1
* 117 9296
+ 9242 676
= 9297 9298
spec 7727 9222 7728
spec 9299 5 9300
subst 9239 9241 8869 9295 9301
refl 9236
law 9303
subst 9238 9231 8869 9302 9304
+ 1 9233
= 9234 9306
refl 9232
law 9308
subst 9307 70 8854 8978 9309
subst 9235 9236 8875 9305 9310
spec 7727 1 7728
spec 6908 9223 9312
subst 9230 9232 8875 9311 9313
subst 9230 8875 8856 8892 9314
= 8848 676
= 8847 1
+ 9223 1
+ 9227 5
= 9319 1
+ 9222 13
+ 9226 8
+ 5 9296
= 9322 9323
* 17 7536
+ 9325 8
+ 9325 1
+ 5 9327
= 9326 9328
all 9329
spec 34 9222 1523
spec 9330 1 9331
spec 9324 5 9332
+ 9222 8
+ 9226 18
= 9335 9296
refl 9334
law 9337
subst 9336 8 13 7099 9338
+ 9227 1
+ 9226 25
= 9340 9341
+ 9325 5
+ 9343 1
= 9344 9326
all 9345
spec 23 9222 1523
spec 9346 5 9347
spec 9342 1 9348
subst 9320 9334 9321 9339 9349
subst 9320 9321 9224 9333 9350
= 8847 13
= 8846 1
* 5 8863
* 17 8866
= 9355 1
+ 5 9222
spec 6205 9222 6206
* 5 8854
+ 6892 9359
* 17 7509
+ 6895 9361
= 9362 1
+ 5 9359
+ 17 9361
= 9365 25
= 9361 1
* 64 17
spec 7830 17 7831
* 59 17
* 69 117
= 9371 8013
refl 9370
law 9373
subst 9372 59 64 8946 9374
= 1 9371
spec 84 17 8956
subst 9376 9370 9359 9377 9374
subst 9367 9370 9368 9375 9378
subst 9367 9368 9222 9369 9379
refl 9364
law 9381
subst 9366 9359 9222 9380 9382
+ 1 9361
= 9362 9384
refl 9360
law 9386
subst 9385 6892 5 6918 9387
subst 9363 9364 9357 9383 9388
spec 6925 8854 6926
subst 9356 9360 9357 9389 9390
subst 9356 9357 9223 9358 9391
= 8846 70
refl 778
law 9394
subst 9393 777 8863 9097 9395
subst 9353 9354 9223 9392 9396
refl 779
law 9398
subst 9352 778 9223 9397 9399
subst 9317 9318 9224 9351 9400
refl 780
law 9402
subst 9316 779 9224 9401 9403
subst 9221 9225 8856 9315 9404
refl 781
law 9406
subst 9220 780 8856 9405 9407
subst 8850 9202 9139 9219 9408
subst 8850 9139 8857 9201 9409
subst 8850 8857 783 9138 9410
gen 9411
gen 9412
gen 9413
mp 787 8844 9414
intro 9415
* 3906 5
* 4822 1
s 9418
= 9417 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
= 58 230
imp 9427 89
all 9428
spec 5646 198 1523
spec 450 1 1523
mp 450 9430 9431
= 118 132
imp 9433 89
all 9434
imp 9435 89
imp 911 191
imp 5485 9437
spec 8498 17 8499
spec 9438 117 9439
+ 198 5
= 9441 17
spec 792 5 1523
+ 6 17
= 9444 1
+ 51 13
+ 173 5
= 1 9447
= 9447 1
+ 2082 5
= 9450 1
+ 51 18
= 9452 346
refl 2464
law 9454
subst 9453 8 13 7099 9455
+ 2082 1
+ 51 25
= 9457 9458
spec 8901 5 8902
spec 9459 1 9460
subst 9451 2464 9446 9456 9461
= 9447 13
= 173 1
spec 6205 51 6206
= 1 2112
= 2112 1
= 2120 198
refl 2439
law 9469
subst 9468 1604 5 1607 9470
addS 5 0
law 9472
subst 9467 2439 6 9471 9473
refl 2434
law 9475
subst 9466 2434 6 9474 9476
subst 9464 2434 2406 9465 9477
refl 7
law 9479
subst 9463 6 2406 9478 9480
subst 9449 8899 9446 9462 9481
subst 9448 7 9446 9482 9480
+ 346 5
spec 8901 1 8902
spec 8900 5 9485
= 9444 42
refl 9441
law 9488
subst 9487 198 346 2452 9489
subst 9445 9484 9446 9486 9490
subst 9445 9446 7 9483 9491
subst 9445 7 17 1523 9492
mp 9442 9443 9493
intro 9494
mp 794 9440 9495
mp 9436 9496 1523
mp 6227 9432 9497
* 5796 5
s 8767
= 9499 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
* 3906 1
* 3905 3905
* 3905 9509
s 9510
= 9508 9511
imp 9512 89
all 9513
= 346 3905
imp 9515 89
all 9516
imp 9517 89
spec 730 755 1523
= 346 236
imp 9520 89
all 9521
imp 9522 89
imp 667 9523
imp 6408 9524
spec 674 173 1523
spec 9525 230 9526
mp 6404 9527 6439
mp 5693 9528 1523
mp 9518 9519 9529
* 231 481
s 9531
* 9532 5
s 8752
= 9533 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
* 228 17
* 228 5795
* 9542 9543
+ 9544 5
* 5796 9545
= 9546 9500
imp 9547 89
all 9548
imp 9549 89
* 251 3905
* 1535 9551
+ 9552 1
spec 9539 9553 1523
* 3906 9553
* 4822 9552
s 9556
= 9555 9557
spec 9548 9552 1523
= 9546 1
* 3906 9552
+ 9561 9508
* 5796 9544
+ 9563 9499
= 9564 1
+ 9561 9511
* 5795 5795
* 5795 9567
s 9568
+ 9563 9569
= 9570 1
* 864 9552
s 9572
+ 9561 9573
* 4735 9544
s 9575
+ 9563 9576
= 9577 1
+ 3906 864
* 9579 9552
s 9580
+ 5796 4735
* 9582 9544
s 9583
* 1 9544
s 9585
= 9584 9586
= 1 4851
= 4851 1
+ 251 173
* 9590 475
s 9591
+ 228 251
* 9593 366
s 9594
= 9595 1
+ 3905 864
s 9597
= 1 9582
+ 5796 1
+ 5795 1
s 9601
= 9600 9602
spec 11 3905 1523
spec 9603 864 9604
refl 9579
law 9606
subst 9599 9579 9598 9605 9607
= 9595 198
* 9593 1
+ 239 256
= 9610 9611
+ 231 5
* 9613 1
* 231 1
+ 9615 59
= 9614 9616
all 9617
spec 80 251 1523
spec 9618 173 9619
spec 9612 475 9620
refl 9592
law 9622
subst 9609 9591 9597 9621 9623
subst 9596 9598 9579 9608 9624
* 1 366
s 9626
= 4851 9627
+ 251 17
s 9629
= 1 9593
addS 251 17
law 9632
refl 9590
law 9634
subst 9631 9590 9630 9633 9635
= 231 198
+ 228 117
= 1 9638
refl 9629
law 9640
subst 9639 9629 132 1523 9641
refl 228
law 9643
subst 9637 132 9629 9642 9644
subst 7068 9630 9590 9636 9645
refl 4822
law 9647
subst 9628 228 9590 9646 9648
subst 9589 9592 9579 9625 9649
subst 9588 4822 9579 9650 9648
refl 9581
law 9652
subst 9587 9579 4822 9651 9653
+ 9561 9572
s 9655
+ 9563 9575
s 9657
= 9658 198
= 1 9583
* 9582 1
* 5796 1
* 4735 1
+ 9662 9663
= 9661 9664
+ 9532 5
* 9666 1
* 9532 1
+ 9668 59
= 9667 9669
all 9670
spec 80 3906 1523
spec 9671 864 9672
spec 9665 9552 9673
refl 9580
law 9675
subst 9660 9580 9655 9674 9676
refl 9656
law 9678
subst 9659 9655 9580 9677 9679
addS 9561 9572
law 9681
subst 9578 9656 9581 9680 9682
subst 9578 9581 9557 9654 9683
+ 9563 198
= 9570 9685
= 1 9575
= 9575 1
* 173 1535
* 475 9551
* 9689 9690
* 366 9543
* 1 9692
= 9693 9568
* 251 9542
= 1 9695
= 9695 1
* 173 5
* 251 9698
* 251 17
* 228 9700
= 9701 239
refl 9699
law 9703
subst 9702 9698 475 1523 9704
+ 9226 7509
+ 7533 9706
+ 5 9707
= 1 9701
= 9701 1
+ 5 7533
* 2084 9711
* 2142 7516
= 9713 1
+ 9711 9706
+ 7516 1
+ 17 8918
= 9716 9717
spec 6799 7533 6800
spec 9718 9706 9719
* 51 9711
* 117 9711
+ 9721 9722
* 51 7516
* 132 7516
+ 9724 9725
= 9726 1
+ 9711 9722
+ 7516 9725
= 9729 9716
= 9725 1
+ 7509 9226
+ 1 7534
= 8886 9733
spec 15 7509 1523
spec 9734 9226 9735
* 117 7533
+ 153 9737
* 132 7511
+ 151 9739
= 9740 1
+ 7509 9737
+ 7534 9739
= 9743 8886
= 9739 1
* 5 732
* 17 7504
= 9747 70
refl 9746
law 9749
subst 9748 732 7511 7918 9750
* 7509 17
* 7534 1
* 17 2676
= 9753 9754
spec 8954 117 8955
spec 9755 17 9756
* 153 17
* 151 117
= 9759 8013
refl 9758
law 9761
subst 9760 153 7509 8254 9762
= 1 9759
* 151 1
* 132 70
= 9765 9766
spec 8229 5 8230
spec 9767 17 9768
subst 9764 9758 9737 9769 9762
subst 9745 9758 9752 9763 9770
subst 9745 9752 9746 9757 9771
subst 9745 9746 9226 9751 9772
refl 9742
law 9774
subst 9744 9737 9226 9773 9775
+ 1 9739
= 9740 9777
refl 9738
law 9779
subst 9778 153 7509 8254 9780
subst 9741 9742 9732 9776 9781
* 132 25
+ 151 2676
= 9783 9784
* 230 8
+ 2847 2684
= 9786 9787
all 9788
spec 74 117 1523
spec 9789 5 9790
spec 9785 7533 9791
subst 9731 9738 9732 9782 9792
subst 9731 9732 9706 9736 9793
refl 9728
law 9795
subst 9730 9722 9706 9794 9796
+ 1 9725
= 9726 9798
= 9724 1
* 51 7533
+ 347 9801
+ 3786 8300
= 9803 1
+ 5 9801
+ 17 8300
= 9806 25
spec 56 7533 1523
refl 9805
law 9809
subst 9807 9801 7533 9808 9810
+ 1 8300
= 9803 9812
refl 9802
law 9814
subst 9813 347 5 8314 9815
subst 9804 9805 9711 9811 9816
spec 8321 7533 8327
subst 9800 9802 9711 9817 9818
refl 9723
law 9820
subst 9799 9721 9711 9819 9821
subst 9727 9728 9715 9797 9822
spec 8417 9711 8418
subst 9714 9723 9715 9823 9824
subst 9714 9715 9708 9720 9825
* 2084 9698
* 2142 9700
= 9828 8415
= 9700 1
* 2082 5
* 2084 17
= 9832 1
+ 347 69
+ 3786 732
= 9835 1
+ 5 69
+ 17 732
= 9838 25
refl 9837
law 9840
subst 9839 69 7533 9127 9841
= 9835 9251
refl 9834
law 9844
subst 9843 347 5 8314 9845
subst 9836 9837 9711 9842 9846
= 8396 8399
spec 7060 17 7061
spec 9848 5 9849
subst 9833 9834 9711 9847 9850
= 9700 8854
refl 9698
law 9853
subst 9852 173 2082 2132 9854
subst 9830 9831 9711 9851 9855
refl 9827
law 9857
subst 9829 9698 9711 9856 9858
* 1 9700
= 9701 9860
subst 9861 251 2084 7890 9704
subst 9710 9827 9712 9859 9862
subst 9710 9712 9708 9826 9863
subst 9709 9699 9708 9864 9704
+ 5 7509
* 2082 9866
+ 17 7534
* 2084 9868
= 9869 1
+ 7533 9226
+ 9866 9871
+ 7511 9325
+ 9868 9873
= 9874 1
+ 7509 9871
+ 5 9876
+ 7534 9873
+ 17 9878
= 9879 25
= 9878 1
+ 7533 9732
+ 7534 9325
+ 7511 9883
= 9884 8918
refl 9882
law 9886
subst 9885 9732 9706 9736 9887
+ 7534 8918
+ 7511 8886
= 9889 9890
+ 7643 8
+ 7643 1
+ 5 9893
= 9892 9894
all 9895
spec 34 7509 1523
spec 9896 7533 9897
spec 9891 9226 9898
subst 9881 9882 9707 9888 9899
refl 9877
law 9901
subst 9880 9876 9707 9900 9902
+ 9868 1
+ 17 8886
= 9904 9905
spec 6799 7509 6800
spec 9906 9871 9907
subst 9875 9877 9708 9903 9908
* 51 9866
* 17 9866
+ 9910 9911
* 51 9868
* 117 9868
+ 9913 9914
= 9915 1
+ 9866 9911
+ 9868 9914
= 9918 9904
= 9914 1
+ 69 9361
* 117 7534
+ 732 9922
= 9923 1
+ 7533 9361
+ 7511 9922
= 9926 8918
= 9922 1
* 7533 117
spec 8992 117 8993
* 732 132
= 9931 7374
refl 9371
law 9933
subst 9932 69 7533 9127 9934
= 1 9931
spec 9269 117 9270
subst 9936 9371 9361 9937 9934
subst 9928 9371 9929 9935 9938
subst 9928 9929 9226 9930 9939
refl 9925
law 9941
subst 9927 9361 9226 9940 9942
+ 1 9922
= 9923 9944
refl 9921
law 9946
subst 9945 69 7533 9127 9947
subst 9924 9925 9871 9943 9948
* 117 25
+ 732 676
= 9950 9951
spec 7727 5 7728
spec 9952 7509 9953
subst 9920 9921 9871 9949 9954
refl 9917
law 9956
subst 9919 9911 9871 9955 9957
+ 1 9914
= 9915 9959
= 9913 1
+ 347 9029
* 51 7534
+ 3786 9963
= 9964 1
+ 5 9029
+ 17 9963
= 9967 25
spec 56 7509 1523
refl 9966
law 9970
subst 9968 9029 7509 9969 9971
+ 1 9963
= 9964 9973
refl 9962
law 9975
subst 9974 347 5 8314 9976
subst 9965 9966 9866 9972 9977
spec 8321 7509 8327
subst 9961 9962 9866 9978 9979
refl 9912
law 9981
subst 9960 9910 9866 9980 9982
subst 9916 9917 9872 9958 9983
spec 9848 9866 9849
subst 9870 9912 9872 9984 9985
subst 9870 9872 9708 9909 9986
* 2082 1535
* 2084 9542
= 9989 8396
= 9542 1
* 2084 5
* 2142 17
= 9993 1
+ 347 153
+ 3786 151
= 9996 1
+ 5 153
+ 17 151
= 9999 25
refl 9998
law 10001
subst 10000 153 7509 8254 10002
+ 1 151
= 9996 10004
refl 9995
law 10006
subst 10005 347 5 8314 10007
subst 9997 9998 9866 10003 10008
spec 8417 5 8418
subst 9994 9995 9866 10009 10010
= 9542 8854
refl 1535
law 10013
subst 10012 251 2084 7890 10014
subst 9991 9992 9866 10011 10015
refl 9988
law 10017
subst 9990 1535 9866 10016 10018
* 1 9542
= 9695 10020
refl 9689
law 10022
subst 10021 173 2082 2132 10023
subst 9697 9988 9867 10019 10024
subst 9697 9867 9708 9987 10025
subst 9697 9708 9699 9865 10026
subst 9697 9699 3905 9705 10027
subst 9696 9689 3905 10028 10023
* 5795 1
= 10030 9568
= 1 9692
= 9692 1
* 475 251
* 10034 3905
* 366 228
* 10036 5795
* 1 5795
= 10037 10038
= 3026 9626
spec 66 475 1523
spec 10040 251 10041
refl 10035
law 10043
subst 10039 10034 3905 10042 10044
= 1 10037
* 10036 1
* 366 239
= 10047 10048
* 481 5
* 10050 1
* 481 59
= 10051 10052
all 10053
spec 86 475 1523
spec 10054 251 10055
spec 10049 3905 10056
subst 10046 10035 9690 10057 10044
subst 10033 10035 9509 10045 10058
refl 9690
law 10060
subst 10032 9690 9509 10059 10061
refl 9510
law 10063
subst 10031 9509 9690 10062 10064
subst 9694 3905 9689 10029 10065
* 9542 1
* 4735 10067
* 9695 3026
= 10068 10069
* 4781 59
* 481 1
* 236 10072
= 10071 10073
all 10074
* 231 17
* 10076 59
* 547 70
= 10077 10078
all 10079
all 10080
spec 738 173 1523
spec 10081 475 10082
spec 10075 1535 10083
spec 10070 9551 10084
subst 9688 9691 9510 10066 10085
refl 9572
law 10087
subst 9687 9572 9510 10086 10088
refl 9566
law 10090
subst 9686 9510 9572 10089 10091
subst 9571 9574 9557 9684 10092
+ 9563 1
= 9564 10094
refl 9562
law 10096
subst 10095 9508 9511 1523 10097
subst 9565 9566 9557 10093 10098
+ 9544 1
* 5796 10100
+ 9563 9662
= 10101 10102
* 9532 8
+ 9533 9668
= 10104 10105
all 10106
spec 74 3906 1523
spec 10107 9552 10108
spec 10103 1 10109
subst 9560 9562 9557 10099 10110
mp 9558 9559 10111
intro 10112
mp 9550 9554 10113
intro 10114
mp 9541 1523 10115
intro 10116
gen 10117
mp 9514 9530 10118
intro 10119
dne 10120
mp 9507 1523 10121
intro 10122
gen 10123
mp 9429 9498 10124
intro 10125
dne 10126
mp 9426 1523 10127
intro 10128
gen 10129
mp 223 1523 10130
intro 10131
dne 10132
intro 10133
intro 10134
intro 10135
intro 10136
gen 10137
gen 10138
gen 10139
gen 10140
mp 776 9416 10141
intro 10142
* 7504 69
= 10144 1
* 117 83
* 117 69
* 132 10147
= 10148 1
* 117 7829
* 151 153
= 1 10151
spec 9767 70 9768
refl 734
law 10154
subst 10152 734 10150 10153 10155
= 10148 2676
= 10147 1
* 17 153
= 1 10159
= 10159 1
= 10159 70
refl 7829
law 10163
subst 10162 70 8854 8978 10164
subst 10161 9359 9222 9380 10165
subst 10160 7829 9222 10166 10164
* 17 64
= 9737 1
* 1 69
= 9746 59
refl 10170
law 10172
subst 10171 69 7533 9127 10173
* 8854 5
spec 8970 5 8971
* 70 5
= 9758 8854
refl 10177
law 10179
subst 10178 70 8854 8978 10180
= 1 9758
spec 8953 5 8983
subst 10182 10177 10168 10183 10180
subst 10169 10177 10175 10181 10184
subst 10169 10175 10170 10176 10185
subst 10169 10170 9222 10174 10186
= 10147 676
refl 83
law 10189
subst 10188 59 64 8946 10190
subst 10158 10168 9222 10187 10191
subst 10158 9222 7829 10167 10192
refl 10146
law 10194
subst 10157 83 7829 10193 10195
subst 10149 10150 734 10156 10196
spec 8228 59 8231
subst 10145 10146 734 10197 10198
gen 10199
gen 10200
gen 10201
gen 10202
mp 739 10143 10203
intro 10204
spec 721 1 1523
mp 667 10206 1523
* 173 1
* 17 8851
s 10209
= 10208 10210
imp 10211 89
all 10212
imp 10213 89
s 59
* 6 10215
= 10216 725
spec 10212 10215 1523
s 64
* 198 10219
* 1 1
* 1 10221
s 10222
= 10220 10223
subst 1773 5 198 1523 2042
* 6 5
s 10226
* 379 10227
= 10228 1
+ 10221 10222
+ 10221 10230
+ 10221 10231
+ 1 10232
+ 1 10233
+ 1 10234
+ 51 10235
+ 51 10236
* 198 198
* 198 10238
s 10239
* 6 6
* 6 10241
s 10242
= 1 10243
= 10243 1
+ 10236 51
+ 723 724
+ 723 10247
+ 723 10248
+ 5 10249
+ 5 10250
+ 5 10251
+ 51 10252
+ 10253 51
= 10254 1
+ 10235 51
+ 51 10256
+ 10252 51
+ 51 10258
= 10259 346
= 10258 1
+ 51 10234
+ 1 10262
spec 2465 10234 2467
+ 10234 51
+ 1 10265
+ 10251 51
+ 5 10267
= 10268 8
= 10267 1
+ 51 10233
+ 1 10271
spec 2465 10233 2467
+ 10233 51
+ 1 10274
+ 10250 51
+ 5 10276
= 10277 8
= 10276 1
+ 51 10232
+ 1 10280
spec 2465 10232 2467
+ 10232 51
+ 1 10283
+ 10249 51
+ 5 10285
= 10286 8
= 10285 1
+ 51 10231
+ 10221 10289
+ 723 346
+ 723 1
+ 51 10292
= 10291 10293
+ 8851 8
+ 8851 1
+ 5 10296
= 10295 10297
all 10298
spec 34 10221 1523
spec 10299 51 10300
spec 10294 10231 10301
+ 10231 51
+ 10221 10303
+ 10248 51
+ 723 10305
= 10306 10292
= 10305 1
+ 51 10230
+ 10221 10309
spec 10294 10230 10301
+ 10230 51
+ 10221 10312
+ 10247 51
+ 723 10314
= 10315 10292
= 10314 1
+ 51 10222
+ 10221 10318
spec 10294 10222 10301
+ 10222 51
+ 10221 10321
+ 724 51
+ 723 10323
= 10324 10292
+ 724 1
+ 1 724
= 10326 10327
spec 15 10222 1523
spec 10328 51 10329
refl 10322
law 10331
subst 10325 10321 10318 10330 10332
+ 10247 1
+ 723 10326
= 10334 10335
+ 8851 5
+ 10337 1
= 10338 10295
all 10339
spec 23 10221 1523
spec 10340 10222 10341
spec 10336 51 10342
subst 10317 10322 10319 10333 10343
subst 10317 10319 10309 10320 10344
refl 10313
law 10346
subst 10316 10312 10309 10345 10347
+ 10248 1
+ 723 10334
= 10349 10350
spec 10340 10230 10341
spec 10351 51 10352
subst 10308 10313 10310 10348 10353
subst 10308 10310 10289 10311 10354
refl 10304
law 10356
subst 10307 10303 10289 10355 10357
+ 10249 1
+ 723 10349
= 10359 10360
spec 10340 10231 10341
spec 10361 51 10362
subst 10288 10304 10290 10358 10363
subst 10288 10290 10280 10302 10364
refl 10284
law 10366
subst 10287 10283 10280 10365 10367
+ 10250 1
+ 5 10359
= 10369 10370
spec 22 10232 2478
spec 10371 51 10372
subst 10279 10284 10281 10368 10373
subst 10279 10281 10271 10282 10374
refl 10275
law 10376
subst 10278 10274 10271 10375 10377
+ 10251 1
+ 5 10369
= 10379 10380
spec 22 10233 2478
spec 10381 51 10382
subst 10270 10275 10272 10378 10383
subst 10270 10272 10262 10273 10384
refl 10266
law 10386
subst 10269 10265 10262 10385 10387
+ 10252 1
+ 5 10379
= 10389 10390
spec 22 10234 2478
spec 10391 51 10392
subst 10261 10266 10263 10388 10393
subst 10261 10263 10236 10264 10394
refl 10257
law 10396
subst 10260 10256 10236 10395 10397
+ 10253 1
+ 51 10389
= 10399 10400
spec 8901 10235 8902
spec 10401 51 10402
subst 10255 10257 10237 10398 10403
s 10236
= 1 10254
+ 10236 0
s 10407
+ 10253 0
s 10409
= 10410 198
add0 10236
law 10412
refl 10408
law 10414
subst 10411 10407 10236 10413 10415
addS 10236 0
law 10417
subst 10255 10408 10405 10416 10418
refl 10246
law 10420
subst 10406 10246 10405 10419 10421
= 10243 198
= 10242 1
+ 1 10221
+ 1 10425
+ 51 10426
* 346 10427
+ 5 723
+ 5 10429
+ 51 10430
* 2406 10431
= 10432 1
+ 1 10231
+ 10427 10434
+ 5 10248
+ 10431 10436
= 10437 1
+ 10426 10434
+ 51 10439
+ 10430 10436
+ 51 10441
= 10442 346
= 10441 1
+ 10425 10434
+ 1 10445
+ 10429 10436
+ 5 10447
= 10448 8
= 10447 1
+ 10221 10434
+ 1 10451
+ 723 10436
+ 5 10453
= 10454 8
+ 723 8
+ 5 10292
= 10456 10457
spec 10299 1 10300
spec 10458 10231 10459
refl 10452
law 10461
subst 10455 10451 10233 10460 10462
+ 10429 1
= 10464 10457
spec 22 10221 2478
spec 10465 10434 10466
subst 10450 10452 10234 10463 10467
refl 10446
law 10469
subst 10449 10445 10234 10468 10470
+ 10430 1
+ 5 10464
= 10472 10473
spec 22 10425 2478
spec 10474 10434 10475
subst 10444 10446 10235 10471 10476
refl 10440
law 10478
subst 10443 10439 10235 10477 10479
+ 10431 1
+ 51 10472
= 10481 10482
spec 8901 10426 8902
spec 10483 10434 10484
subst 10438 10440 10236 10480 10485
* 51 10427
* 1 10427
+ 10487 10488
* 51 10431
* 5 10431
+ 10490 10491
= 10492 1
+ 10427 10488
+ 10431 10491
= 10495 10481
= 10491 1
* 1 10426
+ 52 10498
* 5 10430
+ 6892 10500
= 10501 1
+ 1 10498
+ 5 10500
= 10504 8
= 10500 1
* 1 10425
+ 10221 10507
* 5 10429
+ 723 10509
= 10510 10292
* 5 8
+ 723 59
= 10512 10513
spec 73 1 6946
spec 10514 10221 10515
refl 10508
law 10517
subst 10511 10507 10230 10516 10518
spec 10514 10425 10515
subst 10506 10508 10231 10519 10520
refl 10503
law 10522
subst 10505 10498 10231 10521 10523
+ 1 10500
= 10501 10525
refl 10499
law 10527
subst 10526 52 1 6954 10528
subst 10502 10503 10434 10524 10529
spec 6961 10426 6962
subst 10497 10499 10434 10530 10531
refl 10494
law 10533
subst 10496 10488 10434 10532 10534
+ 1 10491
= 10492 10536
= 10490 1
* 51 10426
+ 9026 10539
* 51 10430
+ 9026 10541
= 10542 1
+ 51 10539
+ 51 10541
= 10545 346
= 10541 1
* 51 10425
+ 55 10548
* 51 10429
+ 347 10550
= 10551 1
+ 1 10548
+ 5 10550
= 10554 8
= 10550 1
* 51 10221
+ 55 10557
* 51 723
+ 347 10559
= 10560 1
+ 1 10557
+ 5 10559
= 10563 8
spec 56 10221 1523
refl 10562
law 10566
subst 10564 10557 10221 10565 10567
+ 1 10559
= 10560 10569
refl 10558
law 10571
subst 10570 55 1 7439 10572
subst 10561 10562 10425 10568 10573
spec 8325 1 8326
spec 8324 10221 10575
subst 10556 10558 10425 10574 10576
refl 10553
law 10578
subst 10555 10548 10425 10577 10579
+ 1 10550
= 10551 10581
refl 10549
law 10583
subst 10582 55 1 7439 10584
subst 10552 10553 10426 10580 10585
spec 8324 10425 10575
subst 10547 10549 10426 10586 10587
refl 10544
law 10589
subst 10546 10539 10426 10588 10590
+ 1 10541
= 10542 10592
refl 10540
law 10594
subst 10593 9026 51 9041 10595
subst 10543 10544 10427 10591 10596
spec 9048 10426 9049
subst 10538 10540 10427 10597 10598
refl 10489
law 10600
subst 10537 10487 10427 10599 10601
subst 10493 10494 10435 10535 10602
spec 7060 1 7061
spec 7059 10427 10604
subst 10433 10489 10435 10603 10605
subst 10433 10435 10236 10486 10606
* 346 10238
* 2406 10241
= 10609 7057
= 10241 1
* 346 346
* 2406 2406
= 10613 1
+ 346 10425
spec 8900 10425 9485
* 1 346
+ 9046 10617
* 51 2406
* 5 2406
+ 10619 10620
= 10621 1
+ 346 10617
+ 2406 10620
= 10624 8899
= 10620 1
+ 52 10221
+ 6892 723
+ 1 723
= 10628 10629
refl 10627
law 10631
subst 10630 52 1 6954 10632
spec 6961 1 6962
subst 10626 10627 10425 10633 10634
refl 10623
law 10636
subst 10625 10617 10425 10635 10637
+ 1 10620
= 10621 10639
= 10619 1
+ 9026 347
= 10642 1
+ 51 55
+ 51 347
= 10645 346
refl 10644
law 10647
subst 10646 55 1 7439 10648
+ 1 347
= 10642 10650
refl 9047
law 10652
subst 10651 9026 51 9041 10653
subst 10643 10644 346 10649 10654
spec 9048 1 9049
subst 10641 9047 346 10655 10656
refl 10618
law 10658
subst 10640 9046 346 10657 10659
subst 10622 10623 10615 10638 10660
spec 7059 346 10604
subst 10614 10618 10615 10661 10662
subst 10614 10615 10427 10616 10663
* 346 198
* 2406 6
= 10666 7057
refl 10665
law 10668
subst 10667 198 346 2452 10669
* 1 6
= 10241 10671
refl 10238
law 10673
subst 10672 198 346 2452 10674
subst 10611 10665 10612 10670 10675
subst 10611 10612 10427 10664 10676
refl 10608
law 10678
subst 10610 10238 10427 10677 10679
* 1 10241
= 10242 10681
refl 10239
law 10683
subst 10682 198 346 2452 10684
subst 10424 10608 10428 10680 10685
subst 10424 10428 10236 10607 10686
refl 10240
law 10688
subst 10423 10239 10236 10687 10689
subst 10245 10405 10246 10422 10690
subst 10245 10246 10237 10404 10691
subst 10244 10240 10237 10692 10689
+ 51 346
+ 51 10425
* 10694 10695
+ 51 2406
+ 51 10429
* 10697 10698
= 10699 1
+ 1 10434
+ 51 10701
+ 10695 10702
+ 5 10436
+ 51 10704
+ 10698 10705
= 10706 1
+ 10425 10702
+ 51 10708
+ 10429 10705
+ 51 10710
= 10711 346
= 10710 1
+ 10221 10702
+ 1 10714
+ 723 10705
+ 5 10716
= 10717 8
= 10716 1
+ 10221 10701
+ 51 10720
+ 723 10704
+ 51 10722
= 10723 346
= 10722 1
spec 10458 10434 10459
subst 10725 10452 10234 10463 10726
refl 10721
law 10728
subst 10724 10720 10234 10727 10729
spec 10294 10701 10301
subst 10719 10721 10262 10730 10731
refl 10715
law 10733
subst 10718 10714 10262 10732 10734
spec 10465 10702 10466
subst 10713 10715 10263 10735 10736
subst 10713 10263 10236 10264 10737
refl 10709
law 10739
subst 10712 10708 10236 10738 10740
+ 10698 1
+ 51 10464
= 10742 10743
spec 8901 10425 8902
spec 10744 10702 10745
subst 10707 10709 10237 10741 10746
* 51 10695
* 346 10695
+ 10748 10749
* 51 10698
* 2406 10698
+ 10751 10752
= 10753 1
+ 10695 10749
+ 10698 10752
= 10756 10742
= 10752 1
+ 1 10230
+ 10695 10759
+ 5 10247
+ 10698 10761
= 10762 1
+ 10425 10759
+ 51 10764
+ 10429 10761
+ 51 10766
= 10767 346
= 10766 1
+ 10221 10759
+ 1 10770
+ 723 10761
+ 5 10772
= 10773 8
spec 10458 10230 10459
refl 10771
law 10776
subst 10774 10770 10434 10775 10777
spec 10465 10759 10466
subst 10769 10771 10701 10778 10779
refl 10765
law 10781
subst 10768 10764 10701 10780 10782
spec 10744 10759 10745
subst 10763 10765 10702 10783 10784
* 1 10695
+ 10748 10786
* 5 10698
+ 10751 10788
= 10789 1
+ 10695 10786
+ 10698 10788
= 10792 10742
= 10788 1
+ 52 10507
+ 6892 10509
= 10796 1
+ 1 10507
+ 5 10509
= 10799 8
refl 10798
law 10801
subst 10800 10507 10230 10516 10802
+ 1 10509
= 10796 10804
refl 10795
law 10806
subst 10805 52 1 6954 10807
subst 10797 10798 10759 10803 10808
spec 6961 10425 6962
subst 10794 10795 10759 10809 10810
refl 10791
law 10812
subst 10793 10786 10759 10811 10813
+ 1 10788
= 10789 10815
= 10751 1
+ 9026 10548
+ 9026 10550
= 10819 1
+ 51 10548
+ 51 10550
= 10822 346
refl 10821
law 10824
subst 10823 10548 10425 10577 10825
= 10819 10581
refl 10818
law 10828
subst 10827 9026 51 9041 10829
subst 10820 10821 10695 10826 10830
spec 9048 10425 9049
subst 10817 10818 10695 10831 10832
refl 10787
law 10834
subst 10816 10748 10695 10833 10835
subst 10790 10791 10760 10814 10836
spec 7059 10695 10604
subst 10758 10787 10760 10837 10838
subst 10758 10760 10702 10785 10839
refl 10755
law 10841
subst 10757 10749 10702 10840 10842
+ 1 10752
= 10753 10844
refl 10750
law 10846
subst 10845 10748 10695 10833 10847
subst 10754 10755 10703 10843 10848
* 10697 1
+ 55 7057
= 10850 10851
spec 7060 346 7061
spec 10852 10695 10853
subst 10700 10750 10703 10849 10854
subst 10700 10703 10237 10747 10855
* 198 1
s 10857
* 10694 10858
* 10697 10227
= 10860 10850
= 10227 1
+ 10425 51
+ 10429 51
= 10864 1
+ 51 10221
+ 1 10866
spec 2465 10221 2467
+ 10221 51
+ 1 10869
+ 723 51
+ 5 10871
= 10872 8
= 10292 10629
spec 15 10221 1523
spec 10874 51 10875
refl 10870
law 10877
subst 10873 10869 10866 10876 10878
spec 10465 51 10466
subst 10865 10870 10867 10879 10880
subst 10865 10867 10695 10868 10881
s 10425
= 1 10864
+ 10425 0
s 10885
+ 10429 0
s 10887
= 10888 198
add0 10425
law 10890
refl 10886
law 10892
subst 10889 10885 10425 10891 10893
addS 10425 0
law 10895
subst 10865 10886 10883 10894 10896
refl 10863
law 10898
subst 10884 10863 10883 10897 10899
= 10227 198
= 10226 1
* 346 1
* 2406 5
= 10904 1
+ 55 10221
+ 347 723
= 10907 10629
refl 10906
law 10909
subst 10908 55 1 7439 10910
spec 7059 1 10604
subst 10905 10906 10425 10911 10912
= 10226 64
refl 10857
law 10915
subst 10914 198 346 2452 10916
subst 10902 10903 10425 10913 10917
refl 10858
law 10919
subst 10901 10857 10425 10918 10920
subst 10862 10883 10863 10900 10921
subst 10862 10863 10695 10882 10922
refl 10859
law 10924
subst 10861 10858 10695 10923 10925
* 1 10227
= 10228 10927
s 198
= 379 1
+ 346 51
+ 2406 51
= 10932 1
+ 51 2431
+ 51 2434
= 10935 346
refl 10934
law 10937
subst 10936 2431 346 2433 10938
spec 8900 51 9485
subst 10933 10934 10694 10939 10940
s 346
= 1 10932
+ 346 0
s 10944
+ 2406 0
s 10946
= 10947 198
add0 346
law 10949
refl 10945
law 10951
subst 10948 10944 346 10950 10952
addS 346 0
law 10954
subst 10933 10945 10942 10953 10955
refl 10931
law 10957
subst 10943 10931 10942 10956 10958
= 379 198
refl 10929
law 10961
subst 10960 198 346 2452 10962
subst 10930 10942 10931 10959 10963
subst 10930 10931 10694 10941 10964
* 10929 10858
refl 10966
law 10967
subst 10928 10929 10694 10965 10968
subst 10229 10859 10696 10926 10969
subst 10229 10696 10237 10856 10970
subst 10229 10237 10240 10693 10971
subst 10224 198 5 10225 10972
mp 10217 10218 10973
intro 10974
mp 10214 1523 10975
intro 10976
gen 10977
mp 201 10207 10978
intro 10979
dne 10980
intro 10981
gen 10982
mp 731 10205 10983
intro 10984
spec 203 1 1523
imp 1422 89
imp 667 10987
spec 194 0 1523
spec 10988 1 10989
mp 667 10990 1523
subst 1128 1 0 1523 8748
mp 1422 10991 10992
intro 10993
mp 197 10986 10994
intro 10995
gen 10996
mp 722 10985 10997
intro 10998
= 8 251
imp 11000 89
all 11001
imp 11002 89
imp 11003 706
imp 667 11004
all 11005
imp 11006 710
imp 11007 89
imp 11008 89
imp 667 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 718 11014
all 11015
imp 1155 706
imp 667 11017
all 11018
imp 11019 205
imp 11020 89
imp 11021 89
imp 667 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
ind 718
= 59 173
imp 11029 89
all 11030
imp 11031 89
imp 1155 11032
imp 667 11033
all 11034
imp 107 89
imp 11035 11036
imp 11037 89
imp 11038 89
imp 450 11039
imp 11040 89
spec 11025 198 1523
mp 450 1523 9431
= 346 0
imp 11044 89
all 11045
imp 11046 89
spec 186 0 1523
imp 113 667
imp 663 11049
all 11050
spec 130 51 1523
spec 11051 1 11052
spec 11050 0 11053
mp 667 11054 1523
mp 1155 11055 1523
mp 11047 11048 11056
intro 11057
dne 11058
intro 11059
intro 11060
gen 11061
mp 11035 1523 11062
mp 107 11063 6171
intro 11064
mp 11038 11043 11065
intro 11066
mp 11041 11042 11067
intro 11068
mp 11027 11028 11069
= 8 228
imp 11071 89
all 11072
imp 11073 89
imp 11074 706
imp 667 11075
all 11076
imp 911 89
imp 11077 11078
imp 11079 89
imp 11080 89
imp 667 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
* 5 173
= 346 11087
imp 11088 89
all 11089
imp 11090 89
* 17 251
= 59 11092
imp 11093 89
all 11094
imp 11095 89
imp 11003 11096
imp 667 11097
all 11098
= 118 11087
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11099 11104
imp 11105 89
imp 11106 89
imp 11091 11107
imp 11108 89
spec 11084 10671 1523
= 346 173
imp 11111 89
all 11112
imp 11113 89
spec 674 1 1523
spec 673 6 11115
mp 667 11116 1523
spec 450 5 1523
mp 11114 11117 11118
mp 11091 1523 11119
= 1 173
imp 11121 89
= 70 117
imp 11123 89
all 11124
imp 11125 89
= 70 153
imp 11127 89
all 11128
imp 11129 89
imp 11126 11130
spec 687 1 1523
spec 686 5 11132
spec 11131 173 11133
imp 747 374
imp 667 11135
spec 11136 1 1523
mp 667 11137 1523
spec 689 17 8731
spec 214 173 8729
mp 11003 11140 1523
mp 11122 11141 1523
mp 268 11139 11142
mp 702 11138 11143
mp 706 11134 11144
mp 11096 1523 11145
intro 11146
= 64 11087
spec 11094 5 1523
= 8854 11092
subst 1128 1 173 1523 8748
* 1 251
= 256 11152
spec 66 173 1523
spec 11153 5 11154
subst 11150 173 1 11151 11155
mp 11148 11149 11156
intro 11157
mp 11096 1523 11158
intro 11159
mp 11122 11147 11160
intro 11161
dne 11162
intro 11163
intro 11164
gen 11165
mp 11099 1523 11166
= 8 11087
imp 11168 89
all 11169
imp 11170 89
spec 5291 1 5292
spec 6351 10671 11172
mp 126 11173 1523
spec 697 1 1523
spec 696 6 11175
mp 11114 11176 11118
mp 11171 11174 11177
mp 11103 11167 11178
intro 11179
mp 11106 11120 11180
intro 11181
mp 11109 11110 11182
intro 11183
intro 11184
mp 126 1523 1523
intro 11186
intro 11187
mp 711 1523 11188
intro 11189
dne 11190
mp 126 11185 11191
intro 11192
mp 709 1523 1523
intro 11194
intro 11195
mp 711 1523 11196
intro 11197
dne 11198
mp 709 11193 11199
intro 11200
mp 712 1523 1523
intro 11202
intro 11203
mp 714 1523 11204
intro 11205
dne 11206
mp 712 11201 11207
intro 11208
mp 714 1523 5463
intro 11210
dne 11211
mp 667 11209 11212
intro 11213
mp 715 11214 1523
mp 11086 1523 11215
intro 11216
gen 11217
mp 717 1523 11218
intro 11219
dne 11220
intro 11221
gen 11222
mp 11016 11070 11223
gen 11224
mp 720 10999 11225
intro 11226
+ 6895 1
= 11228 69
imp 11229 89
all 11230
imp 11231 89
= 25 6895
imp 11233 89
all 11234
imp 11235 89
= 118 7716
imp 11237 89
all 11238
imp 11239 89
+ 7716 1
= 11241 5
imp 11242 89
all 11243
imp 11244 89
imp 11245 126
imp 11240 11246
spec 6352 6892 6353
spec 11247 59 11248
= 5 6892
imp 4183 126
spec 115 5 1523
spec 11251 6892 11252
= 1 6895
refl 6892
law 11255
subst 11254 6892 5 6918 11256
mp 11250 11253 11257
mp 11236 11249 11258
= 11241 153
imp 11260 89
all 11261
imp 11262 89
imp 667 11263
imp 8542 11264
= 152 2917
imp 11266 89
all 11267
imp 11268 89
imp 113 11269
imp 6400 11270
all 11271
= 2090 117
imp 11273 89
all 11274
imp 11275 89
= 2883 153
imp 11277 89
all 11278
imp 11279 89
imp 113 11280
imp 11276 11281
all 11282
all 11283
spec 162 5 1523
spec 11284 5 11285
spec 11272 51 11286
spec 11265 1 11287
mp 5498 11288 5500
mp 667 11289 1523
mp 11232 11259 11290
intro 11291
gen 11292
gen 11293
mp 698 11227 11294
intro 11295
+ 2112 1
= 11297 2434
imp 11298 89
all 11299
imp 11300 89
= 2167 18
imp 11302 89
all 11303
imp 11304 89
imp 11305 6349
all 11306
spec 171 5 1523
spec 11307 1 11308
spec 169 51 11309
= 174 2434
imp 11311 89
all 11312
imp 11313 89
= 11297 173
imp 11315 89
all 11316
imp 11317 89
+ 2117 1
= 11319 251
imp 11320 89
all 11321
imp 11322 89
= 11319 5
imp 11324 89
all 11325
imp 11326 89
imp 3875 11327
imp 11323 11328
+ 2154 1
= 11330 17
imp 11331 89
all 11332
imp 11333 89
= 11330 5
imp 11335 89
all 11336
imp 11337 89
imp 113 11338
imp 11334 11339
all 11340
spec 130 2434 1523
spec 11341 6 11342
spec 11329 2431 11343
= 2434 6
imp 9467 11327
spec 115 2434 1523
spec 11346 6 11347
refl 6
law 11349
subst 11121 6 2406 9478 11350
subst 9467 2406 6 11351 9465
mp 11345 11348 11352
mp 11318 11344 11353
= 7 2434
imp 11355 89
all 11356
imp 11357 89
= 419 173
imp 11359 89
all 11360
imp 11361 89
imp 191 3875
imp 11362 11363
spec 5561 198 5562
spec 11364 2431 11365
mp 178 11366 1523
= 198 2431
imp 2430 191
spec 115 198 1523
spec 11369 2431 11370
subst 2435 2431 346 2433 2450
subst 2430 346 2431 11372 2452
mp 11368 11371 11373
mp 11358 11367 11374
mp 11314 11354 11375
mp 11301 11310 11376
intro 11377
gen 11378
gen 11379
mp 691 11296 11380
intro 11381
= 2676 732
imp 11383 89
all 11384
imp 11385 89
* 117 64
= 11387 69
spec 11384 64 1523
* 132 7533
= 11390 1
* 676 5
* 2917 17
= 11393 8854
refl 11392
law 11395
subst 11394 676 17 1523 11396
= 1 11393
spec 8229 1 8230
spec 7759 5 11399
subst 11398 11392 11387 11400 11396
subst 11391 11392 69 11397 11401
mp 11388 11389 11402
intro 11403
mp 11386 1523 11404
intro 11405
gen 11406
mp 679 1523 11407
intro 11408
dne 11409
intro 11410
gen 11411
gen 11412
gen 11413
mp 688 11382 11414
intro 11415
+ 9026 1
= 11417 69
imp 11418 89
all 11419
imp 11420 89
= 346 9026
imp 11422 89
all 11423
imp 11424 89
= 11417 5
imp 11426 89
all 11427
imp 11428 89
imp 11429 667
imp 11425 11430
spec 11051 9026 11052
spec 11431 59 11432
= 51 9026
= 51 1
imp 11435 667
spec 115 51 1523
spec 11436 9026 11437
= 1 9026
refl 9026
law 11440
subst 11439 9026 51 9041 11441
mp 11434 11438 11442
mp 11425 11433 11443
= 11417 153
imp 11445 89
all 11446
imp 11447 89
imp 667 11448
imp 849 11449
= 6419 2917
imp 11451 89
all 11452
imp 11453 89
imp 113 11454
imp 743 11455
all 11456
spec 6434 5 6435
spec 11457 51 11458
spec 11450 1 11459
mp 663 11460 1523
mp 667 11461 1523
mp 11421 11444 11462
intro 11463
intro 11464
gen 11465
gen 11466
mp 675 11416 11467
intro 11468
= 0 354
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 352 11474
imp 11475 89
imp 577 376
all 11477
= 0 389
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 387 11483
imp 11484 89
imp 11478 11485
imp 11478 89
= 0 403
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 402 11492
imp 11493 89
imp 11487 11494
imp 11495 89
imp 11486 11496
imp 11497 89
imp 5534 11498
imp 365 11499
all 11500
all 11501
imp 11476 89
imp 11502 11503
imp 11504 89
imp 11505 89
imp 11476 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
spec 656 0 1523
* 51 0
s 11513
= 346 11514
imp 11515 89
all 11516
imp 11517 89
* 1 11514
+ 11519 0
= 0 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 11518 11525
imp 11526 89
* 173 0
s 11528
= 7 11529
imp 11530 89
all 11531
imp 11532 89
* 1 11529
+ 11534 5
= 0 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11533 11540
imp 11541 89
* 381 0
s 11543
= 380 11544
imp 11545 89
all 11546
imp 11547 89
* 1 11544
+ 11549 6
= 0 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11548 11555
imp 11556 89
imp 1047 11557
= 7 11544
imp 11559 89
all 11560
imp 11561 89
+ 11549 5
= 0 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11562 11568
imp 11569 89
imp 1048 11570
imp 11571 89
imp 11558 11572
imp 11573 89
imp 11542 11574
imp 365 11575
all 11576
all 11577
imp 11527 89
imp 11578 11579
imp 11580 89
imp 11581 89
imp 11527 11582
imp 11583 89
spec 11509 0 1523
+ 51 0
= 11586 11514
spec 11516 0 1523
= 11586 1
= 1 11514
= 11514 198
mul0 51
law 11592
refl 11514
law 11594
subst 11591 11513 0 11593 11595
subst 11590 11514 51 11596 11595
add0 51
law 11598
subst 11589 51 11514 11597 11599
mp 11587 11588 11600
intro 11601
mp 11518 1523 11602
* 0 11514
+ 11604 0
= 0 11605
spec 11522 0 1523
= 1 11605
= 11605 1
+ 0 0
add0 0
law 11611
= 11605 2437
= 11604 1
* 0 51
spec 49 51 1523
= 11604 48
refl 11604
law 11618
subst 11617 11514 51 11596 11619
subst 11614 11615 0 11616 11620
refl 11605
law 11622
subst 11613 11604 0 11621 11623
subst 11609 11610 0 11612 11624
subst 11608 11605 0 11625 11623
mp 11606 11607 11626
intro 11627
mp 11524 11603 11628
intro 11629
mp 11527 1523 11630
mp 11578 1523 5574
mp 11527 11632 11630
intro 11633
mp 11581 11631 11634
intro 11635
mp 11584 11585 11636
intro 11637
mp 11511 11512 11638
intro 11639
gen 11640
mp 659 11469 11641
intro 11642
imp 1125 109
imp 3358 11644
all 11645
all 11646
imp 628 11647
all 11648
imp 1294 1454
imp 11650 89
imp 11651 89
imp 361 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 1305 109
imp 11660 11661
all 11662
all 11663
ind 628
imp 1421 196
spec 445 17 1523
spec 11666 1 11667
mp 1305 11668 1523
subst 1128 1 0 11669 8748
spec 11666 5 11667
mp 11660 11671 1523
subst 4183 0 1 11670 11672
intro 11673
intro 11674
gen 11675
gen 11676
mp 11664 11665 11677
= 17 198
imp 3296 11679
imp 3361 4183
imp 11681 89
imp 11680 11682
imp 11683 89
imp 11684 89
imp 3294 11685
imp 11686 89
imp 11687 89
all 11688
imp 1881 1493
all 11690
all 11691
= 419 1900
imp 11693 89
all 11694
imp 11695 89
+ 1905 117
= 17 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11696 11702
imp 11703 89
imp 11704 89
imp 11692 11705
imp 11706 89
imp 11707 89
imp 361 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 370 1962
all 11717
imp 11718 199
imp 11718 89
imp 11720 109
imp 11721 89
imp 11719 11722
imp 11723 89
imp 11724 89
imp 11716 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 3203 11730
imp 485 582
all 11732
imp 11733 199
imp 11733 89
imp 11735 109
imp 11736 89
imp 11734 11737
imp 11738 89
imp 11739 89
imp 3271 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 3374 11745
all 11746
spec 599 117 1523
spec 11747 17 11748
spec 11731 5 11749
mp 3358 11750 1523
imp 11718 11679
imp 11720 4183
imp 11753 89
imp 11752 11754
imp 11755 89
imp 11756 89
imp 11716 11757
imp 11758 89
imp 11759 89
all 11760
imp 3945 1895
all 11762
all 11763
* 1733 5
s 11765
= 419 11766
imp 11767 89
all 11768
imp 11769 89
* 1 11766
+ 11771 117
= 17 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 11770 11777
imp 11778 89
imp 11779 89
imp 11764 11780
imp 11781 89
imp 11782 89
imp 361 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 3673 199
imp 3675 109
imp 11793 89
imp 11792 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 3243 11802
imp 1990 562
imp 11804 89
imp 11805 89
imp 361 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 2017 199
imp 2019 109
imp 11816 89
imp 11815 11817
imp 11818 89
imp 11819 89
imp 11814 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 2319 11825
all 11826
spec 599 132 1523
spec 11827 117 11828
spec 11803 5 11829
mp 3192 11830 1523
= 117 17
mp 11753 1523 1523
intro 11833
intro 11834
mp 11755 1523 11835
intro 11836
dne 11837
mp 11720 11838 1523
subst 2700 17 1 11839 2702
imp 11692 1914
imp 11841 89
imp 11842 89
imp 361 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
= 3676 11766
imp 11852 89
all 11853
imp 11854 89
+ 11771 230
= 17 11856
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 11855 11861
imp 11862 89
imp 11863 89
imp 11764 11864
imp 11865 89
imp 11866 89
imp 361 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11791 4183
imp 11875 11876
= 174 1480
imp 11878 89
all 11879
imp 11880 89
imp 11881 1987
all 11882
all 11883
* 1926 5
s 11885
= 229 11886
imp 11887 89
all 11888
imp 11889 89
* 1 11886
+ 11891 132
= 17 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11890 11897
imp 11898 89
imp 11899 89
imp 11884 11900
imp 11901 89
imp 11902 89
imp 361 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
= 419 11886
imp 11912 89
all 11913
imp 11914 89
+ 11891 117
= 17 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11915 11921
imp 11922 89
imp 11923 89
imp 11884 11924
imp 11925 89
imp 11926 89
imp 361 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 109
imp 11911 11936
all 11937
spec 11938 5 1523
spec 11877 1 11939
mp 11851 11940 1523
mp 11716 11941 1523
subst 4183 1 17 11840 11942
= 117 6
imp 11718 11944
= 117 5
imp 11720 11946
imp 11947 89
imp 11945 11948
mp 11947 1523 1523
intro 11950
intro 11951
mp 11949 1523 11952
intro 11953
dne 11954
mp 11720 11955 1523
subst 2831 5 17 11943 11956
mp 11832 1523 11957
intro 11958
mp 11752 1523 1523
intro 11960
intro 11961
mp 11755 1523 11962
intro 11963
dne 11964
mp 11718 11965 1523
subst 2700 17 198 11966 2702
= 173 198
subst 11968 5 1 11942 11350
subst 9464 198 17 11967 11969
mp 11945 1523 1523
intro 11971
intro 11972
mp 11949 1523 11973
intro 11974
dne 11975
mp 11718 11976 1523
subst 2831 6 17 11970 11977
mp 11832 1523 11978
intro 11979
mp 11720 11959 11980
intro 11981
dne 11982
intro 11983
mp 11756 1523 1523
intro 11985
intro 11986
mp 11758 1523 11987
intro 11988
dne 11989
mp 11756 11984 11990
intro 11991
mp 11716 1523 1523
intro 11993
intro 11994
mp 11758 1523 11995
intro 11996
dne 11997
mp 11716 11992 11998
intro 11999
mp 11759 12000 1523
mp 11832 1523 12001
intro 12002
gen 12003
mp 11761 11831 12004
intro 12005
dne 12006
intro 12007
mp 11684 1523 1523
intro 12009
intro 12010
mp 11686 1523 12011
intro 12012
dne 12013
mp 11684 12008 12014
intro 12015
mp 3294 1523 1523
intro 12017
intro 12018
mp 11686 1523 12019
intro 12020
dne 12021
mp 3294 12016 12022
intro 12023
mp 11687 12024 1523
mp 37 1523 12025
intro 12026
gen 12027
mp 11689 11751 12028
intro 12029
dne 12030
intro 12031
intro 12032
gen 12033
gen 12034
intro 12035
gen 12036
mp 11649 11678 12037
gen 12038
mp 630 11643 12039
intro 12040
imp 11689 89
= 117 198
imp 11718 12043
= 117 1
imp 11720 12045
imp 12046 89
imp 12044 12047
imp 12048 89
imp 12049 89
imp 11716 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
s 10076
= 7 12056
imp 12057 89
all 12058
imp 12059 89
* 1 12056
+ 12061 5
= 117 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12060 12067
imp 12068 89
imp 12069 89
all 12070
imp 3706 89
all 12072
imp 12073 89
all 12074
spec 473 5 1523
spec 12075 1 12076
spec 471 117 12077
= 132 198
imp 3673 12079
imp 3675 2831
imp 12081 89
imp 12080 12082
imp 12083 89
imp 12084 89
imp 11791 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
spec 12088 1 1523
= 132 354
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 352 12096
imp 12097 89
= 475 290
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 288 12103
imp 12104 89
= 475 389
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 387 12110
imp 12111 89
imp 1431 12112
= 475 403
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 402 12118
imp 12119 89
imp 1433 12120
imp 12121 89
imp 12113 12122
imp 12123 89
imp 12105 12124
imp 1573 12125
all 12126
all 12127
= 174 1578
imp 12129 89
all 12130
imp 12131 89
+ 1583 17
= 132 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12132 12138
imp 12139 89
imp 12140 89
imp 12128 12141
imp 12142 89
imp 12143 89
imp 12098 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
spec 11714 17 1523
= 346 3787
imp 12151 89
all 12152
imp 12153 89
+ 3792 0
= 117 12155
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 12154 12160
imp 12161 89
* 381 132
s 12163
= 380 12164
imp 12165 89
all 12166
imp 12167 89
* 1 12164
+ 12169 6
= 230 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12168 12175
imp 12176 89
imp 536 12177
= 7 12164
imp 12179 89
all 12180
imp 12181 89
+ 12169 5
= 230 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12182 12188
imp 12189 89
imp 538 12190
imp 12191 89
imp 12178 12192
imp 12193 89
imp 1020 12194
imp 529 12195
all 12196
all 12197
imp 12198 12070
imp 12199 89
imp 12200 89
imp 12162 12201
imp 12202 89
spec 12147 5 1523
mp 12162 1523 1523
= 419 1733
imp 12206 89
all 12207
imp 12208 89
imp 1429 582
all 12210
* 1054 230
s 12212
= 380 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 6
= 475 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 12211 12226
imp 12211 89
= 7 12213
imp 12229 89
all 12230
imp 12231 89
+ 12218 5
= 475 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12232 12238
imp 12239 89
imp 12228 12240
imp 12241 89
imp 12227 12242
imp 12243 89
imp 4820 12244
imp 12209 12245
* 381 475
s 12247
= 380 12248
imp 12249 89
all 12250
imp 12251 89
* 1 12248
+ 12253 6
= 366 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12252 12259
imp 12260 89
imp 1486 12261
= 7 12248
imp 12263 89
all 12264
imp 12265 89
+ 12253 5
= 366 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12266 12272
imp 12273 89
imp 1488 12274
imp 12275 89
imp 12262 12276
imp 12277 89
imp 878 12278
imp 1930 12279
all 12280
spec 12281 5 1523
spec 12246 1 12282
= 2936 1090
imp 12284 89
all 12285
imp 12286 89
imp 5063 3875
imp 5342 12288
spec 5561 475 5562
spec 12289 476 12290
mp 529 12291 1523
spec 107 475 1523
mp 12287 12292 12293
mp 1094 12283 12294
mp 1020 12295 1523
intro 12296
intro 12297
gen 12298
gen 12299
mp 12198 1523 12300
mp 12069 12301 1523
intro 12302
mp 12200 12205 12303
intro 12304
mp 12203 12204 12305
intro 12306
mp 12149 12150 12307
intro 12308
mp 11716 1523 12309
* 1098 17
s 12311
= 380 12312
imp 12313 89
all 12314
imp 12315 89
* 1 12312
+ 12317 6
= 117 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 12316 12323
imp 12324 89
= 229 12312
imp 12326 89
all 12327
imp 12328 89
+ 12317 132
= 117 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12329 12335
imp 12336 89
* 1839 117
s 12338
= 3676 12339
imp 12340 89
all 12341
imp 12342 89
* 1 12339
+ 12344 230
= 132 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12343 12350
imp 12351 89
= 7 12339
imp 12353 89
all 12354
imp 12355 89
+ 12344 5
= 132 12357
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 12356 12362
imp 12363 89
imp 12364 2831
imp 12352 12365
* 1934 132
s 12367
= 174 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 17
= 230 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
= 7 12368
imp 12382 89
all 12383
imp 12384 89
+ 12373 5
= 230 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12385 12391
imp 12392 89
imp 12393 109
imp 12381 12394
all 12395
imp 4820 109
imp 4808 12397
all 12398
all 12399
= 366 319
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 317 12405
imp 12406 89
= 366 331
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 330 12412
imp 12413 89
imp 12414 109
imp 12407 12415
all 12416
all 12417
all 12418
spec 344 17 1523
spec 12419 5 12420
spec 12400 228 12421
spec 12396 117 12422
spec 12366 198 12423
mp 12337 12424 1523
imp 11718 12325
= 7 12312
imp 12427 89
all 12428
imp 12429 89
+ 12317 5
= 117 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
imp 11720 12438
imp 12439 89
imp 12426 12440
= 3676 231
imp 12442 89
all 12443
imp 12444 89
= 4599 476
imp 12446 89
all 12447
imp 12448 89
* 476 117
s 12450
= 7 12451
imp 12452 89
all 12453
imp 12454 89
* 1 12451
+ 12456 5
= 132 12457
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12455 12462
imp 12463 89
= 380 12339
imp 12465 89
all 12466
imp 12467 89
+ 12344 6
= 132 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 3673 12476
imp 3675 12364
imp 12478 89
imp 12477 12479
imp 12480 89
imp 12464 12481
imp 12449 12482
imp 1094 12195
all 12484
spec 12485 132 1523
spec 12483 1 12486
spec 97 228 1523
mp 12445 12487 12488
mp 12069 12489 1523
mp 12426 1523 1523
intro 12491
intro 12492
mp 12441 12490 12493
intro 12494
dne 12495
mp 11718 12496 1523
mp 12325 12425 12497
intro 12498
mp 12044 1523 12499
spec 12366 1 12423
mp 12337 12501 1523
mp 12439 1523 1523
intro 12503
intro 12504
mp 12441 12490 12505
intro 12506
dne 12507
mp 11720 12508 1523
mp 12438 12502 12509
intro 12510
mp 12046 12500 12511
intro 12512
mp 12049 12310 12513
intro 12514
mp 12052 12091 12515
intro 12516
mp 12090 1523 12517
intro 12518
gen 12519
mp 12071 12078 12520
intro 12521
dne 12522
intro 12523
mp 513 1523 1523
intro 12525
intro 12526
mp 515 1523 12527
intro 12528
dne 12529
mp 513 12524 12530
intro 12531
mp 497 1523 1523
intro 12533
intro 12534
mp 515 1523 12535
intro 12536
dne 12537
mp 497 12532 12538
intro 12539
mp 516 1523 1523
intro 12541
intro 12542
mp 518 1523 12543
intro 12544
dne 12545
mp 516 12540 12546
intro 12547
mp 518 1523 4553
intro 12549
dne 12550
mp 361 12548 12551
intro 12552
mp 519 12553 1523
mp 12055 1523 12554
intro 12555
gen 12556
mp 521 1523 12557
intro 12558
dne 12559
mp 12042 1523 12560
intro 12561
gen 12562
mp 524 1523 12563
intro 12564
dne 12565
intro 12566
gen 12567
gen 12568
gen 12569
mp 600 12041 12570
intro 12571
imp 306 89
all 12573
+ 826 5
= 12575 17
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 330 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
* 198 5
spec 462 12586 1523
spec 12585 17 12587
imp 338 89
all 12589
imp 12590 89
spec 12589 1 1523
= 12575 230
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 330 12597
imp 12598 89
imp 12599 338
* 756 1
+ 12601 5
= 12602 475
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 3548 12607
imp 12608 89
imp 12609 3557
all 12610
= 299 366
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 288 12616
imp 12617 89
= 366 290
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 288 12623
imp 12624 89
imp 12618 12625
all 12626
all 12627
spec 467 117 1523
spec 12628 17 12629
spec 12611 5 12630
spec 12600 1 12631
mp 306 12632 1523
mp 297 12592 12633
intro 12634
mp 12591 1523 12635
intro 12636
gen 12637
mp 12574 12588 12638
intro 12639
dne 12640
gen 12641
gen 12642
gen 12643
mp 474 12572 12644
intro 12645
mp 288 1523 1523
intro 12647
intro 12648
mp 305 1523 12649
intro 12650
dne 12651
mp 288 1523 12652
mp 303 1523 1523
intro 12654
intro 12655
mp 305 1523 12656
intro 12657
dne 12658
spec 321 1 1523
= 230 1
+ 6286 17
= 12662 42
= 826 318
spec 66 284 1523
spec 12664 1 12665
refl 299
law 12667
subst 12663 298 289 12666 12668
= 1 12662
subst 12670 299 132 1523 12668
subst 12661 299 290 12669 12671
mp 291 12660 12672
intro 12673
mp 323 1523 12674
intro 12675
gen 12676
mp 302 12659 12677
intro 12678
dne 12679
mp 294 12653 12680
intro 12681
intro 12682
gen 12683
gen 12684
gen 12685
gen 12686
mp 468 12646 12687
intro 12688
= 269 173
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 268 12694
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 461 12699
all 12700
= 7 173
imp 12702 89
all 12703
imp 12704 89
+ 10208 5
= 12706 0
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12705 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
ind 461
+ 58 0
= 12718 0
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 450 12723
imp 12724 89
spec 12714 0 1523
* 198 0
+ 12727 0
= 12728 0
spec 12720 0 1523
* 6 0
+ 12731 0
= 12732 1
mul0 198
law 12734
add0 12727
law 12736
subst 12733 12727 0 12735 12737
mp 12729 12730 12738
intro 12739
mp 12722 11043 12740
intro 12741
mp 12725 12726 12742
intro 12743
mp 12716 12717 12744
+ 239 5
= 12746 251
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 8520 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
mp 455 1523 1523
intro 12757
intro 12758
mp 457 1523 12759
intro 12760
dne 12761
+ 9615 5
= 12763 228
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 8607 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
= 6 251
imp 12774 89
= 3826 228
imp 12776 89
all 12777
imp 12778 89
+ 239 173
= 12780 251
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12779 12785
imp 12786 89
spec 12771 6 1523
imp 9464 89
= 1055 5
imp 12790 89
all 12791
imp 12792 89
imp 12789 12793
imp 3875 12794
spec 215 6 1523
spec 12795 251 12796
mp 5506 12797 1523
mp 12775 12798 1523
mp 12779 1523 12799
+ 256 6
= 12801 173
spec 12782 1 1523
+ 236 173
= 12804 1
s 269
+ 236 17
s 12807
= 12808 198
refl 12806
law 12810
subst 12809 269 17 1523 12811
addS 256 5
law 12813
subst 12805 12806 173 12812 12814
mp 12802 12803 12815
intro 12816
mp 12784 12800 12817
intro 12818
mp 12787 12788 12819
intro 12820
mp 12773 1523 12821
intro 12822
+ 239 0
= 12824 251
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 6408 12829
imp 12830 89
spec 12771 0 1523
spec 450 117 1523
mp 6408 1523 12833
* 251 198
+ 12835 0
= 12836 173
spec 12826 198 1523
* 228 6
+ 12839 0
= 12840 1
+ 256 251
+ 236 228
= 12843 1
+ 64 1
+ 64 173
= 12845 12846
= 1 228
subst 11121 6 251 1523 11350
refl 251
law 12850
subst 12848 251 6 12849 12851
+ 58 6
refl 12853
law 12854
subst 12847 6 251 12852 12855
subst 12844 12801 173 12815 12856
mulS 251 1
law 12858
add0 12835
law 12860
subst 12841 12835 12842 12859 12861
subst 12841 12842 173 12857 12862
mp 12837 12838 12863
intro 12864
mp 12828 12834 12865
intro 12866
mp 12831 12832 12867
intro 12868
mp 12773 1523 12869
intro 12870
mp 12775 12823 12871
intro 12872
dne 12873
mp 12773 1523 12874
intro 12875
gen 12876
mp 454 12762 12877
intro 12878
dne 12879
intro 12880
mp 268 1523 1523
intro 12882
intro 12883
mp 457 1523 12884
intro 12885
dne 12886
mp 268 12881 12887
mp 12756 1523 12888
intro 12889
gen 12890
mp 460 1523 12891
intro 12892
dne 12893
intro 12894
gen 12895
mp 12701 12745 12896
gen 12897
mp 463 12689 12898
intro 12899
imp 102 450
spec 180 0 1523
spec 12901 1 12902
mp 102 12903 3080
gen 12904
mp 451 12900 12905
intro 12906
= 5 0
= 229 3787
imp 12909 89
all 12910
imp 12911 89
+ 3792 132
= 117 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 12912 12918
imp 12919 89
imp 3800 12045
imp 12920 12921
= 174 3749
imp 12923 89
all 12924
imp 12925 89
+ 3754 17
= 132 12927
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12926 12932
imp 12933 89
= 7 3749
imp 12935 89
all 12936
imp 12937 89
+ 3754 5
= 132 12939
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 12938 12944
imp 12945 89
imp 12946 109
imp 12934 12947
all 12948
= 475 319
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 317 12954
imp 12955 89
= 475 331
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 330 12961
imp 12962 89
imp 12963 109
imp 12956 12964
all 12965
all 12966
all 12967
spec 344 5 1523
spec 12968 1 12969
spec 342 0 12970
spec 12949 17 12971
spec 12922 0 12972
mp 431 12973 1523
mp 361 12974 1523
intro 12975
mp 431 1523 1523
intro 12977
intro 12978
mp 433 1523 12979
intro 12980
dne 12981
mp 431 12976 12982
intro 12983
mp 418 1523 1523
intro 12985
intro 12986
mp 433 1523 12987
intro 12988
dne 12989
mp 418 12984 12990
intro 12991
mp 434 1523 1523
intro 12993
intro 12994
mp 436 1523 12995
intro 12996
dne 12997
mp 434 12992 12998
intro 12999
mp 436 1523 4553
intro 13001
dne 13002
mp 361 13000 13003
intro 13004
mp 437 13005 1523
mp 2694 1523 13006
intro 13007
gen 13008
mp 439 1523 13009
intro 13010
dne 13011
mp 12908 1523 13012
intro 13013
gen 13014
mp 442 1523 13015
intro 13016
dne 13017
intro 13018
gen 13019
gen 13020
mp 446 12907 13021
intro 13022
+ 826 17
= 13024 230
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 317 13029
imp 13030 89
+ 6461 117
= 13032 475
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 6267 13037
imp 13038 89
= 7 5618
imp 13040 89
all 13041
imp 13042 89
+ 6461 5
= 13044 475
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13043 13049
imp 13050 89
imp 13051 4183
imp 13039 13052
+ 6473 17
= 13054 366
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 5653 13059
imp 13060 89
= 7 5649
imp 13062 89
all 13063
imp 13064 89
+ 6473 5
= 13066 366
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13065 13071
imp 13072 89
imp 13073 109
imp 13061 13074
all 13075
= 257 481
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 255 13081
imp 13082 89
= 269 481
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 268 13088
imp 13089 89
imp 13090 109
imp 13083 13091
all 13092
all 13093
spec 281 132 1523
spec 13094 283 13095
spec 13076 5 13096
spec 13053 1 13097
+ 5623 5
= 475 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13043 13104
imp 13105 89
imp 13106 13051
+ 6495 5
= 13108 366
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 869 13113
imp 13114 89
imp 878 13115
all 13116
= 481 290
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 288 13122
imp 13123 89
= 299 481
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 288 13129
imp 13130 89
imp 13124 13131
all 13132
all 13133
spec 310 132 1523
spec 13134 117 13135
spec 13117 17 13136
spec 13107 5 13137
mp 326 13138 1523
mp 13031 13098 13139
spec 13107 1 13137
mp 338 13141 1523
mp 12599 13140 13142
intro 13143
intro 13144
gen 13145
gen 13146
gen 13147
gen 13148
gen 13149
mp 345 13023 13150
intro 13151
mp 296 1523 12649
intro 13153
dne 13154
mp 288 1523 13155
spec 13026 1 1523
= 12662 1
subst 13158 290 132 6204 12669
mp 300 13157 13159
intro 13160
mp 13028 1523 13161
intro 13162
gen 13163
mp 293 6194 13164
intro 13165
dne 13166
mp 303 13156 13167
intro 13168
intro 13169
gen 13170
gen 13171
gen 13172
gen 13173
mp 311 13152 13174
intro 13175
imp 241 89
all 13177
= 237 12807
= 2411 2113
= 132 117
imp 13180 13181
= 2091 13
= 230 5
imp 13183 13184
all 13185
spec 46 117 1523
spec 13186 17 13187
spec 13182 236 13188
+ 10076 132
= 13190 1
= 475 1
+ 9615 117
+ 10076 117
= 13193 13194
imp 702 4183
imp 126 13196
spec 219 5 1523
spec 13197 1 13198
= 419 231
imp 13200 89
all 13201
imp 13202 89
= 229 476
imp 13204 89
all 13205
imp 13206 89
+ 547 117
= 13208 475
+ 9615 132
= 13210 475
imp 13211 209
imp 13209 13212
imp 13207 13213
= 3676 1090
imp 13215 89
all 13216
imp 13217 89
+ 1577 132
= 13219 366
* 476 1
+ 13221 230
= 13222 366
imp 13223 209
imp 13220 13224
imp 13218 13225
all 13226
= 4599 1733
imp 13228 89
all 13229
imp 13230 89
+ 1899 230
= 13232 481
* 1090 1
+ 13234 17
= 13235 481
imp 13236 209
imp 13233 13237
imp 13231 13238
all 13239
all 13240
= 229 1926
imp 13242 89
all 13243
imp 13244 89
+ 11765 117
= 13246 530
* 1733 1
+ 13248 17
= 13249 530
imp 13250 209
imp 13247 13251
imp 13245 13252
all 13253
all 13254
all 13255
= 237 1425
= 240 1425
imp 13258 209
imp 13257 13259
imp 235 13260
all 13261
all 13262
all 13263
all 13264
spec 249 230 1523
spec 13265 132 13266
spec 13256 17 13267
spec 13241 117 13268
spec 13227 1 13269
spec 13214 5 13270
mp 13203 13271 1523
mp 241 13272 1523
mp 238 13273 1523
mp 113 13199 13274
= 3676 476
imp 13276 89
all 13277
imp 13278 89
= 13190 475
= 13193 475
imp 13281 702
imp 13280 13282
imp 13279 13283
= 4599 1090
imp 13285 89
all 13286
imp 13287 89
+ 1577 230
= 13289 366
+ 13221 132
= 13291 366
imp 13292 209
imp 13290 13293
imp 13288 13294
all 13295
= 4290 1733
imp 13297 89
all 13298
imp 13299 89
+ 1899 475
= 13301 481
imp 13302 13237
imp 13300 13303
all 13304
all 13305
spec 13256 117 13267
spec 13306 17 13307
spec 13296 5 13308
spec 13284 1 13309
mp 235 13310 1523
mp 238 13311 1523
mp 241 13312 1523
mp 209 13275 13313
subst 1773 5 1 13314 2042
subst 1128 1 5 13315 8748
refl 12807
law 13317
subst 13195 5 1 13316 13318
= 1 13208
refl 240
law 13321
subst 13320 240 230 1523 13322
subst 13192 240 12807 13319 13323
subst 13191 230 12807 13324 1523
mp 13179 13189 13325
mp 11832 1523 13326
intro 13327
gen 13328
mp 13178 1523 13329
intro 13330
dne 13331
mp 37 1523 13332
intro 13333
gen 13334
mp 260 1523 13335
intro 13336
dne 13337
intro 13338
mp 273 1523 1523
intro 13340
intro 13341
mp 275 1523 13342
intro 13343
dne 13344
mp 273 13339 13345
intro 13346
mp 275 1523 12884
intro 13348
dne 13349
mp 268 13347 13350
intro 13351
mp 276 13352 1523
intro 13353
mp 261 1523 1523
intro 13355
intro 13356
mp 263 1523 13357
intro 13358
dne 13359
mp 261 13354 13360
intro 13361
mp 255 1523 1523
intro 13363
intro 13364
mp 263 1523 13365
intro 13366
dne 13367
mp 255 13362 13368
intro 13369
mp 264 13370 1523
intro 13371
intro 13372
gen 13373
gen 13374
gen 13375
gen 13376
mp 282 13176 13377
intro 13378
s 13190
+ 13380 1
= 13381 13190
imp 13382 89
all 13383
imp 13384 89
spec 186 237 1523
+ 13208 1
= 13387 13190
imp 13388 89
all 13389
imp 13390 89
= 13381 13208
imp 13392 89
all 13393
imp 13394 89
+ 12450 230
s 13396
+ 13397 1
* 476 17
+ 13399 132
= 13398 13400
imp 13401 89
all 13402
imp 13403 89
+ 13400 1
= 13405 5
imp 13406 89
all 13407
imp 13408 89
= 13398 5
imp 13410 89
all 13411
imp 13412 89
imp 13409 13413
imp 13404 13414
* 1090 132
+ 13416 475
s 13417
+ 13418 1
= 13419 17
imp 13420 89
all 13421
imp 13422 89
= 13419 5
imp 13424 89
all 13425
imp 13426 89
imp 113 13427
imp 13423 13428
all 13429
s 237
spec 130 13431 1523
spec 13430 240 13432
spec 13415 237 13433
+ 10076 231
+ 13435 1
= 13436 13208
imp 13437 89
all 13438
imp 13439 89
= 13381 13435
imp 13441 89
all 13442
imp 13443 89
+ 12450 476
= 13398 13445
imp 13446 89
all 13447
imp 13448 89
+ 13445 1
= 13450 5
imp 13451 89
all 13452
imp 13453 89
imp 13454 13413
imp 13449 13455
spec 13430 12843 13432
spec 13456 240 13457
+ 10076 228
+ 13459 1
= 13460 13435
imp 13461 89
all 13462
imp 13463 89
= 13381 13459
imp 13465 89
all 13466
imp 13467 89
+ 12450 231
= 13398 13469
imp 13470 89
all 13471
imp 13472 89
+ 13469 1
= 13474 5
imp 13475 89
all 13476
imp 13477 89
imp 13478 13413
imp 13473 13479
+ 236 251
spec 13430 13481 13432
spec 13480 12843 13482
= 13431 13481
= 13380 1
imp 13485 13413
spec 115 13431 1523
spec 13486 13481 13487
= 1 13459
addS 236 117
law 13490
refl 13481
law 13492
subst 13489 13481 13431 13491 13493
mp 13484 13488 13494
mp 13468 13483 13495
+ 10076 1
= 13497 10076
imp 13498 89
all 13499
imp 13500 89
+ 12450 1
= 13502 12450
imp 13503 89
all 13504
imp 13505 89
= 3676 5
imp 13507 89
all 13508
imp 13509 89
+ 12450 5
= 13474 13511
imp 13512 89
all 13513
imp 13514 89
imp 13510 13515
imp 13506 13516
+ 13416 1
= 13518 13416
imp 13519 89
all 13520
imp 13521 89
+ 13416 17
+ 13523 1
+ 13416 5
= 13524 13525
imp 13526 89
all 13527
imp 13528 89
imp 113 13529
imp 13522 13530
all 13531
+ 4404 1
= 13533 117
imp 13534 89
all 13535
imp 13536 89
+ 4404 17
+ 13538 1
= 13539 140
imp 13540 89
all 13541
imp 13542 89
imp 113 13543
imp 13537 13544
all 13545
all 13546
spec 149 236 1523
spec 13547 236 13548
spec 13532 251 13549
spec 13517 228 13550
spec 97 236 1523
mp 13501 13551 13552
mp 235 13553 1523
mp 13464 13496 13554
mp 13444 13458 13555
+ 547 1
= 13557 13208
imp 13558 89
all 13559
imp 13560 89
= 13436 547
imp 13562 89
all 13563
imp 13564 89
= 13450 13399
imp 13566 89
all 13567
imp 13568 89
+ 13399 1
= 13570 5
imp 13571 89
all 13572
imp 13573 89
imp 13574 13454
imp 13569 13575
+ 13416 1090
+ 13577 1
= 13578 17
imp 13579 89
all 13580
imp 13581 89
= 13578 5
imp 13583 89
all 13584
imp 13585 89
imp 113 13586
imp 13582 13587
all 13588
spec 130 12843 1523
spec 13589 239 13590
spec 13576 240 13591
* 231 173
+ 13593 1
= 13594 547
imp 13595 89
all 13596
imp 13597 89
= 13436 13593
imp 13599 89
all 13600
imp 13601 89
* 476 251
= 13450 13603
imp 13604 89
all 13605
imp 13606 89
+ 13603 1
= 13608 5
imp 13609 89
all 13610
imp 13611 89
imp 13612 13454
imp 13607 13613
spec 13589 12839 13590
spec 13614 239 13615
= 12843 12839
= 13435 1
imp 13618 13454
spec 115 12843 1523
spec 13619 12839 13620
= 1 13593
mulS 228 5
law 13623
refl 12839
law 13625
subst 13622 12839 12843 13624 13626
mp 13617 13621 13627
mp 13602 13616 13628
= 13608 1577
imp 13630 89
all 13631
imp 13632 89
imp 3875 13633
imp 12449 13634
= 4290 1090
imp 13636 89
all 13637
imp 13638 89
* 1090 17
+ 13640 1
= 13641 1899
imp 13642 89
all 13643
imp 13644 89
imp 113 13645
imp 13639 13646
all 13647
= 4303 117
imp 13649 89
all 13650
imp 13651 89
* 1733 17
+ 13653 1
= 13654 153
imp 13655 89
all 13656
imp 13657 89
imp 113 13658
imp 13652 13659
all 13660
all 13661
spec 162 228 1523
spec 13662 228 13663
spec 13648 6 13664
spec 13635 1 13665
mp 12445 13666 12488
mp 191 13667 1523
mp 13598 13629 13668
mp 13565 13592 13669
= 240 240
spec 13559 17 1523
mp 13671 13672 13322
intro 13673
mp 13561 13670 13674
mp 13440 13556 13675
mp 13395 13434 13676
= 240 237
= 13208 1
imp 13679 13409
spec 115 240 1523
spec 13680 237 13681
= 1 13190
refl 237
law 13684
subst 13683 237 230 1523 13685
subst 13679 230 237 13686 1523
mp 13678 13682 13687
mp 13391 13677 13688
mp 13385 13386 13689
intro 13690
imp 209 89
spec 226 1 1523
spec 225 5 13693
mp 13692 13694 1523
mp 191 13691 13695
intro 13696
dne 13697
intro 13698
intro 13699
intro 13700
gen 13701
gen 13702
gen 13703
gen 13704
gen 13705
gen 13706
mp 250 13379 13707
intro 13708
imp 1128 89
spec 214 5 8729
mp 209 13711 2975
spec 11251 1 11252
subst 1128 1 5 1523 8748
mp 109 13713 13714
mp 113 1523 13715
intro 13716
mp 13710 13712 13717
intro 13718
gen 13719
gen 13720
mp 227 13709 13721
intro 13722
spec 5561 1 5562
spec 8497 5 13724
spec 4186 1 4187
mp 113 13726 1523
mp 192 13727 1523
mp 191 13725 13728
mp 209 13729 1523
mp 5543 5544 13730
intro 13731
dne 13732
intro 13733
intro 13734
gen 13735
gen 13736
mp 220 13723 13737
intro 13738
mp 197 10986 1523
= 229 117
imp 13741 89
all 13742
imp 13743 89
spec 13742 1 1523
+ 228 5
= 13746 1
= 1 138
refl 140
law 13749
subst 13748 140 17 1523 13750
subst 2700 17 140 13751 2702
= 13746 133
+ 2084 1
+ 2142 5
= 13755 1
+ 2142 1
= 13757 2419
spec 8901 117 8902
spec 13758 1 13759
subst 13756 2145 2402 2417 13760
= 13746 13
refl 419
law 13763
subst 13762 251 2084 7890 13764
subst 13747 13754 2402 13761 13765
subst 13747 2402 2399 2457 13766
subst 13753 198 5 10225 13767
subst 13747 140 17 13752 13768
mp 8492 13745 13769
intro 13770
mp 13744 1523 13771
intro 13772
gen 13773
mp 201 13740 13774
intro 13775
dne 13776
mp 8495 1523 13777
intro 13778
= 117 118
subst 13780 0 1 10992 1569
subst 12045 25 5 1523 13781
mp 37 1523 13782
intro 13783
dne 13784
mp 8495 1523 13785
intro 13786
mp 197 13779 13787
intro 13788
dne 13789
mp 8495 1523 13790
intro 13791
gen 13792
mp 112 1523 13793
intro 13794
dne 13795
intro 13796
intro 13797
gen 13798
gen 13799
mp 216 13739 13800
intro 13801
imp 191 89
= 8 173
imp 13804 89
all 13805
imp 13806 89
imp 13803 13807
all 13808
imp 211 13809
all 13810
imp 102 89
imp 13812 1155
all 13813
ind 211
mp 102 1523 3080
intro 13816
dne 13817
intro 13818
gen 13819
mp 13814 13815 13820
= 25 251
imp 13822 89
all 13823
imp 13824 89
spec 180 1 1523
spec 179 17 13826
imp 11078 747
spec 13828 1 1523
= 229 6
imp 13830 89
all 13831
imp 13832 89
imp 911 13833
spec 180 17 1523
spec 13834 1 13835
mp 126 13836 1523
subst 5558 198 5 10225 13837
mp 8495 1523 13838
intro 13839
mp 710 13829 13840
mp 702 13827 13841
subst 11074 198 5 10225 13842
mp 13825 1523 13843
intro 13844
gen 13845
mp 201 13740 13846
intro 13847
dne 13848
mp 13807 1523 13849
intro 13850
spec 102 6 1523
subst 11003 0 1 10992 13852
mp 13807 1523 13853
intro 13854
mp 197 13851 13855
intro 13856
dne 13857
intro 13858
gen 13859
intro 13860
gen 13861
mp 13811 13821 13862
mp 212 13802 13863
intro 13864
= 198 0
imp 13866 89
= 6 198
imp 13868 89
all 13869
imp 13870 89
imp 13867 13871
imp 203 13872
all 13873
= 0 0
imp 13875 89
= 0 198
imp 13877 89
all 13878
imp 13879 89
imp 13876 13880
ind 203
refl 0
law 13883
mp 13875 1523 13884
intro 13885
dne 13886
intro 13887
mp 13881 13882 13888
= 198 198
spec 13869 1 1523
refl 198
law 13892
mp 13890 13891 13893
intro 13894
intro 13895
intro 13896
gen 13897
mp 13874 13889 13898
mp 204 13865 13899
intro 13900
mp 191 13725 1523
spec 115 1 1523
spec 114 5 13903
subst 1773 5 1 1523 2042
mp 1128 13904 13905
mp 209 13902 13906
mp 5543 5544 13907
intro 13908
intro 13909
gen 13910
gen 13911
mp 195 13901 13912
intro 13913
nz 1
law 13915
+ 5 198
= 13917 1604
+ 1 6
= 13919 2437
= 6 0
imp 13920 13921
+ 1 173
= 13923 13
= 173 5
imp 13924 13925
all 13926
spec 46 198 1523
spec 13927 0 13928
spec 13922 5 13929
+ 17 6
= 13931 1
subst 9449 5 1604 1610 1523
+ 17 2406
= 13934 1
+ 17 346
= 13936 9458
spec 7141 51 7142
spec 13937 1 13938
subst 13935 2464 9446 9456 13939
= 13931 25
refl 13917
law 13942
subst 13941 198 346 2452 13943
subst 13932 2463 9446 13940 13944
subst 13932 9446 7 9483 13945
subst 13932 7 1604 13933 13946
mp 13918 13930 13947
mp 13866 13916 13948
mp 89 1523 13949
intro 13950
gen 13951
mp 184 1523 13952
intro 13953
dne 13954
intro 13955
gen 13956
mp 187 13914 13957
intro 13958
spec 11360 1 1523
+ 251 5
= 13961 198
= 1 140
refl 25
law 13964
subst 13963 25 5 1523 13965
subst 1773 5 25 13966 2042
= 13961 1
+ 51 42
s 25
s 140
= 1 13971
= 13971 1
+ 42 51
+ 5 117
+ 13975 51
= 13976 1
+ 1 2082
spec 2465 17 2467
+ 1 2112
+ 5 2117
= 13981 8
refl 13980
law 13983
subst 13982 2112 2082 2116 13984
+ 13975 1
= 13986 7139
spec 22 17 2478
spec 13987 51 13988
subst 13977 13980 13978 13985 13989
subst 13977 13978 13969 13979 13990
s 42
= 1 13976
+ 42 0
s 13994
+ 13975 0
s 13996
= 13997 198
add0 42
law 13999
refl 13995
law 14001
subst 13998 13994 42 14000 14002
addS 42 0
law 14004
subst 13977 13995 13992 14003 14005
refl 13974
law 14007
subst 13993 13974 13992 14006 14008
= 13971 198
spec 2114 1 2115
refl 13970
law 14012
subst 14010 25 42 14011 14013
subst 13973 13992 13974 14009 14014
subst 13973 13974 13969 13991 14015
subst 13972 13970 13969 14016 14013
+ 2084 5
= 14018 1
+ 51 140
= 14020 346
refl 9458
law 14022
subst 14021 25 42 14011 14023
= 13754 2145
spec 8901 17 8902
spec 14025 1 14026
subst 14019 9458 13969 14024 14027
= 13961 13
refl 174
law 14030
subst 14029 173 2082 2132 14031
subst 13968 9457 13969 14028 14032
subst 13968 13969 13970 14017 14033
subst 13962 25 5 13967 14034
mp 175 13960 14035
intro 14036
mp 11362 1523 14037
intro 14038
gen 14039
mp 112 1523 14040
intro 14041
dne 14042
intro 14043
gen 14044
gen 14045
mp 181 13959 14046
intro 14047
spec 135 1 1523
+ 118 5
= 14050 18
= 2167 118
= 2166 117
imp 14052 14053
= 4976 8
= 4975 5
imp 14055 14056
all 14057
spec 40 118 1523
spec 14058 17 14059
spec 14054 5 14060
+ 2166 17
= 14062 1
+ 1 13975
+ 138 5
= 1 14065
= 14065 1
+ 2077 5
= 14068 1
+ 5 2113
spec 32 117 7157
+ 17 2166
= 14072 25
refl 7139
law 14074
subst 14073 118 2113 2414 14075
+ 2077 1
+ 17 133
= 14077 14078
spec 6799 117 6800
spec 14079 1 14080
subst 14069 7139 14070 14076 14081
subst 14069 14070 14064 14071 14082
= 14065 13
spec 2412 5 2413
refl 164
law 14086
subst 14084 140 13975 14085 14087
subst 14067 13986 14064 14083 14088
subst 14066 164 14064 14089 14087
+ 2113 5
+ 2459 17
= 14092 1
+ 1 140
+ 5 138
= 14095 8
refl 14094
law 14097
subst 14096 140 13975 14085 14098
spec 2477 5 2479
subst 14093 14094 14064 14099 14100
= 14062 42
refl 14050
law 14103
subst 14102 118 2113 2414 14104
subst 14063 14091 14064 14101 14105
subst 14063 14064 164 14090 14106
subst 14063 164 18 1523 14107
mp 14051 14061 14108
mp 119 14049 14109
intro 14110
mp 137 1523 14111
intro 14112
gen 14113
mp 167 1523 14114
intro 14115
dne 14116
intro 14117
gen 14118
gen 14119
gen 14120
mp 172 14048 14121
intro 14122
* 230 117
+ 14124 1
= 14125 151
imp 14126 89
all 14127
imp 14128 89
* 475 132
+ 14130 1
= 14131 14124
imp 14132 89
all 14133
imp 14134 89
+ 7509 2676
+ 14124 14136
= 14137 151
spec 14133 14136 1523
+ 7534 64
+ 14130 14140
= 14141 8013
= 1 6683
refl 831
law 14144
subst 14143 831 132 1523 14145
subst 6201 132 831 14146 6203
* 6683 5
+ 7534 14148
+ 14130 14149
* 6683 1
= 14150 14151
= 1 2166
subst 14153 118 17 1523 2239
subst 2700 17 118 14154 2702
= 14150 1
+ 7509 7643
+ 6723 14157
+ 64 14158
* 831 118
* 6683 2166
= 1 14161
= 14161 1
+ 5 230
* 14164 2113
+ 17 475
* 14166 2459
= 14167 1
+ 64 7509
+ 6723 7643
+ 14169 14170
+ 7533 7534
* 132 475
+ 6742 14173
+ 14172 14174
= 14175 1
+ 7509 14170
+ 64 14177
+ 7534 14174
+ 7533 14179
= 14180 7552
+ 7534 6769
+ 6742 8886
= 14182 14183
spec 9896 6723 9897
spec 14184 7643 14185
refl 14178
law 14187
subst 14181 14177 14158 14186 14188
+ 14172 1
+ 7533 8886
= 14190 14191
spec 7663 7509 7664
spec 14192 14170 14193
subst 14176 14178 14159 14189 14194
* 5 2113
* 230 2113
+ 14196 14197
* 17 2459
* 475 2459
+ 14199 14200
= 14201 1
+ 14169 14197
+ 14172 14200
= 14204 14190
= 14200 1
+ 2684 14124
+ 2929 14130
= 14208 1
+ 6723 14124
+ 6742 14130
= 14211 6769
spec 7363 117 7364
refl 14210
law 14214
subst 14212 14124 7643 14213 14215
+ 1 14130
= 14208 14217
refl 14207
law 14219
subst 14218 2684 6723 7365 14220
subst 14209 14210 14170 14216 14221
spec 3029 1 3030
spec 3114 117 14223
subst 14206 14207 14170 14222 14224
refl 14203
law 14226
subst 14205 14197 14170 14225 14227
+ 1 14200
= 14201 14229
= 14199 1
+ 59 7509
+ 69 7534
= 14233 9733
refl 14232
law 14235
subst 14234 59 64 8946 14236
spec 6909 1 6910
spec 72 117 14238
subst 14231 14232 14169 14237 14239
refl 14198
law 14241
subst 14230 14196 14169 14240 14242
subst 14202 14203 14171 14228 14243
* 14166 1
+ 70 2695
= 14245 14246
* 140 1
+ 676 59
= 14248 14249
all 14250
spec 80 5 1523
spec 14251 230 14252
spec 14247 2113 14253
subst 14168 14198 14171 14244 14254
subst 14168 14171 14159 14195 14255
* 14164 118
* 14166 2166
= 14258 14245
refl 14257
law 14260
subst 14259 118 2113 2414 14261
* 1 2166
= 14161 14263
spec 7002 5 7003
refl 14160
law 14266
subst 14264 831 14164 14265 14267
subst 14163 14257 14165 14262 14268
subst 14163 14165 14159 14256 14269
subst 14162 14160 14159 14270 14267
+ 6723 7509
+ 64 14272
+ 7643 14273
+ 6742 7534
+ 7533 14275
+ 14173 14276
= 14277 1
+ 7643 14272
+ 64 14279
+ 14173 14275
+ 7533 14281
= 14282 7552
= 14281 1
+ 7643 7509
+ 6723 14285
+ 14173 7534
+ 6742 14287
= 14288 6769
+ 14173 1
+ 1 14173
= 14290 14291
spec 15 7643 1523
spec 14292 7509 14293
refl 14286
law 14295
subst 14289 14285 14157 14294 14296
+ 14173 6769
+ 6742 14290
= 14298 14299
* 230 366
+ 14301 8
+ 14301 1
+ 5 14303
= 14302 14304
all 14305
spec 34 7643 1523
spec 14306 6723 14307
spec 14300 7509 14308
subst 14284 14286 14158 14297 14309
refl 14280
law 14311
subst 14283 14279 14158 14310 14312
+ 14173 7552
+ 7533 14290
= 14314 14315
spec 14306 64 14307
spec 14316 14272 14317
subst 14278 14280 14159 14313 14318
* 831 1
+ 7509 14320
+ 7643 14321
+ 14173 14149
= 14323 14290
= 14149 1
+ 64 6723
+ 7509 14326
+ 7533 6742
+ 7534 14328
= 14329 1
+ 7509 6723
+ 64 14331
+ 7534 6742
+ 7533 14333
= 14334 7552
spec 9734 6723 9735
refl 14332
law 14337
subst 14335 14331 14272 14336 14338
+ 7534 7552
= 14340 14191
spec 9896 64 9897
spec 14341 6723 14342
subst 14330 14332 14273 14339 14343
= 14149 8886
= 14148 1
* 14164 1
* 14166 5
= 14348 1
+ 59 2684
+ 69 2929
= 14351 1
+ 64 2684
+ 7533 2929
= 14354 7552
refl 14353
law 14356
subst 14355 2684 6723 7365 14357
= 14351 2996
refl 14350
law 14360
subst 14359 59 64 8946 14361
subst 14352 14353 14326 14358 14362
spec 14247 1 14253
subst 14349 14350 14326 14363 14364
= 14148 64
refl 14320
law 14367
subst 14366 831 14164 14265 14368
subst 14346 14347 14326 14365 14369
refl 14321
law 14371
subst 14345 14320 14326 14370 14372
subst 14325 14327 14273 14344 14373
refl 14322
law 14375
subst 14324 14321 14273 14374 14376
+ 1 14149
= 14150 14378
+ 14124 14321
refl 14380
law 14381
subst 14379 14124 7643 14213 14382
subst 14156 14322 14274 14377 14383
subst 14156 14274 14159 14319 14384
subst 14156 14159 14160 14271 14385
subst 14152 118 17 14155 14386
subst 14142 831 132 14147 14387
mp 14138 14139 14388
intro 14389
mp 14135 1523 14390
intro 14391
gen 14392
mp 121 1523 14393
intro 14394
dne 14395
mp 14129 1523 14396
intro 14397
gen 14398
mp 136 1523 14399
intro 14400
dne 14401
intro 14402
intro 14403
gen 14404
gen 14405
gen 14406
gen 14407
mp 163 14123 14408
intro 14409
+ 1203 1
= 14411 138
imp 14412 89
all 14413
imp 14414 89
+ 1206 1
= 14416 1203
imp 14417 89
all 14418
imp 14419 89
+ 1203 8
= 14421 138
spec 14418 8 1523
+ 1206 18
= 14424 2113
+ 6683 1
= 14424 14426
= 14424 1
+ 5 2139
+ 1 14429
+ 831 118
+ 6683 2166
= 1 14432
= 14432 1
+ 14164 2113
+ 14166 2459
= 14436 1
+ 1 2139
+ 5 14438
spec 32 2139 7157
+ 230 2113
+ 5 14441
+ 475 2459
+ 17 14443
= 14444 25
= 14443 1
+ 1 1203
+ 5 1206
= 14448 8
spec 7002 117 7003
refl 14447
law 14451
subst 14449 1203 2139 14450 14452
+ 366 8
+ 5 2936
= 14454 14455
all 14456
spec 34 230 1523
spec 14457 1 14458
spec 2104 117 14459
subst 14446 14447 14438 14453 14460
refl 14442
law 14462
subst 14445 14441 14438 14461 14463
+ 14166 1
+ 17 2102
= 14465 14466
spec 6799 230 6800
spec 14467 2113 14468
subst 14437 14442 14439 14464 14469
subst 14437 14439 14430 14440 14470
+ 14164 118
+ 14166 2166
= 14473 14465
refl 14472
law 14475
subst 14474 118 2113 2414 14476
+ 1 2166
= 14432 14478
refl 14431
law 14480
subst 14479 831 14164 14265 14481
subst 14434 14472 14435 14477 14482
subst 14434 14435 14430 14471 14483
subst 14433 14431 14430 14484 14481
+ 2139 13
+ 132 475
+ 14487 6850
= 14488 1
+ 1 14164
+ 117 14490
+ 5 14166
+ 132 14492
= 14493 1
+ 117 14164
+ 1 14495
+ 132 14166
+ 5 14497
= 14498 8
+ 132 25
= 14500 14078
spec 2424 5 2425
spec 14501 230 14502
refl 14496
law 14504
subst 14499 14495 14429 14503 14505
spec 2149 14164 7301
subst 14494 14496 14430 14506 14507
+ 230 13
+ 117 14509
+ 475 6850
+ 132 14511
= 14512 133
= 14511 1
+ 1 831
+ 5 6683
= 14516 8
refl 14515
law 14518
subst 14517 831 14164 14265 14519
spec 2104 5 14459
subst 14514 14515 14490 14520 14521
refl 14510
law 14523
subst 14513 14509 14490 14522 14524
+ 14487 1
+ 132 2102
= 14526 14527
= 2729 2421
all 14529
spec 23 117 1523
spec 14530 230 14531
spec 14528 13 14532
subst 14489 14510 14491 14525 14533
subst 14489 14491 14430 14508 14534
+ 2139 8
+ 14487 18
= 14537 14526
refl 14536
law 14539
subst 14538 8 13 7099 14540
+ 1 18
= 14424 14542
refl 14421
law 14544
subst 14543 1203 2139 14450 14545
subst 14428 14536 14486 14541 14546
subst 14428 14486 14430 14535 14547
subst 14428 14430 14431 14485 14548
subst 14427 118 17 14155 14549
subst 14425 831 132 14147 14550
mp 14422 14423 14551
intro 14552
mp 14420 1523 14553
intro 14554
gen 14555
mp 121 1523 14556
intro 14557
dne 14558
mp 14415 1523 14559
intro 14560
gen 14561
mp 136 1523 14562
intro 14563
dne 14564
intro 14565
intro 14566
gen 14567
gen 14568
gen 14569
gen 14570
mp 150 14410 14571
intro 14572
= 2147 17
spec 11274 8 1523
+ 230 18
= 14576 1
= 14576 13
= 1 4975
subst 14579 2166 117 1523 5112
refl 117
law 14581
subst 8685 117 2166 14580 14582
+ 1 2459
+ 4975 5
= 1 14585
= 14585 1
+ 5295 5
= 14588 1
+ 5 2411
spec 32 132 7157
+ 17 831
= 14592 25
spec 2092 1 2093
refl 2148
law 14595
subst 14593 133 2411 14594 14596
+ 5295 1
+ 17 2090
= 14598 14599
spec 6799 132 6800
spec 14600 1 14601
subst 14589 2148 14590 14597 14602
subst 14589 14590 14584 14591 14603
= 14585 13
spec 2092 5 2093
refl 2167
law 14607
subst 14605 2166 2459 14606 14608
subst 14587 2476 14584 14604 14609
subst 14586 2167 14584 14610 14608
+ 132 13
+ 230 6850
= 14613 1
+ 5 4975
= 14615 8
refl 14478
law 14617
subst 14616 2166 2459 14606 14618
spec 2105 1 2106
spec 2423 5 14620
subst 14614 14478 14584 14619 14621
= 14576 2090
refl 2147
law 14624
subst 14623 8 13 7099 14625
subst 14577 14612 14584 14622 14626
subst 14577 14584 2167 14611 14627
subst 14578 2166 117 14583 14628
subst 14577 118 17 14155 14629
mp 14574 14575 14630
intro 14631
mp 11276 1523 14632
intro 14633
gen 14634
mp 121 1523 14635
intro 14636
dne 14637
mp 6349 1523 14638
intro 14639
gen 14640
mp 121 1523 14641
intro 14642
dne 14643
intro 14644
intro 14645
gen 14646
gen 14647
gen 14648
mp 131 14573 14649
intro 14650
= 1604 1
spec 111 0 1523
= 1562 1
subst 14654 5 1 1523 1607
mp 14652 14653 14655
intro 14656
intro 14657
gen 14658
gen 14659
mp 116 14651 14660
intro 14661
= 2431 198
spec 105 51 1523
subst 1126 198 346 2452 13893
subst 2436 346 198 14665 2433
mp 14663 14664 14666
intro 14667
gen 14668
mp 108 14662 14669
intro 14670
spec 100 1 1523
spec 3 1 1523
mp 3 14672 14673
intro 14674
gen 14675
mp 103 14671 14676
intro 14677
= 2437 1
spec 95 0 1523
mp 14679 14680 2442
intro 14681
gen 14682
mp 98 14678 14683
intro 14684
* 1 0
= 14686 0
spec 90 0 1523
mul0 1
law 14689
mp 14687 14688 14690
intro 14691
gen 14692
mp 93 14685 14693
intro 14694
* 69 198
* 5 198
* 17 14697
= 14696 14698
imp 84 14699
all 14700
* 59 0
* 5 14686
= 14702 14703
ind 84
* 69 0
= 14706 1
* 5 0
* 17 0
= 14709 70
= 1 14708
refl 14686
law 14712
subst 14711 14686 0 14690 14713
refl 14708
law 14715
subst 14710 0 14686 14714 14716
= 1 14709
mul0 5
law 14719
subst 14718 14708 0 14720 14716
subst 1422 14708 14703 14717 14721
mul0 59
law 14723
subst 14707 0 14703 14722 14724
mp 14704 14705 14725
* 732 6
= 14727 1
+ 82 69
* 732 5
+ 14730 732
= 14731 1
+ 83 69
+ 10147 732
= 14734 1
+ 59 5
* 17 14736
+ 69 17
* 117 14738
= 14739 676
* 17 6
= 1 14741
mulS 5 1
law 14743
refl 14697
law 14745
subst 14742 14697 14736 14744 14746
refl 14737
law 14748
subst 14740 14736 14697 14747 14749
= 1 14739
+ 69 1
* 117 14752
+ 10147 676
= 14753 14754
spec 7727 59 7728
spec 14755 5 14756
subst 14751 14737 14733 14757 14749
subst 14735 14737 14698 14750 14758
= 14731 9251
refl 14729
law 14761
subst 14760 82 83 1523 14762
subst 14732 14733 14698 14759 14763
mulS 69 1
law 14765
subst 14728 14729 14698 14764 14766
intro 14767
gen 14768
mp 14701 14726 14769
gen 14770
gen 14771
mp 87 14695 14772
intro 14773
* 1163 5
= 14775 1
* 1 18
* 5 1163
= 14778 1
+ 8854 64
+ 7509 7533
= 14781 1
+ 70 64
+ 153 7533
+ 153 1
= 14784 14785
spec 66 1 1523
spec 65 5 14787
refl 14783
law 14789
subst 14786 64 59 14788 14790
+ 1 7533
= 14781 14792
spec 65 17 14787
refl 14780
law 14795
subst 14793 8854 70 14794 14796
subst 14782 14783 77 14791 14797
* 5 118
+ 7509 59
= 14799 14800
spec 73 17 6946
spec 14801 5 14802
subst 14779 14780 77 14798 14803
* 1163 1
* 1 1163
= 14805 14806
spec 66 18 1523
spec 14807 1 14808
subst 14776 14777 77 14804 14809
gen 14810
gen 14811
gen 14812
mp 81 14774 14813
intro 14814
* 17 13917
* 17 198
+ 69 14817
= 14816 14818
imp 72 14819
all 14820
* 5 2437
+ 59 14708
= 14822 14823
ind 72
* 17 1604
= 14826 1
= 69 1
+ 59 0
+ 69 0
= 14830 14752
refl 14829
law 14832
subst 14831 0 14708 14721 14833
= 1 14830
add0 59
law 14836
subst 14835 14829 59 14837 14833
subst 14828 14829 14823 14834 14838
= 14826 70
refl 14822
law 14841
subst 14840 2437 1 2442 14842
subst 14827 59 14823 14839 14843
mp 14824 14825 14844
* 117 13931
= 14846 1
* 17 9
s 18
* 117 14849
= 14850 1
+ 68 17
* 117 18
+ 14853 117
= 14854 1
+ 71 17
+ 732 153
+ 14857 117
= 14858 1
+ 70 17
+ 69 14860
+ 153 117
+ 732 14862
+ 732 1
= 14863 14864
* 117 6
= 1 14866
mulS 17 1
law 14868
refl 14817
law 14870
subst 14867 14817 14860 14869 14871
refl 14861
law 14873
subst 14865 14860 14817 14872 14874
+ 14857 1
+ 732 14785
= 14876 14877
+ 7504 5
+ 14879 1
+ 7504 8
= 14880 14881
all 14882
spec 23 69 1523
spec 14883 70 14884
spec 14878 17 14885
subst 14859 14861 14818 14875 14886
= 14854 2113
refl 14852
law 14889
subst 14888 68 71 1523 14890
subst 14855 14856 14818 14887 14891
mulS 17 8
law 14893
subst 14851 14852 14818 14892 14894
= 14846 676
addS 5 1
law 14897
refl 14816
law 14899
subst 14896 13917 9 14898 14900
subst 14847 14848 14818 14895 14901
intro 14902
gen 14903
mp 14821 14845 14904
gen 14905
gen 14906
mp 75 14815 14907
intro 14908
= 14697 12586
imp 65 14910
all 14911
= 14686 48
ind 65
= 14708 1
* 0 5
= 1 14916
spec 49 1 1523
refl 48
law 14919
subst 14917 48 0 14918 14920
subst 14915 0 48 14921 14690
mp 14913 14914 14922
= 14741 1
= 14738 1
+ 64 5
* 6 17
= 1 14927
spec 62 1 1523
spec 61 5 14929
refl 12586
law 14931
subst 14928 12586 14926 14930 14932
= 14738 42
refl 14736
law 14935
subst 14934 59 64 1523 14936
subst 14925 14926 12586 14933 14937
subst 14924 14736 12586 14938 14744
intro 14939
gen 14940
mp 14912 14923 14941
gen 14942
mp 67 14909 14943
intro 14944
* 6 198
+ 14697 198
= 14946 14947
imp 61 14948
all 14949
+ 14686 0
= 12727 14951
ind 61
= 12731 1
+ 14708 0
= 1 14955
add0 14686
law 14957
refl 14951
law 14959
subst 14956 14951 14686 14958 14960
subst 1422 14686 14951 14961 14714
subst 14954 0 14951 14962 12735
mp 14952 14953 14963
* 173 6
= 14965 1
+ 9698 173
= 14967 1
+ 60 6
+ 69 5
+ 14970 173
= 14971 1
+ 60 5
s 14973
+ 14970 17
s 14975
= 14976 1
+ 14736 1
s 14978
+ 14738 5
s 14980
= 14981 1
+ 14736 198
+ 14738 6
= 14984 13919
refl 14983
law 14986
subst 14985 14736 14697 14747 14987
= 1 14984
addS 14736 1
law 14990
subst 14989 14983 14979 14991 14987
subst 14982 14983 14947 14988 14992
= 14976 198
+ 14970 1
+ 14752 5
= 14995 14996
+ 814 1
+ 14864 5
= 14998 14999
all 15000
spec 29 59 1523
spec 15001 1 15002
spec 14997 5 15003
refl 14974
law 15005
subst 14994 14973 14978 15004 15006
subst 14977 14979 14947 14993 15007
addS 60 5
law 15009
subst 14972 14974 14947 15008 15010
= 14967 13923
subst 15012 58 60 1523 12855
subst 14968 14969 14947 15011 15013
mulS 6 1
law 15015
subst 14966 12853 14947 15014 15016
intro 15017
gen 15018
mp 14950 14964 15019
gen 15020
mp 63 14945 15021
intro 15022
* 51 198
= 15024 198
imp 56 15025
all 15026
= 11513 0
ind 56
mp 15028 15029 11593
* 51 6
= 15031 1
+ 55 51
+ 347 51
= 15034 1
+ 55 0
s 15036
+ 347 0
s 15038
= 15039 1
s 55
= 348 198
refl 15041
law 15043
subst 15042 55 1 1523 15044
= 15039 198
add0 55
law 15047
refl 15037
law 15049
subst 15046 15036 55 15048 15050
subst 15040 15041 198 15045 15051
addS 55 0
law 15053
subst 15035 15037 198 15052 15054
mulS 51 1
law 15056
subst 15032 15033 198 15055 15057
intro 15058
gen 15059
mp 15027 15030 15060
mp 57 15023 15061
intro 15062
= 6892 1
+ 14686 1
+ 14708 5
= 15066 1
= 15066 13
refl 15065
law 15069
subst 15068 14686 0 14690 15070
subst 15067 2 1 14673 15071
mulS 1 0
law 15073
subst 15064 15065 1 15072 15074
gen 15075
mp 54 15063 15076
intro 15077
* 0 198
= 15079 0
imp 49 15080
all 15081
* 0 0
= 15083 0
ind 49
mul0 0
law 15086
mp 15084 15085 15087
* 0 6
= 15089 1
+ 48 0
+ 14916 0
= 15092 1
add0 48
law 15094
subst 15093 48 0 1523 15095
mulS 0 1
law 15097
subst 15090 15091 0 15096 15098
intro 15099
gen 15100
mp 15082 15088 15101
mp 50 15078 15102
intro 15103
= 118 25
imp 15105 11832
= 133 8
= 132 5
imp 15107 15108
all 15109
spec 40 17 1523
spec 15110 5 15111
spec 15106 1 15112
= 140 1
= 13975 1
spec 14 5 2432
subst 15115 13 8 15116 1523
subst 15114 42 8 15117 14011
mp 36 15113 15118
intro 15119
gen 15120
gen 15121
gen 15122
mp 47 15104 15123
intro 15124
+ 17 198
= 15126 13917
imp 15127 37
imp 38 15128
all 15129
= 1604 2437
imp 15131 109
ind 38
subst 14654 2437 1 2442 1523
subst 4183 1604 1 15134 1610
intro 15135
mp 15132 15133 15136
= 13970 9
inj 25 8
law 15139
+ 117 6
= 15141 1
subst 15142 13917 9 14898 1523
= 1 15141
addS 17 1
law 15145
refl 15126
law 15147
subst 15144 15126 13970 15146 15148
subst 13973 15126 9 15143 15149
mp 15138 15140 15150
mp 36 1523 15151
intro 15152
intro 15153
gen 15154
mp 15130 15137 15155
gen 15156
gen 15157
mp 41 15125 15158
intro 15159
+ 117 18
= 15161 1
+ 1163 5
= 15163 1
+ 6850 1
+ 2783 1
= 15166 7579
spec 6799 17 6800
spec 15167 1 15168
= 15163 13
spec 2114 5 2115
refl 19
law 15172
subst 15170 18 6850 15171 15173
subst 15164 15165 31 15169 15174
= 1 15163
+ 1163 1
= 15177 7578
spec 2169 5 2170
spec 15178 1 15179
subst 15176 19 20 15180 15173
subst 15162 19 31 15175 15181
gen 15182
gen 15183
gen 15184
mp 35 15160 15185
intro 15186
+ 17 13
+ 140 17
= 1 15189
spec 2169 1 2170
spec 6798 5 15191
refl 26
law 15193
subst 15190 26 15188 15192 15194
= 15161 118
refl 20
law 15197
subst 15196 8 13 7099 15198
subst 15162 15188 26 15195 15199
subst 15164 20 26 15200 15180
gen 15201
gen 15202
gen 15203
mp 30 15187 15204
intro 15205
+ 18 198
+ 17 13917
= 15207 15208
imp 21 15209
all 15210
+ 8 0
+ 5 2437
= 15212 15213
ind 21
+ 18 0
= 15216 1
= 18 25
= 1 1604
refl 2437
law 15220
subst 15219 2437 1 2442 15221
refl 8
law 15223
subst 15218 1 2437 15222 15224
add0 8
law 15226
subst 15217 8 15213 15225 15227
mp 15214 15215 15228
+ 1163 6
= 15230 1
s 19
s 15163
= 15233 1
s 20
s 15161
= 15236 1
+ 17 9
+ 117 14849
= 15239 118
= 1 13931
subst 15241 13917 9 14898 13943
refl 15238
law 15243
subst 15240 9 13917 15242 15244
= 1 15239
addS 17 8
law 15247
subst 15246 15238 15235 15248 15244
subst 15237 15238 15208 15245 15249
= 15233 198
refl 15232
law 15252
subst 15251 19 20 1523 15253
subst 15234 15235 15208 15250 15254
addS 18 1
law 15256
subst 15231 15232 15208 15255 15257
intro 15258
gen 15259
mp 15211 15229 15260
gen 15261
gen 15262
mp 24 15206 15263
intro 15264
= 13917 9441
imp 14 15266
all 15267
= 2437 2
ind 14
= 1 2719
refl 2
law 15272
subst 15271 2 1 14673 15273
subst 14652 1 2 15274 2442
mp 15269 15270 15275
= 14849 1
s 13
= 1 9444
spec 11 1 1523
spec 10 5 15280
subst 15279 9441 15278 15281 9489
= 14849 198
refl 9
law 15284
subst 15283 8 13 1523 15285
subst 15277 15278 9441 15282 15286
subst 13932 9 9441 15287 14898
intro 15288
gen 15289
mp 15268 15276 15290
gen 15291
mp 16 15265 15292
intro 15293
+ 6 198
s 13917
= 15295 15296
imp 10 15297
all 15298
+ 198 0
= 15300 2438
ind 10
+ 6 0
= 15303 1
subst 13868 1 2437 15222 13893
add0 198
law 15306
subst 15304 198 2438 15305 15307
mp 15301 15302 15308
+ 173 6
= 15310 1
s 7
s 9447
= 15313 1
s 9
s 14849
= 15316 198
refl 15315
law 15318
subst 15317 9 13917 15242 15319
= 15313 198
refl 15312
law 15322
subst 15321 7 9 1523 15323
subst 15314 15315 15296 15320 15324
addS 6 1
law 15326
subst 15311 15312 15296 15325 15327
intro 15328
gen 15329
mp 15299 15309 15330
gen 15331
mp 12 15294 15332
intro 15333
+ 0 198
= 15335 198
imp 3 15336
all 15337
= 11610 0
ind 3
mp 15339 15340 11612
+ 0 6
= 15342 1
s 2
s 2719
= 15345 198
refl 15344
law 15347
subst 15346 2 1 1523 15348
addS 0 1
law 15350
subst 15343 15344 198 15349 15351
intro 15352
gen 15353
mp 15338 15341 15354
mp 4 15334 15355"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 7 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n1 + n3)) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + (n1 + n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n1 + n3)) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + (n1 + n3))))))))))))))) :=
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
