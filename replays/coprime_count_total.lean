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
imp 131 8
all 132
imp 133 8
all 134
all 135"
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
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
= 169 0
imp 232 89
all 233
imp 234 89
* 168 112
s 236
= 7 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 5
= 127 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
v n6
= 59 251
imp 252 89
all 253
imp 254 89
= 59 112
imp 256 89
all 257
imp 258 89
= 1 51
imp 259 260
imp 255 261
all 262
s 6
+ 264 1
s 168
* 266 112
s 267
= 265 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 6
= 127 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
imp 263 281
imp 263 89
= 7 268
imp 284 89
all 285
imp 286 89
+ 273 5
= 127 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 287 293
imp 294 89
imp 283 295
imp 296 89
imp 282 297
imp 298 89
imp 250 299
imp 235 300
all 301
all 302
imp 231 89
imp 303 304
imp 305 89
imp 306 89
imp 231 307
imp 308 89
imp 309 89
all 310
imp 311 89
imp 312 89
all 313
imp 314 89
all 315
= 216 6
imp 317 89
all 318
imp 319 89
all 320
= 216 17
imp 322 89
all 323
imp 324 89
= 216 5
imp 326 89
all 327
imp 328 89
= 216 69
imp 330 89
all 331
imp 332 89
imp 329 333
imp 325 334
all 335
all 336
* 112 1
= 338 17
imp 339 89
all 340
imp 341 89
= 338 69
imp 343 89
all 344
imp 345 89
imp 342 346
all 347
all 348
all 349
imp 173 108
all 351
all 352
= 25 69
imp 354 89
all 355
imp 356 89
imp 329 357
all 358
all 359
= 8 112
imp 361 89
all 362
imp 363 89
= 59 17
imp 365 89
all 366
imp 367 89
imp 364 368
imp 329 369
all 370
imp 121 89
imp 371 372
imp 373 89
imp 374 89
imp 329 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
s 112
= 7 383
imp 384 89
all 385
imp 386 89
* 383 1
+ 388 5
= 389 17
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
* 237 1
+ 402 5
= 403 127
imp 404 89
all 405
imp 406 89
imp 407 89
imp 241 408
imp 409 89
imp 410 250
all 411
all 412
all 413
all 414
imp 250 89
all 416
imp 417 89
all 418
all 419
all 420
imp 329 197
all 422
* 5 5
* 5 424
s 425
= 58 426
imp 427 89
all 428
imp 429 89
imp 329 430
all 431
* 112 17
* 433 59
* 148 70
= 434 435
all 436
all 437
all 438
all 439
= 216 127
imp 441 89
all 442
imp 443 89
= 8 127
imp 445 89
all 446
imp 447 89
v n5
= 59 449
imp 450 89
all 451
imp 452 89
imp 448 453
imp 329 454
all 455
= 25 112
imp 457 89
all 458
imp 459 89
= 7 17
imp 461 89
all 462
imp 463 89
* 168 449
s 465
* 466 5
* 383 449
s 468
* 469 1
s 470
= 467 471
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 464 478
imp 460 479
imp 456 480
imp 444 481
all 482
all 483
all 484
all 485
s 70
* 5 487
+ 488 1
* 17 489
s 490
s 69
* 492 487
= 491 493
all 494
all 495
all 496
imp 204 259
imp 329 498
all 499
= 7 112
imp 501 89
all 502
imp 503 89
* 6 127
s 505
* 506 1
* 383 127
s 508
* 509 17
s 510
= 507 511
imp 512 89
all 513
imp 514 89
imp 504 515
all 516
imp 517 89
all 518
imp 519 89
imp 500 520
imp 325 521
all 522
all 523
s 388
+ 433 5
* 525 526
+ 17 527
* 1 526
+ 529 17
* 530 383
+ 531 5
= 528 532
all 533
all 534
all 535
all 536
= 169 509
imp 538 89
all 539
imp 540 89
* 1 509
+ 542 17
= 449 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
* 509 1
= 551 5
imp 552 89
all 553
imp 554 89
+ 449 5
= 556 543
imp 557 89
all 558
imp 559 89
imp 560 89
imp 541 561
imp 562 89
imp 555 563
imp 550 564
all 565
all 566
all 567
all 568
all 569
= 216 112
imp 571 89
all 572
imp 573 89
= 59 127
imp 575 89
all 576
imp 577 89
imp 364 578
imp 329 579
all 580
= 5 543
imp 582 89
all 583
imp 584 89
imp 585 89
imp 541 586
imp 587 89
= 169 449
imp 589 89
all 590
imp 591 89
* 168 251
s 593
= 7 594
imp 595 89
all 596
imp 597 89
v n7
* 1 594
+ 600 5
= 599 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 598 606
imp 607 89
= 112 601
imp 609 89
all 610
imp 611 89
imp 612 89
imp 598 613
imp 614 89
imp 608 615
imp 592 616
all 617
all 618
imp 619 89
imp 588 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 364 625
imp 581 626
imp 574 627
all 628
all 629
all 630
all 631
imp 250 448
all 633
all 634
all 635
all 636
imp 200 464
all 638
all 639
s 127
+ 641 1
s 449
= 642 643
imp 644 89
all 645
imp 646 89
* 641 5
+ 648 112
= 649 449
* 641 1
+ 651 17
= 652 449
imp 653 204
imp 650 654
imp 647 655
all 656
all 657
all 658
all 659
all 660
all 661
= 169 383
imp 663 89
all 664
imp 665 89
+ 388 17
= 667 127
imp 668 89
all 669
imp 670 89
imp 671 89
imp 666 672
imp 673 89
= 389 127
imp 675 89
all 676
imp 677 89
imp 678 89
imp 387 679
imp 680 89
imp 681 104
imp 674 682
all 683
all 684
all 685
all 686
imp 250 410
all 688
all 689
all 690
all 691
= 7 509
imp 693 89
all 694
imp 695 89
+ 542 5
= 449 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
imp 704 104
imp 550 705
all 706
all 707
all 708
all 709
all 710
= 128 5
imp 712 89
all 713
imp 714 89
* 168 127
s 716
= 7 717
imp 718 89
all 719
imp 720 89
* 1 717
+ 722 5
= 112 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
imp 608 730
imp 592 731
all 732
all 733
imp 734 89
all 735
imp 736 89
imp 715 737
imp 371 738
imp 329 739
all 740
all 741
all 742
all 743
+ 383 1
s 648
= 745 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 112
= 17 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 169 251
imp 760 89
all 761
imp 762 89
* 168 599
s 764
= 7 765
imp 766 89
all 767
imp 768 89
v n8
* 1 765
+ 771 5
= 770 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 769 777
imp 778 89
imp 779 250
imp 763 780
all 781
all 782
imp 783 89
imp 759 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
all 792
all 793
all 794
all 795
* 168 770
s 797
= 7 798
imp 799 89
all 800
imp 801 89
v n9
* 1 798
+ 804 5
= 803 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 802 810
imp 811 89
imp 812 608
imp 592 813
all 814
all 815
= 169 112
imp 817 89
all 818
imp 819 89
= 449 723
imp 821 89
all 822
imp 823 89
imp 824 89
imp 721 825
imp 826 89
imp 827 608
imp 820 828
imp 816 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
= 59 770
imp 838 89
all 839
imp 840 89
imp 841 261
all 842
imp 843 281
imp 843 89
imp 845 295
imp 846 89
imp 844 847
imp 848 89
imp 250 849
imp 763 850
all 851
all 852
imp 759 89
imp 853 854
imp 855 89
imp 856 89
imp 231 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 578 261
all 866
imp 867 89
s 251
= 169 869
imp 870 89
all 871
imp 872 89
imp 873 850
all 874
all 875
s 641
* 877 5
s 878
= 745 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 112
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 876 893
imp 894 89
imp 895 89
imp 231 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 868 904
imp 865 905
all 906
all 907
all 908
s 383
+ 910 1
= 911 879
imp 912 89
all 913
imp 914 89
+ 884 383
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 876 924
imp 925 89
imp 926 89
imp 231 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 867 935
imp 865 936
all 937
all 938
all 939
imp 865 89
all 941
imp 942 89
imp 904 89
all 944
imp 945 89
imp 943 946
all 947
= 59 599
imp 949 89
all 950
imp 951 89
imp 952 261
all 953
imp 954 281
imp 954 89
imp 956 295
imp 957 89
imp 955 958
imp 959 89
imp 250 960
imp 235 961
all 962
all 963
= 745 218
imp 965 89
all 966
imp 967 89
+ 223 112
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 968 974
imp 975 89
imp 976 89
imp 964 977
imp 978 89
imp 979 89
imp 231 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
ind 943
hyp
spec 989 0 993
spec 315 1 993
mp 315 994 995
intro 996
mp 991 992 997
s 599
= 169 999
imp 1000 89
all 1001
imp 1002 89
= 59 803
imp 1004 89
all 1005
imp 1006 89
imp 1007 261
all 1008
imp 1009 281
imp 1009 89
imp 1011 295
imp 1012 89
imp 1010 1013
imp 1014 89
imp 250 1015
imp 1003 1016
all 1017
all 1018
s 643
* 1020 5
s 1021
= 745 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 112
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1019 1036
imp 1037 89
imp 1038 89
imp 231 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
spec 1048 1 993
= 169 599
imp 1052 89
all 1053
imp 1054 89
imp 1055 1016
all 1056
all 1057
* 643 5
s 1059
= 745 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 231 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 578 260
imp 453 1086
all 1087
imp 1088 89
imp 1089 1047
imp 1085 1090
v n10
= 59 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 261
all 1097
imp 1098 281
imp 1098 89
imp 1100 295
imp 1101 89
imp 1099 1102
imp 1103 89
imp 250 1104
imp 763 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 231 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 873 1105
all 1120
all 1121
imp 1122 893
imp 1123 89
imp 1124 89
imp 231 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 283 1133
imp 1119 1134
all 1135
spec 908 17 993
spec 1136 5 1137
spec 1091 1 1138
mp 865 1139 993
mp 868 1140 993
mp 904 1051 1141
intro 1142
mp 1050 993 1143
intro 1144
spec 1048 193 993
= 911 1022
imp 1147 89
all 1148
imp 1149 89
+ 1027 383
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
imp 1158 89
imp 1019 1159
imp 1160 89
imp 1161 89
imp 231 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1088 1170
imp 1085 1171
imp 1122 924
imp 1173 89
imp 1174 89
imp 231 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 263 1183
imp 1119 1184
all 1185
spec 939 17 993
spec 1186 5 1187
spec 1172 1 1188
mp 865 1189 993
mp 867 1190 993
mp 935 1146 1191
intro 1192
mp 1050 993 1193
intro 1194
mp 868 1145 1195
intro 1196
dne 1197
mp 1050 993 1198
intro 1199
gen 1200
mp 942 993 1201
intro 1202
dne 1203
intro 1204
gen 1205
mp 948 998 1206
gen 1207
intro 1208
+ 877 1
= 1210 1022
imp 1211 89
all 1212
imp 1213 89
+ 1027 641
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 1222 89
imp 1019 1223
imp 1224 89
imp 1225 89
imp 231 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
s 770
= 169 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 1105
all 1240
all 1241
+ 1020 1
s 869
* 1244 5
s 1245
= 1243 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 643
= 17 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 89
imp 1242 1260
imp 1261 89
imp 1262 89
imp 231 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
= 7 466
imp 1272 89
all 1273
imp 1274 89
* 1 466
+ 1276 5
= 251 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1284 250
imp 1239 1285
all 1286
all 1287
imp 1288 89
imp 1259 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
s 999
* 1297 5
s 1298
= 745 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 112
= 17 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
s 803
= 169 1313
imp 1314 89
all 1315
imp 1316 89
imp 608 250
imp 1317 1318
all 1319
all 1320
imp 1321 89
imp 1312 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
= 803 772
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 769 1335
imp 1336 89
imp 1337 250
imp 763 1338
all 1339
all 1340
imp 1341 89
imp 759 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
all 1350
all 1351
spec 795 5 993
spec 1352 1 1353
spec 793 383 1354
spec 1330 168 1355
v n11
= 59 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 261
all 1362
imp 1363 281
imp 1363 89
imp 1365 295
imp 1366 89
imp 1364 1367
imp 1368 89
imp 250 1369
imp 1317 1370
all 1371
all 1372
+ 1244 1
= 1374 1299
imp 1375 89
all 1376
imp 1377 89
+ 1304 869
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1378 1384
imp 1385 89
imp 1386 89
imp 1373 1387
imp 1388 89
imp 1389 89
imp 231 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
s 1092
= 169 1399
imp 1400 89
all 1401
imp 1402 89
v n12
= 59 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 261
all 1409
imp 1410 281
imp 1410 89
imp 1412 295
imp 1413 89
imp 1411 1414
imp 1415 89
imp 250 1416
imp 1403 1417
all 1418
all 1419
+ 1297 1
s 1235
* 1422 5
s 1423
= 1421 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 999
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
imp 1420 1438
imp 1439 89
imp 1440 89
imp 231 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 952 260
imp 841 1450
all 1451
imp 1452 1259
imp 1452 89
+ 643 1
= 1455 1246
imp 1456 89
all 1457
imp 1458 89
+ 1251 449
= 17 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 1454 1467
imp 1468 89
imp 1453 1469
imp 1470 89
= 112 224
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 222 1476
imp 1477 89
= 449 243
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 241 1483
imp 1484 89
= 449 274
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 272 1490
imp 1491 89
imp 1363 1492
= 449 288
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 287 1498
imp 1499 89
imp 1365 1500
imp 1501 89
imp 1493 1502
imp 1503 89
imp 1485 1504
imp 1317 1505
all 1506
all 1507
= 112 1379
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1378 1513
imp 1514 89
imp 1515 89
imp 1508 1516
imp 1517 89
imp 1518 89
imp 1478 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
spec 1447 5 993
spec 1522 1 993
* 51 112
s 1527
= 216 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 0
= 127 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
= 216 869
imp 1542 89
all 1543
imp 1544 89
= 216 999
imp 1546 89
all 1547
imp 1548 89
* 51 127
s 1550
= 7 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 5
= 449 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
* 51 17
s 1565
= 7 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 5
= 112 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1564 1579
imp 1549 1580
spec 1287 0 993
spec 1581 0 1582
spec 320 449 993
mp 1545 1583 1584
mp 1541 1585 993
mp 231 993 1586
= 5 599
imp 1588 89
= 169 770
imp 1590 89
all 1591
imp 1592 89
* 266 449
s 1594
= 265 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 6
= 251 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
+ 266 1
= 1609 1235
imp 1610 89
all 1611
imp 1612 89
= 911 1313
imp 1614 89
all 1615
imp 1616 89
* 910 251
s 1618
= 7 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 5
= 599 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
* 910 127
s 1633
= 7 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 5
= 449 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
imp 1632 1647
imp 1617 1648
imp 779 1284
imp 1403 1650
all 1651
spec 1652 6 993
spec 1649 193 1653
= 745 5
imp 1655 89
all 1656
imp 1657 89
= 911 6
imp 1659 89
all 1660
imp 1661 89
imp 1658 1662
spec 175 6 993
spec 1663 599 1664
mp 1593 1665 993
mp 1613 1654 1666
imp 1098 1608
= 7 1595
imp 1669 89
all 1670
imp 1671 89
+ 1600 5
= 251 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
imp 1100 1680
imp 1681 89
imp 1668 1682
= 745 803
imp 1684 89
all 1685
imp 1686 89
* 383 251
s 1688
= 7 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 5
= 599 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1361 1086
all 1703
= 265 1619
imp 1705 89
all 1706
imp 1707 89
+ 1624 6
= 599 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1708 1714
imp 1715 89
imp 1704 1716
imp 1704 89
imp 1718 1632
imp 1719 89
imp 1717 1720
imp 1721 89
imp 1702 1722
imp 1687 1723
= 169 1092
imp 1725 89
all 1726
imp 1727 89
* 266 599
s 1729
= 265 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 6
= 770 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1410 1743
= 7 1730
imp 1745 89
all 1746
imp 1747 89
+ 1735 5
= 770 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 1412 1756
imp 1757 89
imp 1744 1758
imp 1759 89
imp 779 1760
imp 1728 1761
all 1762
spec 1763 5 993
spec 1724 1 1764
mp 1593 1765 993
all 1652
s 1357
= 169 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 813
all 1773
all 1774
= 745 1313
imp 1776 89
all 1777
imp 1778 89
imp 704 1702
imp 1779 1780
imp 1775 1781
s 1404
= 169 1783
imp 1784 89
all 1785
imp 1786 89
* 168 803
s 1788
= 7 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 5
= 1092 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 779
imp 1787 1803
all 1804
all 1805
imp 1284 779
imp 1403 1807
imp 1806 1808
all 1809
* 168 1092
s 1811
= 7 1812
imp 1813 89
all 1814
imp 1815 89
* 1 1812
+ 1817 5
= 1357 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1816 1823
imp 1824 89
imp 1825 812
imp 592 1826
all 1827
all 1828
imp 608 812
imp 820 1830
imp 1829 1831
all 1832
all 1833
* 168 1357
s 1835
= 7 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 5
= 1404 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
= 1092 601
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 598 1854
imp 1855 89
imp 1849 1856
imp 592 1857
all 1858
all 1859
= 770 723
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 721 1865
imp 1866 89
imp 1867 1802
imp 820 1868
imp 1860 1869
all 1870
all 1871
all 1872
* 168 1404
s 1874
= 7 1875
imp 1876 89
all 1877
imp 1878 89
v n13
* 1 1875
+ 1881 5
= 1880 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1879 1887
imp 1888 89
imp 1889 608
imp 592 1890
all 1891
all 1892
imp 827 1825
imp 820 1894
imp 1893 1895
all 1896
all 1897
all 1898
all 1899
v n14
= 1901 805
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 802 1906
imp 1907 89
imp 1908 608
imp 592 1909
all 1910
all 1911
= 1404 601
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 598 1917
imp 1918 89
imp 827 1919
imp 820 1920
imp 1912 1921
all 1922
all 1923
all 1924
all 1925
all 1926
spec 836 449 993
spec 1927 127 1928
spec 1900 112 1929
spec 1873 17 1930
spec 1834 999 1931
spec 1810 5 1932
spec 1782 1 1933
mp 1767 1934 993
mp 1239 1935 993
mp 250 1936 993
mp 1284 1766 1937
mp 1668 993 993
intro 1939
intro 1940
mp 1683 1938 1941
intro 1942
dne 1943
mp 1098 1944 993
mp 1608 1667 1945
intro 1946
mp 1099 993 1947
spec 1649 1 1653
mp 1613 1949 1666
mp 1681 993 993
intro 1951
intro 1952
mp 1683 1938 1953
intro 1954
dne 1955
mp 1100 1956 993
mp 1680 1950 1957
intro 1958
mp 1101 1948 1959
intro 1960
intro 1961
= 25 770
imp 1963 89
all 1964
imp 1965 89
= 17 1
imp 1967 89
imp 1968 1658
imp 121 1969
spec 210 5 993
spec 1970 599 1971
= 745 6
imp 1973 89
all 1974
imp 1975 89
imp 1976 121
spec 352 5 993
spec 1977 599 1978
mp 1239 1979 993
mp 1966 1972 1980
mp 1589 1981 993
mp 1593 1962 1982
mp 1104 993 1983
intro 1984
imp 368 260
imp 1361 1986
all 1987
* 264 127
s 1989
= 1609 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 168
= 449 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 1988 2003
imp 1988 89
= 169 1990
imp 2006 89
all 2007
imp 2008 89
+ 1995 17
= 449 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 2005 2017
imp 2018 89
imp 2004 2019
imp 2020 89
= 1 17
refl 5
law 2023
subst 2022 5 599 993 2024
imp 1096 260
imp 1361 2026
all 2027
s 1313
* 2029 127
s 2030
= 265 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 6
= 449 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
imp 2028 2044
imp 2028 89
= 7 2031
imp 2047 89
all 2048
imp 2049 89
+ 2036 5
= 449 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 2046 2058
imp 2059 89
imp 2045 2060
imp 2061 89
* 1235 112
s 2063
= 7 2064
imp 2065 89
all 2066
imp 2067 89
* 1 2064
+ 2069 5
= 127 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2068 2075
imp 2076 89
+ 999 1
= 2078 2064
imp 2079 89
all 2080
imp 2081 89
+ 2069 599
= 127 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
+ 1235 1
* 1313 127
s 2092
= 2091 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 770
= 449 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
= 7 2093
imp 2107 89
all 2108
imp 2109 89
+ 2098 5
= 449 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2110 2116
imp 2117 89
= 599 1
imp 2118 2119
imp 2106 2120
* 1399 449
s 2122
= 169 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 17
= 251 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
= 7 2123
imp 2137 89
all 2138
imp 2139 89
+ 2128 5
= 251 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
imp 2148 104
imp 2136 2149
all 2150
= 169 1689
imp 2152 89
all 2153
imp 2154 89
+ 1694 17
= 599 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 1702 104
imp 2163 2164
all 2165
all 2166
= 770 543
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 541 2172
imp 2173 89
= 770 697
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 696 2179
imp 2180 89
imp 2181 104
imp 2174 2182
all 2183
all 2184
all 2185
spec 710 112 993
spec 2186 17 2187
spec 2167 599 2188
spec 2151 251 2189
spec 2121 1 2190
* 1235 449
s 2192
= 2078 2193
imp 2194 89
all 2195
imp 2196 89
* 1 2193
+ 2198 599
= 251 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2197 2204
imp 2205 89
= 2091 1235
imp 2207 89
all 2208
imp 2209 89
+ 1313 1
= 2211 1313
imp 2212 89
all 2213
imp 2214 89
* 1313 251
s 2216
= 7 2217
imp 2218 89
all 2219
imp 2220 89
* 1 2217
+ 2222 5
= 599 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2221 2228
imp 2229 89
imp 2230 2118
imp 2215 2231
spec 1652 599 993
spec 2232 251 2233
spec 92 999 993
mp 2210 2234 2235
mp 2206 2236 993
mp 2090 2191 2237
= 169 506
imp 2239 89
all 2240
imp 2241 89
* 1 506
+ 2243 17
= 449 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
subst 2251 5 599 993 993
mp 2077 2238 2252
subst 2062 251 1 2253 993
subst 2021 599 5 2025 2254
mp 1104 993 2255
intro 2256
mp 1589 1985 2257
intro 2258
dne 2259
intro 2260
intro 2261
gen 2262
gen 2263
mp 1242 993 2264
mp 1259 2265 993
intro 2266
mp 1262 1587 2267
intro 2268
mp 1265 1526 2269
intro 2270
mp 1524 1525 2271
intro 2272
intro 2273
intro 993
mp 1453 993 2275
mp 1452 993 993
intro 2277
dne 2278
intro 2279
mp 1468 2276 2280
intro 2281
mp 1471 2274 2282
intro 2283
mp 1288 993 993
intro 2285
intro 2286
mp 1290 993 2287
intro 2288
dne 2289
mp 1288 2284 2290
intro 2291
mp 1259 993 993
intro 2293
intro 2294
mp 1290 993 2295
intro 2296
dne 2297
mp 1259 2292 2298
intro 2299
mp 1291 2300 993
mp 1449 993 2301
intro 2302
gen 2303
mp 1293 993 2304
intro 2305
dne 2306
mp 1398 993 2307
intro 2308
gen 2309
mp 1296 1356 2310
intro 2311
dne 2312
intro 2313
mp 759 993 993
intro 2315
intro 2316
mp 855 993 2317
intro 2318
dne 2319
mp 759 2314 2320
intro 2321
mp 853 993 993
intro 2323
intro 2324
mp 855 993 2325
intro 2326
dne 2327
mp 853 2322 2328
intro 2329
mp 856 993 993
intro 2331
intro 2332
mp 858 993 2333
intro 2334
dne 2335
mp 856 2330 2336
intro 2337
mp 231 993 993
intro 2339
intro 2340
mp 858 993 2341
intro 2342
dne 2343
mp 231 2338 2344
intro 2345
mp 859 2346 993
mp 1271 993 2347
intro 2348
gen 2349
mp 861 993 2350
intro 2351
dne 2352
mp 1234 993 2353
intro 2354
gen 2355
mp 864 993 2356
intro 2357
dne 2358
intro 2359
intro 2360
gen 2361
gen 2362
gen 2363
mp 940 1209 2364
intro 2365
= 642 1022
imp 2367 89
all 2368
imp 2369 89
+ 1027 127
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 2378 89
imp 1019 2379
imp 2380 89
imp 2381 89
imp 231 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 1467 89
imp 1242 2391
imp 2392 89
imp 2393 89
imp 231 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 1467 1289
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
spec 1330 17 1355
+ 869 1
= 2411 1299
imp 2412 89
all 2413
imp 2414 89
+ 1304 251
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 89
imp 1373 2424
imp 2425 89
imp 2426 89
imp 231 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 2078 1424
imp 2436 89
all 2437
imp 2438 89
+ 1429 599
= 17 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
imp 2439 2445
imp 2446 89
imp 2447 89
imp 1420 2448
imp 2449 89
imp 2450 89
imp 231 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
= 112 2416
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2415 2464
imp 2465 89
imp 2466 89
imp 1508 2467
imp 2468 89
imp 2469 89
imp 1478 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
spec 2457 5 993
spec 2473 1 993
mp 1467 2265 993
intro 2478
mp 2393 1587 2479
intro 2480
mp 2396 2477 2481
intro 2482
mp 2475 2476 2483
intro 2484
intro 2485
mp 1453 993 2280
mp 1468 2487 2275
intro 2488
mp 1471 2486 2489
intro 2490
mp 2403 993 2287
intro 2492
dne 2493
mp 1288 2491 2494
intro 2495
mp 1467 993 993
intro 2497
intro 2498
mp 2403 993 2499
intro 2500
dne 2501
mp 1467 2496 2502
intro 2503
mp 2404 2504 993
mp 2459 993 2505
intro 2506
gen 2507
mp 2406 993 2508
intro 2509
dne 2510
mp 2435 993 2511
intro 2512
gen 2513
mp 2409 2410 2514
intro 2515
dne 2516
intro 2517
mp 759 2518 2320
intro 2519
mp 853 2520 2328
intro 2521
mp 856 2522 2336
intro 2523
mp 231 2524 2344
intro 2525
mp 859 2526 993
mp 2402 993 2527
intro 2528
gen 2529
mp 861 993 2530
intro 2531
dne 2532
mp 2390 993 2533
intro 2534
gen 2535
mp 864 993 2536
intro 2537
dne 2538
intro 2539
intro 2540
gen 2541
gen 2542
gen 2543
mp 909 2366 2544
intro 2545
* 383 599
s 2547
= 7 2548
imp 2549 89
all 2550
imp 2551 89
* 1 2548
+ 2553 5
= 770 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2561 89
all 2562
imp 812 89
all 2564
imp 2565 89
= 1092 243
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 241 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
all 2576
spec 420 251 993
spec 2577 449 2578
spec 2566 5 2579
= 169 2548
imp 2581 89
all 2582
imp 2583 89
+ 2553 17
= 770 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
* 641 770
s 2593
= 7 2594
imp 2595 89
all 2596
imp 2597 89
* 1 2594
+ 2599 5
= 803 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2598 2605
imp 2606 89
= 169 469
imp 2608 89
all 2609
imp 2610 89
* 1 469
+ 2612 17
= 251 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
= 7 469
imp 2621 89
all 2622
imp 2623 89
+ 2612 5
= 251 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
* 641 251
s 2633
= 169 2634
imp 2635 89
all 2636
imp 2637 89
* 1 2634
+ 2639 17
= 599 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2638 2645
imp 2646 89
= 7 2634
imp 2648 89
all 2649
imp 2650 89
+ 2639 5
= 599 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 104
imp 2647 2660
* 643 599
s 2662
= 169 2663
imp 2664 89
all 2665
imp 2666 89
* 1 2663
+ 2668 17
= 770 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2667 2674
imp 2675 89
= 7 2663
imp 2677 89
all 2678
imp 2679 89
+ 2668 5
= 770 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
imp 2688 104
imp 2676 2689
all 2690
* 383 770
s 2692
= 169 2693
imp 2694 89
all 2695
imp 2696 89
* 1 2693
+ 2698 17
= 803 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2697 2704
imp 2705 89
= 7 2693
imp 2707 89
all 2708
imp 2709 89
+ 2698 5
= 803 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 2718 104
imp 2706 2719
all 2720
all 2721
= 1092 543
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 541 2727
imp 2728 89
= 1092 697
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 696 2734
imp 2735 89
imp 2736 104
imp 2729 2737
all 2738
all 2739
all 2740
spec 710 449 993
spec 2741 127 2742
spec 2722 17 2743
spec 2691 1 2744
spec 2661 5 2745
= 745 127
imp 2747 89
all 2748
imp 2749 89
= 642 449
imp 2751 89
all 2752
imp 2753 89
imp 2607 2659
imp 2754 2755
imp 763 1803
all 2757
spec 2758 17 993
spec 2756 1 2759
mp 2750 2760 993
mp 2561 2761 993
mp 2632 2746 2762
mp 2620 2763 993
subst 2607 1 5 2764 993
mp 2592 993 2765
intro 2766
gen 2767
mp 2563 2580 2768
intro 2769
dne 2770
intro 2771
intro 2772
intro 2773
gen 2774
gen 2775
gen 2776
gen 2777
gen 2778
gen 2779
gen 2780
mp 837 2546 2781
intro 2782
imp 448 368
imp 329 2784
all 2785
+ 449 17
+ 2787 1
= 2788 5
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2786 2793
imp 2794 89
imp 2795 89
imp 329 2796
imp 2797 89
imp 2798 89
all 2799
+ 251 112
+ 2801 1
= 2802 5
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 371 2807
imp 2808 89
imp 2809 89
imp 329 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
spec 381 113 993
spec 2815 5 2816
= 642 1060
imp 2818 89
all 2819
imp 2820 89
+ 1065 127
= 17 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 812 250
imp 1055 2830
all 2831
all 2832
imp 2833 89
imp 2829 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 779 730
imp 763 2843
all 2844
all 2845
imp 2846 89
all 2847
+ 449 1
= 2849 5
imp 2850 89
all 2851
imp 2852 89
= 8 449
imp 2854 89
all 2855
imp 2856 89
imp 2857 368
imp 329 2858
all 2859
+ 251 1
= 2861 5
imp 2862 89
all 2863
imp 2864 89
imp 812 730
imp 1055 2866
all 2867
all 2868
imp 2869 89
all 2870
imp 2871 89
imp 2865 2872
imp 2860 2873
imp 329 2874
+ 599 1
= 2876 5
imp 2877 89
all 2878
imp 2879 89
imp 1802 730
imp 592 2881
all 2882
all 2883
imp 2884 89
all 2885
imp 2886 89
imp 2880 2887
imp 371 2888
imp 329 2889
all 2890
+ 770 1
= 2892 5
imp 2893 89
all 2894
imp 2895 89
= 1357 601
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 598 2901
imp 2902 89
imp 2903 730
imp 592 2904
all 2905
all 2906
imp 2907 89
all 2908
imp 2909 89
imp 2896 2910
imp 371 2911
imp 329 2912
all 2913
all 2914
spec 743 127 993
spec 2915 112 2916
spec 2891 17 2917
spec 2875 1 2918
mp 329 2919 993
mp 2786 2920 993
= 2849 2787
imp 2922 89
all 2923
imp 2924 89
= 2861 2801
imp 2926 89
all 2927
imp 2928 89
imp 2806 2865
imp 2929 2930
= 2876 17
imp 2932 89
all 2933
imp 2934 89
imp 108 2880
imp 2935 2936
all 2937
+ 127 5
spec 125 127 993
spec 2938 2939 2940
spec 2931 1 2941
= 2939 2939
spec 2923 5 993
refl 2939
law 2945
mp 2943 2944 2946
intro 2947
mp 2925 2942 2948
mp 2792 2949 993
mp 2853 2921 2950
* 869 5
s 2952
= 1455 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 449
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 1802 250
imp 1593 2967
all 2968
all 2969
imp 2970 89
imp 2966 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
* 643 112
s 2980
= 642 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 127
= 5 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
= 127 1277
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 1275 2999
imp 3000 89
= 112 1277
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 1275 3006
imp 3007 89
imp 3001 3008
imp 1055 3009
all 3010
all 3011
imp 3012 89
imp 2994 3013
imp 3014 89
imp 3015 89
all 3016
imp 2857 259
imp 329 3018
all 3019
= 8 251
imp 3021 89
all 3022
imp 3023 89
imp 3024 578
imp 329 3025
all 3026
* 869 127
s 3028
= 169 3029
imp 3030 89
all 3031
imp 3032 89
* 1 3029
+ 3034 17
= 5 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3033 3040
imp 3041 89
= 449 601
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 598 3047
imp 3048 89
imp 3049 615
imp 1593 3050
all 3051
all 3052
imp 3053 89
imp 3042 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 364 3059
imp 3027 3060
imp 574 3061
imp 364 453
imp 329 3063
all 3064
= 5 2613
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 2611 3070
imp 3071 89
= 251 772
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 769 3077
imp 3078 89
= 112 772
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 769 3084
imp 3085 89
imp 3079 3086
imp 592 3087
all 3088
all 3089
imp 3090 89
imp 3072 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 448 3096
imp 3065 3097
imp 444 3098
all 3099
spec 631 1 993
spec 630 5 3101
spec 3100 112 3102
spec 3062 17 3103
mp 325 3104 993
mp 3020 3105 993
= 2802 17
imp 3107 89
all 3108
imp 3109 89
= 113 2801
imp 3111 89
all 3112
imp 3113 89
+ 599 127
= 128 3115
imp 3116 89
all 3117
imp 3118 89
+ 3115 1
= 3120 5
imp 3121 89
all 3122
imp 3123 89
imp 3124 715
imp 3119 3125
= 2849 17
imp 3127 89
all 3128
imp 3129 89
imp 108 2853
imp 3130 3131
all 3132
spec 125 17 993
spec 3133 2787 3134
spec 3126 5 3135
+ 17 449
= 3137 2787
spec 3112 449 993
+ 1 112
= 113 3140
spec 15 17 993
spec 3141 449 3142
mp 3138 3139 3143
intro 3144
mp 3114 3136 3145
mp 3110 3146 993
mp 117 3106 3147
* 999 5
s 3149
= 2411 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 251
= 17 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
= 169 803
imp 3164 89
all 3165
imp 3166 89
imp 1825 250
imp 3167 3168
all 3169
all 3170
imp 3171 89
imp 3163 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
spec 3178 1 993
imp 812 3008
imp 1055 3182
all 3183
all 3184
imp 3185 89
imp 2994 3186
imp 3187 89
spec 2974 17 993
mp 2994 993 993
= 745 770
imp 3191 89
all 3192
imp 3193 89
= 449 1695
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 1693 3199
imp 3200 89
= 127 1695
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 1693 3206
imp 3207 89
imp 3201 3208
imp 3194 3209
= 449 772
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 769 3215
imp 3216 89
imp 3079 3217
imp 3167 3218
all 3219
spec 3220 5 993
spec 3210 1 3221
mp 1055 3222 993
* 383 803
s 3224
= 7 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 5
= 1092 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 3201
imp 3194 3239
imp 1825 3079
imp 3167 3241
all 3242
spec 3243 5 993
spec 3240 1 3244
mp 1055 3245 993
mp 812 3246 993
mp 3001 3223 3247
intro 3248
intro 3249
gen 3250
gen 3251
mp 3185 3190 3252
intro 3253
mp 3188 3189 3254
intro 3255
mp 2976 3181 3256
intro 3257
intro 3258
mp 3012 993 993
intro 3260
intro 3261
mp 3014 993 3262
intro 3263
dne 3264
mp 3012 3259 3265
intro 3266
intro 3190
intro 3268
mp 3014 993 3269
intro 3270
dne 3271
mp 2994 3267 3272
intro 3273
mp 3015 3274 993
mp 3180 993 3275
intro 3276
gen 3277
mp 3017 3148 3278
intro 3279
dne 3280
mp 2979 993 3281
intro 3282
gen 3283
mp 2848 2951 3284
intro 3285
dne 3286
intro 3287
mp 2792 993 993
intro 3289
intro 3290
mp 2794 993 3291
intro 3292
dne 3293
mp 2792 3288 3294
intro 3295
mp 2786 993 993
intro 3297
intro 3298
mp 2794 993 3299
intro 3300
dne 3301
mp 2786 3296 3302
intro 3303
mp 2795 993 993
intro 3305
intro 3306
mp 2797 993 3307
intro 3308
dne 3309
mp 2795 3304 3310
intro 3311
mp 329 993 993
intro 3313
intro 3314
mp 2797 993 3315
intro 3316
dne 3317
mp 329 3312 3318
intro 3319
mp 2798 3320 993
mp 2842 993 3321
intro 3322
gen 3323
mp 2800 2817 3324
intro 3325
dne 3326
gen 3327
gen 3328
gen 3329
gen 3330
mp 796 2783 3331
intro 3332
= 169 127
imp 3334 89
all 3335
imp 3336 89
imp 779 3008
imp 3337 3338
all 3339
all 3340
imp 3341 89
all 3342
imp 3343 89
imp 364 3344
all 3345
= 25 17
imp 3347 89
all 3348
imp 3349 89
spec 3345 5 993
spec 92 5 993
mp 3350 3351 3352
intro 3353
= 169 641
imp 3355 89
all 3356
imp 3357 89
imp 3358 3338
all 3359
all 3360
imp 3361 89
all 3362
imp 3363 89
imp 504 3364
imp 3345 3365
all 3366
= 2 17
imp 3368 89
all 3369
imp 3370 89
imp 235 731
all 3372
all 3373
imp 3374 89
all 3375
imp 3376 89
imp 3371 3377
ind 3345
= 0 243
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 241 3384
imp 3385 89
imp 1284 3386
imp 235 3387
all 3388
all 3389
spec 3375 0 993
= 169 17
imp 3392 89
all 3393
imp 3394 89
spec 181 5 993
= 745 0
imp 3397 89
all 3398
imp 3399 89
imp 97 1658
imp 3400 3401
= 642 17
imp 3403 89
all 3404
imp 3405 89
= 642 5
imp 3407 89
all 3408
imp 3409 89
imp 108 3410
imp 3406 3411
all 3412
spec 125 6 993
spec 3413 0 3414
spec 3402 5 3415
mp 235 3416 993
spec 97 5 993
mp 3371 3417 3418
mp 3395 3396 3419
intro 3420
dne 3421
intro 3422
intro 3423
gen 3424
gen 3425
mp 3390 3391 3426
intro 3427
intro 3428
mp 3378 3379 3429
mp 364 993 993
= 169 643
imp 3432 89
all 3433
imp 3434 89
imp 812 615
imp 3435 3436
all 3437
all 3438
imp 3439 89
all 3440
imp 3441 89
imp 1702 89
all 3443
imp 779 89
all 3445
imp 3446 89
= 803 243
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 241 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
all 3457
spec 420 449 993
spec 3458 127 3459
spec 3447 5 3460
imp 1802 3086
imp 873 3462
all 3463
all 3464
imp 3465 89
all 3466
imp 3467 89
* 641 449
s 3469
= 169 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 17
= 5 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
imp 3217 3086
imp 763 3484
all 3485
all 3486
imp 3487 89
imp 3483 3488
imp 3489 89
imp 3490 89
all 3491
= 216 449
imp 3493 89
all 3494
imp 3495 89
imp 2857 255
imp 329 3497
all 3498
* 643 251
s 3500
= 169 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 17
= 5 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
= 251 805
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 802 3519
imp 3520 89
= 112 805
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 802 3526
imp 3527 89
imp 3521 3528
imp 1055 3529
all 3530
all 3531
imp 3532 89
imp 3514 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 2857 3538
imp 3499 3539
imp 3496 3540
= 216 251
imp 3542 89
all 3543
imp 3544 89
imp 364 952
imp 329 3546
all 3547
= 5 2585
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 2584 3553
imp 3554 89
= 599 1795
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 1793 3560
imp 3561 89
= 112 1795
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 1793 3567
imp 3568 89
imp 3562 3569
imp 592 3570
all 3571
all 3572
imp 3573 89
imp 3555 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3024 3579
imp 3548 3580
imp 3545 3581
all 3582
= 770 601
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 598 3588
imp 3589 89
imp 3590 615
imp 592 3591
all 3592
all 3593
imp 3594 89
imp 588 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 364 3600
imp 581 3601
imp 574 3602
all 3603
all 3604
spec 631 5 993
spec 3605 112 3606
spec 3583 17 3607
spec 3541 1 3608
mp 444 3609 993
= 8 599
imp 3611 89
all 3612
imp 3613 89
imp 3614 255
imp 329 3615
spec 3616 1 993
mp 329 3617 993
= 128 251
imp 3619 89
all 3620
imp 3621 89
= 25 449
imp 3623 89
all 3624
imp 3625 89
imp 2853 108
imp 3626 3627
spec 125 1 993
spec 124 112 3629
spec 3628 449 3630
mp 448 3631 993
mp 3622 3632 993
mp 3024 3618 3633
intro 3634
intro 3635
gen 3636
mp 456 3610 3637
= 2876 127
imp 3639 89
all 3640
imp 3641 89
imp 2896 108
imp 1966 3643
spec 124 251 3629
spec 3644 112 3645
* 641 599
s 3647
= 7 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 5
= 770 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
= 8 770
imp 3662 89
all 3663
imp 3664 89
imp 3661 3665
= 8 803
imp 3667 89
all 3668
imp 3669 89
imp 812 3670
all 3671
= 8 1092
imp 3673 89
all 3674
imp 3675 89
imp 2573 3676
all 3677
all 3678
spec 636 251 993
spec 3679 449 3680
spec 3672 17 3681
spec 3666 1 3682
mp 1702 3683 993
mp 3614 3646 3684
mp 3642 3685 993
mp 448 3638 3686
imp 1825 3528
imp 1003 3688
all 3689
all 3690
imp 3691 89
all 3692
imp 3693 89
spec 3692 1 993
= 5 449
imp 3696 89
= 745 599
imp 3698 89
all 3699
imp 3700 89
= 251 2711
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 2710 3706
imp 3707 89
= 127 2711
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 2710 3713
imp 3714 89
imp 3708 3715
imp 3701 3716
= 449 1795
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 1793 3722
imp 3723 89
imp 3562 3724
imp 1593 3725
all 3726
spec 3727 5 993
spec 3717 1 3728
mp 763 3729 993
* 383 1092
s 3731
= 7 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 5
= 1357 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3745 3708
imp 3701 3746
imp 1849 3562
imp 1593 3748
all 3749
spec 3750 5 993
spec 3747 1 3751
mp 763 3752 993
mp 1802 3753 993
mp 3217 3730 3754
intro 3755
= 25 251
imp 3757 89
all 3758
imp 3759 89
spec 1970 449 1971
spec 1977 449 1978
mp 873 3762 993
mp 3760 3761 3763
mp 3697 3764 993
mp 763 3756 3765
mp 3086 993 3766
intro 3767
* 6 770
s 3769
= 169 3770
imp 3771 89
all 3772
imp 3773 89
* 1 3770
+ 3775 17
= 127 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3774 3781
imp 3782 89
subst 2022 5 449 993 2024
* 869 803
s 3785
= 7 3786
imp 3787 89
all 3788
imp 3789 89
* 1 3786
+ 3791 5
= 1092 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3790 3797
imp 3798 89
* 999 770
s 3800
= 7 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 5
= 127 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
= 642 3786
imp 3815 89
all 3816
imp 3817 89
+ 3791 127
= 1092 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
* 999 1092
s 3827
= 1455 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 449
= 1357 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
= 7 3828
imp 3842 89
all 3843
imp 3844 89
+ 3833 5
= 1357 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
= 127 1
imp 3853 3854
imp 3841 3855
* 1235 1357
s 3857
= 169 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 17
= 1404 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
= 7 3858
imp 3872 89
all 3873
imp 3874 89
+ 3863 5
= 1404 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 104
imp 3871 3884
all 3885
* 383 1404
s 3887
= 169 3888
imp 3889 89
all 3890
imp 3891 89
* 1 3888
+ 3893 17
= 1880 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3892 3899
imp 3900 89
= 7 3888
imp 3902 89
all 3903
imp 3904 89
+ 3893 5
= 1880 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 104
imp 3901 3914
all 3915
all 3916
= 1901 543
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 541 3922
imp 3923 89
= 1901 697
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 696 3929
imp 3930 89
imp 3931 104
imp 3924 3932
all 3933
all 3934
all 3935
spec 710 803 993
spec 3936 770 3937
spec 3917 449 3938
spec 3886 112 3939
spec 3856 1 3940
mp 3826 3941 993
mp 3799 3942 993
subst 3814 112 1 3943 993
intro 3944
* 6 1092
s 3946
= 169 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 17
= 1357 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 1 251
refl 449
law 3962
subst 3961 449 5 3784 3963
subst 3960 5 449 3964 993
mp 3799 3945 3965
subst 3783 449 5 3784 3966
mp 3086 993 3967
intro 3968
mp 3697 3768 3969
intro 3970
dne 3971
intro 3972
intro 3973
gen 3974
gen 3975
mp 3465 3695 3976
intro 3977
intro 3978
mp 3487 993 993
intro 3980
intro 3981
mp 3489 993 3982
intro 3983
dne 3984
mp 3487 3979 3985
intro 3986
mp 3483 993 993
intro 3988
intro 3989
mp 3489 993 3990
intro 3991
dne 3992
mp 3483 3987 3993
intro 3994
mp 3490 3995 993
mp 3694 993 3996
intro 3997
gen 3998
mp 3492 3687 3999
intro 4000
dne 4001
mp 3468 993 4002
intro 4003
gen 4004
mp 3444 3461 4005
intro 4006
dne 4007
mp 3442 993 4008
intro 4009
gen 4010
mp 3343 3431 4011
intro 4012
dne 4013
intro 4014
= 25 168
imp 4016 89
all 4017
imp 4018 89
imp 186 108
imp 4019 4020
spec 124 193 3629
spec 4021 17 4022
spec 102 1 993
mp 102 4023 4024
mp 504 4025 993
mp 364 4015 4026
intro 4027
intro 4028
gen 4029
mp 3367 3430 4030
mp 3346 3354 4031
intro 4032
intro 4033
intro 4034
gen 4035
gen 4036
gen 4037
gen 4038
mp 744 3333 4039
intro 4040
+ 551 5
= 4042 449
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 696 4047
imp 4048 89
+ 551 17
= 4050 449
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 541 4055
imp 4056 89
= 745 3470
imp 4058 89
all 4059
imp 4060 89
* 3470 1
+ 4062 112
= 4063 251
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
= 7 3470
imp 4071 89
all 4072
imp 4073 89
+ 4062 5
= 4075 251
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 4082 1967
imp 4070 4083
* 3501 1
+ 4085 17
= 4086 599
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 3505 4091
imp 4092 89
= 7 3501
imp 4094 89
all 4095
imp 4096 89
+ 4085 5
= 4098 599
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
imp 4097 4103
imp 4104 89
imp 4105 104
imp 4093 4106
all 4107
= 667 770
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 666 4113
imp 4114 89
= 389 770
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 387 4120
imp 4121 89
imp 4122 104
imp 4115 4123
all 4124
all 4125
spec 686 127 993
spec 4126 236 4127
spec 4108 5 4128
spec 4084 1 4129
+ 3475 5
= 251 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4074 4136
imp 4137 89
imp 4138 4082
* 594 1
+ 4140 5
= 4141 599
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 598 4146
imp 4147 89
imp 608 4148
all 4149
= 770 243
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 241 4155
imp 4156 89
= 403 770
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 241 4162
imp 4163 89
imp 4157 4164
all 4165
all 4166
spec 691 127 993
spec 4167 112 4168
spec 4150 17 4169
spec 4139 5 4170
mp 550 4171 993
mp 4057 4130 4172
spec 4139 1 4170
mp 704 4174 993
mp 4049 4173 4175
intro 4176
intro 4177
gen 4178
gen 4179
gen 4180
gen 4181
gen 4182
mp 711 4041 4183
intro 4184
mp 241 993 993
intro 4186
intro 4187
mp 249 993 4188
intro 4189
dne 4190
mp 241 993 4191
mp 247 993 993
intro 4193
intro 4194
mp 249 993 4195
intro 4196
dne 4197
spec 4052 1 993
* 509 5
+ 4200 17
= 4201 1
= 1 449
refl 127
law 4204
subst 4203 127 243 993 4205
= 4201 42
= 551 542
spec 66 237 993
spec 4208 1 4209
refl 403
law 4211
subst 4207 402 242 4210 4212
subst 4202 243 127 4206 4213
mp 404 4199 4214
intro 4215
mp 4054 993 4216
intro 4217
gen 4218
mp 246 4198 4219
intro 4220
dne 4221
mp 407 4192 4222
intro 4223
intro 4224
gen 4225
gen 4226
gen 4227
gen 4228
mp 692 4185 4229
intro 4230
imp 653 89
all 4232
= 112 17
+ 648 17
= 649 4235
+ 1 127
= 4237 3140
= 127 112
imp 4238 4239
+ 1 449
= 4241 13
= 449 5
imp 4242 4243
all 4244
spec 46 112 993
spec 4245 17 4246
spec 4240 648 4247
* 643 17
+ 4249 127
= 4250 1
= 251 1
* 643 1
+ 4253 112
+ 4249 112
= 4254 4255
= 1 5
imp 364 1967
imp 121 4258
spec 214 5 993
spec 4259 1 4260
= 745 643
imp 4262 89
all 4263
imp 4264 89
= 642 869
imp 4266 89
all 4267
imp 4268 89
+ 1059 112
= 4270 251
+ 4253 127
= 4272 251
imp 4273 204
imp 4271 4274
imp 4269 4275
= 1455 999
imp 4277 89
all 4278
imp 4279 89
+ 2952 127
= 4281 599
* 869 1
+ 4283 449
= 4284 599
imp 4285 204
imp 4282 4286
imp 4280 4287
all 4288
= 2411 1235
imp 4290 89
all 4291
imp 4292 89
+ 3149 449
= 4294 770
* 999 1
+ 4296 17
= 4297 770
imp 4298 204
imp 4295 4299
imp 4293 4300
all 4301
all 4302
= 642 1313
imp 4304 89
all 4305
imp 4306 89
* 1235 5
+ 4308 112
= 4309 803
* 1235 1
+ 4311 17
= 4312 803
imp 4313 204
imp 4310 4314
imp 4307 4315
all 4316
all 4317
all 4318
= 649 1092
= 652 1092
imp 4321 204
imp 4320 4322
imp 647 4323
all 4324
all 4325
all 4326
all 4327
spec 661 449 993
spec 4328 127 4329
spec 4319 17 4330
spec 4303 112 4331
spec 4289 1 4332
spec 4276 5 4333
mp 4265 4334 993
mp 653 4335 993
mp 650 4336 993
mp 108 4261 4337
= 1455 869
imp 4339 89
all 4340
imp 4341 89
= 4250 251
= 4254 251
imp 4344 364
imp 4343 4345
imp 4342 4346
= 2411 999
imp 4348 89
all 4349
imp 4350 89
+ 2952 449
= 4352 599
+ 4283 127
= 4354 599
imp 4355 204
imp 4353 4356
imp 4351 4357
all 4358
= 2078 1235
imp 4360 89
all 4361
imp 4362 89
+ 3149 251
= 4364 770
imp 4365 4299
imp 4363 4366
all 4367
all 4368
spec 4319 112 4330
spec 4369 17 4370
spec 4359 5 4371
spec 4347 1 4372
mp 647 4373 993
mp 650 4374 993
mp 653 4375 993
mp 204 4338 4376
subst 2022 5 1 4377 2024
refl 1
law 4379
subst 4257 1 5 4378 4380
refl 4235
law 4382
subst 4256 5 1 4381 4383
= 1 4270
refl 652
law 4386
subst 4385 652 449 993 4387
subst 4252 652 4235 4384 4388
subst 4251 449 4235 4389 993
mp 4236 4248 4390
mp 4234 993 4391
intro 4392
gen 4393
mp 4233 993 4394
intro 4395
dne 4396
mp 37 993 4397
intro 4398
gen 4399
mp 670 993 4400
intro 4401
dne 4402
intro 4403
mp 678 993 993
intro 4405
intro 4406
mp 680 993 4407
intro 4408
dne 4409
mp 678 4404 4410
intro 4411
mp 387 993 993
intro 4413
intro 4414
mp 680 993 4415
intro 4416
dne 4417
mp 387 4412 4418
intro 4419
mp 681 4420 993
intro 4421
mp 671 993 993
intro 4423
intro 4424
mp 673 993 4425
intro 4426
dne 4427
mp 671 4422 4428
intro 4429
mp 666 993 993
intro 4431
intro 4432
mp 673 993 4433
intro 4434
dne 4435
mp 666 4430 4436
intro 4437
mp 674 4438 993
intro 4439
intro 4440
gen 4441
gen 4442
gen 4443
gen 4444
mp 687 4231 4445
intro 4446
s 4250
+ 4448 1
= 4449 4250
imp 4450 89
all 4451
imp 4452 89
spec 181 649 993
+ 4270 1
= 4455 4250
imp 4456 89
all 4457
imp 4458 89
= 4449 4270
imp 4460 89
all 4461
imp 4462 89
* 869 112
+ 4464 449
s 4465
+ 4466 1
* 869 17
+ 4468 127
= 4467 4469
imp 4470 89
all 4471
imp 4472 89
+ 4469 1
= 4474 5
imp 4475 89
all 4476
imp 4477 89
= 4467 5
imp 4479 89
all 4480
imp 4481 89
imp 4478 4482
imp 4473 4483
* 999 127
+ 4485 251
s 4486
+ 4487 1
= 4488 17
imp 4489 89
all 4490
imp 4491 89
= 4488 5
imp 4493 89
all 4494
imp 4495 89
imp 108 4496
imp 4492 4497
all 4498
s 649
spec 125 4500 993
spec 4499 652 4501
spec 4484 649 4502
+ 4249 643
+ 4504 1
= 4505 4270
imp 4506 89
all 4507
imp 4508 89
= 4449 4504
imp 4510 89
all 4511
imp 4512 89
+ 4464 869
= 4467 4514
imp 4515 89
all 4516
imp 4517 89
+ 4514 1
= 4519 5
imp 4520 89
all 4521
imp 4522 89
imp 4523 4482
imp 4518 4524
+ 648 641
spec 4499 4526 4501
spec 4525 652 4527
+ 4249 641
+ 4529 1
= 4530 4504
imp 4531 89
all 4532
imp 4533 89
= 4449 4529
imp 4535 89
all 4536
imp 4537 89
+ 4464 643
= 4467 4539
imp 4540 89
all 4541
imp 4542 89
+ 4539 1
= 4544 5
imp 4545 89
all 4546
imp 4547 89
imp 4548 4482
imp 4543 4549
+ 648 383
spec 4499 4551 4501
spec 4550 4526 4552
= 4500 4551
= 4448 1
imp 4555 4482
spec 110 4500 993
spec 4556 4551 4557
= 1 4529
addS 648 112
law 4560
refl 4551
law 4562
subst 4559 4551 4500 4561 4563
mp 4554 4558 4564
mp 4538 4553 4565
+ 4249 1
= 4567 4249
imp 4568 89
all 4569
imp 4570 89
+ 4464 1
= 4572 4464
imp 4573 89
all 4574
imp 4575 89
= 1455 5
imp 4577 89
all 4578
imp 4579 89
+ 4464 5
= 4544 4581
imp 4582 89
all 4583
imp 4584 89
imp 4580 4585
imp 4576 4586
+ 4485 1
= 4588 4485
imp 4589 89
all 4590
imp 4591 89
+ 4485 17
+ 4593 1
+ 4485 5
= 4594 4595
imp 4596 89
all 4597
imp 4598 89
imp 108 4599
imp 4592 4600
all 4601
+ 2192 1
= 4603 112
imp 4604 89
all 4605
imp 4606 89
+ 2192 17
+ 4608 1
= 4609 135
imp 4610 89
all 4611
imp 4612 89
imp 108 4613
imp 4607 4614
all 4615
all 4616
spec 144 648 993
spec 4617 648 4618
spec 4602 383 4619
spec 4587 641 4620
spec 92 648 993
mp 4571 4621 4622
mp 647 4623 993
mp 4534 4566 4624
mp 4513 4528 4625
+ 1059 1
= 4627 4270
imp 4628 89
all 4629
imp 4630 89
= 4505 1059
imp 4632 89
all 4633
imp 4634 89
= 4519 4468
imp 4636 89
all 4637
imp 4638 89
+ 4468 1
= 4640 5
imp 4641 89
all 4642
imp 4643 89
imp 4644 4523
imp 4639 4645
+ 4485 999
+ 4647 1
= 4648 17
imp 4649 89
all 4650
imp 4651 89
= 4648 5
imp 4653 89
all 4654
imp 4655 89
imp 108 4656
imp 4652 4657
all 4658
spec 125 4526 993
spec 4659 651 4660
spec 4646 652 4661
* 643 168
+ 4663 1
= 4664 1059
imp 4665 89
all 4666
imp 4667 89
= 4505 4663
imp 4669 89
all 4670
imp 4671 89
* 869 383
= 4519 4673
imp 4674 89
all 4675
imp 4676 89
+ 4673 1
= 4678 5
imp 4679 89
all 4680
imp 4681 89
imp 4682 4523
imp 4677 4683
* 641 6
spec 4659 4685 4660
spec 4684 651 4686
= 4526 4685
= 4504 1
imp 4689 4523
spec 110 4526 993
spec 4690 4685 4691
= 1 4663
mulS 641 5
law 4694
refl 4685
law 4696
subst 4693 4685 4526 4695 4697
mp 4688 4692 4698
mp 4672 4687 4699
= 1455 643
imp 4701 89
all 4702
imp 4703 89
= 2411 869
imp 4705 89
all 4706
imp 4707 89
= 4678 2952
imp 4709 89
all 4710
imp 4711 89
imp 1658 4712
imp 4708 4713
= 2078 999
imp 4715 89
all 4716
imp 4717 89
* 999 17
+ 4719 1
= 4720 3149
imp 4721 89
all 4722
imp 4723 89
imp 108 4724
imp 4718 4725
all 4726
= 2091 112
imp 4728 89
all 4729
imp 4730 89
* 1235 17
+ 4732 1
= 4733 148
imp 4734 89
all 4735
imp 4736 89
imp 108 4737
imp 4731 4738
all 4739
all 4740
spec 157 641 993
spec 4741 641 4742
spec 4727 6 4743
spec 4714 1 4744
spec 92 641 993
mp 4704 4745 4746
mp 186 4747 993
mp 4668 4700 4748
mp 4635 4662 4749
= 652 652
spec 4629 17 993
mp 4751 4752 4387
intro 4753
mp 4631 4750 4754
mp 4509 4626 4755
mp 4463 4503 4756
= 652 649
= 4270 1
imp 4759 4478
spec 110 652 993
spec 4760 649 4761
= 1 4250
refl 649
law 4764
subst 4763 649 449 993 4765
subst 4759 449 649 4766 993
mp 4758 4762 4767
mp 4459 4757 4768
mp 4453 4454 4769
intro 4770
imp 204 89
spec 639 1 993
spec 638 5 4773
mp 4772 4774 993
mp 186 4771 4775
intro 4776
dne 4777
intro 4778
intro 4779
intro 4780
gen 4781
gen 4782
gen 4783
gen 4784
gen 4785
gen 4786
mp 662 4447 4787
intro 4788
imp 4257 89
spec 210 1 993
spec 209 5 4791
imp 372 364
spec 206 5 993
spec 4793 1 4794
mp 200 4795 993
mp 204 4792 4796
imp 1967 121
spec 110 5 993
spec 4798 1 4799
subst 4257 1 5 993 4380
mp 104 4800 4801
mp 108 993 4802
intro 4803
mp 4790 4797 4804
intro 4805
gen 4806
gen 4807
mp 640 4789 4808
intro 4809
+ 5 242
= 4811 127
spec 3624 242 993
* 5 509
+ 17 4814
= 4815 1
= 25 42
spec 15 5 993
spec 4817 242 4818
subst 4816 243 127 4206 4819
mp 4812 4813 4820
intro 4821
mp 3626 993 4822
intro 4823
gen 4824
mp 246 4198 4825
intro 4826
dne 4827
intro 4828
gen 4829
gen 4830
gen 4831
gen 4832
mp 637 4810 4833
intro 4834
= 7 127
imp 4836 89
all 4837
imp 4838 89
* 6 449
s 4840
* 4841 1
* 3470 17
s 4843
= 4842 4844
imp 4845 89
all 4846
imp 4847 89
imp 4839 4848
all 4849
imp 4850 89
all 4851
imp 204 453
imp 329 4853
all 4854
* 6 251
s 4856
* 4857 1
* 1689 17
s 4859
= 4858 4860
imp 4861 89
all 4862
imp 4863 89
imp 504 4864
all 4865
imp 4866 89
all 4867
imp 4868 89
imp 4855 4869
imp 444 4870
spec 523 17 993
spec 4871 5 4872
mp 574 4873 993
mp 581 4874 993
+ 3475 112
= 5 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4061 4881
imp 4882 89
imp 779 3086
imp 763 4884
all 4885
all 4886
imp 4887 89
imp 4883 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
s 4200
* 508 449
+ 4895 17
* 4894 4896
+ 449 4897
= 4898 543
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 541 4903
imp 4904 89
* 3501 112
s 4906
* 3500 599
+ 4908 127
* 4907 4909
+ 599 4910
= 4911 601
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 598 4916
imp 4917 89
imp 608 4918
imp 592 4919
all 4920
all 4921
imp 4922 89
imp 4905 4923
imp 4924 89
s 402
* 236 127
+ 4927 5
* 4926 4928
+ 127 4929
spec 4891 4930 993
= 25 508
imp 4932 89
all 4933
imp 4934 89
imp 121 1976
spec 175 5 993
spec 4936 236 4937
= 128 508
imp 4939 89
all 4940
imp 4941 89
= 25 127
imp 4943 89
all 4944
imp 4945 89
= 113 449
imp 4947 89
all 4948
imp 4949 89
imp 2853 121
imp 4950 4951
= 128 17
imp 4953 89
all 4954
imp 4955 89
imp 108 715
imp 4956 4957
all 4958
spec 125 5 993
spec 4959 112 4960
spec 4952 236 4961
mp 4946 4962 993
+ 1550 1
= 4964 508
imp 4965 89
all 4966
imp 4967 89
= 128 1550
imp 4969 89
all 4970
imp 4971 89
* 51 449
= 2849 4973
imp 4974 89
all 4975
imp 4976 89
+ 4973 1
= 4978 5
imp 4979 89
all 4980
imp 4981 89
imp 4982 2853
imp 4977 4983
= 2861 17
imp 4985 89
all 4986
imp 4987 89
imp 108 2865
imp 4988 4989
all 4990
spec 125 112 993
spec 4991 1527 4992
spec 4984 236 4993
= 112 1527
imp 3854 2853
spec 110 112 993
spec 4996 1527 4997
= 1 1550
spec 56 112 993
refl 1527
law 5001
subst 4999 1527 112 5000 5002
mp 4995 4998 5003
mp 4972 4994 5004
= 128 127
imp 5006 89
all 5007
imp 5008 89
= 216 383
imp 5010 89
all 5011
imp 5012 89
= 216 641
imp 5014 89
all 5015
imp 5016 89
= 4978 648
imp 5018 89
all 5019
imp 5020 89
imp 2853 5021
imp 5017 5022
= 216 643
imp 5024 89
all 5025
imp 5026 89
+ 1565 1
= 5028 1059
imp 5029 89
all 5030
imp 5031 89
imp 108 5032
imp 5027 5033
all 5034
= 5028 148
imp 5036 89
all 5037
imp 5038 89
imp 108 5039
imp 574 5040
all 5041
all 5042
spec 157 51 993
spec 5043 168 5044
spec 5035 112 5045
spec 5023 112 5046
spec 320 17 993
mp 5013 5047 5048
spec 92 112 993
mp 5009 5049 5050
mp 4968 5005 5051
mp 4942 4963 5052
mp 4935 4938 5053
mp 541 993 5054
* 1 4928
+ 5056 127
* 5057 237
+ 5058 5
= 4930 5059
spec 4900 5057 993
s 551
* 5062 4896
+ 449 5063
* 1 4896
+ 5065 449
* 5066 509
+ 5067 17
= 5064 5068
s 4062
* 3469 251
+ 5071 5
* 5070 5072
+ 251 5073
* 1 5072
+ 5075 251
* 5076 3470
+ 5077 5
= 5074 5078
all 5079
s 4085
* 3500 17
+ 5082 5
* 5081 5083
+ 17 5084
* 1 5083
+ 5086 17
* 5087 3501
+ 5088 5
= 5085 5089
all 5090
all 5091
spec 536 236 993
spec 5092 127 5093
spec 5080 5 5094
spec 5069 1 5095
mp 5060 5061 5096
intro 5097
mp 4902 5055 5098
intro 5099
mp 4905 993 5100
= 4140 4910
imp 5102 89
all 5103
imp 5104 89
* 2548 1
= 5106 5
imp 5107 89
all 5108
imp 5109 89
+ 770 5
= 5111 2585
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 2584 5116
imp 5117 89
imp 5110 5118
imp 2592 5119
+ 5071 112
* 4844 5121
= 169 2594
imp 5123 89
all 5124
imp 5125 89
+ 2599 17
= 803 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
* 2594 1
= 5135 5
imp 5136 89
all 5137
imp 5138 89
+ 803 5
= 5140 5127
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5126 5145
imp 5146 89
imp 5139 5147
imp 5134 5148
all 5149
= 169 3225
imp 5151 89
all 5152
imp 5153 89
+ 3230 17
= 1092 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
* 3225 1
= 5163 5
imp 5164 89
all 5165
imp 5166 89
+ 1092 5
= 5168 5155
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5154 5173
imp 5174 89
imp 5167 5175
imp 5162 5176
all 5177
all 5178
= 1357 543
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 541 5184
imp 5185 89
+ 1357 5
= 5187 543
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 541 5192
imp 5193 89
imp 555 5194
imp 5186 5195
all 5196
all 5197
all 5198
spec 569 251 993
spec 5199 449 5200
spec 5179 5 5201
spec 5150 1 5202
spec 5120 5122 5203
mp 608 5204 993
= 4140 4907
imp 5206 89
all 5207
imp 5208 89
* 869 599
s 5210
* 5211 127
s 5212
= 5106 5213
imp 5214 89
all 5215
imp 5216 89
* 5213 5
= 5106 5218
imp 5219 89
all 5220
imp 5221 89
imp 5217 5222
= 5135 17
imp 5224 89
all 5225
imp 5226 89
= 5135 69
imp 5228 89
all 5229
imp 5230 89
imp 5227 5231
all 5232
spec 349 4841 993
spec 5233 4844 5234
spec 5223 5121 5235
= 7 251
imp 5237 89
all 5238
imp 5239 89
* 6 599
s 5241
* 5242 1
= 5243 5213
imp 5244 89
all 5245
imp 5246 89
imp 5240 5247
spec 5248 5 993
mp 592 5249 993
mp 5209 5236 5250
mp 5105 5205 5251
intro 5252
intro 5253
gen 5254
gen 5255
mp 4922 5101 5256
intro 5257
mp 4925 4931 5258
intro 5259
mp 4893 993 5260
intro 5261
gen 5262
mp 4852 4875 5263
intro 5264
dne 5265
intro 5266
intro 5267
intro 5268
gen 5269
gen 5270
gen 5271
gen 5272
mp 632 4835 5273
intro 5274
mp 541 993 993
intro 5276
intro 5277
mp 549 993 5278
intro 5279
dne 5280
mp 541 993 5281
mp 547 993 993
intro 5283
intro 5284
mp 549 993 5285
intro 5286
dne 5287
+ 251 17
= 5289 4876
imp 5290 89
all 5291
imp 5292 89
= 4062 17
imp 5294 89
all 5295
+ 599 112
+ 3506 127
= 5297 5298
imp 5299 89
all 5300
imp 5301 89
* 8 3470
+ 5303 112
= 5289 5304
spec 5300 8 993
* 18 3501
+ 5307 127
= 3140 5308
* 5 3470
+ 5310 112
= 1 599
refl 251
law 5313
subst 5312 251 5311 993 5314
* 17 3501
+ 5316 127
+ 5317 1
= 5318 5308
= 1 112
* 3501 5
= 1 5321
refl 4062
law 5323
subst 5322 4062 17 993 5324
refl 17
law 5326
subst 5320 17 4062 5325 5327
+ 5317 5321
= 5329 1
* 127 449
* 1 5331
* 1 449
* 5 5331
* 5 449
+ 5335 112
+ 5334 5336
+ 5 5337
+ 5333 5338
+ 5332 5339
+ 1 5340
= 1 5308
= 5308 1
+ 5334 5335
+ 5 5344
+ 5333 5345
+ 5332 5346
+ 1 5347
+ 5348 112
* 449 251
* 5 5350
* 5 251
* 17 5350
* 17 251
+ 5353 5354
+ 17 5355
+ 5352 5356
+ 5351 5357
+ 5 5358
+ 5359 127
= 5360 1
+ 5347 112
+ 1 5362
+ 5358 127
+ 5 5364
= 5365 8
= 5364 1
+ 5346 112
+ 5332 5368
+ 5357 127
+ 5351 5370
+ 5351 1
= 5371 5372
= 5370 1
+ 5345 112
+ 5333 5375
+ 5356 127
+ 5352 5377
+ 5352 1
= 5378 5379
= 5377 1
+ 5344 112
+ 5 5382
+ 5355 127
+ 17 5384
= 5385 25
+ 5355 1
+ 5354 1
+ 5353 5388
= 5387 5389
* 251 599
* 112 5391
+ 5392 5
+ 5393 1
+ 5392 8
= 5394 5395
all 5396
spec 23 5334 993
spec 5397 5335 5398
spec 5390 112 5399
refl 5383
law 5401
subst 5386 5382 5337 5400 5402
+ 5356 1
+ 17 5387
= 5404 5405
+ 112 8
= 159 5407
all 5408
spec 23 5 993
spec 5409 5344 5410
spec 5406 112 5411
subst 5381 5383 5338 5403 5412
refl 5376
law 5414
subst 5380 5375 5338 5413 5415
+ 5357 1
+ 5352 5404
= 5417 5418
* 17 599
+ 5420 5
+ 5421 1
+ 5420 8
= 5422 5423
all 5424
spec 23 5333 993
spec 5425 5345 5426
spec 5419 112 5427
subst 5374 5376 5339 5416 5428
refl 5369
law 5430
subst 5373 5368 5339 5429 5431
+ 5358 1
+ 5351 5417
= 5433 5434
* 17 5391
+ 5436 5
+ 5437 1
+ 5436 8
= 5438 5439
all 5440
spec 23 5332 993
spec 5441 5346 5442
spec 5435 112 5443
subst 5367 5369 5340 5432 5444
refl 5363
law 5446
subst 5366 5362 5340 5445 5447
+ 5359 1
+ 5 5433
= 5449 5450
spec 23 1 993
spec 22 5347 5452
spec 5451 112 5453
subst 5361 5363 5341 5448 5454
= 5308 4237
= 5307 1
+ 5331 449
+ 51 5458
* 13 5459
+ 5 17
+ 5350 251
+ 51 5462
* 5461 5463
= 5464 1
+ 5332 5333
+ 1 5466
+ 5467 5345
+ 5351 5352
+ 5 5469
+ 5470 5356
= 5471 1
+ 5466 5345
+ 1 5473
+ 5469 5356
+ 5 5475
= 5476 8
+ 5469 1
+ 5351 5379
= 5478 5479
spec 5441 5333 5442
spec 5480 5345 5481
refl 5474
law 5483
subst 5477 5473 5347 5482 5484
+ 5470 1
+ 5 5478
= 5486 5487
spec 22 5466 5452
spec 5488 5345 5489
subst 5472 5474 5348 5485 5490
* 1 5459
* 5 5459
+ 5492 5493
* 5 5463
* 17 5463
+ 5495 5496
= 5497 1
+ 5467 5493
+ 5470 5496
= 5500 5486
= 5496 1
* 5 51
* 5 5458
+ 5503 5504
* 17 51
* 17 5462
+ 5506 5507
= 5508 1
+ 5 5504
+ 17 5507
= 5511 25
+ 5350 1
* 17 5513
+ 5353 70
= 5514 5515
* 112 8
+ 148 338
= 5517 5518
all 5519
spec 74 5 993
spec 5520 5331 5521
spec 5516 449 5522
refl 5510
law 5524
subst 5512 5504 5344 5523 5525
+ 1 5507
= 5508 5527
spec 53 5 993
refl 5505
law 5530
subst 5528 5503 5 5529 5531
subst 5509 5510 5345 5526 5532
* 17 216
+ 5506 70
= 5534 5535
spec 5520 51 5521
spec 5536 5458 5537
subst 5502 5505 5345 5533 5538
refl 5499
law 5540
subst 5501 5493 5345 5539 5541
+ 1 5496
= 5497 5543
= 5495 1
* 1 5458
+ 52 5546
* 5 5462
+ 5503 5548
= 5549 1
+ 1 5546
+ 5 5548
= 5552 8
* 5 5513
+ 5351 59
= 5554 5555
spec 74 1 993
spec 73 5331 5557
spec 5556 449 5558
refl 5551
law 5560
subst 5553 5546 5466 5559 5561
+ 1 5548
= 5549 5563
spec 53 1 993
refl 5547
law 5566
subst 5564 52 1 5565 5567
subst 5550 5551 5467 5562 5568
* 5 216
+ 5503 59
= 5570 5571
spec 73 51 5557
spec 5572 5458 5573
subst 5545 5547 5467 5569 5574
refl 5494
law 5576
subst 5544 5492 5467 5575 5577
subst 5498 5499 5468 5542 5578
* 5461 1
+ 59 70
= 5580 5581
spec 80 1 993
spec 79 5 5583
spec 5582 5459 5584
subst 5465 5494 5468 5579 5585
subst 5465 5468 5348 5491 5586
* 13 3470
* 5461 3501
= 5589 5580
= 3501 1
+ 5458 51
+ 5462 51
= 5593 1
+ 51 449
+ 5331 5595
+ 5350 216
+ 51 5513
= 5597 5598
+ 5391 8
+ 5391 1
+ 5 5601
= 5600 5602
all 5603
spec 34 5331 993
spec 5604 51 5605
spec 5599 449 5606
+ 449 51
+ 5331 5608
+ 251 51
+ 5350 5610
= 5611 5513
+ 1 251
= 2861 5613
spec 15 449 993
spec 5614 51 5615
refl 5609
law 5617
subst 5612 5608 5595 5616 5618
+ 5462 1
+ 5350 2861
= 5620 5621
+ 5391 5
+ 5623 1
= 5624 5600
all 5625
spec 23 5331 993
spec 5626 449 5627
spec 5622 51 5628
subst 5594 5609 5596 5619 5629
subst 5594 5596 5459 5607 5630
s 5458
= 1 5593
+ 5458 0
s 5634
+ 5462 0
s 5636
= 5637 193
add0 5458
law 5639
refl 5635
law 5641
subst 5638 5634 5458 5640 5642
addS 5458 0
law 5644
subst 5594 5635 5632 5643 5645
refl 5592
law 5647
subst 5633 5592 5632 5646 5648
= 3501 193
= 3500 1
+ 51 127
* 5652 449
* 5595 251
= 5654 1
+ 449 5331
spec 5614 5331 5615
+ 4973 5331
* 51 251
+ 5659 5350
+ 1 5350
= 5660 5661
spec 56 449 993
refl 5658
law 5664
subst 5662 4973 449 5663 5665
* 5595 1
* 449 1
+ 55 5668
= 5667 5669
+ 51 5
* 5671 1
+ 55 59
= 5672 5673
all 5674
spec 80 51 993
spec 5675 127 5676
spec 5670 449 5677
subst 5655 5658 5656 5666 5678
subst 5655 5656 5458 5657 5679
* 1 251
= 3500 5681
= 643 1
+ 127 51
= 2849 4241
spec 15 127 993
spec 5685 51 5686
= 1 5608
= 5608 1
+ 127 0
s 5690
+ 449 0
s 5692
= 5693 193
add0 127
law 5695
refl 5691
law 5697
subst 5694 5690 127 5696 5698
addS 127 0
law 5700
subst 5689 5691 641 5699 5701
refl 5684
law 5703
subst 5688 5684 641 5702 5704
subst 5683 5684 5652 5687 5705
refl 3469
law 5707
subst 5682 641 5652 5706 5708
subst 5651 5653 5458 5680 5709
refl 3470
law 5711
subst 5650 3469 5458 5710 5712
subst 5591 5632 5592 5649 5713
subst 5591 5592 5459 5631 5714
refl 5588
law 5716
subst 5590 3470 5459 5715 5717
= 5307 3506
spec 4817 1 4818
refl 5303
law 5721
subst 5719 8 13 5720 5722
subst 5457 5588 5460 5718 5723
subst 5457 5460 5348 5587 5724
refl 5304
law 5726
subst 5456 5303 5348 5725 5727
subst 5343 5349 5341 5455 5728
subst 5342 5304 5341 5729 5727
+ 5338 5467
+ 5354 127
+ 5353 5732
+ 17 5733
+ 5734 5470
= 5735 1
+ 5333 5337
+ 5332 5737
+ 1 5738
+ 5 5739
+ 5352 5733
+ 5351 5741
+ 5 5742
+ 17 5743
= 5744 1
+ 5 5738
+ 1 5746
+ 17 5742
+ 5 5748
= 5749 8
= 5748 1
+ 5 5737
+ 5332 5752
+ 17 5741
+ 5351 5754
= 5755 5372
+ 17 5379
+ 5352 25
= 5757 5758
+ 5 113
= 5407 5760
all 5761
spec 34 5 993
spec 5762 5333 5763
spec 5759 5337 5764
refl 5753
law 5766
subst 5756 5752 5339 5765 5767
+ 17 5372
+ 5351 25
= 5769 5770
spec 5762 5332 5763
spec 5771 5737 5772
subst 5751 5753 5340 5768 5773
refl 5747
law 5775
subst 5750 5746 5340 5774 5776
spec 5762 1 5763
spec 32 5738 5778
subst 5745 5747 5341 5777 5779
+ 5337 5467
+ 5 5781
+ 5733 5470
+ 17 5783
= 5784 25
= 5783 1
+ 5333 5336
+ 5332 5787
+ 1 5788
+ 5334 5789
+ 5352 5732
+ 5351 5791
+ 5 5792
+ 5353 5793
= 5794 1
+ 5334 5788
+ 1 5796
+ 5353 5792
+ 5 5798
= 5799 8
= 5798 1
+ 5334 5787
+ 5332 5802
+ 5353 5791
+ 5351 5804
= 5805 5372
+ 5353 5379
+ 5353 1
+ 5352 5808
= 5807 5809
+ 5392 1
+ 5 5811
= 5395 5812
all 5813
spec 34 5334 993
spec 5814 5333 5815
spec 5810 5336 5816
refl 5803
law 5818
subst 5806 5802 5737 5817 5819
+ 5353 5372
+ 5351 5808
= 5821 5822
spec 5814 5332 5815
spec 5823 5787 5824
subst 5801 5803 5738 5820 5825
refl 5797
law 5827
subst 5800 5796 5738 5826 5828
+ 5353 8
+ 5 5808
= 5830 5831
spec 5814 1 5815
spec 5832 5788 5833
subst 5795 5797 5739 5829 5834
+ 5336 5467
+ 5334 5836
+ 5732 5470
+ 5353 5838
= 5839 5808
= 5838 1
+ 5333 112
+ 5332 5842
+ 1 5843
+ 5335 5844
+ 5352 127
+ 5351 5846
+ 5 5847
+ 5354 5848
= 5849 1
+ 5335 5843
+ 1 5851
+ 5354 5847
+ 5 5853
= 5854 8
= 5853 1
+ 5335 5842
+ 5332 5857
+ 5354 5846
+ 5351 5859
= 5860 5372
+ 5354 5379
+ 5352 5388
= 5862 5863
* 112 599
+ 5865 8
+ 5865 1
+ 5 5867
= 5866 5868
all 5869
spec 34 5335 993
spec 5870 5333 5871
spec 5864 112 5872
refl 5858
law 5874
subst 5861 5857 5787 5873 5875
+ 5354 5372
+ 5351 5388
= 5877 5878
spec 5870 5332 5871
spec 5879 5842 5880
subst 5856 5858 5788 5876 5881
refl 5852
law 5883
subst 5855 5851 5788 5882 5884
+ 5354 8
+ 5 5388
= 5886 5887
spec 5870 1 5871
spec 5888 5843 5889
subst 5850 5852 5789 5885 5890
+ 112 5467
+ 5335 5892
+ 127 5470
+ 5354 5894
= 5895 5388
= 5894 1
+ 112 5466
+ 1 5898
+ 127 5469
+ 5 5900
= 5901 8
= 5900 1
+ 112 5333
+ 5332 5904
+ 127 5352
+ 5351 5906
= 5907 5372
= 128 4237
spec 15 112 993
spec 5909 5333 5910
refl 5905
law 5912
subst 5908 5904 5842 5911 5913
+ 127 5372
+ 5351 128
= 5915 5916
+ 449 8
+ 5 2849
= 5918 5919
all 5920
spec 34 112 993
spec 5921 5332 5922
spec 5917 5333 5923
subst 5903 5905 5843 5914 5924
refl 5899
law 5926
subst 5902 5898 5843 5925 5927
+ 127 8
+ 5 128
= 5929 5930
spec 5921 1 5922
spec 5931 5466 5932
subst 5897 5899 5844 5928 5933
refl 5893
law 5935
subst 5896 5892 5844 5934 5936
+ 5732 1
+ 5354 128
= 5938 5939
+ 5865 5
+ 5941 1
= 5942 5866
all 5943
spec 23 5335 993
spec 5944 112 5945
spec 5940 5467 5946
subst 5841 5893 5845 5937 5947
subst 5841 5845 5789 5891 5948
refl 5837
law 5950
subst 5840 5836 5789 5949 5951
+ 5733 1
+ 5353 5938
= 5953 5954
spec 5397 5336 5398
spec 5955 5467 5956
subst 5786 5837 5790 5952 5957
subst 5786 5790 5739 5835 5958
refl 5782
law 5960
subst 5785 5781 5739 5959 5961
+ 5734 1
+ 17 5953
= 5963 5964
spec 5409 5337 5410
spec 5965 5467 5966
subst 5736 5782 5740 5962 5967
subst 5736 5740 5341 5780 5968
+ 5338 4062
+ 5734 5321
= 5971 5963
= 5321 1
* 5459 1
* 5463 5
= 5975 1
* 5458 1
+ 55 5977
* 5462 5
+ 217 5979
= 5980 1
+ 1 5977
+ 5 5979
= 5983 8
= 5979 1
* 5331 1
+ 5986 5668
* 5350 5
* 251 5
+ 5988 5989
= 5990 1
+ 5332 5668
+ 5351 5989
= 5993 5372
* 251 1
= 5995 5681
spec 66 449 993
spec 5996 1 5997
refl 5992
law 5999
subst 5994 5668 5333 5998 6000
+ 1 5989
= 5990 6002
= 5988 1
* 127 5333
* 449 5352
= 6006 1
* 1 127
* 6008 449
* 5335 1
* 5 5668
= 6010 6011
spec 86 1 993
spec 85 127 6013
spec 6012 449 6014
* 127 1
* 6016 449
* 449 5
* 6018 251
= 6019 5681
= 5668 5333
spec 66 127 993
spec 6021 1 6022
refl 6017
law 6024
subst 6020 6016 6008 6023 6025
= 1 6019
* 6018 1
* 449 59
= 6028 6029
* 5989 1
* 251 59
= 6031 6032
all 6033
spec 86 127 993
spec 6034 1 6035
spec 6030 449 6036
subst 6027 6017 6005 6037 6025
subst 6007 6017 6009 6026 6038
subst 6007 6009 5332 6015 6039
* 127 5668
* 449 5989
= 6042 5668
refl 6041
law 6044
subst 6043 5668 5333 5998 6045
* 5350 1
* 449 5995
= 6047 6048
spec 6034 449 6035
spec 6049 1 6050
subst 6004 6041 6005 6046 6051
subst 6004 6005 5332 6040 6052
refl 5987
law 6054
subst 6003 5986 5332 6053 6055
subst 5991 5992 5466 6001 6056
* 5462 1
+ 6047 5995
= 6058 6059
* 5623 1
* 5391 1
+ 6062 59
= 6061 6063
all 6064
spec 80 5331 993
spec 6065 449 6066
spec 6060 1 6067
subst 5985 5987 5466 6057 6068
refl 5982
law 6070
subst 5984 5977 5466 6069 6071
+ 1 5979
= 5980 6073
spec 56 1 993
refl 5978
law 6076
subst 6074 55 1 6075 6077
subst 5981 5982 5467 6072 6078
* 5463 1
+ 55 6058
= 6080 6081
spec 5675 5458 5676
spec 6082 1 6083
subst 5976 5978 5467 6079 6084
= 5321 64
subst 6086 3470 5459 5715 5324
subst 5973 5974 5467 6085 6087
refl 5970
law 6089
subst 5972 4062 5467 6088 6090
+ 1 5321
= 5329 6092
= 5317 1
= 5317 4237
= 5316 1
= 5316 70
refl 5310
law 6098
subst 6097 3470 5459 5715 6099
subst 6096 5493 5345 5539 6100
refl 5311
law 6102
subst 6095 5310 5345 6101 6103
subst 6094 5375 5338 5413 6104
+ 5311 4062
refl 6106
law 6107
subst 6093 5311 5338 6105 6108
subst 5330 5970 5731 6091 6109
subst 5330 5731 5341 5969 6110
subst 5330 5341 5304 5730 6111
subst 5319 4062 17 5328 6112
subst 5309 5311 251 5315 6113
mp 5305 5306 6114
intro 6115
mp 5302 993 6116
intro 6117
gen 6118
mp 5296 993 6119
intro 6120
dne 6121
mp 5293 993 6122
intro 6123
gen 6124
mp 546 5288 6125
intro 6126
dne 6127
mp 560 5282 6128
intro 6129
intro 6130
intro 6131
gen 6132
gen 6133
gen 6134
gen 6135
gen 6136
mp 570 5275 6137
intro 6138
* 127 112
+ 6140 17
* 746 6141
+ 112 6142
= 6143 1
* 5 112
* 1 6145
* 17 112
* 1 6147
* 112 112
* 17 6149
* 1 6150
+ 17 6147
+ 5 6152
+ 6151 6153
+ 6148 6154
+ 6146 6155
+ 64 6156
* 5 6141
+ 6158 112
* 6159 641
+ 6160 17
= 1 6161
= 6161 1
+ 6151 6152
+ 6148 6164
+ 6146 6165
+ 64 6166
+ 6167 5
* 5 17
* 17 127
* 5 6170
* 112 127
* 5 6172
* 127 127
* 112 6174
* 5 6175
+ 112 6172
+ 6176 6177
+ 6173 6178
+ 6171 6179
+ 6169 6180
+ 6181 17
= 6182 1
+ 6166 5
+ 64 6184
+ 6180 17
+ 6169 6186
+ 6169 1
= 6187 6188
= 6186 1
+ 6165 5
+ 6146 6191
+ 6179 17
+ 6171 6193
+ 6171 1
= 6194 6195
= 6193 1
+ 6164 5
+ 6148 6198
+ 6178 17
+ 6173 6200
+ 6173 1
= 6201 6202
= 6200 1
+ 6152 5
+ 6151 6205
+ 6177 17
+ 6176 6207
+ 6176 1
= 6208 6209
= 6207 1
+ 5 6147
+ 17 6212
+ 112 25
+ 17 113
= 6214 6215
all 5931
spec 34 17 993
spec 6217 5 6218
spec 6216 6147 6219
+ 6147 5
+ 17 6221
+ 6172 17
+ 112 6223
= 6224 113
+ 6172 1
+ 1 6172
= 6226 6227
spec 15 6147 993
spec 6228 5 6229
refl 6222
law 6231
subst 6225 6221 6212 6230 6232
+ 6177 1
+ 112 6226
= 6234 6235
+ 2939 1
= 6237 5929
all 6238
spec 23 17 993
spec 6239 6147 6240
spec 6236 5 6241
subst 6211 6222 6213 6233 6242
subst 6211 6213 6153 6220 6243
refl 6206
law 6245
subst 6210 6205 6153 6244 6246
+ 6178 1
+ 6176 6234
= 6248 6249
* 449 449
* 127 6251
* 17 6252
+ 6253 5
+ 6254 1
+ 6253 8
= 6255 6256
all 6257
spec 23 6151 993
spec 6258 6152 6259
spec 6250 5 6260
subst 6204 6206 6154 6247 6261
refl 6199
law 6263
subst 6203 6198 6154 6262 6264
+ 6179 1
+ 6173 6248
= 6266 6267
* 17 5331
+ 6269 5
+ 6270 1
+ 6269 8
= 6271 6272
all 6273
spec 23 6148 993
spec 6274 6164 6275
spec 6268 5 6276
subst 6197 6199 6155 6265 6277
refl 6192
law 6279
subst 6196 6191 6155 6278 6280
+ 6180 1
+ 6171 6266
= 6282 6283
* 112 449
* 17 6285
+ 6286 5
+ 6287 1
+ 6286 8
= 6288 6289
all 6290
spec 23 6146 993
spec 6291 6165 6292
spec 6284 5 6293
subst 6190 6192 6156 6281 6294
refl 6185
law 6296
subst 6189 6184 6156 6295 6297
+ 6181 1
+ 6169 6282
= 6299 6300
+ 6221 1
+ 6147 8
= 6302 6303
all 6304
spec 23 64 993
spec 6305 6166 6306
spec 6301 5 6307
subst 6183 6185 6157 6298 6308
= 6161 42
= 6160 1
+ 6148 17
+ 64 6312
+ 51 112
* 6313 6314
+ 6173 112
+ 6169 6316
* 6317 5652
= 6318 1
+ 64 6146
+ 6320 6165
+ 6169 6171
+ 6322 1
+ 6169 6195
= 6323 6324
spec 6305 6146 6306
spec 6325 6165 6326
* 64 6314
* 6312 6314
+ 6328 6329
* 6169 5652
* 6316 5652
+ 6331 6332
= 6333 1
+ 6320 6329
+ 6322 6332
= 6336 6323
= 6332 1
+ 6148 6151
+ 6339 6152
+ 6173 6176
+ 6341 1
+ 6173 6209
= 6342 6343
spec 6274 6151 6275
spec 6344 6152 6345
* 6148 6314
* 17 6314
+ 6347 6348
* 6173 5652
* 112 5652
+ 6350 6351
= 6352 1
+ 6339 6348
+ 6341 6351
= 6355 6342
= 6351 1
+ 5506 6147
* 112 51
+ 6359 6172
= 6360 6227
spec 53 17 993
refl 6358
law 6363
subst 6361 5506 17 6362 6364
* 112 216
+ 6359 338
= 6366 6367
* 127 8
* 127 5
+ 6370 6016
= 6369 6371
all 6372
spec 74 17 993
spec 6373 51 6374
spec 6368 112 6375
subst 6357 6358 6152 6365 6376
refl 6354
law 6378
subst 6356 6348 6152 6377 6379
+ 1 6351
= 6352 6381
= 6350 1
* 6148 51
* 6148 112
+ 6384 6385
* 6173 51
* 6173 127
+ 6387 6388
= 6389 1
+ 6148 6385
+ 6173 6388
= 6392 6202
= 6388 1
* 6147 112
* 1 6395
* 6172 127
* 5 6397
= 6398 59
* 6172 1
* 112 6016
= 6400 6401
* 6370 1
* 127 59
= 6403 6404
all 6405
spec 86 17 993
spec 6406 112 6407
spec 6402 112 6408
refl 6396
law 6410
subst 6399 6395 6150 6409 6411
* 6173 1
* 5 6400
= 6413 6414
spec 85 6147 6013
spec 6415 112 6416
subst 6394 6396 6151 6412 6417
refl 6391
law 6419
subst 6393 6385 6151 6418 6420
+ 1 6388
= 6389 6422
spec 53 6148 993
refl 6386
law 6425
subst 6423 6384 6148 6424 6426
subst 6390 6391 6339 6421 6427
* 6173 216
+ 6387 6413
= 6429 6430
* 6269 8
* 6269 5
* 6269 1
+ 6433 6434
= 6432 6435
all 6436
spec 74 6148 993
spec 6437 51 6438
spec 6431 112 6439
subst 6383 6386 6339 6428 6440
refl 6349
law 6442
subst 6382 6347 6339 6441 6443
subst 6353 6354 6340 6380 6444
* 6316 1
+ 6413 338
= 6446 6447
* 6270 1
+ 6434 59
= 6449 6450
all 6451
spec 80 6148 993
spec 6452 17 6453
spec 6448 6314 6454
subst 6338 6349 6340 6445 6455
subst 6338 6340 6165 6346 6456
refl 6335
law 6458
subst 6337 6329 6165 6457 6459
+ 1 6332
= 6333 6461
= 6331 1
* 64 51
* 64 112
+ 6464 6465
* 6169 51
* 6169 127
+ 6467 6468
= 6469 1
+ 64 6465
+ 6169 6468
= 6472 6188
* 6169 1
* 5 70
= 6474 6475
spec 85 5 6013
spec 6476 112 6477
refl 6471
law 6479
subst 6473 6465 6146 6478 6480
+ 1 6468
= 6469 6482
spec 53 64 993
refl 6466
law 6485
subst 6483 6464 64 6484 6486
subst 6470 6471 6320 6481 6487
* 6169 216
+ 6467 6474
= 6489 6490
* 6147 8
* 6147 5
* 6147 1
+ 6493 6494
= 6492 6495
all 6496
spec 74 64 993
spec 6497 51 6498
spec 6491 112 6499
subst 6463 6466 6320 6488 6500
refl 6330
law 6502
subst 6462 6328 6320 6501 6503
subst 6334 6335 6321 6460 6504
* 6317 1
+ 6474 6446
= 6506 6507
* 6221 1
+ 6494 59
= 6509 6510
all 6511
spec 80 64 993
spec 6512 6312 6513
spec 6508 6314 6514
subst 6319 6330 6321 6505 6515
subst 6319 6321 6167 6327 6516
* 6313 383
* 6317 641
= 6519 6506
= 641 1
+ 112 51
spec 5909 51 5910
= 1 5684
= 5684 1
+ 112 0
s 6526
= 5691 193
add0 112
law 6529
refl 6527
law 6531
subst 6528 6526 112 6530 6532
addS 112 0
law 6534
subst 6525 6527 383 6533 6535
refl 6522
law 6537
subst 6524 6522 383 6536 6538
subst 6521 6522 6314 6523 6539
refl 6518
law 6541
subst 6520 383 6314 6540 6542
* 1 641
= 6160 6544
= 6159 1
+ 64 6148
+ 6547 17
+ 6169 6173
+ 6549 1
+ 6169 6202
= 6550 6551
spec 6305 6148 6306
spec 6552 17 6553
= 6159 3140
= 6158 1
* 1 6212
* 5 25
+ 6169 59
= 6558 6559
spec 73 5 5557
spec 6560 6147 6561
= 6158 59
= 6141 1
= 6141 42
= 6016 6008
spec 66 112 993
spec 6566 17 6567
refl 526
law 6569
subst 6565 433 6147 6568 6570
subst 6564 6221 6212 6230 6571
refl 529
law 6573
subst 6563 526 6212 6572 6574
subst 6556 6557 6547 6562 6575
refl 530
law 6577
subst 6555 529 6547 6576 6578
subst 6546 6548 6313 6554 6579
refl 531
law 6581
subst 6545 530 6313 6580 6582
subst 6311 6518 6315 6543 6583
subst 6311 6315 6167 6517 6584
refl 532
law 6586
subst 6310 531 6167 6585 6587
subst 6163 6168 6157 6309 6588
subst 6162 532 6157 6589 6587
+ 6151 6212
+ 6148 6591
+ 6146 6592
+ 64 6593
+ 17 6594
+ 17 6172
+ 6176 6596
+ 6173 6597
+ 6171 6598
+ 6169 6599
+ 112 6600
= 6601 1
+ 17 6593
+ 64 6603
+ 112 6599
+ 6169 6605
= 6606 6188
= 6605 1
+ 17 6592
+ 6146 6609
+ 112 6598
+ 6171 6611
= 6612 6195
= 6611 1
+ 17 6591
+ 6148 6615
+ 112 6597
+ 6173 6617
= 6618 6202
= 6617 1
+ 6151 6213
+ 112 6596
+ 6176 6622
= 6623 6209
refl 6621
law 6625
subst 6624 6213 6153 6220 6626
+ 112 6209
+ 6176 113
= 6628 6629
spec 6217 6151 6218
spec 6630 6212 6631
subst 6620 6621 6154 6627 6632
refl 6616
law 6634
subst 6619 6615 6154 6633 6635
+ 112 6202
+ 6173 113
= 6637 6638
spec 6217 6148 6218
spec 6639 6591 6640
subst 6614 6616 6155 6636 6641
refl 6610
law 6643
subst 6613 6609 6155 6642 6644
+ 112 6195
+ 6171 113
= 6646 6647
spec 6217 6146 6218
spec 6648 6592 6649
subst 6608 6610 6156 6645 6650
refl 6604
law 6652
subst 6607 6603 6156 6651 6653
+ 112 6188
+ 6169 113
= 6655 6656
spec 6217 64 6218
spec 6657 6593 6658
subst 6602 6604 6157 6654 6659
= 6143 113
= 6142 1
* 1 112
+ 1 6663
+ 51 6664
* 6665 6212
* 5 127
+ 5 6667
+ 51 6668
* 6669 6596
= 6670 1
+ 6146 6339
+ 64 6672
+ 6212 6673
+ 6171 6341
+ 6169 6675
+ 6596 6676
= 6677 1
+ 6151 6147
+ 6148 6679
+ 6146 6680
+ 64 6681
+ 5 6682
+ 6176 6172
+ 6173 6684
+ 6171 6685
+ 6169 6686
+ 17 6687
= 6688 1
+ 5 6681
+ 64 6690
+ 17 6686
+ 6169 6692
= 6693 6188
= 6692 1
+ 5 6680
+ 6146 6696
+ 17 6685
+ 6171 6698
= 6699 6195
= 6698 1
+ 5 6679
+ 6148 6702
+ 17 6684
+ 6173 6704
= 6705 6202
+ 17 6209
+ 6176 25
= 6707 6708
spec 5762 6151 5763
spec 6709 6147 6710
refl 6703
law 6712
subst 6706 6702 6591 6711 6713
+ 17 6202
+ 6173 25
= 6715 6716
spec 5762 6148 5763
spec 6717 6679 6718
subst 6701 6703 6592 6714 6719
refl 6697
law 6721
subst 6700 6696 6592 6720 6722
+ 17 6195
+ 6171 25
= 6724 6725
spec 5762 6146 5763
spec 6726 6680 6727
subst 6695 6697 6593 6723 6728
refl 6691
law 6730
subst 6694 6690 6593 6729 6731
+ 17 6188
+ 6169 25
= 6733 6734
spec 5762 64 5763
spec 6735 6681 6736
subst 6689 6691 6594 6732 6737
+ 6147 6673
+ 5 6739
+ 6172 6676
+ 17 6741
= 6742 25
= 6741 1
+ 6147 6672
+ 64 6745
+ 6172 6675
+ 6169 6747
= 6748 6188
= 6747 1
+ 6147 6339
+ 6146 6751
+ 6172 6341
+ 6171 6753
= 6754 6195
= 6753 1
+ 6147 6151
+ 6148 6757
+ 6172 6176
+ 6173 6759
= 6760 6202
spec 6228 6151 6229
refl 6758
law 6763
subst 6761 6757 6679 6762 6764
+ 6172 6202
+ 6173 6226
= 6766 6767
+ 5331 8
+ 5331 1
+ 5 6770
= 6769 6771
all 6772
spec 34 6147 993
spec 6773 6148 6774
spec 6768 6151 6775
subst 6756 6758 6680 6765 6776
refl 6752
law 6778
subst 6755 6751 6680 6777 6779
+ 6172 6195
+ 6171 6226
= 6781 6782
spec 6773 6146 6774
spec 6783 6339 6784
subst 6750 6752 6681 6780 6785
refl 6746
law 6787
subst 6749 6745 6681 6786 6788
+ 6172 6188
+ 6169 6226
= 6790 6791
spec 6773 64 6774
spec 6792 6672 6793
subst 6744 6746 6682 6789 6794
refl 6740
law 6796
subst 6743 6739 6682 6795 6797
+ 6596 1
+ 17 6226
= 6799 6800
spec 5409 6147 5410
spec 6801 6673 6802
subst 6678 6740 6683 6798 6803
subst 6678 6683 6594 6738 6804
* 51 6212
* 6664 6212
+ 6806 6807
* 51 6596
* 6668 6596
+ 6809 6810
= 6811 1
+ 6212 6807
+ 6596 6810
= 6814 6799
= 6810 1
+ 6146 6151
+ 6547 6817
+ 6171 6176
+ 6549 6819
= 6820 1
+ 6148 6817
+ 64 6822
+ 6173 6819
+ 6169 6824
= 6825 6188
+ 6173 6195
+ 6171 6202
= 6827 6828
+ 6269 1
+ 5 6830
= 6272 6831
all 6832
spec 34 6148 993
spec 6833 6146 6834
spec 6829 6151 6835
refl 6823
law 6837
subst 6826 6822 6672 6836 6838
spec 6552 6817 6553
subst 6821 6823 6673 6839 6840
* 6663 6212
+ 6557 6842
* 5 6596
* 6667 6596
+ 6844 6845
= 6846 1
+ 6547 6842
+ 6549 6845
= 6849 6550
= 6845 1
* 6663 5
* 6663 6147
+ 6852 6853
* 6667 17
* 6667 6172
+ 6855 6856
= 6857 1
+ 6146 6853
+ 6171 6856
= 6860 6195
= 6856 1
* 112 6147
* 1 6863
* 127 6172
* 5 6865
= 6866 59
= 6865 1
* 433 112
* 6140 127
= 6870 6008
refl 6869
law 6872
subst 6871 433 6147 6568 6873
= 1 6870
* 6140 1
* 127 338
= 6876 6877
all 6030
spec 86 112 993
spec 6879 17 6880
spec 6878 112 6881
subst 6875 6869 6863 6882 6873
subst 6868 6869 6395 6874 6883
subst 6868 6395 6150 6409 6884
refl 6864
law 6886
subst 6867 6863 6150 6885 6887
* 6667 1
* 5 6016
= 6889 6890
spec 85 112 6013
spec 6891 6147 6892
subst 6862 6864 6151 6888 6893
refl 6859
law 6895
subst 6861 6853 6151 6894 6896
+ 1 6856
= 6857 6898
= 6855 1
* 1 148
* 5 146
= 6902 59
spec 6566 5 6567
refl 6901
law 6905
subst 6903 148 6145 6904 6906
spec 6891 5 6892
subst 6900 6901 6146 6907 6908
refl 6854
law 6910
subst 6899 6852 6146 6909 6911
subst 6858 6859 6817 6897 6912
* 6667 25
+ 6855 6889
= 6914 6915
* 17 449
* 6917 8
* 6917 5
* 6917 1
+ 6919 6920
= 6918 6921
all 6922
spec 74 6663 993
spec 6923 5 6924
spec 6916 6147 6925
subst 6851 6854 6817 6913 6926
refl 6848
law 6928
subst 6850 6842 6817 6927 6929
+ 1 6845
= 6846 6931
refl 6843
law 6933
subst 6932 6557 6547 6562 6934
subst 6847 6848 6818 6930 6935
* 6668 1
+ 59 6889
= 6937 6938
spec 79 6663 5583
spec 6939 6212 6940
subst 6816 6843 6818 6936 6941
subst 6816 6818 6673 6841 6942
refl 6813
law 6944
subst 6815 6807 6673 6943 6945
+ 1 6810
= 6811 6947
= 6809 1
* 51 6147
+ 217 6950
* 51 6172
+ 1565 6952
= 6953 1
+ 5 6950
+ 17 6952
= 6956 25
spec 56 6147 993
refl 6955
law 6959
subst 6957 6950 6147 6958 6960
+ 1 6952
= 6953 6962
spec 56 5 993
refl 6951
law 6965
subst 6963 217 5 6964 6966
subst 6954 6955 6212 6961 6967
* 51 25
+ 1565 55
= 6969 6970
* 51 8
+ 217 55
= 6972 6973
all 6974
spec 74 51 993
spec 6975 5 6976
spec 6971 6147 6977
subst 6949 6951 6212 6968 6978
refl 6808
law 6980
subst 6948 6806 6212 6979 6981
subst 6812 6813 6674 6946 6982
* 6669 1
+ 55 6937
= 6984 6985
spec 5675 6664 5676
spec 6986 6212 6987
subst 6671 6808 6674 6983 6988
subst 6671 6674 6594 6805 6989
* 6665 526
* 6669 6141
= 6992 6984
refl 6991
law 6994
subst 6993 526 6212 6572 6995
* 1 6141
= 6142 6997
= 746 1
+ 6664 51
+ 6668 51
= 7001 1
+ 51 6663
+ 1 7003
+ 5 216
+ 51 8
= 7005 7006
spec 34 1 993
spec 33 51 7008
spec 7007 6663 7009
+ 6663 51
+ 1 7011
+ 6667 51
+ 5 7013
= 7014 8
+ 6667 1
+ 1 6667
= 7016 7017
spec 15 6663 993
spec 7018 51 7019
refl 7012
law 7021
subst 7015 7011 7003 7020 7022
+ 6668 1
+ 5 7016
= 7024 7025
spec 22 6663 5452
spec 7026 51 7027
subst 7002 7012 7004 7023 7028
subst 7002 7004 6665 7010 7029
s 6664
= 1 7001
+ 6664 0
s 7033
+ 6668 0
s 7035
= 7036 193
add0 6664
law 7038
refl 7034
law 7040
subst 7037 7033 6664 7039 7041
addS 6664 0
law 7043
subst 7002 7034 7031 7042 7044
refl 7000
law 7046
subst 7032 7000 7031 7045 7047
= 746 193
= 648 1
* 6314 1
* 5652 5
= 7052 1
+ 55 338
+ 217 6370
= 7055 1
+ 1 338
+ 5 6370
= 7058 8
spec 6566 1 6567
refl 7057
law 7061
subst 7059 338 6663 7060 7062
+ 1 6370
= 7055 7064
refl 7054
law 7066
subst 7065 55 1 6075 7067
subst 7056 7057 6664 7063 7068
* 5652 1
+ 55 6016
= 7070 7071
spec 5675 112 5676
spec 7072 1 7073
subst 7053 7054 6664 7069 7074
= 648 64
refl 388
law 7077
subst 7076 383 6314 6540 7078
subst 7050 7051 6664 7075 7079
refl 525
law 7081
subst 7049 388 6664 7080 7082
subst 6999 7031 7000 7048 7083
subst 6999 7000 6665 7030 7084
refl 527
law 7086
subst 6998 525 6665 7085 7087
subst 6662 6991 6666 6996 7088
subst 6662 6666 6594 6990 7089
refl 528
law 7091
subst 6661 527 6594 7090 7092
subst 6144 6595 6157 6660 7093
subst 6144 6157 532 6590 7094
gen 7095
gen 7096
gen 7097
gen 7098
mp 537 6139 7099
intro 7100
imp 504 4848
all 7102
imp 7103 89
all 7104
imp 7105 89
imp 204 7106
all 7107
spec 7107 1 993
spec 92 1 993
mp 92 7109 7110
intro 7111
imp 387 4848
all 7113
imp 7114 89
all 7115
imp 7116 89
imp 464 7117
imp 7107 7118
all 7119
= 7 0
imp 7121 89
all 7122
imp 7123 89
imp 7124 515
all 7125
imp 7126 89
all 7127
imp 7128 89
imp 97 7129
ind 7107
* 6 112
s 7132
* 7133 1
* 237 0
s 7135
= 7134 7136
imp 7137 89
all 7138
imp 7139 89
imp 7124 7140
all 7141
spec 7127 0 993
spec 181 1 993
imp 97 186
imp 235 7145
= 745 17
imp 7147 89
all 7148
imp 7149 89
imp 108 1658
imp 7150 7151
all 7152
spec 125 193 993
spec 7153 0 7154
spec 7146 1 7155
mp 7124 7156 993
spec 97 1 993
mp 97 7157 7158
mp 180 7144 7159
intro 7160
dne 7161
intro 7162
gen 7163
mp 7142 7143 7164
intro 7165
intro 7166
mp 7130 7131 7167
spec 4021 5 4022
mp 102 7169 4024
mp 464 7170 993
mp 204 993 7171
= 7 641
imp 7173 89
all 7174
imp 7175 89
* 3501 17
s 7177
= 4858 7178
imp 7179 89
all 7180
imp 7181 89
imp 7176 7182
all 7183
imp 7184 89
all 7185
imp 7186 89
* 469 5
= 7188 5070
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
= 113 112
imp 7195 89
all 7196
imp 7197 89
* 594 5
= 7199 5081
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 4839 7206
imp 5009 7207
imp 3499 7208
imp 3496 7209
imp 3024 952
imp 329 7211
all 7212
* 765 5
s 5106
= 7214 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 464 7222
imp 3626 7223
imp 7213 7224
imp 3545 7225
all 7226
= 216 599
imp 7228 89
all 7229
imp 7230 89
imp 448 841
imp 329 7232
all 7233
* 798 5
* 2693 1
s 7236
= 7235 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 464 7244
imp 460 7245
imp 7234 7246
imp 7231 7247
all 7248
all 7249
spec 485 112 993
spec 7250 17 7251
spec 7227 17 7252
spec 7210 5 7253
mp 444 7254 993
mp 456 7255 993
spec 92 17 993
mp 7198 7256 7257
mp 820 7258 993
= 7 643
imp 7260 89
all 7261
imp 7262 89
* 5211 17
s 7264
= 5243 7265
imp 7266 89
all 7267
imp 7268 89
imp 7263 7269
all 7270
imp 7271 89
all 7272
imp 7273 89
= 7 869
imp 7275 89
all 7276
imp 7277 89
* 3770 1
* 3801 17
s 7280
= 7279 7281
imp 7282 89
all 7283
imp 7284 89
imp 7278 7285
all 7286
imp 7287 89
all 7288
imp 7289 89
* 127 7265
+ 7291 17
* 5211 7292
s 7293
= 5243 7294
imp 7295 89
all 7296
imp 7297 89
imp 7263 7298
all 7299
* 17 5070
+ 7301 1
spec 7288 7302 993
* 798 1
= 7304 5
imp 7305 89
all 7306
imp 7307 89
s 5321
* 4907 7309
* 112 7309
+ 7311 5
* 3501 7312
s 7313
= 1 7294
* 5211 1
s 7316
* 127 7317
+ 7318 1
* 5211 7319
s 7320
* 5213 7317
= 7321 7322
* 3801 1
s 7324
* 5 7325
+ 7326 1
* 3801 7327
s 7328
* 3801 5
s 7330
* 7331 7325
= 7329 7332
all 7333
spec 496 3501 993
spec 7334 112 7335
spec 7323 5 7336
refl 7314
law 7338
subst 7315 7314 7310 7337 7339
= 1 127
imp 7341 89
* 5213 7265
= 5243 7343
imp 7344 89
all 7345
imp 7346 89
* 3801 449
s 7348
= 7304 7349
imp 7350 89
all 7351
imp 7352 89
* 7349 5
= 7304 7354
imp 7355 89
all 7356
imp 7357 89
imp 7353 7358
= 5163 17
imp 7360 89
all 7361
imp 7362 89
= 5163 69
imp 7364 89
all 7365
imp 7366 89
imp 7363 7367
all 7368
* 193 251
s 7370
spec 349 7371 993
spec 7369 4907 7372
spec 7359 7309 7373
= 7 449
imp 7375 89
all 7376
imp 7377 89
= 7279 7349
imp 7379 89
all 7380
imp 7381 89
imp 5240 7382
spec 7383 1 993
spec 209 127 4791
spec 352 1 993
spec 351 127 7386
mp 7263 7387 993
mp 2857 7385 7388
mp 7342 7389 993
mp 7378 7384 7390
mp 5247 7374 7391
mp 7347 993 7392
intro 7393
* 3801 112
s 7395
* 7349 7396
= 7279 7397
imp 7398 89
all 7399
imp 7400 89
subst 4257 1 127 993 4380
* 869 770
s 7403
* 7404 1
= 7405 5
imp 7406 89
all 7407
imp 7408 89
* 7309 4907
= 1 7343
* 5213 1
* 1 5213
= 7412 7413
spec 66 4907 993
spec 7414 7309 7415
refl 7310
law 7417
subst 7411 7310 7410 7416 7418
* 2663 1
= 7420 7265
imp 7421 89
all 7422
imp 7423 89
= 7405 7396
imp 7425 89
all 7426
imp 7427 89
* 7396 5
= 7405 7429
imp 7430 89
all 7431
imp 7432 89
imp 7428 7433
* 999 803
s 7435
* 7436 1
= 7437 17
imp 7438 89
all 7439
imp 7440 89
= 7437 69
imp 7442 89
all 7443
imp 7444 89
imp 7441 7445
all 7446
spec 349 2634 993
spec 7447 7309 7448
spec 7434 4907 7449
* 2634 17
= 7451 7309
spec 7422 17 993
mp 7452 7453 993
intro 7454
mp 7424 7450 7455
subst 7409 7410 7310 7419 7456
subst 7401 127 1 7402 7457
mp 7347 993 7458
intro 7459
mp 7342 7394 7460
intro 7461
dne 7462
subst 7308 7310 7314 7340 7463
intro 7464
gen 7465
mp 7300 7303 7466
intro 7467
mp 7290 993 7468
intro 7469
gen 7470
mp 7191 993 7471
intro 7472
dne 7473
mp 7274 993 7474
intro 7475
gen 7476
mp 7194 7259 7477
intro 7478
dne 7479
mp 7187 993 7480
intro 7481
gen 7482
mp 7105 7172 7483
intro 7484
dne 7485
intro 7486
intro 7487
gen 7488
mp 7120 7168 7489
mp 7108 7112 7490
intro 7491
intro 7492
gen 7493
gen 7494
mp 524 7101 7495
intro 7496
s 148
* 17 7498
+ 7499 5
* 112 7500
s 7501
= 7502 1
* 17 17
* 5 7504
* 1 7505
* 1 17
+ 7507 6169
+ 7506 7508
+ 51 7509
s 433
* 7511 7498
= 1 7512
= 7512 1
+ 51 6169
+ 51 7507
* 7515 7516
+ 51 6147
+ 51 6145
* 7518 7519
= 7520 1
+ 7506 6169
+ 7516 7522
* 5 6150
+ 7524 6147
+ 7519 7525
= 7526 1
+ 7507 7522
+ 51 7528
+ 6145 7525
+ 51 7530
= 7531 216
+ 7524 1
+ 6145 7533
+ 6145 1
+ 7524 7535
= 7534 7536
+ 6170 8
+ 6170 1
+ 5 7539
= 7538 7540
all 7541
spec 34 7507 993
spec 7542 7506 7543
spec 7537 6169 7544
refl 7529
law 7546
subst 7532 7528 7509 7545 7547
+ 7519 1
+ 51 7535
= 7549 7550
+ 5671 1
= 7552 7006
all 7553
spec 23 51 993
spec 7554 7507 7555
spec 7551 7522 7556
subst 7527 7529 7510 7548 7557
* 51 7516
* 6169 7516
+ 7559 7560
* 51 7519
* 6147 7519
+ 7562 7563
= 7564 1
+ 7516 7560
+ 7519 7563
= 7567 7549
= 7563 1
+ 6169 7506
+ 6147 1
+ 1 6147
= 7571 7572
spec 15 6169 993
spec 7573 7506 7574
* 6169 7507
+ 6467 7576
* 6147 51
* 6147 6145
+ 7578 7579
= 7580 1
+ 6169 7576
+ 6147 7579
= 7583 7571
= 7579 1
* 1 7504
* 5 7586
* 5 6149
* 17 7588
= 7589 1
* 64 7504
spec 6476 7504 6477
* 59 7504
* 69 6149
* 1 6149
= 7594 7595
= 70 7507
spec 66 5 993
spec 7597 1 7598
refl 7593
law 7600
subst 7596 59 64 7599 7601
= 1 7594
* 148 1
* 112 59
= 7604 7605
all 7606
spec 86 5 993
spec 7607 1 7608
spec 84 7504 7609
subst 7603 7593 7587 7610 7601
subst 7590 7593 7591 7602 7611
subst 7590 7591 7506 7592 7612
* 17 7507
* 5 7614
* 112 6145
* 17 7616
= 7617 70
= 7616 1
* 7507 17
* 6145 1
* 5 338
= 7621 7622
spec 85 17 6013
spec 7623 17 7624
* 70 17
* 148 112
= 7627 6663
= 338 6663
spec 66 17 993
spec 7629 1 7630
refl 7626
law 7632
subst 7628 70 7507 7631 7633
= 1 7627
spec 6406 1 6407
spec 7606 17 7636
subst 7635 7626 7614 7637 7633
subst 7619 7626 7620 7634 7638
subst 7619 7620 7586 7625 7639
refl 7615
law 7641
subst 7618 7614 7586 7640 7642
* 17 338
= 6494 7644
spec 7607 17 7608
spec 7645 7507 7646
subst 7585 7615 7587 7643 7647
subst 7585 7587 7506 7613 7648
refl 7582
law 7650
subst 7584 7576 7506 7649 7651
+ 1 7579
= 7580 7653
spec 53 6169 993
refl 7577
law 7656
subst 7654 6467 6169 7655 7657
subst 7581 7582 7570 7652 7658
* 6147 216
+ 7578 6494
= 7660 7661
* 6172 8
* 6172 5
+ 7664 6400
= 7663 7665
all 7666
spec 74 6169 993
spec 7667 51 7668
spec 7662 7507 7669
subst 7569 7577 7570 7659 7670
subst 7569 7570 7522 7575 7671
refl 7566
law 7673
subst 7568 7560 7522 7672 7674
+ 1 7563
= 7564 7676
= 7562 1
* 51 51
* 51 7507
+ 7679 7680
* 51 6145
+ 7679 7682
= 7683 1
+ 51 7680
+ 51 7682
= 7686 216
spec 56 7507 993
refl 7685
law 7689
subst 7687 7680 7507 7688 7690
+ 1 7682
= 7683 7692
spec 56 51 993
refl 7681
law 7695
subst 7693 7679 51 7694 7696
subst 7684 7685 7516 7691 7697
* 51 216
+ 7679 55
= 7699 7700
spec 6975 51 6976
spec 7701 7507 7702
subst 7678 7681 7516 7698 7703
refl 7561
law 7705
subst 7677 7559 7516 7704 7706
subst 7565 7566 7523 7675 7707
* 7518 1
+ 55 6494
= 7709 7710
spec 5675 6169 5676
spec 7711 7516 7712
subst 7521 7561 7523 7708 7713
subst 7521 7523 7510 7558 7714
* 7515 487
* 7518 7498
= 7717 7709
= 7498 1
+ 7507 51
+ 1 6145
= 7535 7721
spec 15 7507 993
spec 7722 51 7723
s 7507
+ 6145 51
= 1 7726
= 7726 1
+ 7507 0
s 7729
+ 6145 0
s 7731
= 7732 193
add0 7507
law 7734
refl 7730
law 7736
subst 7733 7729 7507 7735 7737
addS 7507 0
law 7739
subst 7728 7730 7725 7738 7740
refl 7720
law 7742
subst 7727 7720 7725 7741 7743
= 7498 193
refl 487
law 7746
subst 7745 70 7507 7631 7747
subst 7719 7725 7720 7744 7748
subst 7719 7720 7516 7724 7749
refl 7716
law 7751
subst 7718 487 7516 7750 7752
* 1 7498
= 7512 7754
= 7511 1
+ 6169 51
spec 7573 51 7574
s 6169
+ 6147 51
= 1 7760
= 7760 1
+ 6169 0
s 7763
+ 6147 0
s 7765
= 7766 193
add0 6169
law 7768
refl 7764
law 7770
subst 7767 7763 6169 7769 7771
addS 6169 0
law 7773
subst 7762 7764 7759 7772 7774
refl 7757
law 7776
subst 7761 7757 7759 7775 7777
= 7511 193
spec 7629 5 7630
refl 492
law 7781
subst 7779 69 6169 7780 7782
subst 7756 7759 7757 7778 7783
subst 7756 7757 7515 7758 7784
refl 493
law 7786
subst 7755 492 7515 7785 7787
subst 7514 7716 7517 7753 7788
subst 7514 7517 7510 7715 7789
subst 7513 493 7510 7790 7787
+ 7509 51
+ 6145 6147
+ 7524 7793
+ 7794 51
= 7795 1
+ 51 7508
+ 7506 7797
+ 7524 216
+ 51 7533
= 7799 7800
* 17 6175
+ 7802 8
+ 7802 1
+ 5 7804
= 7803 7805
all 7806
spec 34 7506 993
spec 7807 51 7808
spec 7801 7508 7809
+ 7508 51
+ 7506 7811
+ 7793 51
+ 7524 7813
= 7814 7533
= 7813 1
+ 7507 7515
+ 6145 216
= 7818 7550
spec 7542 51 7543
spec 7819 6169 7820
+ 7507 7757
+ 6145 7760
= 7823 7535
refl 7822
law 7825
subst 7824 7757 7515 7758 7826
+ 7793 1
+ 6145 7571
= 7828 7829
+ 6170 5
+ 7831 1
= 7832 7538
all 7833
spec 23 7507 993
spec 7834 6169 7835
spec 7830 51 7836
subst 7816 7822 7817 7827 7837
subst 7816 7817 7797 7821 7838
refl 7812
law 7840
subst 7815 7811 7797 7839 7841
+ 7794 1
+ 7524 7828
= 7843 7844
+ 7802 5
+ 7846 1
= 7847 7803
all 7848
spec 23 7506 993
spec 7849 7508 7850
spec 7845 51 7851
subst 7796 7812 7798 7842 7852
subst 7796 7798 7510 7810 7853
s 7509
= 1 7795
+ 7509 0
s 7857
+ 7794 0
s 7859
= 7860 193
add0 7509
law 7862
refl 7858
law 7864
subst 7861 7857 7509 7863 7865
addS 7509 0
law 7867
subst 7796 7858 7855 7866 7868
refl 7792
law 7870
subst 7856 7792 7855 7869 7871
= 7502 193
= 7501 1
* 1 6169
+ 7875 5
+ 1 7876
* 17 7877
* 5 6147
+ 7879 17
+ 5 7880
* 112 7881
= 7882 1
* 17 7876
+ 70 7884
* 112 7880
+ 148 7886
= 7887 1
+ 7507 7884
+ 6145 7886
= 7890 7535
= 7886 1
* 17 7875
+ 7893 69
* 112 7879
+ 7895 433
= 7896 1
+ 7506 69
+ 7524 433
= 7899 7533
refl 7898
law 7901
subst 7900 69 6169 7780 7902
+ 1 433
= 7896 7904
= 7895 1
* 17 6169
* 1 7907
* 5 6863
= 7909 59
= 6863 1
* 6169 17
spec 7645 17 7646
* 69 17
= 6869 6663
refl 7914
law 7916
subst 7915 69 6169 7780 7917
= 1 6869
* 433 1
* 112 70
= 7920 7921
spec 6406 5 6407
spec 7922 17 7923
subst 7919 7914 7907 7924 7917
subst 7911 7914 7912 7918 7925
subst 7911 7912 7505 7913 7926
refl 7908
law 7928
subst 7910 7907 7505 7927 7929
* 7507 6169
spec 7623 6169 7624
* 70 6169
* 148 6147
= 7934 6148
refl 7933
law 7936
subst 7935 70 7507 7631 7937
= 1 7934
spec 7606 6169 7636
subst 7939 7933 7893 7940 7937
subst 7906 7933 7931 7938 7941
subst 7906 7931 7908 7932 7942
subst 7906 7908 7506 7930 7943
refl 7894
law 7945
subst 7905 7893 7506 7944 7946
subst 7897 7898 7522 7903 7947
+ 7879 1
* 112 7949
+ 7895 338
= 7950 7951
spec 6373 7875 6374
spec 7952 5 7953
subst 7892 7894 7522 7948 7954
refl 7889
law 7956
subst 7891 7884 7522 7955 7957
+ 1 7886
= 7887 7959
refl 7885
law 7961
subst 7960 70 7507 7631 7962
subst 7888 7889 7528 7958 7963
spec 6373 1 6374
spec 5519 7876 7965
subst 7883 7885 7528 7964 7966
subst 7883 7528 7509 7545 7967
= 7501 338
= 7500 1
+ 7876 1
+ 7880 5
= 7972 1
+ 7875 13
+ 7879 8
+ 5 7949
= 7975 7976
* 17 6172
+ 7978 8
+ 7978 1
+ 5 7980
= 7979 7981
all 7982
spec 34 7875 993
spec 7983 1 7984
spec 7977 5 7985
+ 7875 8
+ 7879 18
= 7988 7949
refl 7987
law 7990
subst 7989 8 13 5720 7991
+ 7880 1
+ 7879 25
= 7993 7994
+ 7978 5
+ 7996 1
= 7997 7979
all 7998
spec 23 7875 993
spec 7999 5 8000
spec 7995 1 8001
subst 7973 7987 7974 7992 8002
subst 7973 7974 7877 7986 8003
= 7500 13
= 7499 1
* 5 7516
* 17 7519
= 8008 1
+ 5 7875
spec 4817 7875 4818
* 5 7507
+ 5503 8012
* 17 6145
+ 5506 8014
= 8015 1
+ 5 8012
+ 17 8014
= 8018 25
= 8014 1
* 64 17
spec 6476 17 6477
* 59 17
* 69 112
= 8024 6663
refl 8023
law 8026
subst 8025 59 64 7599 8027
= 1 8024
spec 84 17 7609
subst 8029 8023 8012 8030 8027
subst 8020 8023 8021 8028 8031
subst 8020 8021 7875 8022 8032
refl 8017
law 8034
subst 8019 8012 7875 8033 8035
+ 1 8014
= 8015 8037
refl 8013
law 8039
subst 8038 5503 5 5529 8040
subst 8016 8017 8010 8036 8041
spec 5536 7507 5537
subst 8009 8013 8010 8042 8043
subst 8009 8010 7876 8011 8044
= 7499 70
refl 488
law 8047
subst 8046 487 7516 7750 8048
subst 8006 8007 7876 8045 8049
refl 489
law 8051
subst 8005 488 7876 8050 8052
subst 7970 7971 7877 8004 8053
refl 490
law 8055
subst 7969 489 7877 8054 8056
subst 7874 7878 7509 7968 8057
refl 491
law 8059
subst 7873 490 7509 8058 8060
subst 7503 7855 7792 7872 8061
subst 7503 7792 7510 7854 8062
subst 7503 7510 493 7791 8063
gen 8064
gen 8065
gen 8066
mp 497 7497 8067
intro 8068
* 1689 5
* 2634 1
s 8071
= 8070 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
= 58 449
imp 8080 89
all 8081
spec 3498 193 993
spec 320 1 993
mp 320 8083 8084
= 113 127
imp 8086 89
all 8087
imp 8088 89
imp 715 186
imp 3337 8090
spec 7153 17 7154
spec 8091 112 8092
+ 193 5
= 8094 17
spec 502 5 993
+ 6 17
= 8097 1
+ 51 13
+ 168 5
= 1 8100
= 8100 1
+ 51 17
+ 8103 5
= 8104 1
+ 51 18
= 8106 216
refl 7006
law 8108
subst 8107 8 13 5720 8109
+ 8103 1
+ 51 25
= 8111 8112
spec 7554 5 7555
spec 8113 1 8114
subst 8105 7006 8099 8110 8115
= 8100 13
= 168 1
+ 5 51
spec 4817 51 4818
+ 17 51
= 1 8121
= 8121 1
+ 5 0
s 8124
+ 17 0
s 8126
= 8127 193
add0 5
law 8129
refl 8125
law 8131
subst 8128 8124 5 8130 8132
addS 5 0
law 8134
subst 8123 8125 6 8133 8135
refl 8119
law 8137
subst 8122 8119 6 8136 8138
subst 8118 8119 5671 8120 8139
refl 7
law 8141
subst 8117 6 5671 8140 8142
subst 8102 7552 8099 8116 8143
subst 8101 7 8099 8144 8142
+ 216 5
spec 7554 1 7555
spec 7553 5 8147
= 8097 42
= 6 1
+ 1 51
spec 15 1 993
spec 14 51 8152
= 1 8119
= 8119 1
+ 1 0
s 8156
= 8125 193
add0 1
law 8159
refl 8157
law 8161
subst 8158 8156 1 8160 8162
addS 1 0
law 8164
subst 8155 8157 193 8163 8165
refl 8151
law 8167
subst 8154 8151 193 8166 8168
subst 8150 8151 216 8153 8169
refl 8094
law 8171
subst 8149 193 216 8170 8172
subst 8098 8146 8099 8148 8173
subst 8098 8099 7 8145 8174
subst 8098 7 17 993 8175
mp 8095 8096 8176
intro 8177
mp 504 8093 8178
mp 8089 8179 993
mp 4839 8085 8180
* 3648 5
s 7420
= 8182 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
* 1689 1
* 1688 1688
* 1688 8192
s 8193
= 8191 8194
imp 8195 89
all 8196
= 216 1688
imp 8198 89
all 8199
imp 8200 89
spec 431 465 993
= 216 648
imp 8203 89
all 8204
imp 8205 89
imp 329 8206
imp 5017 8207
spec 336 168 993
spec 8208 449 8209
mp 5013 8210 5048
mp 3545 8211 993
mp 8201 8202 8212
* 643 770
s 8214
* 8215 5
s 7405
= 8216 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
* 641 17
* 641 3647
* 8225 8226
+ 8227 5
* 3648 8228
= 8229 8183
imp 8230 89
all 8231
imp 8232 89
* 383 5
* 383 1688
* 8234 8235
+ 8236 1
spec 8222 8237 993
* 1689 8237
* 2634 8236
s 8240
= 8239 8241
spec 8231 8236 993
= 8229 1
* 1689 8236
+ 8245 8191
* 3648 8227
+ 8247 8182
= 8248 1
+ 8245 8194
* 3647 3647
* 3647 8251
s 8252
+ 8247 8253
= 8254 1
* 593 8236
s 8256
+ 8245 8257
* 2547 8227
s 8259
+ 8247 8260
= 8261 1
+ 1689 593
* 8263 8236
s 8264
+ 3648 2547
* 8266 8227
s 8267
* 1 8227
s 8269
= 8268 8270
= 1 2663
= 2663 1
+ 383 168
* 8274 251
s 8275
+ 641 383
* 8277 599
s 8278
= 8279 1
+ 1688 593
s 8281
= 1 8266
+ 3648 1
+ 3647 1
s 8285
= 8284 8286
spec 11 1688 993
spec 8287 593 8288
refl 8263
law 8290
subst 8283 8263 8282 8289 8291
= 8279 193
* 8277 1
+ 651 388
= 8294 8295
+ 643 5
* 8297 1
+ 4253 59
= 8298 8299
all 8300
spec 80 383 993
spec 8301 168 8302
spec 8296 251 8303
refl 8276
law 8305
subst 8293 8275 8281 8304 8306
subst 8280 8282 8263 8292 8307
* 1 599
s 8309
= 2663 8310
+ 383 17
s 8312
= 1 8277
addS 383 17
law 8315
refl 8274
law 8317
subst 8314 8274 8313 8316 8318
= 643 193
+ 641 112
= 1 8321
refl 8312
law 8323
subst 8322 8312 127 993 8324
refl 641
law 8326
subst 8320 127 8312 8325 8327
subst 5683 8313 8274 8319 8328
refl 2634
law 8330
subst 8311 641 8274 8329 8331
subst 8273 8276 8263 8308 8332
subst 8272 2634 8263 8333 8331
refl 8265
law 8335
subst 8271 8263 2634 8334 8336
+ 8245 8256
s 8338
+ 8247 8259
s 8340
= 8341 193
= 1 8267
* 8266 1
* 3648 1
* 2547 1
+ 8345 8346
= 8344 8347
+ 8215 5
* 8349 1
* 8215 1
+ 8351 59
= 8350 8352
all 8353
spec 80 1689 993
spec 8354 593 8355
spec 8348 8236 8356
refl 8264
law 8358
subst 8343 8264 8338 8357 8359
refl 8339
law 8361
subst 8342 8338 8264 8360 8362
addS 8245 8256
law 8364
subst 8262 8339 8265 8363 8365
subst 8262 8265 8241 8337 8366
+ 8247 193
= 8254 8368
= 1 8259
= 8259 1
* 168 8234
* 251 8235
* 8372 8373
* 599 8226
* 1 8375
= 8376 8252
* 383 8225
= 1 8378
= 8378 1
* 168 5
* 383 8381
* 383 17
* 641 8383
= 8384 651
refl 8382
law 8386
subst 8385 8381 251 993 8387
+ 7879 6145
+ 6169 8389
+ 5 8390
= 1 8384
= 8384 1
+ 5 6169
* 6314 8394
* 5652 6152
= 8396 1
+ 8394 8389
+ 6152 1
+ 17 7571
= 8399 8400
spec 5409 6169 5410
spec 8401 8389 8402
* 51 8394
* 112 8394
+ 8404 8405
* 51 6152
* 127 6152
+ 8407 8408
= 8409 1
+ 8394 8405
+ 6152 8408
= 8412 8399
= 8408 1
+ 6145 7879
+ 1 6170
= 7539 8416
spec 15 6145 993
spec 8417 7879 8418
* 112 6169
+ 148 8420
* 127 6147
+ 146 8422
= 8423 1
+ 6145 8420
+ 6170 8422
= 8426 7539
= 8422 1
* 5 433
* 17 6140
= 8430 70
refl 8429
law 8432
subst 8431 433 6147 6568 8433
* 6145 17
* 6170 1
* 17 6016
= 8436 8437
spec 7607 112 7608
spec 8438 17 8439
* 148 17
* 146 112
= 8442 6663
refl 8441
law 8444
subst 8443 148 6145 6904 8445
= 1 8442
* 146 1
* 127 70
= 8448 8449
spec 6879 5 6880
spec 8450 17 8451
subst 8447 8441 8420 8452 8445
subst 8428 8441 8435 8446 8453
subst 8428 8435 8429 8440 8454
subst 8428 8429 7879 8434 8455
refl 8425
law 8457
subst 8427 8420 7879 8456 8458
+ 1 8422
= 8423 8460
refl 8421
law 8462
subst 8461 148 6145 6904 8463
subst 8424 8425 8415 8459 8464
* 127 25
+ 146 6016
= 8466 8467
* 449 8
+ 6018 5668
= 8469 8470
all 8471
spec 74 112 993
spec 8472 5 8473
spec 8468 6169 8474
subst 8414 8421 8415 8465 8475
subst 8414 8415 8389 8419 8476
refl 8411
law 8478
subst 8413 8405 8389 8477 8479
+ 1 8408
= 8409 8481
= 8407 1
* 51 6169
+ 217 8484
+ 1565 6950
= 8486 1
+ 5 8484
+ 17 6950
= 8489 25
spec 56 6169 993
refl 8488
law 8492
subst 8490 8484 6169 8491 8493
+ 1 6950
= 8486 8495
refl 8485
law 8497
subst 8496 217 5 6964 8498
subst 8487 8488 8394 8494 8499
spec 6971 6169 6977
subst 8483 8485 8394 8500 8501
refl 8406
law 8503
subst 8482 8404 8394 8502 8504
subst 8410 8411 8398 8480 8505
spec 7072 8394 7073
subst 8397 8406 8398 8506 8507
subst 8397 8398 8391 8403 8508
* 6314 8381
* 5652 8383
= 8511 7070
= 8383 1
* 8103 5
* 6314 17
= 8515 1
+ 217 69
+ 1565 433
= 8518 1
+ 5 69
+ 17 433
= 8521 25
refl 8520
law 8523
subst 8522 69 6169 7780 8524
= 8518 7904
refl 8517
law 8527
subst 8526 217 5 6964 8528
subst 8519 8520 8394 8525 8529
= 7051 7054
spec 5675 17 5676
spec 8531 5 8532
subst 8516 8517 8394 8530 8533
= 8383 7507
= 383 1
spec 3141 51 3142
= 1 6522
= 6522 1
= 6527 193
add0 17
law 8541
refl 8127
law 8543
subst 8540 8126 17 8542 8544
addS 17 0
law 8546
subst 8539 8127 168 8545 8547
refl 8121
law 8549
subst 8538 8121 168 8548 8550
subst 8536 8121 8103 8537 8551
refl 8381
law 8553
subst 8535 168 8103 8552 8554
subst 8513 8514 8394 8534 8555
refl 8510
law 8557
subst 8512 8381 8394 8556 8558
* 1 8383
= 8384 8560
subst 8561 383 6314 6540 8387
subst 8393 8510 8395 8559 8562
subst 8393 8395 8391 8509 8563
subst 8392 8382 8391 8564 8387
+ 5 6145
* 8103 8566
+ 17 6170
* 6314 8568
= 8569 1
+ 6169 7879
+ 8566 8571
+ 6147 7978
+ 8568 8573
= 8574 1
+ 6145 8571
+ 5 8576
+ 6170 8573
+ 17 8578
= 8579 25
= 8578 1
+ 6169 8415
+ 6170 7978
+ 6147 8583
= 8584 7571
refl 8582
law 8586
subst 8585 8415 8389 8419 8587
+ 6170 7571
+ 6147 7539
= 8589 8590
+ 6285 8
+ 6285 1
+ 5 8593
= 8592 8594
all 8595
spec 34 6145 993
spec 8596 6169 8597
spec 8591 7879 8598
subst 8581 8582 8390 8588 8599
refl 8577
law 8601
subst 8580 8576 8390 8600 8602
+ 8568 1
+ 17 7539
= 8604 8605
spec 5409 6145 5410
spec 8606 8571 8607
subst 8575 8577 8391 8603 8608
* 51 8566
* 17 8566
+ 8610 8611
* 51 8568
* 112 8568
+ 8613 8614
= 8615 1
+ 8566 8611
+ 8568 8614
= 8618 8604
= 8614 1
+ 69 8014
* 112 6170
+ 433 8622
= 8623 1
+ 6169 8014
+ 6147 8622
= 8626 7571
= 8622 1
* 6169 112
spec 7645 112 7646
* 433 127
= 8631 6008
refl 8024
law 8633
subst 8632 69 6169 7780 8634
= 1 8631
spec 7922 112 7923
subst 8636 8024 8014 8637 8634
subst 8628 8024 8629 8635 8638
subst 8628 8629 7879 8630 8639
refl 8625
law 8641
subst 8627 8014 7879 8640 8642
+ 1 8622
= 8623 8644
refl 8621
law 8646
subst 8645 69 6169 7780 8647
subst 8624 8625 8571 8643 8648
* 112 25
+ 433 338
= 8650 8651
spec 6373 5 6374
spec 8652 6145 8653
subst 8620 8621 8571 8649 8654
refl 8617
law 8656
subst 8619 8611 8571 8655 8657
+ 1 8614
= 8615 8659
= 8613 1
+ 217 7682
* 51 6170
+ 1565 8663
= 8664 1
+ 5 7682
+ 17 8663
= 8667 25
spec 56 6145 993
refl 8666
law 8670
subst 8668 7682 6145 8669 8671
+ 1 8663
= 8664 8673
refl 8662
law 8675
subst 8674 217 5 6964 8676
subst 8665 8666 8566 8672 8677
spec 6971 6145 6977
subst 8661 8662 8566 8678 8679
refl 8612
law 8681
subst 8660 8610 8566 8680 8682
subst 8616 8617 8572 8658 8683
spec 8531 8566 8532
subst 8570 8612 8572 8684 8685
subst 8570 8572 8391 8609 8686
* 8103 8234
* 6314 8225
= 8689 7051
= 8225 1
* 6314 5
* 5652 17
= 8693 1
+ 217 148
+ 1565 146
= 8696 1
+ 5 148
+ 17 146
= 8699 25
refl 8698
law 8701
subst 8700 148 6145 6904 8702
+ 1 146
= 8696 8704
refl 8695
law 8706
subst 8705 217 5 6964 8707
subst 8697 8698 8566 8703 8708
spec 7072 5 7073
subst 8694 8695 8566 8709 8710
= 8225 7507
refl 8234
law 8713
subst 8712 383 6314 6540 8714
subst 8691 8692 8566 8711 8715
refl 8688
law 8717
subst 8690 8234 8566 8716 8718
* 1 8225
= 8378 8720
refl 8372
law 8722
subst 8721 168 8103 8552 8723
subst 8380 8688 8567 8719 8724
subst 8380 8567 8391 8687 8725
subst 8380 8391 8382 8565 8726
subst 8380 8382 1688 8388 8727
subst 8379 8372 1688 8728 8723
* 3647 1
= 8730 8252
= 1 8375
= 8375 1
* 251 383
* 8734 1688
* 599 641
* 8736 3647
* 1 3647
= 8737 8738
* 599 1
= 8740 8309
spec 66 251 993
spec 8741 383 8742
refl 8735
law 8744
subst 8739 8734 1688 8743 8745
= 1 8737
* 8736 1
* 599 651
= 8748 8749
* 770 5
* 8751 1
* 770 59
= 8752 8753
all 8754
spec 86 251 993
spec 8755 383 8756
spec 8750 1688 8757
subst 8747 8735 8373 8758 8745
subst 8733 8735 8192 8746 8759
refl 8373
law 8761
subst 8732 8373 8192 8760 8762
refl 8193
law 8764
subst 8731 8192 8373 8763 8765
subst 8377 1688 8372 8729 8766
* 8225 1
* 2547 8768
* 8378 8740
= 8769 8770
* 2593 59
* 770 1
* 648 8773
= 8772 8774
all 8775
* 4249 59
* 1059 70
= 8777 8778
all 8779
all 8780
spec 439 168 993
spec 8781 251 8782
spec 8776 8234 8783
spec 8771 8235 8784
subst 8371 8374 8193 8767 8785
refl 8256
law 8787
subst 8370 8256 8193 8786 8788
refl 8250
law 8790
subst 8369 8193 8256 8789 8791
subst 8255 8258 8241 8367 8792
+ 8247 1
= 8248 8794
refl 8246
law 8796
subst 8795 8191 8194 993 8797
subst 8249 8250 8241 8793 8798
+ 8227 1
* 3648 8800
+ 8247 8345
= 8801 8802
* 8215 8
+ 8216 8351
= 8804 8805
all 8806
spec 74 1689 993
spec 8807 8236 8808
spec 8803 1 8809
subst 8244 8246 8241 8799 8810
mp 8242 8243 8811
intro 8812
mp 8233 8238 8813
intro 8814
mp 8224 993 8815
intro 8816
gen 8817
mp 8197 8213 8818
intro 8819
dne 8820
mp 8190 993 8821
intro 8822
gen 8823
mp 8082 8181 8824
intro 8825
dne 8826
mp 8079 993 8827
intro 8828
gen 8829
mp 463 993 8830
intro 8831
dne 8832
intro 8833
intro 8834
intro 8835
intro 8836
gen 8837
gen 8838
gen 8839
gen 8840
mp 486 8069 8841
intro 8842
* 6140 69
= 8844 1
* 112 83
* 112 69
* 127 8847
= 8848 1
* 112 6475
* 146 148
= 1 8851
spec 8450 70 8451
refl 435
law 8854
subst 8852 435 8850 8853 8855
= 8848 6016
= 8847 1
* 17 148
= 1 8859
= 8859 1
= 8859 70
refl 6475
law 8863
subst 8862 70 7507 7631 8864
subst 8861 8012 7875 8033 8865
subst 8860 6475 7875 8866 8864
* 17 64
= 8420 1
* 1 69
= 8429 59
refl 8870
law 8872
subst 8871 69 6169 7780 8873
* 7507 5
spec 7623 5 7624
* 70 5
= 8441 7507
refl 8877
law 8879
subst 8878 70 7507 7631 8880
= 1 8441
spec 7606 5 7636
subst 8882 8877 8868 8883 8880
subst 8869 8877 8875 8881 8884
subst 8869 8875 8870 8876 8885
subst 8869 8870 7875 8874 8886
= 8847 338
refl 83
law 8889
subst 8888 59 64 7599 8890
subst 8858 8868 7875 8887 8891
subst 8858 7875 6475 8867 8892
refl 8846
law 8894
subst 8857 83 6475 8893 8895
subst 8849 8850 435 8856 8896
spec 6878 59 6881
subst 8845 8846 435 8897 8898
gen 8899
gen 8900
gen 8901
gen 8902
mp 440 8843 8903
intro 8904
spec 422 1 993
mp 329 8906 993
* 168 1
* 17 7504
s 8909
= 8908 8910
imp 8911 89
all 8912
imp 8913 89
s 59
* 6 8915
= 8916 426
spec 8912 8915 993
s 64
* 193 8919
* 1 1
* 1 8921
s 8922
= 8920 8923
subst 2022 5 193 993 2024
* 6 5
s 8926
* 264 8927
= 8928 1
+ 8921 8922
+ 8921 8930
+ 8921 8931
+ 1 8932
+ 1 8933
+ 1 8934
+ 51 8935
+ 51 8936
* 193 193
* 193 8938
s 8939
* 6 6
* 6 8941
s 8942
= 1 8943
= 8943 1
+ 8936 51
+ 424 425
+ 424 8947
+ 424 8948
+ 5 8949
+ 5 8950
+ 5 8951
+ 51 8952
+ 8953 51
= 8954 1
+ 8935 51
+ 51 8956
+ 8952 51
+ 51 8958
= 8959 216
= 8958 1
+ 51 8934
+ 1 8962
spec 7007 8934 7009
+ 8934 51
+ 1 8965
+ 8951 51
+ 5 8967
= 8968 8
= 8967 1
+ 51 8933
+ 1 8971
spec 7007 8933 7009
+ 8933 51
+ 1 8974
+ 8950 51
+ 5 8976
= 8977 8
= 8976 1
+ 51 8932
+ 1 8980
spec 7007 8932 7009
+ 8932 51
+ 1 8983
+ 8949 51
+ 5 8985
= 8986 8
= 8985 1
+ 51 8931
+ 8921 8989
+ 424 216
+ 424 1
+ 51 8992
= 8991 8993
+ 7504 8
+ 7504 1
+ 5 8996
= 8995 8997
all 8998
spec 34 8921 993
spec 8999 51 9000
spec 8994 8931 9001
+ 8931 51
+ 8921 9003
+ 8948 51
+ 424 9005
= 9006 8992
= 9005 1
+ 51 8930
+ 8921 9009
spec 8994 8930 9001
+ 8930 51
+ 8921 9012
+ 8947 51
+ 424 9014
= 9015 8992
= 9014 1
+ 51 8922
+ 8921 9018
spec 8994 8922 9001
+ 8922 51
+ 8921 9021
+ 425 51
+ 424 9023
= 9024 8992
+ 425 1
+ 1 425
= 9026 9027
spec 15 8922 993
spec 9028 51 9029
refl 9022
law 9031
subst 9025 9021 9018 9030 9032
+ 8947 1
+ 424 9026
= 9034 9035
+ 7504 5
+ 9037 1
= 9038 8995
all 9039
spec 23 8921 993
spec 9040 8922 9041
spec 9036 51 9042
subst 9017 9022 9019 9033 9043
subst 9017 9019 9009 9020 9044
refl 9013
law 9046
subst 9016 9012 9009 9045 9047
+ 8948 1
+ 424 9034
= 9049 9050
spec 9040 8930 9041
spec 9051 51 9052
subst 9008 9013 9010 9048 9053
subst 9008 9010 8989 9011 9054
refl 9004
law 9056
subst 9007 9003 8989 9055 9057
+ 8949 1
+ 424 9049
= 9059 9060
spec 9040 8931 9041
spec 9061 51 9062
subst 8988 9004 8990 9058 9063
subst 8988 8990 8980 9002 9064
refl 8984
law 9066
subst 8987 8983 8980 9065 9067
+ 8950 1
+ 5 9059
= 9069 9070
spec 22 8932 5452
spec 9071 51 9072
subst 8979 8984 8981 9068 9073
subst 8979 8981 8971 8982 9074
refl 8975
law 9076
subst 8978 8974 8971 9075 9077
+ 8951 1
+ 5 9069
= 9079 9080
spec 22 8933 5452
spec 9081 51 9082
subst 8970 8975 8972 9078 9083
subst 8970 8972 8962 8973 9084
refl 8966
law 9086
subst 8969 8965 8962 9085 9087
+ 8952 1
+ 5 9079
= 9089 9090
spec 22 8934 5452
spec 9091 51 9092
subst 8961 8966 8963 9088 9093
subst 8961 8963 8936 8964 9094
refl 8957
law 9096
subst 8960 8956 8936 9095 9097
+ 8953 1
+ 51 9089
= 9099 9100
spec 7554 8935 7555
spec 9101 51 9102
subst 8955 8957 8937 9098 9103
s 8936
= 1 8954
+ 8936 0
s 9107
+ 8953 0
s 9109
= 9110 193
add0 8936
law 9112
refl 9108
law 9114
subst 9111 9107 8936 9113 9115
addS 8936 0
law 9117
subst 8955 9108 9105 9116 9118
refl 8946
law 9120
subst 9106 8946 9105 9119 9121
= 8943 193
= 8942 1
+ 1 8921
+ 1 9125
+ 51 9126
* 216 9127
+ 5 424
+ 5 9129
+ 51 9130
* 5671 9131
= 9132 1
+ 1 8931
+ 9127 9134
+ 5 8948
+ 9131 9136
= 9137 1
+ 9126 9134
+ 51 9139
+ 9130 9136
+ 51 9141
= 9142 216
= 9141 1
+ 9125 9134
+ 1 9145
+ 9129 9136
+ 5 9147
= 9148 8
= 9147 1
+ 8921 9134
+ 1 9151
+ 424 9136
+ 5 9153
= 9154 8
+ 424 8
+ 5 8992
= 9156 9157
spec 8999 1 9000
spec 9158 8931 9159
refl 9152
law 9161
subst 9155 9151 8933 9160 9162
+ 9129 1
= 9164 9157
spec 22 8921 5452
spec 9165 9134 9166
subst 9150 9152 8934 9163 9167
refl 9146
law 9169
subst 9149 9145 8934 9168 9170
+ 9130 1
+ 5 9164
= 9172 9173
spec 22 9125 5452
spec 9174 9134 9175
subst 9144 9146 8935 9171 9176
refl 9140
law 9178
subst 9143 9139 8935 9177 9179
+ 9131 1
+ 51 9172
= 9181 9182
spec 7554 9126 7555
spec 9183 9134 9184
subst 9138 9140 8936 9180 9185
* 51 9127
* 1 9127
+ 9187 9188
* 51 9131
* 5 9131
+ 9190 9191
= 9192 1
+ 9127 9188
+ 9131 9191
= 9195 9181
= 9191 1
* 1 9126
+ 52 9198
* 5 9130
+ 5503 9200
= 9201 1
+ 1 9198
+ 5 9200
= 9204 8
= 9200 1
* 1 9125
+ 8921 9207
* 5 9129
+ 424 9209
= 9210 8992
* 5 8
+ 424 59
= 9212 9213
spec 73 1 5557
spec 9214 8921 9215
refl 9208
law 9217
subst 9211 9207 8930 9216 9218
spec 9214 9125 9215
subst 9206 9208 8931 9219 9220
refl 9203
law 9222
subst 9205 9198 8931 9221 9223
+ 1 9200
= 9201 9225
refl 9199
law 9227
subst 9226 52 1 5565 9228
subst 9202 9203 9134 9224 9229
spec 5572 9126 5573
subst 9197 9199 9134 9230 9231
refl 9194
law 9233
subst 9196 9188 9134 9232 9234
+ 1 9191
= 9192 9236
= 9190 1
* 51 9126
+ 7679 9239
* 51 9130
+ 7679 9241
= 9242 1
+ 51 9239
+ 51 9241
= 9245 216
= 9241 1
* 51 9125
+ 55 9248
* 51 9129
+ 217 9250
= 9251 1
+ 1 9248
+ 5 9250
= 9254 8
= 9250 1
* 51 8921
+ 55 9257
* 51 424
+ 217 9259
= 9260 1
+ 1 9257
+ 5 9259
= 9263 8
spec 56 8921 993
refl 9262
law 9266
subst 9264 9257 8921 9265 9267
+ 1 9259
= 9260 9269
refl 9258
law 9271
subst 9270 55 1 6075 9272
subst 9261 9262 9125 9268 9273
spec 6975 1 6976
spec 6974 8921 9275
subst 9256 9258 9125 9274 9276
refl 9253
law 9278
subst 9255 9248 9125 9277 9279
+ 1 9250
= 9251 9281
refl 9249
law 9283
subst 9282 55 1 6075 9284
subst 9252 9253 9126 9280 9285
spec 6974 9125 9275
subst 9247 9249 9126 9286 9287
refl 9244
law 9289
subst 9246 9239 9126 9288 9290
+ 1 9241
= 9242 9292
refl 9240
law 9294
subst 9293 7679 51 7694 9295
subst 9243 9244 9127 9291 9296
spec 7701 9126 7702
subst 9238 9240 9127 9297 9298
refl 9189
law 9300
subst 9237 9187 9127 9299 9301
subst 9193 9194 9135 9235 9302
spec 5675 1 5676
spec 5674 9127 9304
subst 9133 9189 9135 9303 9305
subst 9133 9135 8936 9186 9306
* 216 8938
* 5671 8941
= 9309 5672
= 8941 1
* 216 216
* 5671 5671
= 9313 1
+ 216 9125
spec 7553 9125 8147
* 1 216
+ 7699 9317
* 51 5671
* 5 5671
+ 9319 9320
= 9321 1
+ 216 9317
+ 5671 9320
= 9324 7552
= 9320 1
+ 52 8921
+ 5503 424
+ 1 424
= 9328 9329
refl 9327
law 9331
subst 9330 52 1 5565 9332
spec 5572 1 5573
subst 9326 9327 9125 9333 9334
refl 9323
law 9336
subst 9325 9317 9125 9335 9337
+ 1 9320
= 9321 9339
= 9319 1
+ 7679 217
= 9342 1
+ 51 55
+ 51 217
= 9345 216
refl 9344
law 9347
subst 9346 55 1 6075 9348
+ 1 217
= 9342 9350
refl 7700
law 9352
subst 9351 7679 51 7694 9353
subst 9343 9344 216 9349 9354
spec 7701 1 7702
subst 9341 7700 216 9355 9356
refl 9318
law 9358
subst 9340 7699 216 9357 9359
subst 9322 9323 9315 9338 9360
spec 5674 216 9304
subst 9314 9318 9315 9361 9362
subst 9314 9315 9127 9316 9363
* 216 193
* 5671 6
= 9366 5672
refl 9365
law 9368
subst 9367 193 216 8170 9369
* 1 6
= 8941 9371
refl 8938
law 9373
subst 9372 193 216 8170 9374
subst 9311 9365 9312 9370 9375
subst 9311 9312 9127 9364 9376
refl 9308
law 9378
subst 9310 8938 9127 9377 9379
* 1 8941
= 8942 9381
refl 8939
law 9383
subst 9382 193 216 8170 9384
subst 9124 9308 9128 9380 9385
subst 9124 9128 8936 9307 9386
refl 8940
law 9388
subst 9123 8939 8936 9387 9389
subst 8945 9105 8946 9122 9390
subst 8945 8946 8937 9104 9391
subst 8944 8940 8937 9392 9389
+ 51 216
+ 51 9125
* 9394 9395
+ 51 5671
+ 51 9129
* 9397 9398
= 9399 1
+ 1 9134
+ 51 9401
+ 9395 9402
+ 5 9136
+ 51 9404
+ 9398 9405
= 9406 1
+ 9125 9402
+ 51 9408
+ 9129 9405
+ 51 9410
= 9411 216
= 9410 1
+ 8921 9402
+ 1 9414
+ 424 9405
+ 5 9416
= 9417 8
= 9416 1
+ 8921 9401
+ 51 9420
+ 424 9404
+ 51 9422
= 9423 216
= 9422 1
spec 9158 9134 9159
subst 9425 9152 8934 9163 9426
refl 9421
law 9428
subst 9424 9420 8934 9427 9429
spec 8994 9401 9001
subst 9419 9421 8962 9430 9431
refl 9415
law 9433
subst 9418 9414 8962 9432 9434
spec 9165 9402 9166
subst 9413 9415 8963 9435 9436
subst 9413 8963 8936 8964 9437
refl 9409
law 9439
subst 9412 9408 8936 9438 9440
+ 9398 1
+ 51 9164
= 9442 9443
spec 7554 9125 7555
spec 9444 9402 9445
subst 9407 9409 8937 9441 9446
* 51 9395
* 216 9395
+ 9448 9449
* 51 9398
* 5671 9398
+ 9451 9452
= 9453 1
+ 9395 9449
+ 9398 9452
= 9456 9442
= 9452 1
+ 1 8930
+ 9395 9459
+ 5 8947
+ 9398 9461
= 9462 1
+ 9125 9459
+ 51 9464
+ 9129 9461
+ 51 9466
= 9467 216
= 9466 1
+ 8921 9459
+ 1 9470
+ 424 9461
+ 5 9472
= 9473 8
spec 9158 8930 9159
refl 9471
law 9476
subst 9474 9470 9134 9475 9477
spec 9165 9459 9166
subst 9469 9471 9401 9478 9479
refl 9465
law 9481
subst 9468 9464 9401 9480 9482
spec 9444 9459 9445
subst 9463 9465 9402 9483 9484
* 1 9395
+ 9448 9486
* 5 9398
+ 9451 9488
= 9489 1
+ 9395 9486
+ 9398 9488
= 9492 9442
= 9488 1
+ 52 9207
+ 5503 9209
= 9496 1
+ 1 9207
+ 5 9209
= 9499 8
refl 9498
law 9501
subst 9500 9207 8930 9216 9502
+ 1 9209
= 9496 9504
refl 9495
law 9506
subst 9505 52 1 5565 9507
subst 9497 9498 9459 9503 9508
spec 5572 9125 5573
subst 9494 9495 9459 9509 9510
refl 9491
law 9512
subst 9493 9486 9459 9511 9513
+ 1 9488
= 9489 9515
= 9451 1
+ 7679 9248
+ 7679 9250
= 9519 1
+ 51 9248
+ 51 9250
= 9522 216
refl 9521
law 9524
subst 9523 9248 9125 9277 9525
= 9519 9281
refl 9518
law 9528
subst 9527 7679 51 7694 9529
subst 9520 9521 9395 9526 9530
spec 7701 9125 7702
subst 9517 9518 9395 9531 9532
refl 9487
law 9534
subst 9516 9448 9395 9533 9535
subst 9490 9491 9460 9514 9536
spec 5674 9395 9304
subst 9458 9487 9460 9537 9538
subst 9458 9460 9402 9485 9539
refl 9455
law 9541
subst 9457 9449 9402 9540 9542
+ 1 9452
= 9453 9544
refl 9450
law 9546
subst 9545 9448 9395 9533 9547
subst 9454 9455 9403 9543 9548
* 9397 1
+ 55 5672
= 9550 9551
spec 5675 216 5676
spec 9552 9395 9553
subst 9400 9450 9403 9549 9554
subst 9400 9403 8937 9447 9555
* 193 1
s 9557
* 9394 9558
* 9397 8927
= 9560 9550
= 8927 1
+ 9125 51
+ 9129 51
= 9564 1
+ 51 8921
+ 1 9566
spec 7007 8921 7009
+ 8921 51
+ 1 9569
+ 424 51
+ 5 9571
= 9572 8
= 8992 9329
spec 15 8921 993
spec 9574 51 9575
refl 9570
law 9577
subst 9573 9569 9566 9576 9578
spec 9165 51 9166
subst 9565 9570 9567 9579 9580
subst 9565 9567 9395 9568 9581
s 9125
= 1 9564
+ 9125 0
s 9585
+ 9129 0
s 9587
= 9588 193
add0 9125
law 9590
refl 9586
law 9592
subst 9589 9585 9125 9591 9593
addS 9125 0
law 9595
subst 9565 9586 9583 9594 9596
refl 9563
law 9598
subst 9584 9563 9583 9597 9599
= 8927 193
= 8926 1
* 216 1
* 5671 5
= 9604 1
+ 55 8921
+ 217 424
= 9607 9329
refl 9606
law 9609
subst 9608 55 1 6075 9610
spec 5674 1 9304
subst 9605 9606 9125 9611 9612
= 8926 64
refl 9557
law 9615
subst 9614 193 216 8170 9616
subst 9602 9603 9125 9613 9617
refl 9558
law 9619
subst 9601 9557 9125 9618 9620
subst 9562 9583 9563 9600 9621
subst 9562 9563 9395 9582 9622
refl 9559
law 9624
subst 9561 9558 9395 9623 9625
* 1 8927
= 8928 9627
s 193
= 264 1
+ 216 51
+ 5671 51
= 9632 1
+ 51 8151
+ 51 8119
= 9635 216
refl 9634
law 9637
subst 9636 8151 216 8153 9638
spec 7553 51 8147
subst 9633 9634 9394 9639 9640
s 216
= 1 9632
+ 216 0
s 9644
+ 5671 0
s 9646
= 9647 193
add0 216
law 9649
refl 9645
law 9651
subst 9648 9644 216 9650 9652
addS 216 0
law 9654
subst 9633 9645 9642 9653 9655
refl 9631
law 9657
subst 9643 9631 9642 9656 9658
= 264 193
refl 9629
law 9661
subst 9660 193 216 8170 9662
subst 9630 9642 9631 9659 9663
subst 9630 9631 9394 9641 9664
* 9629 9558
refl 9666
law 9667
subst 9628 9629 9394 9665 9668
subst 8929 9559 9396 9626 9669
subst 8929 9396 8937 9556 9670
subst 8929 8937 8940 9393 9671
subst 8924 193 5 8925 9672
mp 8917 8918 9673
intro 9674
mp 8914 993 9675
intro 9676
gen 9677
mp 196 8907 9678
intro 9679
dne 9680
intro 9681
gen 9682
mp 432 8905 9683
intro 9684
spec 198 1 993
= 0 1
imp 9687 89
imp 329 9688
spec 189 0 993
spec 9689 1 9690
mp 329 9691 993
subst 4257 1 0 993 4380
mp 9687 9692 9693
intro 9694
mp 192 9686 9695
intro 9696
gen 9697
mp 423 9685 9698
intro 9699
imp 410 89
all 9701
= 4042 17
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 696 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
* 193 5
spec 400 9713 993
spec 9712 17 9714
imp 704 89
all 9716
imp 9717 89
spec 9716 1 993
imp 4049 704
* 466 1
+ 9721 5
= 9722 251
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 1275 9727
imp 9728 89
imp 9729 1284
all 9730
= 403 599
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 241 9736
imp 9737 89
= 599 243
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 241 9743
imp 9744 89
imp 9738 9745
all 9746
all 9747
spec 414 112 993
spec 9748 17 9749
spec 9731 5 9750
spec 9720 1 9751
mp 410 9752 993
mp 250 9719 9753
intro 9754
mp 9718 993 9755
intro 9756
gen 9757
mp 9702 9715 9758
intro 9759
dne 9760
gen 9761
gen 9762
gen 9763
mp 421 9700 9764
intro 9765
mp 409 993 4188
intro 9767
dne 9768
mp 241 993 9769
mp 407 993 993
intro 9771
intro 9772
mp 409 993 9773
intro 9774
dne 9775
spec 545 1 993
= 449 1
= 1 4201
subst 9779 403 127 993 4212
subst 9778 403 243 4213 9780
mp 244 9777 9781
intro 9782
mp 547 993 9783
intro 9784
gen 9785
mp 406 9776 9786
intro 9787
dne 9788
mp 247 9770 9789
intro 9790
intro 9791
gen 9792
gen 9793
gen 9794
gen 9795
mp 415 9766 9796
intro 9797
= 389 168
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 387 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 399 9808
all 9809
= 7 168
imp 9811 89
all 9812
imp 9813 89
+ 8908 5
= 9815 0
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
ind 399
+ 58 0
= 9827 0
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 320 9832
imp 9833 89
spec 9823 0 993
mp 320 993 8084
* 193 0
+ 9837 0
= 9838 0
spec 9829 0 993
* 6 0
+ 9841 0
= 9842 1
mul0 193
law 9844
add0 9837
law 9846
subst 9843 9837 0 9845 9847
mp 9839 9840 9848
intro 9849
mp 9831 9836 9850
intro 9851
mp 9834 9835 9852
intro 9853
mp 9825 9826 9854
+ 651 5
= 9856 383
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 7176 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
mp 393 993 993
intro 9867
intro 9868
mp 395 993 9869
intro 9870
dne 9871
+ 4253 5
= 9873 641
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 7263 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
= 6 383
imp 9884 89
= 1609 641
imp 9886 89
all 9887
imp 9888 89
+ 651 168
= 9890 383
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
spec 9881 6 993
imp 8118 89
= 911 5
imp 9900 89
all 9901
imp 9902 89
imp 9899 9903
imp 1658 9904
spec 210 6 993
spec 9905 383 9906
mp 3358 9907 993
mp 9885 9908 993
mp 9889 993 9909
+ 388 6
= 9911 168
spec 9892 1 993
+ 648 168
= 9914 1
s 389
s 4235
= 9917 193
refl 9916
law 9919
subst 9918 389 17 993 9920
addS 388 5
law 9922
subst 9915 9916 168 9921 9923
mp 9912 9913 9924
intro 9925
mp 9894 9910 9926
intro 9927
mp 9897 9898 9928
intro 9929
mp 9883 993 9930
intro 9931
+ 651 0
= 9933 383
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 5017 9938
imp 9939 89
spec 9881 0 993
spec 320 112 993
mp 5017 993 9942
* 383 193
+ 9944 0
= 9945 168
spec 9935 193 993
+ 4685 0
= 9948 1
+ 388 383
= 4526 1
+ 64 1
+ 64 168
= 9952 9953
= 1 641
= 1 168
refl 6
law 9957
subst 9956 6 383 993 9958
refl 383
law 9960
subst 9955 383 6 9959 9961
+ 58 6
refl 9963
law 9964
subst 9954 6 383 9962 9965
subst 9951 9911 168 9924 9966
mulS 383 1
law 9968
add0 9944
law 9970
subst 9949 9944 9950 9969 9971
subst 9949 9950 168 9967 9972
mp 9946 9947 9973
intro 9974
mp 9937 9943 9975
intro 9976
mp 9940 9941 9977
intro 9978
mp 9883 993 9979
intro 9980
mp 9885 9932 9981
intro 9982
dne 9983
mp 9883 993 9984
intro 9985
gen 9986
mp 392 9872 9987
intro 9988
dne 9989
intro 9990
mp 395 993 4415
intro 9992
dne 9993
mp 387 9991 9994
mp 9866 993 9995
intro 9996
gen 9997
mp 398 993 9998
intro 9999
dne 10000
intro 10001
gen 10002
mp 9810 9855 10003
gen 10004
mp 401 9798 10005
intro 10006
= 8 383
imp 10008 89
all 10009
imp 10010 89
imp 10011 368
imp 329 10012
all 10013
imp 10014 372
imp 10015 89
imp 10016 89
imp 329 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 380 10022
all 10023
= 8 0
imp 10025 89
all 10026
imp 10027 89
imp 10028 368
imp 329 10029
all 10030
imp 10031 200
imp 10032 89
imp 10033 89
imp 329 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
ind 380
= 59 168
imp 10041 89
all 10042
imp 10043 89
imp 10028 10044
imp 329 10045
all 10046
imp 102 89
imp 10047 10048
imp 10049 89
imp 10050 89
imp 320 10051
imp 10052 89
spec 10037 193 993
= 216 0
imp 10055 89
all 10056
imp 10057 89
spec 181 0 993
imp 108 329
imp 325 10060
all 10061
spec 125 51 993
spec 10062 1 10063
spec 10061 0 10064
mp 329 10065 993
mp 10028 10066 993
mp 10058 10059 10067
intro 10068
dne 10069
intro 10070
intro 10071
gen 10072
mp 10047 993 10073
mp 102 10074 4024
intro 10075
mp 10050 9836 10076
intro 10077
mp 10053 10054 10078
intro 10079
mp 10039 10040 10080
= 8 641
imp 10082 89
all 10083
imp 10084 89
imp 10085 368
imp 329 10086
all 10087
imp 715 89
imp 10088 10089
imp 10090 89
imp 10091 89
imp 329 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
* 5 168
= 216 10098
imp 10099 89
all 10100
imp 10101 89
* 17 383
= 59 10103
imp 10104 89
all 10105
imp 10106 89
imp 10011 10107
imp 329 10108
all 10109
= 113 10098
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10110 10115
imp 10116 89
imp 10117 89
imp 10102 10118
imp 10119 89
spec 10095 9371 993
= 216 168
imp 10122 89
all 10123
imp 10124 89
spec 336 1 993
spec 335 6 10126
mp 329 10127 993
spec 320 5 993
mp 10125 10128 10129
mp 10102 993 10130
imp 9956 89
= 70 112
imp 10133 89
all 10134
imp 10135 89
= 70 148
imp 10137 89
all 10138
imp 10139 89
imp 10136 10140
spec 349 1 993
spec 348 5 10142
spec 10141 168 10143
imp 448 259
imp 329 10145
spec 10146 1 993
mp 329 10147 993
spec 351 17 7386
spec 209 168 4791
mp 10011 10150 993
mp 10132 10151 993
mp 387 10149 10152
mp 364 10148 10153
mp 368 10144 10154
mp 10107 993 10155
intro 10156
= 64 10098
spec 10105 5 993
= 7507 10103
subst 4257 1 168 993 4380
* 1 383
= 388 10162
spec 66 168 993
spec 10163 5 10164
subst 10160 168 1 10161 10165
mp 10158 10159 10166
intro 10167
mp 10107 993 10168
intro 10169
mp 10132 10157 10170
intro 10171
dne 10172
intro 10173
intro 10174
gen 10175
mp 10110 993 10176
= 8 10098
imp 10178 89
all 10179
imp 10180 89
spec 3133 1 3134
spec 4958 9371 10182
mp 121 10183 993
spec 359 1 993
spec 358 6 10185
mp 10125 10186 10129
mp 10181 10184 10187
mp 10114 10177 10188
intro 10189
mp 10117 10131 10190
intro 10191
mp 10120 10121 10192
intro 10193
intro 10194
mp 121 993 993
intro 10196
intro 10197
mp 373 993 10198
intro 10199
dne 10200
mp 121 10195 10201
intro 10202
mp 371 993 993
intro 10204
intro 10205
mp 373 993 10206
intro 10207
dne 10208
mp 371 10203 10209
intro 10210
mp 374 993 993
intro 10212
intro 10213
mp 376 993 10214
intro 10215
dne 10216
mp 374 10211 10217
intro 10218
mp 376 993 3315
intro 10220
dne 10221
mp 329 10219 10222
intro 10223
mp 377 10224 993
mp 10097 993 10225
intro 10226
gen 10227
mp 379 993 10228
intro 10229
dne 10230
intro 10231
gen 10232
mp 10024 10081 10233
gen 10234
mp 382 10007 10235
intro 10236
+ 5506 1
= 10238 69
imp 10239 89
all 10240
imp 10241 89
= 25 5506
imp 10243 89
all 10244
imp 10245 89
= 113 6359
imp 10247 89
all 10248
imp 10249 89
+ 6359 1
= 10251 5
imp 10252 89
all 10253
imp 10254 89
imp 10255 121
imp 10250 10256
spec 4959 5503 4960
spec 10257 59 10258
= 5 5503
spec 4798 5503 4799
= 1 5506
refl 5503
law 10263
subst 10262 5503 5 5529 10264
mp 10260 10261 10265
mp 10246 10259 10266
= 10251 148
imp 10268 89
all 10269
imp 10270 89
imp 329 10271
imp 7198 10272
= 147 6370
imp 10274 89
all 10275
imp 10276 89
imp 108 10277
imp 5009 10278
all 10279
= 2849 112
imp 10281 89
all 10282
imp 10283 89
* 449 17
+ 10285 1
= 10286 148
imp 10287 89
all 10288
imp 10289 89
imp 108 10290
imp 10284 10291
all 10292
all 10293
spec 157 5 993
spec 10294 5 10295
spec 10280 51 10296
spec 10273 1 10297
mp 3350 10298 3352
mp 329 10299 993
mp 10242 10267 10300
intro 10301
gen 10302
gen 10303
mp 360 10237 10304
intro 10305
+ 8121 1
= 10307 8119
imp 10308 89
all 10309
imp 10310 89
= 6237 18
imp 10312 89
all 10313
imp 10314 89
imp 10315 4956
all 10316
spec 166 5 993
spec 10317 1 10318
spec 164 51 10319
= 169 8119
imp 10321 89
all 10322
imp 10323 89
= 10307 168
imp 10325 89
all 10326
imp 10327 89
+ 6522 1
= 10329 383
imp 10330 89
all 10331
imp 10332 89
= 10329 5
imp 10334 89
all 10335
imp 10336 89
imp 1658 10337
imp 10333 10338
+ 5684 1
= 10340 17
imp 10341 89
all 10342
imp 10343 89
= 10340 5
imp 10345 89
all 10346
imp 10347 89
imp 108 10348
imp 10344 10349
all 10350
spec 125 8119 993
spec 10351 6 10352
spec 10339 8151 10353
= 8119 6
imp 8123 10337
spec 110 8119 993
spec 10356 6 10357
subst 9956 6 5671 8140 9958
subst 8123 5671 6 10359 8120
mp 10355 10358 10360
mp 10328 10354 10361
= 7 8119
imp 10363 89
all 10364
imp 10365 89
= 745 168
imp 10367 89
all 10368
imp 10369 89
imp 186 1658
imp 10370 10371
spec 3413 193 3414
spec 10372 8151 10373
mp 173 10374 993
= 193 8151
imp 8150 186
spec 110 193 993
spec 10377 8151 10378
subst 8154 8151 216 8153 8168
subst 8150 216 8151 10380 8170
mp 10376 10379 10381
mp 10366 10375 10382
mp 10324 10362 10383
mp 10311 10320 10384
intro 10385
gen 10386
gen 10387
mp 353 10306 10388
intro 10389
= 6016 433
imp 10391 89
all 10392
imp 10393 89
* 112 64
= 10395 69
spec 10392 64 993
* 127 6169
= 10398 1
* 338 5
* 6370 17
= 10401 7507
refl 10400
law 10403
subst 10402 338 17 993 10404
= 1 10401
spec 6879 1 6880
spec 6405 5 10407
subst 10406 10400 10395 10408 10404
subst 10399 10400 69 10405 10409
mp 10396 10397 10410
intro 10411
mp 10394 993 10412
intro 10413
gen 10414
mp 341 993 10415
intro 10416
dne 10417
intro 10418
gen 10419
gen 10420
gen 10421
mp 350 10390 10422
intro 10423
+ 7679 1
= 10425 69
imp 10426 89
all 10427
imp 10428 89
= 216 7679
imp 10430 89
all 10431
imp 10432 89
= 10425 5
imp 10434 89
all 10435
imp 10436 89
imp 10437 329
imp 10433 10438
spec 10062 7679 10063
spec 10439 59 10440
= 51 7679
= 51 1
imp 10443 329
spec 110 51 993
spec 10444 7679 10445
= 1 7679
refl 7679
law 10448
subst 10447 7679 51 7694 10449
mp 10442 10446 10450
mp 10433 10441 10451
= 10425 148
imp 10453 89
all 10454
imp 10455 89
imp 329 10456
imp 574 10457
= 5028 6370
imp 10459 89
all 10460
imp 10461 89
imp 108 10462
imp 444 10463
all 10464
spec 5043 5 5044
spec 10465 51 10466
spec 10458 1 10467
mp 325 10468 993
mp 329 10469 993
mp 10429 10452 10470
intro 10471
intro 10472
gen 10473
gen 10474
mp 337 10424 10475
intro 10476
imp 97 320
spec 175 0 993
spec 10478 1 10479
mp 97 10480 7158
gen 10481
mp 321 10477 10482
intro 10483
= 0 224
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 222 10489
imp 10490 89
imp 453 261
all 10492
= 0 274
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 272 10498
imp 10499 89
imp 10493 10500
imp 10493 89
= 0 288
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 287 10507
imp 10508 89
imp 10502 10509
imp 10510 89
imp 10501 10511
imp 10512 89
imp 3386 10513
imp 235 10514
all 10515
all 10516
imp 10491 89
imp 10517 10518
imp 10519 89
imp 10520 89
imp 10491 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
spec 313 0 993
* 51 0
s 10528
= 216 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 0
= 0 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
* 168 0
s 10543
= 7 10544
imp 10545 89
all 10546
imp 10547 89
* 1 10544
+ 10549 5
= 0 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10548 10555
imp 10556 89
* 266 0
s 10558
= 265 10559
imp 10560 89
all 10561
imp 10562 89
* 1 10559
+ 10564 6
= 0 10565
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10563 10570
imp 10571 89
imp 867 10572
= 7 10559
imp 10574 89
all 10575
imp 10576 89
+ 10564 5
= 0 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10577 10583
imp 10584 89
imp 868 10585
imp 10586 89
imp 10573 10587
imp 10588 89
imp 10557 10589
imp 235 10590
all 10591
all 10592
imp 10542 89
imp 10593 10594
imp 10595 89
imp 10596 89
imp 10542 10597
imp 10598 89
spec 10524 0 993
+ 51 0
= 10601 10529
spec 10531 0 993
= 10601 1
= 1 10529
= 10529 193
mul0 51
law 10607
refl 10529
law 10609
subst 10606 10528 0 10608 10610
subst 10605 10529 51 10611 10610
add0 51
law 10613
subst 10604 51 10529 10612 10614
mp 10602 10603 10615
intro 10616
mp 10533 993 10617
* 0 10529
+ 10619 0
= 0 10620
spec 10537 0 993
= 1 10620
= 10620 1
+ 0 0
add0 0
law 10626
= 10620 8156
= 10619 1
* 0 51
spec 49 51 993
= 10619 48
refl 10619
law 10633
subst 10632 10529 51 10611 10634
subst 10629 10630 0 10631 10635
refl 10620
law 10637
subst 10628 10619 0 10636 10638
subst 10624 10625 0 10627 10639
subst 10623 10620 0 10640 10638
mp 10621 10622 10641
intro 10642
mp 10539 10618 10643
intro 10644
mp 10542 993 10645
mp 10593 993 3426
mp 10542 10647 10645
intro 10648
mp 10596 10646 10649
intro 10650
mp 10599 10600 10651
intro 10652
mp 10526 10527 10653
intro 10654
gen 10655
mp 316 10484 10656
intro 10657
spec 3413 1 3414
spec 7152 5 10659
spec 1970 1 1971
mp 108 10661 993
mp 187 10662 993
mp 186 10660 10663
mp 204 10664 993
mp 3395 3396 10665
intro 10666
dne 10667
intro 10668
intro 10669
gen 10670
gen 10671
mp 215 10658 10672
intro 10673
mp 192 9686 993
= 642 112
imp 10676 89
all 10677
imp 10678 89
spec 10677 1 993
+ 641 5
= 10681 1
= 1 133
refl 135
law 10684
subst 10683 135 17 993 10685
subst 5320 17 135 10686 5327
= 10681 128
+ 51 3140
+ 112 193
+ 127 6
= 1 10691
= 10691 1
+ 112 216
+ 127 5671
= 10695 1
+ 51 113
+ 51 2939
= 10698 216
spec 5909 1 5910
refl 10697
law 10701
subst 10699 113 3140 10700 10702
+ 127 216
+ 51 128
= 10704 10705
spec 5921 51 5922
spec 10706 1 10707
subst 10696 10697 10689 10703 10708
= 10691 128
refl 10690
law 10711
subst 10710 193 216 8170 10712
subst 10693 10694 10689 10709 10713
subst 10692 10690 10689 10714 10712
+ 6314 1
+ 5652 5
= 10717 1
+ 5652 1
= 10719 10705
spec 7554 112 7555
spec 10720 1 10721
subst 10718 10697 10689 10703 10722
= 10681 13
refl 745
law 10725
subst 10724 383 6314 6540 10726
subst 10682 10716 10689 10723 10727
subst 10682 10689 10690 10715 10728
subst 10688 193 5 8925 10729
subst 10682 135 17 10687 10730
mp 7147 10680 10731
intro 10732
mp 10679 993 10733
intro 10734
gen 10735
mp 196 10675 10736
intro 10737
dne 10738
mp 7150 993 10739
intro 10740
= 112 1
= 112 113
= 1 6526
refl 8126
law 10745
subst 10744 8126 17 8542 10746
subst 10743 0 1 9693 10747
subst 10742 25 5 993 10748
mp 37 993 10749
intro 10750
dne 10751
mp 7150 993 10752
intro 10753
mp 192 10741 10754
intro 10755
dne 10756
mp 7150 993 10757
intro 10758
gen 10759
mp 107 993 10760
intro 10761
dne 10762
intro 10763
intro 10764
gen 10765
gen 10766
mp 211 10674 10767
intro 10768
imp 186 89
= 8 168
imp 10771 89
all 10772
imp 10773 89
imp 10770 10774
all 10775
imp 206 10776
all 10777
imp 97 89
imp 10779 10028
all 10780
ind 206
mp 97 993 7158
intro 10783
dne 10784
intro 10785
gen 10786
mp 10781 10782 10787
= 25 383
imp 10789 89
all 10790
imp 10791 89
spec 175 1 993
spec 174 17 10793
imp 10089 448
spec 10795 1 993
= 642 6
imp 10797 89
all 10798
imp 10799 89
imp 715 10800
spec 175 17 993
spec 10801 1 10802
mp 121 10803 993
subst 3410 193 5 8925 10804
mp 7150 993 10805
intro 10806
mp 372 10796 10807
mp 364 10794 10808
subst 10085 193 5 8925 10809
mp 10792 993 10810
intro 10811
gen 10812
mp 196 10675 10813
intro 10814
dne 10815
mp 10774 993 10816
intro 10817
spec 97 6 993
subst 10011 0 1 9693 10819
mp 10774 993 10820
intro 10821
mp 192 10818 10822
intro 10823
dne 10824
intro 10825
gen 10826
intro 10827
gen 10828
mp 10778 10788 10829
mp 207 10769 10830
intro 10831
= 193 0
imp 10833 89
= 6 193
imp 10835 89
all 10836
imp 10837 89
imp 10834 10838
imp 198 10839
all 10840
= 0 0
imp 10842 89
= 0 193
imp 10844 89
all 10845
imp 10846 89
imp 10843 10847
ind 198
refl 0
law 10850
mp 10842 993 10851
intro 10852
dne 10853
intro 10854
mp 10848 10849 10855
= 193 193
spec 10836 1 993
refl 193
law 10859
mp 10857 10858 10860
intro 10861
intro 10862
intro 10863
gen 10864
mp 10841 10856 10865
mp 199 10832 10866
intro 10867
mp 186 10660 993
spec 110 1 993
spec 109 5 10870
subst 2022 5 1 993 2024
mp 4257 10871 10872
mp 204 10869 10873
mp 3395 3396 10874
intro 10875
intro 10876
gen 10877
gen 10878
mp 190 10868 10879
intro 10880
nz 1
law 10882
+ 5 193
= 10884 8124
+ 1 6
= 10886 8156
= 6 0
imp 10887 10888
+ 1 168
= 10890 13
= 168 5
imp 10891 10892
all 10893
spec 46 193 993
spec 10894 0 10895
spec 10889 5 10896
+ 17 6
= 10898 1
= 1 8126
refl 8124
law 10901
subst 10900 8124 5 8130 10902
subst 8102 5 8124 10903 993
+ 17 5671
= 10905 1
+ 17 216
= 10907 8112
spec 5762 51 5763
spec 10908 1 10909
subst 10906 7006 8099 8110 10910
= 10898 25
refl 10884
law 10913
subst 10912 193 216 8170 10914
subst 10899 7005 8099 10911 10915
subst 10899 8099 7 8145 10916
subst 10899 7 8124 10904 10917
mp 10885 10897 10918
mp 10833 10883 10919
mp 89 993 10920
intro 10921
gen 10922
mp 179 993 10923
intro 10924
dne 10925
intro 10926
gen 10927
mp 182 10881 10928
intro 10929
spec 10368 1 993
+ 383 5
= 10932 193
= 1 135
refl 25
law 10935
subst 10934 25 5 993 10936
subst 2022 5 25 10937 2024
= 10932 1
+ 51 42
s 25
s 135
= 1 10942
= 10942 1
+ 42 51
+ 5 112
+ 10946 51
= 10947 1
+ 1 8103
spec 7007 17 7009
+ 1 8121
+ 5 6522
= 10952 8
refl 10951
law 10954
subst 10953 8121 8103 8537 10955
+ 10946 1
= 10957 5760
spec 22 17 5452
spec 10958 51 10959
subst 10948 10951 10949 10956 10960
subst 10948 10949 10940 10950 10961
s 42
= 1 10947
+ 42 0
s 10965
+ 10946 0
s 10967
= 10968 193
add0 42
law 10970
refl 10966
law 10972
subst 10969 10965 42 10971 10973
addS 42 0
law 10975
subst 10948 10966 10963 10974 10976
refl 10945
law 10978
subst 10964 10945 10963 10977 10979
= 10942 193
spec 3141 1 3142
refl 10941
law 10983
subst 10981 25 42 10982 10984
subst 10944 10963 10945 10980 10985
subst 10944 10945 10940 10962 10986
subst 10943 10941 10940 10987 10984
+ 6314 5
= 10989 1
+ 51 135
= 10991 216
refl 8112
law 10993
subst 10992 25 42 10982 10994
= 10716 10697
spec 7554 17 7555
spec 10996 1 10997
subst 10990 8112 10940 10995 10998
= 10932 13
refl 169
law 11001
subst 11000 168 8103 8552 11002
subst 10939 8111 10940 10999 11003
subst 10939 10940 10941 10988 11004
subst 10933 25 5 10938 11005
mp 170 10931 11006
intro 11007
mp 10370 993 11008
intro 11009
gen 11010
mp 107 993 11011
intro 11012
dne 11013
intro 11014
gen 11015
gen 11016
mp 176 10930 11017
intro 11018
spec 130 1 993
+ 113 5
= 11021 18
= 6237 113
= 2939 112
imp 11023 11024
= 2788 8
= 2787 5
imp 11026 11027
all 11028
spec 40 113 993
spec 11029 17 11030
spec 11025 5 11031
+ 2939 17
= 11033 1
+ 1 10946
+ 133 5
= 1 11036
= 11036 1
+ 17 127
+ 11039 5
= 11040 1
+ 5 3140
spec 32 112 5778
+ 17 2939
= 11044 25
refl 5760
law 11046
subst 11045 113 3140 10700 11047
+ 11039 1
+ 17 128
= 11049 11050
spec 5409 112 5410
spec 11051 1 11052
subst 11041 5760 11042 11048 11053
subst 11041 11042 11035 11043 11054
= 11036 13
spec 5909 5 5910
refl 159
law 11058
subst 11056 135 10946 11057 11059
subst 11038 10957 11035 11055 11060
subst 11037 159 11035 11061 11059
+ 3140 5
+ 5 127
+ 11064 17
= 11065 1
+ 1 135
+ 5 133
= 11068 8
refl 11067
law 11070
subst 11069 135 10946 11057 11071
+ 11064 1
= 11073 5930
spec 22 112 5452
spec 11074 5 11075
subst 11066 11067 11035 11072 11076
= 11033 42
refl 11021
law 11079
subst 11078 113 3140 10700 11080
subst 11034 11063 11035 11077 11081
subst 11034 11035 159 11062 11082
subst 11034 159 18 993 11083
mp 11022 11032 11084
mp 114 11020 11085
intro 11086
mp 132 993 11087
intro 11088
gen 11089
mp 162 993 11090
intro 11091
dne 11092
intro 11093
gen 11094
gen 11095
gen 11096
mp 167 11019 11097
intro 11098
* 449 112
+ 11100 1
= 11101 146
imp 11102 89
all 11103
imp 11104 89
* 251 127
+ 11106 1
= 11107 11100
imp 11108 89
all 11109
imp 11110 89
+ 6145 6016
+ 11100 11112
= 11113 146
spec 11109 11112 993
+ 6170 64
+ 11106 11116
= 11117 6663
= 1 5289
refl 556
law 11120
subst 11119 556 127 993 11121
subst 4203 127 556 11122 4205
* 5289 5
+ 6170 11124
+ 11106 11125
* 5289 1
= 11126 11127
= 1 2939
refl 113
law 11130
subst 11129 113 17 993 11131
subst 5320 17 113 11132 5327
= 11126 1
+ 6145 6285
+ 5333 11135
+ 64 11136
* 556 113
* 5289 2939
= 1 11139
= 11139 1
+ 5 449
* 11142 3140
+ 17 251
* 11144 11064
= 11145 1
+ 64 6145
+ 5333 6285
+ 11147 11148
+ 6169 6170
* 127 251
+ 5352 11151
+ 11150 11152
= 11153 1
+ 6145 11148
+ 64 11155
+ 6170 11152
+ 6169 11157
= 11158 6188
+ 6170 5379
+ 5352 7539
= 11160 11161
spec 8596 5333 8597
spec 11162 6285 11163
refl 11156
law 11165
subst 11159 11155 11136 11164 11166
+ 11150 1
+ 6169 7539
= 11168 11169
spec 6305 6145 6306
spec 11170 11148 11171
subst 11154 11156 11137 11167 11172
* 5 3140
* 449 3140
+ 11174 11175
* 17 11064
* 251 11064
+ 11177 11178
= 11179 1
+ 11147 11175
+ 11150 11178
= 11182 11168
= 11178 1
+ 5668 11100
+ 5989 11106
= 11186 1
+ 5333 11100
+ 5352 11106
= 11189 5379
spec 5996 112 5997
refl 11188
law 11192
subst 11190 11100 6285 11191 11193
+ 1 11106
= 11186 11195
refl 11185
law 11197
subst 11196 5668 5333 5998 11198
subst 11187 11188 11148 11194 11199
* 251 8
+ 5989 5995
= 11201 11202
* 599 8
* 599 5
+ 11205 8740
= 11204 11206
all 11207
spec 74 449 993
spec 11208 1 11209
spec 11203 112 11210
subst 11184 11185 11148 11200 11211
refl 11181
law 11213
subst 11183 11175 11148 11212 11214
+ 1 11178
= 11179 11216
= 11177 1
+ 59 6145
+ 69 6170
= 11220 8416
refl 11219
law 11222
subst 11221 59 64 7599 11223
spec 5520 1 5521
spec 72 112 11225
subst 11218 11219 11147 11224 11226
refl 11176
law 11228
subst 11217 11174 11147 11227 11229
subst 11180 11181 11149 11215 11230
* 11144 1
+ 70 5995
= 11232 11233
* 135 1
+ 338 59
= 11235 11236
all 11237
spec 80 5 993
spec 11238 449 11239
spec 11234 3140 11240
subst 11146 11176 11149 11231 11241
subst 11146 11149 11137 11173 11242
* 11142 113
* 11144 2939
= 11245 11232
refl 11244
law 11247
subst 11246 113 3140 10700 11248
* 1 2939
= 11139 11250
spec 5614 5 5615
refl 11138
law 11253
subst 11251 556 11142 11252 11254
subst 11141 11244 11143 11249 11255
subst 11141 11143 11137 11243 11256
subst 11140 11138 11137 11257 11254
+ 5333 6145
+ 64 11259
+ 6285 11260
+ 5352 6170
+ 6169 11262
+ 11151 11263
= 11264 1
+ 6285 11259
+ 64 11266
+ 11151 11262
+ 6169 11268
= 11269 6188
= 11268 1
+ 6285 6145
+ 5333 11272
+ 11151 6170
+ 5352 11274
= 11275 5379
+ 11151 1
+ 1 11151
= 11277 11278
spec 15 6285 993
spec 11279 6145 11280
refl 11273
law 11282
subst 11276 11272 11135 11281 11283
+ 11151 5379
+ 5352 11277
= 11285 11286
* 449 599
+ 11288 8
+ 11288 1
+ 5 11290
= 11289 11291
all 11292
spec 34 6285 993
spec 11293 5333 11294
spec 11287 6145 11295
subst 11271 11273 11136 11284 11296
refl 11267
law 11298
subst 11270 11266 11136 11297 11299
+ 11151 6188
+ 6169 11277
= 11301 11302
spec 11293 64 11294
spec 11303 11259 11304
subst 11265 11267 11137 11300 11305
* 556 1
+ 6145 11307
+ 6285 11308
+ 11151 11125
= 11310 11277
= 11125 1
+ 64 5333
+ 6145 11313
+ 6169 5352
+ 6170 11315
= 11316 1
+ 6145 5333
+ 64 11318
+ 6170 5352
+ 6169 11320
= 11321 6188
spec 8417 5333 8418
refl 11319
law 11324
subst 11322 11318 11259 11323 11325
+ 6170 6188
= 11327 11169
spec 8596 64 8597
spec 11328 5333 11329
subst 11317 11319 11260 11326 11330
= 11125 7539
= 11124 1
* 11142 1
* 11144 5
= 11335 1
+ 59 5668
+ 69 5989
= 11338 1
+ 64 5668
+ 6169 5989
= 11341 6188
refl 11340
law 11343
subst 11342 5668 5333 5998 11344
= 11338 6002
refl 11337
law 11347
subst 11346 59 64 7599 11348
subst 11339 11340 11313 11345 11349
spec 11234 1 11240
subst 11336 11337 11313 11350 11351
= 11124 64
refl 11307
law 11354
subst 11353 556 11142 11252 11355
subst 11333 11334 11313 11352 11356
refl 11308
law 11358
subst 11332 11307 11313 11357 11359
subst 11312 11314 11260 11331 11360
refl 11309
law 11362
subst 11311 11308 11260 11361 11363
+ 1 11125
= 11126 11365
+ 11100 11308
refl 11367
law 11368
subst 11366 11100 6285 11191 11369
subst 11134 11309 11261 11364 11370
subst 11134 11261 11137 11306 11371
subst 11134 11137 11138 11258 11372
subst 11128 113 17 11133 11373
subst 11118 556 127 11123 11374
mp 11114 11115 11375
intro 11376
mp 11111 993 11377
intro 11378
gen 11379
mp 116 993 11380
intro 11381
dne 11382
mp 11105 993 11383
intro 11384
gen 11385
mp 131 993 11386
intro 11387
dne 11388
intro 11389
intro 11390
gen 11391
gen 11392
gen 11393
gen 11394
mp 158 11099 11395
intro 11396
+ 449 112
+ 11398 1
= 11399 133
imp 11400 89
all 11401
imp 11402 89
+ 251 127
+ 11404 1
= 11405 11398
imp 11406 89
all 11407
imp 11408 89
+ 11398 8
= 11410 133
spec 11407 8 993
+ 11404 18
= 11413 3140
+ 5289 1
= 11413 11415
= 11413 1
+ 112 449
+ 5 11418
+ 1 11419
+ 556 113
+ 5289 2939
= 1 11422
= 11422 1
+ 11142 3140
+ 11144 11064
= 11426 1
+ 1 11418
+ 5 11428
spec 32 11418 5778
+ 449 3140
+ 5 11431
+ 251 11064
+ 17 11433
= 11434 25
= 11433 1
+ 1 11398
+ 5 11404
= 11438 8
spec 5614 112 5615
refl 11437
law 11441
subst 11439 11398 11418 11440 11442
+ 251 8
+ 5 2861
= 11444 11445
+ 599 8
+ 5 2876
= 11447 11448
all 11449
spec 34 449 993
spec 11450 1 11451
spec 11446 112 11452
subst 11436 11437 11428 11443 11453
refl 11432
law 11455
subst 11435 11431 11428 11454 11456
+ 11144 1
+ 17 2861
= 11458 11459
spec 5409 449 5410
spec 11460 3140 11461
subst 11427 11432 11429 11457 11462
subst 11427 11429 11420 11430 11463
+ 11142 113
+ 11144 2939
= 11466 11458
refl 11465
law 11468
subst 11467 113 3140 10700 11469
+ 1 2939
= 11422 11471
refl 11421
law 11473
subst 11472 556 11142 11252 11474
subst 11424 11465 11425 11470 11475
subst 11424 11425 11420 11464 11476
subst 11423 11421 11420 11477 11474
+ 11418 13
+ 127 251
+ 11480 5461
= 11481 1
+ 1 11142
+ 112 11483
+ 5 11144
+ 127 11485
= 11486 1
+ 112 11142
+ 1 11488
+ 127 11144
+ 5 11490
= 11491 8
+ 127 25
= 11493 11050
spec 5921 5 5922
spec 11494 449 11495
refl 11489
law 11497
subst 11492 11488 11419 11496 11498
spec 5931 11142 5932
subst 11487 11489 11420 11499 11500
+ 449 13
+ 112 11502
+ 251 5461
+ 127 11504
= 11505 128
= 11504 1
+ 1 556
+ 5 5289
= 11509 8
refl 11508
law 11511
subst 11510 556 11142 11252 11512
spec 11446 5 11452
subst 11507 11508 11483 11513 11514
refl 11503
law 11516
subst 11506 11502 11483 11515 11517
+ 11480 1
+ 127 2861
= 11519 11520
+ 556 1
= 11522 5918
all 11523
spec 23 112 993
spec 11524 449 11525
spec 11521 13 11526
subst 11482 11503 11484 11518 11527
subst 11482 11484 11420 11501 11528
+ 11418 8
+ 11480 18
= 11531 11519
refl 11530
law 11533
subst 11532 8 13 5720 11534
+ 1 18
= 11413 11536
refl 11410
law 11538
subst 11537 11398 11418 11440 11539
subst 11417 11530 11479 11535 11540
subst 11417 11479 11420 11529 11541
subst 11417 11420 11421 11478 11542
subst 11416 113 17 11133 11543
subst 11414 556 127 11123 11544
mp 11411 11412 11545
intro 11546
mp 11409 993 11547
intro 11548
gen 11549
mp 116 993 11550
intro 11551
dne 11552
mp 11403 993 11553
intro 11554
gen 11555
mp 131 993 11556
intro 11557
dne 11558
intro 11559
intro 11560
gen 11561
gen 11562
gen 11563
gen 11564
mp 145 11397 11565
intro 11566
= 5929 17
spec 10282 8 993
+ 449 18
= 11570 1
= 11570 13
= 1 2787
subst 11573 2939 112 993 2946
refl 112
law 11575
subst 7341 112 2939 11574 11576
+ 1 11064
+ 2787 5
= 1 11579
= 11579 1
+ 3137 5
= 11582 1
+ 5 4237
spec 32 127 5778
+ 17 556
= 11586 25
spec 5685 1 5686
refl 5930
law 11589
subst 11587 128 4237 11588 11590
+ 3137 1
+ 17 2849
= 11592 11593
spec 5409 127 5410
spec 11594 1 11595
subst 11583 5930 11584 11591 11596
subst 11583 11584 11578 11585 11597
= 11579 13
spec 5685 5 5686
refl 6237
law 11601
subst 11599 2939 11064 11600 11602
subst 11581 11073 11578 11598 11603
subst 11580 6237 11578 11604 11602
+ 127 13
+ 449 5461
= 11607 1
+ 5 2787
= 11609 8
refl 11471
law 11611
subst 11610 2939 11064 11600 11612
all 11446
spec 34 127 993
spec 11614 1 11615
spec 5920 5 11616
subst 11608 11471 11578 11613 11617
= 11570 2849
refl 5929
law 11620
subst 11619 8 13 5720 11621
subst 11571 11606 11578 11618 11622
subst 11571 11578 6237 11605 11623
subst 11572 2939 112 11577 11624
subst 11571 113 17 11133 11625
mp 11568 11569 11626
intro 11627
mp 10284 993 11628
intro 11629
gen 11630
mp 116 993 11631
intro 11632
dne 11633
mp 4956 993 11634
intro 11635
gen 11636
mp 116 993 11637
intro 11638
dne 11639
intro 11640
intro 11641
gen 11642
gen 11643
gen 11644
mp 126 11567 11645
intro 11646
= 8124 1
spec 106 0 993
= 8126 1
subst 11650 5 1 993 8130
mp 11648 11649 11651
intro 11652
intro 11653
gen 11654
gen 11655
mp 111 11647 11656
intro 11657
= 8151 193
spec 100 51 993
= 1 6
subst 11661 193 216 8170 10860
subst 8155 216 193 11662 8153
mp 11659 11660 11663
intro 11664
gen 11665
mp 103 11658 11666
intro 11667
spec 95 1 993
spec 3 1 993
mp 3 11669 11670
intro 11671
gen 11672
mp 98 11668 11673
intro 11674
= 8156 1
spec 90 0 993
mp 11676 11677 8160
intro 11678
gen 11679
mp 93 11675 11680
intro 11681
* 69 193
* 5 193
* 17 11684
= 11683 11685
imp 84 11686
all 11687
* 59 0
* 1 0
* 5 11690
= 11689 11691
ind 84
* 69 0
= 11694 1
* 5 0
* 17 0
= 11697 70
= 1 11696
mul0 1
law 11700
refl 11690
law 11702
subst 11699 11690 0 11701 11703
refl 11696
law 11705
subst 11698 0 11690 11704 11706
= 1 11697
mul0 5
law 11709
subst 11708 11696 0 11710 11706
subst 9687 11696 11691 11707 11711
mul0 59
law 11713
subst 11695 0 11691 11712 11714
mp 11692 11693 11715
* 433 6
= 11717 1
+ 82 69
* 433 5
+ 11720 433
= 11721 1
+ 83 69
+ 8847 433
= 11724 1
+ 59 5
* 17 11726
+ 69 17
* 112 11728
= 11729 338
* 17 6
= 1 11731
mulS 5 1
law 11733
refl 11684
law 11735
subst 11732 11684 11726 11734 11736
refl 11727
law 11738
subst 11730 11726 11684 11737 11739
= 1 11729
+ 69 1
* 112 11742
+ 8847 338
= 11743 11744
spec 6373 59 6374
spec 11745 5 11746
subst 11741 11727 11723 11747 11739
subst 11725 11727 11685 11740 11748
= 11721 7904
refl 11719
law 11751
subst 11750 82 83 993 11752
subst 11722 11723 11685 11749 11753
mulS 69 1
law 11755
subst 11718 11719 11685 11754 11756
intro 11757
gen 11758
mp 11688 11716 11759
gen 11760
gen 11761
mp 87 11682 11762
intro 11763
+ 112 17
* 11765 5
= 11766 1
* 1 18
* 5 11765
= 11769 1
+ 7507 64
+ 6145 6169
= 11772 1
+ 70 64
+ 148 6169
+ 148 1
= 11775 11776
spec 66 1 993
spec 65 5 11778
refl 11774
law 11780
subst 11777 64 59 11779 11781
+ 1 6169
= 11772 11783
spec 65 17 11778
refl 11771
law 11786
subst 11784 7507 70 11785 11787
subst 11773 11774 77 11782 11788
* 5 113
+ 6145 59
= 11790 11791
spec 73 17 5557
spec 11792 5 11793
subst 11770 11771 77 11789 11794
* 11765 1
* 1 11765
= 11796 11797
spec 66 18 993
spec 11798 1 11799
subst 11767 11768 77 11795 11800
gen 11801
gen 11802
gen 11803
mp 81 11764 11804
intro 11805
* 17 10884
* 17 193
+ 69 11808
= 11807 11809
imp 72 11810
all 11811
* 5 8156
+ 59 11696
= 11813 11814
ind 72
* 17 8124
= 11817 1
= 69 1
+ 59 0
+ 69 0
= 11821 11742
refl 11820
law 11823
subst 11822 0 11696 11711 11824
= 1 11821
add0 59
law 11827
subst 11826 11820 59 11828 11824
subst 11819 11820 11814 11825 11829
= 11817 70
refl 11813
law 11832
subst 11831 8156 1 8160 11833
subst 11818 59 11814 11830 11834
mp 11815 11816 11835
* 112 10898
= 11837 1
* 17 9
s 18
* 112 11840
= 11841 1
+ 68 17
* 112 18
+ 11844 112
= 11845 1
+ 71 17
+ 433 148
+ 11848 112
= 11849 1
+ 70 17
+ 69 11851
+ 148 112
+ 433 11853
+ 433 1
= 11854 11855
* 112 6
= 1 11857
mulS 17 1
law 11859
refl 11808
law 11861
subst 11858 11808 11851 11860 11862
refl 11852
law 11864
subst 11856 11851 11808 11863 11865
+ 11848 1
+ 433 11776
= 11867 11868
+ 6140 5
+ 11870 1
+ 6140 8
= 11871 11872
all 11873
spec 23 69 993
spec 11874 70 11875
spec 11869 17 11876
subst 11850 11852 11809 11866 11877
= 11845 3140
refl 11843
law 11880
subst 11879 68 71 993 11881
subst 11846 11847 11809 11878 11882
mulS 17 8
law 11884
subst 11842 11843 11809 11883 11885
= 11837 338
addS 5 1
law 11888
refl 11807
law 11890
subst 11887 10884 9 11889 11891
subst 11838 11839 11809 11886 11892
intro 11893
gen 11894
mp 11812 11836 11895
gen 11896
gen 11897
mp 75 11806 11898
intro 11899
= 11684 9713
imp 65 11901
all 11902
= 11690 48
ind 65
= 11696 1
* 0 5
= 1 11907
spec 49 1 993
refl 48
law 11910
subst 11908 48 0 11909 11911
subst 11906 0 48 11912 11701
mp 11904 11905 11913
= 11731 1
= 11728 1
+ 64 5
* 6 17
= 1 11918
spec 62 1 993
spec 61 5 11920
refl 9713
law 11922
subst 11919 9713 11917 11921 11923
= 11728 42
refl 11726
law 11926
subst 11925 59 64 993 11927
subst 11916 11917 9713 11924 11928
subst 11915 11726 9713 11929 11734
intro 11930
gen 11931
mp 11903 11914 11932
gen 11933
mp 67 11900 11934
intro 11935
* 6 193
+ 11684 193
= 11937 11938
imp 61 11939
all 11940
+ 11690 0
= 9837 11942
ind 61
= 9841 1
+ 11696 0
= 1 11946
add0 11690
law 11948
refl 11942
law 11950
subst 11947 11942 11690 11949 11951
subst 9687 11690 11942 11952 11704
subst 11945 0 11942 11953 9845
mp 11943 11944 11954
* 168 6
= 11956 1
+ 8381 168
= 11958 1
+ 60 6
+ 69 5
+ 11961 168
= 11962 1
+ 60 5
s 11964
+ 11961 17
s 11966
= 11967 1
+ 11726 1
s 11969
+ 11728 5
s 11971
= 11972 1
+ 11726 193
+ 11728 6
= 11975 10886
refl 11974
law 11977
subst 11976 11726 11684 11737 11978
= 1 11975
addS 11726 1
law 11981
subst 11980 11974 11970 11982 11978
subst 11973 11974 11938 11979 11983
= 11967 193
+ 11961 1
+ 11742 5
= 11986 11987
+ 526 1
+ 11855 5
= 11989 11990
all 11991
spec 29 59 993
spec 11992 1 11993
spec 11988 5 11994
refl 11965
law 11996
subst 11985 11964 11969 11995 11997
subst 11968 11970 11938 11984 11998
addS 60 5
law 12000
subst 11963 11965 11938 11999 12001
= 11958 10890
subst 12003 58 60 993 9965
subst 11959 11960 11938 12002 12004
mulS 6 1
law 12006
subst 11957 9963 11938 12005 12007
intro 12008
gen 12009
mp 11941 11955 12010
gen 12011
mp 63 11936 12012
intro 12013
* 51 193
= 12015 193
imp 56 12016
all 12017
= 10528 0
ind 56
mp 12019 12020 10608
* 51 6
= 12022 1
+ 55 51
+ 217 51
= 12025 1
+ 55 0
s 12027
+ 217 0
s 12029
= 12030 1
s 55
= 218 193
refl 12032
law 12034
subst 12033 55 1 993 12035
= 12030 193
add0 55
law 12038
refl 12028
law 12040
subst 12037 12027 55 12039 12041
subst 12031 12032 193 12036 12042
addS 55 0
law 12044
subst 12026 12028 193 12043 12045
mulS 51 1
law 12047
subst 12023 12024 193 12046 12048
intro 12049
gen 12050
mp 12018 12021 12051
mp 57 12014 12052
intro 12053
= 5503 1
+ 11690 1
+ 11696 5
= 12057 1
= 12057 13
refl 12056
law 12060
subst 12059 11690 0 11701 12061
subst 12058 2 1 11670 12062
mulS 1 0
law 12064
subst 12055 12056 1 12063 12065
gen 12066
mp 54 12054 12067
intro 12068
* 0 193
= 12070 0
imp 49 12071
all 12072
* 0 0
= 12074 0
ind 49
mul0 0
law 12077
mp 12075 12076 12078
* 0 6
= 12080 1
+ 48 0
+ 11907 0
= 12083 1
add0 48
law 12085
subst 12084 48 0 993 12086
mulS 0 1
law 12088
subst 12081 12082 0 12087 12089
intro 12090
gen 12091
mp 12073 12079 12092
mp 50 12069 12093
intro 12094
= 113 25
imp 12096 4234
= 128 8
= 127 5
imp 12098 12099
all 12100
spec 40 17 993
spec 12101 5 12102
spec 12097 1 12103
= 135 1
= 10946 1
spec 14 5 8152
subst 12106 13 8 12107 993
subst 12105 42 8 12108 10982
mp 36 12104 12109
intro 12110
gen 12111
gen 12112
gen 12113
mp 47 12095 12114
intro 12115
+ 17 193
= 12117 10884
imp 12118 37
imp 38 12119
all 12120
= 8124 8156
imp 12122 104
ind 38
subst 11650 8156 1 8160 993
subst 1967 8124 1 12125 10903
intro 12126
mp 12123 12124 12127
= 10941 9
inj 25 8
law 12130
+ 112 6
= 12132 1
subst 12133 10884 9 11889 993
= 1 12132
addS 17 1
law 12136
refl 12117
law 12138
subst 12135 12117 10941 12137 12139
subst 10944 12117 9 12134 12140
mp 12129 12131 12141
mp 36 993 12142
intro 12143
intro 12144
gen 12145
mp 12121 12128 12146
gen 12147
gen 12148
mp 41 12116 12149
intro 12150
+ 112 18
= 12152 1
+ 11765 5
= 12154 1
+ 5461 1
+ 17 112
+ 12157 1
= 12158 6215
spec 5409 17 5410
spec 12159 1 12160
= 12154 13
spec 3141 5 3142
refl 19
law 12164
subst 12162 18 5461 12163 12165
subst 12155 12156 31 12161 12166
= 1 12154
+ 11765 1
= 12169 6214
spec 6239 5 6240
spec 12170 1 12171
subst 12168 19 20 12172 12165
subst 12153 19 31 12167 12173
gen 12174
gen 12175
gen 12176
mp 35 12151 12177
intro 12178
+ 17 13
+ 135 17
= 1 12181
spec 6239 1 6240
spec 5408 5 12183
refl 26
law 12185
subst 12182 26 12180 12184 12186
= 12152 113
refl 20
law 12189
subst 12188 8 13 5720 12190
subst 12153 12180 26 12187 12191
subst 12155 20 26 12192 12172
gen 12193
gen 12194
gen 12195
mp 30 12179 12196
intro 12197
+ 18 193
+ 17 10884
= 12199 12200
imp 21 12201
all 12202
+ 8 0
+ 5 8156
= 12204 12205
ind 21
+ 18 0
= 12208 1
= 18 25
= 1 8124
refl 8156
law 12212
subst 12211 8156 1 8160 12213
refl 8
law 12215
subst 12210 1 8156 12214 12216
add0 8
law 12218
subst 12209 8 12205 12217 12219
mp 12206 12207 12220
+ 11765 6
= 12222 1
s 19
s 12154
= 12225 1
s 20
s 12152
= 12228 1
+ 17 9
+ 112 11840
= 12231 113
= 1 10898
subst 12233 10884 9 11889 10914
refl 12230
law 12235
subst 12232 9 10884 12234 12236
= 1 12231
addS 17 8
law 12239
subst 12238 12230 12227 12240 12236
subst 12229 12230 12200 12237 12241
= 12225 193
refl 12224
law 12244
subst 12243 19 20 993 12245
subst 12226 12227 12200 12242 12246
addS 18 1
law 12248
subst 12223 12224 12200 12247 12249
intro 12250
gen 12251
mp 12203 12221 12252
gen 12253
gen 12254
mp 24 12198 12255
intro 12256
= 10884 8094
imp 14 12258
all 12259
= 8156 2
ind 14
+ 0 5
= 1 12263
refl 2
law 12265
subst 12264 2 1 11670 12266
subst 11648 1 2 12267 8160
mp 12261 12262 12268
= 11840 1
s 13
= 1 8097
spec 11 1 993
spec 10 5 12273
subst 12272 8094 12271 12274 8172
= 11840 193
refl 9
law 12277
subst 12276 8 13 993 12278
subst 12270 12271 8094 12275 12279
subst 10899 9 8094 12280 11889
intro 12281
gen 12282
mp 12260 12269 12283
gen 12284
mp 16 12257 12285
intro 12286
+ 6 193
s 10884
= 12288 12289
imp 10 12290
all 12291
+ 193 0
= 12293 8157
ind 10
+ 6 0
= 12296 1
subst 10835 1 8156 12214 10860
add0 193
law 12299
subst 12297 193 8157 12298 12300
mp 12294 12295 12301
+ 168 6
= 12303 1
s 7
s 8100
= 12306 1
s 9
s 11840
= 12309 193
refl 12308
law 12311
subst 12310 9 10884 12234 12312
= 12306 193
refl 12305
law 12315
subst 12314 7 9 993 12316
subst 12307 12308 12289 12313 12317
addS 6 1
law 12319
subst 12304 12305 12289 12318 12320
intro 12321
gen 12322
mp 12292 12302 12323
gen 12324
mp 12 12287 12325
intro 12326
+ 0 193
= 12328 193
imp 3 12329
all 12330
= 10625 0
ind 3
mp 12332 12333 10627
+ 0 6
= 12335 1
s 2
s 12263
= 12338 193
refl 12337
law 12340
subst 12339 2 1 993 12341
addS 0 1
law 12343
subst 12336 12337 193 12342 12344
intro 12345
gen 12346
mp 12331 12334 12347
mp 4 12327 12348"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) :=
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
