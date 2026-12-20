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
v n7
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
v n9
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
s 38
+ 102 2
v n5
s 104
* 105 4
s 106
= 103 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 38
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
imp 120 8
imp 101 121
imp 122 8
imp 123 8
imp 21 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
all 130
imp 131 8
s 31
+ 133 2
= 134 107
imp 135 8
all 136
imp 137 8
+ 112 31
= 12 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 138 144
imp 145 8
imp 146 8
imp 101 147
imp 148 8
imp 149 8
imp 21 150
imp 151 8
imp 152 8
all 153
imp 154 8
imp 155 8
all 156
imp 157 8
= 4 2
imp 158 159
imp 132 160
all 161
all 162
all 163
all 164"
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
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
= 160 0
imp 345 89
all 346
imp 347 89
v n7
= 59 349
imp 350 89
all 351
imp 352 89
= 59 112
imp 354 89
all 355
imp 356 89
= 1 51
imp 357 358
imp 353 359
all 360
s 6
+ 362 1
s 159
* 364 112
s 365
= 363 366
imp 367 89
all 368
imp 369 89
* 1 366
+ 371 6
= 127 372
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 361 379
imp 361 89
= 7 366
imp 382 89
all 383
imp 384 89
+ 371 5
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 381 393
imp 394 89
imp 380 395
imp 396 89
imp 280 397
imp 348 398
all 399
all 400
+ 234 1
= 402 331
imp 403 89
all 404
imp 405 89
+ 336 112
= 17 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 414 89
imp 401 415
imp 416 89
imp 417 89
imp 344 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 174
all 427
all 428
= 329 6
imp 430 89
all 431
imp 432 89
all 433
= 252 17
imp 435 89
all 436
imp 437 89
imp 438 89
imp 251 439
imp 440 89
imp 441 89
all 442
imp 443 89
all 444
all 445
imp 289 280
all 447
all 448
all 449
all 450
imp 280 89
all 452
imp 453 89
all 454
all 455
all 456
v n6
s 458
= 160 459
imp 460 89
all 461
imp 462 89
v n8
= 59 464
imp 465 89
all 466
imp 467 89
imp 468 359
all 469
imp 470 379
imp 470 89
imp 472 393
imp 473 89
imp 471 474
imp 475 89
imp 280 476
imp 463 477
all 478
all 479
s 211
* 481 5
s 482
= 402 483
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
imp 480 497
imp 498 89
imp 499 89
imp 344 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
= 160 349
imp 509 89
all 510
imp 511 89
v n9
= 59 513
imp 514 89
all 515
imp 516 89
imp 517 359
all 518
imp 519 379
imp 519 89
imp 521 393
imp 522 89
imp 520 523
imp 524 89
imp 280 525
imp 512 526
all 527
all 528
* 214 5
s 530
= 402 531
imp 532 89
all 533
imp 534 89
* 1 531
+ 536 112
= 17 537
imp 538 89
all 539
imp 540 89
imp 541 89
imp 535 542
imp 543 89
imp 544 89
imp 529 545
imp 546 89
imp 547 89
imp 344 548
imp 549 89
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
= 59 213
imp 557 89
all 558
imp 559 89
= 59 127
imp 561 89
all 562
imp 563 89
imp 564 358
imp 560 565
all 566
imp 567 177
imp 567 89
imp 569 104
imp 570 89
imp 568 571
imp 572 89
imp 573 89
imp 556 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 508 579
all 580
all 581
all 582
= 212 531
imp 584 89
all 585
imp 586 89
+ 536 127
= 17 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 587 593
imp 594 89
imp 595 89
imp 529 596
imp 597 89
imp 598 89
imp 344 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 556 104
imp 607 608
all 609
all 610
s 349
= 160 612
imp 613 89
all 614
imp 615 89
imp 616 526
all 617
all 618
s 214
* 620 5
s 621
= 212 622
imp 623 89
all 624
imp 625 89
* 1 622
+ 627 127
= 17 628
imp 629 89
all 630
imp 631 89
imp 632 89
imp 626 633
imp 634 89
imp 635 89
imp 619 636
imp 637 89
imp 638 89
imp 344 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
= 402 622
imp 648 89
all 649
imp 650 89
+ 627 112
= 17 652
imp 653 89
all 654
imp 655 89
imp 656 89
imp 651 657
imp 658 89
imp 659 89
imp 619 660
imp 661 89
imp 662 89
imp 344 663
imp 664 89
imp 665 89
all 666
imp 667 89
imp 668 89
all 669
imp 670 89
imp 671 104
imp 647 672
all 673
all 674
imp 611 675
all 676
imp 348 477
all 678
all 679
= 212 331
imp 681 89
all 682
imp 683 89
+ 336 127
= 17 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 684 690
imp 691 89
imp 692 89
imp 680 693
imp 694 89
imp 695 89
imp 344 696
imp 697 89
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 680 415
imp 705 89
imp 706 89
imp 344 707
imp 708 89
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 715 104
imp 704 716
all 717
all 718
ind 611
= 17 1
= 1 5
imp 348 526
all 723
all 724
imp 725 415
imp 726 89
imp 727 89
imp 344 728
imp 729 89
imp 730 89
all 731
imp 732 89
imp 733 89
all 734
imp 735 89
imp 736 174
hyp
spec 428 17 738
spec 737 1 739
mp 715 740 738
refl 1
law 742
subst 722 1 0 741 743
spec 737 5 739
mp 704 745 738
subst 721 0 1 744 746
intro 747
intro 748
gen 749
gen 750
mp 719 720 751
= 160 464
imp 753 89
all 754
imp 755 89
v n10
= 59 757
imp 758 89
all 759
imp 760 89
imp 761 359
all 762
imp 763 379
imp 763 89
imp 765 393
imp 766 89
imp 764 767
imp 768 89
imp 280 769
imp 756 770
all 771
all 772
* 459 5
s 774
= 402 775
imp 776 89
all 777
imp 778 89
* 1 775
+ 780 112
= 17 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 779 786
imp 787 89
imp 788 89
imp 773 789
imp 790 89
imp 791 89
imp 344 792
imp 793 89
imp 794 89
all 795
imp 796 89
imp 797 89
all 798
imp 799 89
= 59 458
imp 801 89
all 802
imp 803 89
imp 560 358
imp 804 805
all 806
= 17 176
imp 807 808
imp 807 89
imp 810 721
imp 811 89
imp 809 812
imp 813 89
imp 814 89
imp 800 815
imp 816 89
imp 817 89
all 818
s 464
= 160 820
imp 821 89
all 822
imp 823 89
imp 824 770
all 825
all 826
s 459
* 828 5
s 829
= 402 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 112
= 17 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 843 89
imp 827 844
imp 845 89
imp 846 89
imp 344 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
= 160 513
imp 856 89
all 857
imp 858 89
v n11
= 59 860
imp 861 89
all 862
imp 863 89
imp 864 359
all 865
imp 866 379
imp 866 89
imp 868 393
imp 869 89
imp 867 870
imp 871 89
imp 280 872
imp 859 873
all 874
all 875
* 612 5
s 877
= 402 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
imp 891 89
imp 876 892
imp 893 89
imp 894 89
imp 344 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 804 358
imp 353 904
all 905
imp 906 177
imp 906 89
imp 908 104
imp 909 89
imp 907 910
imp 911 89
imp 912 89
imp 903 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 855 918
imp 463 873
all 920
all 921
imp 922 497
imp 923 89
imp 924 89
imp 344 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
v n12
= 59 934
imp 935 89
all 936
imp 937 89
imp 938 359
all 939
imp 940 379
imp 940 89
imp 942 393
imp 943 89
imp 941 944
imp 945 89
imp 280 946
imp 512 947
all 948
all 949
imp 950 545
imp 951 89
imp 952 89
imp 344 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 468 565
all 962
imp 963 177
imp 963 89
imp 965 104
imp 966 89
imp 964 967
imp 968 89
imp 969 89
imp 961 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 933 975
all 976
spec 582 112 738
spec 977 17 978
spec 919 5 979
mp 647 980 738
imp 906 808
imp 908 721
imp 983 89
imp 982 984
imp 985 89
imp 986 89
imp 903 987
imp 988 89
imp 989 89
all 990
= 212 830
imp 992 89
all 993
imp 994 89
+ 835 127
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 827 1004
imp 1005 89
imp 1006 89
imp 344 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
s 513
= 160 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 873
all 1021
all 1022
s 612
* 1024 5
s 1025
= 402 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 112
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 89
imp 1023 1040
imp 1041 89
imp 1042 89
imp 344 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
= 160 757
imp 1052 89
all 1053
imp 1054 89
imp 1055 947
all 1056
all 1057
* 820 5
s 1059
= 402 1060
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
imp 344 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
imp 353 358
imp 468 1086
all 1087
imp 1088 177
imp 1088 89
imp 1090 104
imp 1091 89
imp 1089 1092
imp 1093 89
imp 1094 89
imp 1085 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1051 1100
imp 463 947
all 1102
all 1103
imp 1104 497
imp 1105 89
imp 1106 89
imp 344 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
v n13
= 59 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 359
all 1121
imp 1122 379
imp 1122 89
imp 1124 393
imp 1125 89
imp 1123 1126
imp 1127 89
imp 280 1128
imp 512 1129
all 1130
all 1131
imp 1132 545
imp 1133 89
imp 1134 89
imp 344 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 517 565
all 1144
imp 1145 177
imp 1145 89
imp 1147 104
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1143 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1115 1157
all 1158
spec 582 127 738
spec 1159 112 1160
spec 1101 5 1161
mp 1015 1162 738
= 112 17
= 127 1
= 1 112
mp 983 738 738
intro 1167
intro 1168
mp 985 738 1169
intro 1170
dne 1171
mp 908 1172 738
refl 17
law 1174
subst 1166 17 1 1173 1175
= 212 878
imp 1177 89
all 1178
imp 1179 89
+ 883 127
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
imp 1188 89
imp 876 1189
imp 1190 89
imp 1191 89
imp 344 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
+ 214 1
= 1201 1060
imp 1202 89
all 1203
imp 1204 89
+ 1065 213
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
imp 1213 89
imp 1058 1214
imp 1215 89
imp 1216 89
imp 344 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1085 721
imp 1225 1226
= 160 860
imp 1228 89
all 1229
imp 1230 89
imp 1231 1129
all 1232
all 1233
* 1016 5
s 1235
= 212 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 127
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1234 1250
imp 1251 89
imp 1252 89
imp 344 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
= 402 1236
imp 1262 89
all 1263
imp 1264 89
+ 1241 112
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1265 1271
imp 1272 89
imp 1273 89
imp 1234 1274
imp 1275 89
imp 1276 89
imp 344 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 104
imp 1261 1286
all 1287
spec 1288 5 738
spec 1227 1 1289
mp 1200 1290 738
mp 903 1291 738
subst 721 1 17 1176 1292
= 112 6
imp 906 1294
= 112 5
imp 908 1296
imp 1297 89
imp 1295 1298
mp 1297 738 738
intro 1300
intro 1301
mp 1299 738 1302
intro 1303
dne 1304
mp 908 1305 738
subst 1165 5 17 1293 1306
mp 1164 738 1307
intro 1308
= 159 1
mp 982 738 738
intro 1311
intro 1312
mp 985 738 1313
intro 1314
dne 1315
mp 906 1316 738
subst 1166 17 176 1317 1175
= 159 176
refl 6
law 1320
subst 1319 5 1 1292 1321
subst 1310 176 17 1318 1322
mp 1295 738 738
intro 1324
intro 1325
mp 1299 738 1326
intro 1327
dne 1328
mp 906 1329 738
subst 1165 6 17 1323 1330
mp 1164 738 1331
intro 1332
mp 908 1309 1333
intro 1334
dne 1335
intro 1336
mp 986 738 738
intro 1338
intro 1339
mp 988 738 1340
intro 1341
dne 1342
mp 986 1337 1343
intro 1344
mp 903 738 738
intro 1346
intro 1347
mp 988 738 1348
intro 1349
dne 1350
mp 903 1345 1351
intro 1352
mp 989 1353 738
mp 1164 738 1354
intro 1355
gen 1356
mp 991 1163 1357
intro 1358
dne 1359
intro 1360
mp 814 738 738
intro 1362
intro 1363
mp 816 738 1364
intro 1365
dne 1366
mp 814 1361 1367
intro 1368
mp 800 738 738
intro 1370
intro 1371
mp 816 738 1372
intro 1373
dne 1374
mp 800 1369 1375
intro 1376
mp 817 1377 738
mp 37 738 1378
intro 1379
gen 1380
mp 819 981 1381
intro 1382
dne 1383
intro 1384
intro 1385
gen 1386
gen 1387
intro 1388
gen 1389
mp 677 752 1390
gen 1391
intro 1392
imp 819 89
= 112 176
imp 906 1395
= 112 1
imp 908 1397
imp 1398 89
imp 1396 1399
imp 1400 89
imp 1401 89
imp 903 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
* 214 17
s 1408
= 7 1409
imp 1410 89
all 1411
imp 1412 89
* 1 1409
+ 1414 5
= 112 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1413 1420
imp 1421 89
imp 1422 89
all 1423
= 213 273
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 271 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
all 1434
spec 456 5 738
spec 1435 1 1436
spec 454 112 1437
= 127 176
imp 1088 1439
imp 1090 1165
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 89
imp 1085 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
spec 1448 1 738
= 127 337
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 335 1456
imp 1457 89
= 458 273
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 271 1463
imp 1464 89
= 458 372
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 370 1470
imp 1471 89
imp 763 1472
= 458 386
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 385 1478
imp 1479 89
imp 765 1480
imp 1481 89
imp 1473 1482
imp 1483 89
imp 1465 1484
imp 756 1485
all 1486
all 1487
= 160 775
imp 1489 89
all 1490
imp 1491 89
+ 780 17
= 127 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 1500 89
imp 1488 1501
imp 1502 89
imp 1503 89
imp 1458 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
spec 901 17 738
* 51 17
s 1511
= 329 1512
imp 1513 89
all 1514
imp 1515 89
* 1 1512
+ 1517 0
= 112 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1516 1523
imp 1524 89
* 159 127
s 1526
= 7 1527
imp 1528 89
all 1529
imp 1530 89
* 1 1527
+ 1532 5
= 213 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1531 1538
imp 1539 89
* 364 127
s 1541
= 363 1542
imp 1543 89
all 1544
imp 1545 89
* 1 1542
+ 1547 6
= 213 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1546 1553
imp 1554 89
imp 519 1555
= 7 1542
imp 1557 89
all 1558
imp 1559 89
+ 1547 5
= 213 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 521 1568
imp 1569 89
imp 1556 1570
imp 1571 89
imp 1540 1572
imp 512 1573
all 1574
all 1575
imp 1576 1423
imp 1577 89
imp 1578 89
imp 1525 1579
imp 1580 89
spec 1507 5 738
mp 1525 738 738
= 402 820
imp 1584 89
all 1585
imp 1586 89
* 234 213
s 1588
= 7 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 5
= 458 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 761 565
all 1603
s 234
* 1605 213
s 1606
= 363 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 6
= 458 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1604 1620
imp 1604 89
= 7 1607
imp 1623 89
all 1624
imp 1625 89
+ 1612 5
= 458 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1626 1632
imp 1633 89
imp 1622 1634
imp 1635 89
imp 1621 1636
imp 1637 89
imp 1602 1638
imp 1587 1639
* 159 458
s 1641
= 7 1642
imp 1643 89
all 1644
imp 1645 89
* 1 1642
+ 1647 5
= 349 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1646 1653
imp 1654 89
* 364 458
s 1656
= 363 1657
imp 1658 89
all 1659
imp 1660 89
* 1 1657
+ 1662 6
= 349 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1661 1668
imp 1669 89
imp 866 1670
= 7 1657
imp 1672 89
all 1673
imp 1674 89
+ 1662 5
= 349 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1675 1681
imp 1682 89
imp 868 1683
imp 1684 89
imp 1671 1685
imp 1686 89
imp 1655 1687
imp 1020 1688
all 1689
spec 1690 5 738
spec 1640 1 1691
+ 349 1
= 1693 612
imp 1694 89
all 1695
imp 1696 89
= 402 464
imp 1698 89
all 1699
imp 1700 89
+ 464 1
= 1702 5
imp 1703 89
all 1704
imp 1705 89
= 402 5
imp 1707 89
all 1708
imp 1709 89
imp 1706 1710
imp 1701 1711
= 212 17
imp 1713 89
all 1714
imp 1715 89
= 212 5
imp 1717 89
all 1718
imp 1719 89
imp 108 1720
imp 1716 1721
all 1722
spec 125 6 738
spec 1723 458 1724
spec 1712 459 1725
mp 512 1726 738
spec 102 458 738
mp 1697 1727 1728
mp 616 1692 1729
mp 1540 1730 738
intro 1731
intro 1732
gen 1733
gen 1734
mp 1576 738 1735
mp 1422 1736 738
intro 1737
mp 1578 1583 1738
intro 1739
mp 1581 1582 1740
intro 1741
mp 1509 1510 1742
intro 1743
mp 903 738 1744
* 620 17
s 1746
= 363 1747
imp 1748 89
all 1749
imp 1750 89
* 1 1747
+ 1752 6
= 112 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1751 1758
imp 1759 89
= 212 1747
imp 1761 89
all 1762
imp 1763 89
+ 1752 127
= 112 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
* 828 112
s 1773
= 1201 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 213
= 127 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
= 7 1774
imp 1788 89
all 1789
imp 1790 89
+ 1779 5
= 127 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 1165
imp 1787 1800
* 1024 127
s 1802
= 160 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 17
= 213 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
= 7 1803
imp 1817 89
all 1818
imp 1819 89
+ 1808 5
= 213 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 1828 104
imp 1816 1829
all 1830
= 160 1589
imp 1832 89
all 1833
imp 1834 89
+ 1594 17
= 458 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1602 104
imp 1843 1844
all 1845
all 1846
= 349 302
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 300 1852
imp 1853 89
= 349 314
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 313 1859
imp 1860 89
imp 1861 104
imp 1854 1862
all 1863
all 1864
all 1865
spec 327 17 738
spec 1866 5 1867
spec 1847 211 1868
spec 1831 112 1869
spec 1801 176 1870
mp 1772 1871 738
imp 906 1760
= 7 1747
imp 1874 89
all 1875
imp 1876 89
+ 1752 5
= 112 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 908 1885
imp 1886 89
imp 1873 1887
= 1201 214
imp 1889 89
all 1890
imp 1891 89
+ 459 1
= 1893 459
imp 1894 89
all 1895
imp 1896 89
* 459 112
s 1898
= 7 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 5
= 127 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
= 363 1774
imp 1913 89
all 1914
imp 1915 89
+ 1779 6
= 127 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1088 1924
imp 1090 1799
imp 1926 89
imp 1925 1927
imp 1928 89
imp 1912 1929
imp 1897 1930
imp 616 1573
all 1932
spec 1933 127 738
spec 1931 1 1934
spec 92 211 738
mp 1892 1935 1936
mp 1422 1937 738
mp 1873 738 738
intro 1939
intro 1940
mp 1888 1938 1941
intro 1942
dne 1943
mp 906 1944 738
mp 1760 1872 1945
intro 1946
mp 1396 738 1947
spec 1801 1 1870
mp 1772 1949 738
mp 1886 738 738
intro 1951
intro 1952
mp 1888 1938 1953
intro 1954
dne 1955
mp 908 1956 738
mp 1885 1950 1957
intro 1958
mp 1398 1948 1959
intro 1960
mp 1401 1745 1961
intro 1962
mp 1404 1451 1963
intro 1964
mp 1450 738 1965
intro 1966
gen 1967
mp 1424 1438 1968
intro 1969
dne 1970
intro 1971
mp 496 738 738
intro 1973
intro 1974
mp 498 738 1975
intro 1976
dne 1977
mp 496 1972 1978
intro 1979
mp 480 738 738
intro 1981
intro 1982
mp 498 738 1983
intro 1984
dne 1985
mp 480 1980 1986
intro 1987
mp 499 738 738
intro 1989
intro 1990
mp 501 738 1991
intro 1992
dne 1993
mp 499 1988 1994
intro 1995
mp 344 738 738
intro 1997
intro 1998
mp 501 738 1999
intro 2000
dne 2001
mp 344 1996 2002
intro 2003
mp 502 2004 738
mp 1407 738 2005
intro 2006
gen 2007
mp 504 738 2008
intro 2009
dne 2010
mp 1394 738 2011
intro 2012
gen 2013
mp 507 738 2014
intro 2015
dne 2016
intro 2017
gen 2018
gen 2019
gen 2020
mp 583 1393 2021
intro 2022
imp 289 89
all 2024
* 296 1
+ 2026 5
= 2027 17
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 313 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
* 176 5
spec 445 2038 738
spec 2037 17 2039
imp 321 89
all 2041
imp 2042 89
spec 2041 1 738
= 2027 213
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 313 2049
imp 2050 89
imp 2051 321
* 159 213
s 2053
= 7 2054
imp 2055 89
all 2056
imp 2057 89
* 2054 1
+ 2059 5
= 2060 458
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2058 2065
imp 2066 89
* 1 2054
+ 2068 5
= 458 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2058 2074
imp 2075 89
imp 2067 2076
all 2077
= 282 349
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 271 2083
imp 2084 89
= 349 273
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 271 2090
imp 2091 89
imp 2085 2092
all 2093
all 2094
spec 450 112 738
spec 2095 17 2096
spec 2078 5 2097
spec 2052 1 2098
mp 289 2099 738
mp 280 2044 2100
intro 2101
mp 2043 738 2102
intro 2103
gen 2104
mp 2025 2040 2105
intro 2106
dne 2107
gen 2108
gen 2109
gen 2110
mp 457 2023 2111
intro 2112
mp 271 738 738
intro 2114
intro 2115
mp 288 738 2116
intro 2117
dne 2118
mp 271 738 2119
mp 286 738 738
intro 2121
intro 2122
mp 288 738 2123
intro 2124
dne 2125
spec 304 1 738
= 213 1
* 296 5
+ 2129 17
= 2130 42
= 2026 301
spec 66 267 738
spec 2132 1 2133
refl 282
law 2135
subst 2131 281 272 2134 2136
= 1 2130
subst 2138 282 127 738 2136
subst 2128 282 273 2137 2139
mp 274 2127 2140
intro 2141
mp 306 738 2142
intro 2143
gen 2144
mp 285 2126 2145
intro 2146
dne 2147
mp 277 2120 2148
intro 2149
intro 2150
gen 2151
gen 2152
gen 2153
gen 2154
mp 451 2113 2155
intro 2156
= 252 159
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 251 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 444 2167
all 2168
= 7 159
imp 2170 89
all 2171
imp 2172 89
* 159 1
+ 2174 5
= 2175 0
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
ind 444
+ 58 0
= 2187 0
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 433 2192
imp 2193 89
spec 2183 0 738
spec 433 1 738
mp 433 738 2196
* 176 0
+ 2198 0
= 2199 0
spec 2189 0 738
* 6 0
+ 2202 0
= 2203 1
mul0 176
law 2205
add0 2198
law 2207
subst 2204 2198 0 2206 2208
mp 2200 2201 2209
intro 2210
mp 2191 2197 2211
intro 2212
mp 2194 2195 2213
intro 2214
mp 2185 2186 2215
= 7 211
imp 2217 89
all 2218
imp 2219 89
+ 222 5
= 2221 234
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
mp 438 738 738
intro 2232
intro 2233
mp 440 738 2234
intro 2235
dne 2236
= 7 214
imp 2238 89
all 2239
imp 2240 89
* 214 1
+ 2242 5
= 2243 211
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
= 6 234
imp 2254 89
+ 364 1
= 2256 211
imp 2257 89
all 2258
imp 2259 89
+ 222 159
= 2261 234
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
spec 2251 6 738
= 160 211
imp 2270 89
all 2271
imp 2272 89
imp 1310 89
+ 1605 1
= 2275 5
imp 2276 89
all 2277
imp 2278 89
imp 2274 2279
imp 1710 2280
spec 198 6 738
spec 2281 234 2282
mp 2273 2283 738
mp 2255 2284 738
mp 2260 738 2285
+ 239 6
= 2287 159
spec 2263 1 738
+ 219 159
= 2290 1
s 252
+ 219 17
s 2293
= 2294 176
refl 2292
law 2296
subst 2295 252 17 738 2297
addS 239 5
law 2299
subst 2291 2292 159 2298 2300
mp 2288 2289 2301
intro 2302
mp 2265 2286 2303
intro 2304
mp 2268 2269 2305
intro 2306
mp 2253 738 2307
intro 2308
= 329 211
imp 2310 89
all 2311
imp 2312 89
+ 222 0
= 2314 234
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
spec 2251 0 738
spec 433 112 738
mp 2313 738 2323
* 234 176
+ 2325 0
= 2326 159
spec 2316 176 738
* 211 6
+ 2329 0
= 2330 1
+ 239 234
+ 219 211
= 2333 1
+ 64 1
+ 64 159
= 2335 2336
= 1 211
= 1 159
subst 2339 6 234 738 1321
refl 234
law 2341
subst 2338 234 6 2340 2342
+ 58 6
refl 2344
law 2345
subst 2337 6 234 2343 2346
subst 2334 2287 159 2301 2347
mulS 234 1
law 2349
add0 2325
law 2351
subst 2331 2325 2332 2350 2352
subst 2331 2332 159 2348 2353
mp 2327 2328 2354
intro 2355
mp 2318 2324 2356
intro 2357
mp 2321 2322 2358
intro 2359
mp 2253 738 2360
intro 2361
mp 2255 2309 2362
intro 2363
dne 2364
mp 2253 738 2365
intro 2366
gen 2367
mp 437 2237 2368
intro 2369
dne 2370
intro 2371
mp 251 738 738
intro 2373
intro 2374
mp 440 738 2375
intro 2376
dne 2377
mp 251 2372 2378
mp 2231 738 2379
intro 2380
gen 2381
mp 443 738 2382
intro 2383
dne 2384
intro 2385
gen 2386
mp 2169 2216 2387
gen 2388
mp 446 2157 2389
intro 2390
imp 97 433
spec 166 0 738
spec 2392 1 2393
spec 97 1 738
mp 97 2394 2395
gen 2396
mp 434 2391 2397
intro 2398
= 5 0
= 17 0
= 212 1512
imp 2402 89
all 2403
imp 2404 89
+ 1517 127
= 112 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
= 7 1512
imp 2414 89
all 2415
imp 2416 89
+ 1517 5
= 112 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 2425 1397
imp 2413 2426
* 51 112
s 2428
= 160 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 17
= 127 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
= 7 2429
imp 2443 89
all 2444
imp 2445 89
+ 2434 5
= 127 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 104
imp 2442 2455
all 2456
= 458 302
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 300 2462
imp 2463 89
= 458 314
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 313 2469
imp 2470 89
imp 2471 104
imp 2464 2472
all 2473
all 2474
all 2475
spec 327 5 738
spec 2476 1 2477
spec 325 0 2478
spec 2457 17 2479
spec 2427 0 2480
mp 414 2481 738
mp 344 2482 738
intro 2483
mp 414 738 738
intro 2485
intro 2486
mp 416 738 2487
intro 2488
dne 2489
mp 414 2484 2490
intro 2491
mp 401 738 738
intro 2493
intro 2494
mp 416 738 2495
intro 2496
dne 2497
mp 401 2492 2498
intro 2499
mp 417 738 738
intro 2501
intro 2502
mp 419 738 2503
intro 2504
dne 2505
mp 417 2500 2506
intro 2507
mp 419 738 1999
intro 2509
dne 2510
mp 344 2508 2511
intro 2512
mp 420 2513 738
mp 2401 738 2514
intro 2515
gen 2516
mp 422 738 2517
intro 2518
dne 2519
mp 2400 738 2520
intro 2521
gen 2522
mp 425 738 2523
intro 2524
dne 2525
intro 2526
gen 2527
gen 2528
mp 429 2399 2529
intro 2530
+ 2026 17
= 2532 213
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 300 2537
imp 2538 89
* 211 213
s 2540
= 402 2541
imp 2542 89
all 2543
imp 2544 89
* 2541 1
+ 2546 112
= 2547 458
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
= 7 2541
imp 2555 89
all 2556
imp 2557 89
+ 2546 5
= 2559 458
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2558 2564
imp 2565 89
imp 2566 721
imp 2554 2567
* 214 458
s 2569
= 160 2570
imp 2571 89
all 2572
imp 2573 89
* 2570 1
+ 2575 17
= 2576 349
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
= 7 2570
imp 2584 89
all 2585
imp 2586 89
+ 2575 5
= 2588 349
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 104
imp 2583 2596
all 2597
= 240 464
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 238 2603
imp 2604 89
= 252 464
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 251 2610
imp 2611 89
imp 2612 104
imp 2605 2613
all 2614
all 2615
spec 264 127 738
spec 2616 266 2617
spec 2598 5 2618
spec 2568 1 2619
* 1 2541
+ 2621 5
= 458 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2558 2627
imp 2628 89
imp 2629 2566
* 1642 1
+ 2631 5
= 2632 349
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 1646 2637
imp 2638 89
imp 1655 2639
all 2640
= 464 273
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 271 2646
imp 2647 89
= 282 464
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 271 2653
imp 2654 89
imp 2648 2655
all 2656
all 2657
spec 293 127 738
spec 2658 112 2659
spec 2641 17 2660
spec 2630 5 2661
mp 309 2662 738
mp 2539 2620 2663
spec 2630 1 2661
mp 321 2665 738
mp 2051 2664 2666
intro 2667
intro 2668
gen 2669
gen 2670
gen 2671
gen 2672
gen 2673
mp 328 2531 2674
intro 2675
mp 279 738 2116
intro 2677
dne 2678
mp 271 738 2679
mp 277 738 738
intro 2681
intro 2682
mp 279 738 2683
intro 2684
dne 2685
spec 2534 1 738
= 2130 1
= 1 213
refl 127
law 2690
subst 2689 127 273 738 2691
subst 2688 273 127 2692 2137
mp 283 2687 2693
intro 2694
mp 2536 738 2695
intro 2696
gen 2697
mp 276 2686 2698
intro 2699
dne 2700
mp 286 2680 2701
intro 2702
intro 2703
gen 2704
gen 2705
gen 2706
gen 2707
mp 294 2676 2708
intro 2709
imp 224 89
all 2711
= 220 2293
+ 1 127
+ 1 112
= 2714 2715
= 127 112
imp 2716 2717
+ 1 213
= 2719 13
= 213 5
imp 2720 2721
all 2722
spec 46 112 738
spec 2723 17 2724
spec 2718 219 2725
+ 1408 127
= 2727 1
= 458 1
+ 2242 112
+ 1408 112
= 2730 2731
= 1 17
= 8 112
imp 2734 89
all 2735
imp 2736 89
imp 2737 721
imp 121 2738
spec 202 5 738
spec 2739 1 2740
= 402 214
imp 2742 89
all 2743
imp 2744 89
= 212 459
imp 2746 89
all 2747
imp 2748 89
+ 530 112
= 2750 458
+ 2242 127
= 2752 458
imp 2753 187
imp 2751 2754
imp 2749 2755
= 1201 612
imp 2757 89
all 2758
imp 2759 89
+ 774 127
= 2761 349
* 459 1
+ 2763 213
= 2764 349
imp 2765 187
imp 2762 2766
imp 2760 2767
all 2768
= 1893 820
imp 2770 89
all 2771
imp 2772 89
+ 877 213
= 2774 464
* 612 1
+ 2776 17
= 2777 464
imp 2778 187
imp 2775 2779
imp 2773 2780
all 2781
all 2782
= 212 1016
imp 2784 89
all 2785
imp 2786 89
+ 1059 112
= 2788 513
* 820 1
+ 2790 17
= 2791 513
imp 2792 187
imp 2789 2793
imp 2787 2794
all 2795
all 2796
all 2797
= 220 757
= 223 757
imp 2800 187
imp 2799 2801
imp 218 2802
all 2803
all 2804
all 2805
all 2806
spec 232 213 738
spec 2807 127 2808
spec 2798 17 2809
spec 2783 112 2810
spec 2769 1 2811
spec 2756 5 2812
mp 2745 2813 738
mp 224 2814 738
mp 221 2815 738
mp 108 2741 2816
= 1201 459
imp 2818 89
all 2819
imp 2820 89
= 2727 458
= 2730 458
imp 2823 2737
imp 2822 2824
imp 2821 2825
= 1893 612
imp 2827 89
all 2828
imp 2829 89
+ 774 213
= 2831 349
+ 2763 127
= 2833 349
imp 2834 187
imp 2832 2835
imp 2830 2836
all 2837
+ 612 1
= 2839 820
imp 2840 89
all 2841
imp 2842 89
+ 877 458
= 2844 464
imp 2845 2779
imp 2843 2846
all 2847
all 2848
spec 2798 112 2809
spec 2849 17 2850
spec 2838 5 2851
spec 2826 1 2852
mp 218 2853 738
mp 221 2854 738
mp 224 2855 738
mp 187 2817 2856
refl 5
law 2858
subst 2733 5 1 2857 2859
subst 722 1 5 2860 743
refl 2293
law 2862
subst 2732 5 1 2861 2863
= 1 2750
refl 223
law 2866
subst 2865 223 213 738 2867
subst 2729 223 2293 2864 2868
subst 2728 213 2293 2869 738
mp 2713 2726 2870
mp 1164 738 2871
intro 2872
gen 2873
mp 2712 738 2874
intro 2875
dne 2876
mp 37 738 2877
intro 2878
gen 2879
mp 243 738 2880
intro 2881
dne 2882
intro 2883
mp 256 738 738
intro 2885
intro 2886
mp 258 738 2887
intro 2888
dne 2889
mp 256 2884 2890
intro 2891
mp 258 738 2375
intro 2893
dne 2894
mp 251 2892 2895
intro 2896
mp 259 2897 738
intro 2898
mp 244 738 738
intro 2900
intro 2901
mp 246 738 2902
intro 2903
dne 2904
mp 244 2899 2905
intro 2906
mp 238 738 738
intro 2908
intro 2909
mp 246 738 2910
intro 2911
dne 2912
mp 238 2907 2913
intro 2914
mp 247 2915 738
intro 2916
intro 2917
gen 2918
gen 2919
gen 2920
gen 2921
mp 265 2710 2922
intro 2923
s 2727
+ 2925 1
= 2926 2727
imp 2927 89
all 2928
imp 2929 89
spec 172 220 738
+ 2750 1
= 2932 2727
imp 2933 89
all 2934
imp 2935 89
= 2926 2750
imp 2937 89
all 2938
imp 2939 89
+ 1898 213
s 2941
+ 2942 1
* 459 17
+ 2944 127
= 2943 2945
imp 2946 89
all 2947
imp 2948 89
+ 2945 1
= 2950 5
imp 2951 89
all 2952
imp 2953 89
= 2943 5
imp 2955 89
all 2956
imp 2957 89
imp 2954 2958
imp 2949 2959
* 612 127
+ 2961 458
s 2962
+ 2963 1
= 2964 17
imp 2965 89
all 2966
imp 2967 89
= 2964 5
imp 2969 89
all 2970
imp 2971 89
imp 108 2972
imp 2968 2973
all 2974
s 220
spec 125 2976 738
spec 2975 223 2977
spec 2960 220 2978
+ 1408 214
+ 2980 1
= 2981 2750
imp 2982 89
all 2983
imp 2984 89
= 2926 2980
imp 2986 89
all 2987
imp 2988 89
+ 1898 459
= 2943 2990
imp 2991 89
all 2992
imp 2993 89
+ 2990 1
= 2995 5
imp 2996 89
all 2997
imp 2998 89
imp 2999 2958
imp 2994 3000
spec 2975 2333 2977
spec 3001 223 3002
+ 1408 211
+ 3004 1
= 3005 2980
imp 3006 89
all 3007
imp 3008 89
= 2926 3004
imp 3010 89
all 3011
imp 3012 89
+ 1898 214
= 2943 3014
imp 3015 89
all 3016
imp 3017 89
+ 3014 1
= 3019 5
imp 3020 89
all 3021
imp 3022 89
imp 3023 2958
imp 3018 3024
+ 219 234
spec 2975 3026 2977
spec 3025 2333 3027
= 2976 3026
= 2925 1
imp 3030 2958
spec 110 2976 738
spec 3031 3026 3032
= 1 3004
addS 219 112
law 3035
refl 3026
law 3037
subst 3034 3026 2976 3036 3038
mp 3029 3033 3039
mp 3013 3028 3040
+ 1408 1
= 3042 1408
imp 3043 89
all 3044
imp 3045 89
+ 1898 1
= 3047 1898
imp 3048 89
all 3049
imp 3050 89
= 1201 5
imp 3052 89
all 3053
imp 3054 89
+ 1898 5
= 3019 3056
imp 3057 89
all 3058
imp 3059 89
imp 3055 3060
imp 3051 3061
+ 2961 1
= 3063 2961
imp 3064 89
all 3065
imp 3066 89
+ 2961 17
+ 3068 1
+ 2961 5
= 3069 3070
imp 3071 89
all 3072
imp 3073 89
imp 108 3074
imp 3067 3075
all 3076
* 820 213
+ 3078 1
= 3079 112
imp 3080 89
all 3081
imp 3082 89
+ 3078 17
+ 3084 1
= 3085 135
imp 3086 89
all 3087
imp 3088 89
imp 108 3089
imp 3083 3090
all 3091
all 3092
spec 144 219 738
spec 3093 219 3094
spec 3077 234 3095
spec 3062 211 3096
spec 92 219 738
mp 3046 3097 3098
mp 218 3099 738
mp 3009 3041 3100
mp 2989 3003 3101
+ 530 1
= 3103 2750
imp 3104 89
all 3105
imp 3106 89
= 2981 530
imp 3108 89
all 3109
imp 3110 89
= 2995 2944
imp 3112 89
all 3113
imp 3114 89
+ 2944 1
= 3116 5
imp 3117 89
all 3118
imp 3119 89
imp 3120 2999
imp 3115 3121
+ 2961 612
+ 3123 1
= 3124 17
imp 3125 89
all 3126
imp 3127 89
= 3124 5
imp 3129 89
all 3130
imp 3131 89
imp 108 3132
imp 3128 3133
all 3134
spec 125 2333 738
spec 3135 222 3136
spec 3122 223 3137
* 214 159
+ 3139 1
= 3140 530
imp 3141 89
all 3142
imp 3143 89
= 2981 3139
imp 3145 89
all 3146
imp 3147 89
* 459 234
= 2995 3149
imp 3150 89
all 3151
imp 3152 89
+ 3149 1
= 3154 5
imp 3155 89
all 3156
imp 3157 89
imp 3158 2999
imp 3153 3159
spec 3135 2329 3136
spec 3160 222 3161
= 2333 2329
= 2980 1
imp 3164 2999
spec 110 2333 738
spec 3165 2329 3166
= 1 3139
mulS 211 5
law 3169
refl 2329
law 3171
subst 3168 2329 2333 3170 3172
mp 3163 3167 3173
mp 3148 3162 3174
= 3154 774
imp 3176 89
all 3177
imp 3178 89
imp 1710 3179
imp 1897 3180
= 2839 612
imp 3182 89
all 3183
imp 3184 89
* 612 17
+ 3186 1
= 3187 877
imp 3188 89
all 3189
imp 3190 89
imp 108 3191
imp 3185 3192
all 3193
+ 820 1
= 3195 112
imp 3196 89
all 3197
imp 3198 89
* 820 17
+ 3200 1
= 3201 148
imp 3202 89
all 3203
imp 3204 89
imp 108 3205
imp 3199 3206
all 3207
all 3208
spec 157 211 738
spec 3209 211 3210
spec 3194 6 3211
spec 3181 1 3212
mp 1892 3213 1936
mp 195 3214 738
mp 3144 3175 3215
mp 3111 3138 3216
= 223 223
spec 3105 17 738
mp 3218 3219 2867
intro 3220
mp 3107 3217 3221
mp 2985 3102 3222
mp 2940 2979 3223
= 223 220
= 2750 1
imp 3226 2954
spec 110 223 738
spec 3227 220 3228
= 1 2727
refl 220
law 3231
subst 3230 220 213 738 3232
subst 3226 213 220 3233 738
mp 3225 3229 3234
mp 2936 3224 3235
mp 2930 2931 3236
intro 3237
imp 187 89
spec 209 1 738
spec 208 5 3240
mp 3239 3241 738
mp 195 3238 3242
intro 3243
dne 3244
intro 3245
intro 3246
intro 3247
gen 3248
gen 3249
gen 3250
gen 3251
gen 3252
gen 3253
mp 233 2924 3254
intro 3255
imp 722 89
spec 198 1 738
spec 197 5 3258
imp 121 89
imp 3260 2737
spec 189 5 738
spec 3261 1 3262
mp 183 3263 738
mp 187 3259 3264
imp 721 121
spec 110 5 738
spec 3266 1 3267
subst 722 1 5 738 743
mp 104 3268 3269
mp 108 738 3270
intro 3271
mp 3257 3265 3272
intro 3273
gen 3274
gen 3275
mp 210 3256 3276
intro 3277
= 160 17
imp 3279 89
all 3280
imp 3281 89
spec 172 5 738
= 402 17
imp 3284 89
all 3285
imp 3286 89
imp 108 1710
imp 3287 3288
spec 1723 1 1724
spec 3289 5 3290
imp 721 89
imp 3292 1710
imp 121 3293
spec 198 5 738
spec 3294 1 3295
mp 108 3296 738
mp 191 3297 738
mp 195 3291 3298
mp 187 3299 738
mp 3282 3283 3300
intro 3301
dne 3302
intro 3303
intro 3304
gen 3305
gen 3306
mp 203 3278 3307
intro 3308
spec 181 1 738
mp 175 3310 738
= 212 112
imp 3312 89
all 3313
imp 3314 89
spec 3313 1 738
+ 211 5
= 3317 1
= 1 133
refl 135
law 3320
subst 3319 135 17 738 3321
subst 1166 17 135 3322 1175
= 3317 128
subst 2733 5 176 738 2859
+ 51 2715
+ 112 176
+ 127 6
= 1 3328
= 3328 1
+ 112 329
+ 51 5
+ 127 3332
= 3333 1
+ 51 113
+ 127 5
+ 51 3336
= 3337 329
= 128 2714
spec 15 112 738
spec 3339 1 3340
refl 3335
law 3342
subst 3338 113 2715 3341 3343
+ 127 329
+ 51 128
= 3345 3346
+ 213 8
+ 213 1
+ 5 3349
= 3348 3350
all 3351
spec 34 112 738
spec 3352 51 3353
spec 3347 1 3354
subst 3334 3335 3326 3344 3355
= 3328 128
= 6 1
+ 1 51
spec 15 1 738
spec 14 51 3360
+ 5 51
= 1 3362
= 3362 1
+ 1 0
s 3365
+ 5 0
s 3367
= 3368 176
add0 1
law 3370
refl 3366
law 3372
subst 3369 3365 1 3371 3373
addS 1 0
law 3375
subst 3364 3366 176 3374 3376
refl 3359
law 3378
subst 3363 3359 176 3377 3379
subst 3358 3359 329 3361 3380
refl 3327
law 3382
subst 3357 176 329 3381 3383
subst 3330 3331 3326 3356 3384
subst 3329 3327 3326 3385 3383
+ 51 112
+ 3387 1
+ 51 127
+ 3389 5
= 3390 1
+ 3389 1
= 3392 3346
+ 3332 1
+ 51 8
= 3394 3395
all 3396
spec 23 51 738
spec 3397 112 3398
spec 3393 1 3399
subst 3391 3335 3326 3344 3400
= 3317 13
= 211 1
+ 112 51
spec 3339 51 3340
+ 127 51
= 1 3406
= 3406 1
+ 112 0
s 3409
+ 127 0
s 3411
= 3412 176
add0 112
law 3414
refl 3410
law 3416
subst 3413 3409 112 3415 3417
addS 112 0
law 3419
subst 3408 3410 234 3418 3420
refl 3404
law 3422
subst 3407 3404 234 3421 3423
subst 3403 3404 3387 3405 3424
refl 402
law 3426
subst 3402 234 3387 3425 3427
subst 3318 3388 3326 3401 3428
subst 3318 3326 3327 3386 3429
subst 3324 176 5 3325 3430
subst 3318 135 17 3323 3431
mp 3284 3316 3432
intro 3433
mp 3315 738 3434
intro 3435
gen 3436
mp 179 3311 3437
intro 3438
dne 3439
mp 3287 738 3440
intro 3441
= 112 113
subst 722 1 0 738 743
= 1 3409
+ 17 0
add0 17
law 3447
refl 3446
law 3449
subst 3445 3446 17 3448 3450
subst 3443 0 1 3444 3451
subst 1397 25 5 738 3452
mp 37 738 3453
intro 3454
dne 3455
mp 3287 738 3456
intro 3457
mp 175 3442 3458
intro 3459
dne 3460
mp 3287 738 3461
intro 3462
gen 3463
mp 107 738 3464
intro 3465
dne 3466
intro 3467
intro 3468
gen 3469
gen 3470
mp 199 3309 3471
intro 3472
imp 195 89
= 8 159
imp 3475 89
all 3476
imp 3477 89
imp 3474 3478
all 3479
imp 189 3480
all 3481
imp 97 89
= 8 0
imp 3484 89
all 3485
imp 3486 89
imp 3483 3487
all 3488
ind 189
mp 97 738 2395
intro 3491
dne 3492
intro 3493
gen 3494
mp 3489 3490 3495
= 25 234
imp 3497 89
all 3498
imp 3499 89
= 8 211
imp 3501 89
all 3502
imp 3503 89
spec 166 1 738
spec 165 17 3505
= 128 5
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
= 8 127
imp 3512 89
all 3513
imp 3514 89
imp 3511 3515
spec 3516 1 738
= 212 6
imp 3518 89
all 3519
imp 3520 89
imp 3510 3521
spec 166 17 738
spec 3522 1 3523
mp 121 3524 738
subst 1720 176 5 3325 3525
mp 3287 738 3526
intro 3527
mp 3260 3517 3528
mp 2737 3506 3529
subst 3504 176 5 3325 3530
mp 3500 738 3531
intro 3532
gen 3533
mp 179 3311 3534
intro 3535
dne 3536
mp 3478 738 3537
intro 3538
= 8 234
imp 3540 89
all 3541
imp 3542 89
spec 97 6 738
subst 3543 0 1 3444 3544
mp 3478 738 3545
intro 3546
mp 175 3539 3547
intro 3548
dne 3549
intro 3550
gen 3551
intro 3552
gen 3553
mp 3482 3496 3554
mp 190 3473 3555
intro 3556
= 176 0
imp 3558 89
= 6 176
imp 3560 89
all 3561
imp 3562 89
imp 3559 3563
imp 181 3564
all 3565
= 0 0
imp 3567 89
= 0 176
imp 3569 89
all 3570
imp 3571 89
imp 3568 3572
ind 181
refl 0
law 3575
mp 3567 738 3576
intro 3577
dne 3578
intro 3579
mp 3573 3574 3580
= 176 176
spec 3561 1 738
refl 176
law 3584
mp 3582 3583 3585
intro 3586
intro 3587
intro 3588
gen 3589
mp 3566 3581 3590
mp 182 3557 3591
intro 3592
nz 1
law 3594
+ 5 176
= 3596 3367
+ 1 6
= 3598 3365
= 6 0
imp 3599 3600
+ 1 159
= 3602 13
= 159 5
imp 3603 3604
all 3605
spec 46 176 738
spec 3606 0 3607
spec 3601 5 3608
+ 17 6
= 3610 1
+ 159 5
= 3612 1
= 1 3446
add0 5
law 3615
refl 3367
law 3617
subst 3614 3367 5 3616 3618
subst 3613 5 3367 3619 738
+ 51 13
= 1 3612
+ 51 17
+ 3623 5
= 3624 1
+ 51 18
= 3626 329
= 25 42
spec 15 5 738
spec 3628 1 3629
refl 3395
law 3631
subst 3627 8 13 3630 3632
+ 3623 1
+ 51 25
= 3634 3635
spec 3397 5 3398
spec 3636 1 3637
subst 3625 3395 3621 3633 3638
= 3612 13
spec 3628 51 3629
+ 17 51
= 1 3642
= 3642 1
s 3446
= 3645 176
refl 3368
law 3647
subst 3646 3367 5 3616 3648
addS 5 0
law 3650
subst 3644 3368 6 3649 3651
refl 3362
law 3653
subst 3643 3362 6 3652 3654
subst 1310 3362 3332 3641 3655
refl 7
law 3657
subst 3640 6 3332 3656 3658
subst 3613 3394 3621 3639 3659
subst 3622 7 3621 3660 3658
+ 5 329
+ 17 3332
= 3663 1
+ 17 329
= 3665 3635
+ 112 8
+ 5 113
= 3667 3668
all 3669
spec 34 5 738
spec 3670 51 3671
spec 3666 1 3672
subst 3664 3395 3621 3633 3673
= 3610 25
refl 3596
law 3676
subst 3675 176 329 3381 3677
subst 3611 3662 3621 3674 3678
subst 3611 3621 7 3661 3679
subst 3611 7 3367 3620 3680
mp 3597 3609 3681
mp 3558 3595 3682
mp 89 738 3683
intro 3684
gen 3685
mp 170 738 3686
intro 3687
dne 3688
intro 3689
gen 3690
mp 173 3593 3691
intro 3692
= 402 159
imp 3694 89
all 3695
imp 3696 89
spec 3695 1 738
+ 234 5
= 3699 176
= 1 135
refl 25
law 3702
subst 3701 25 5 738 3703
subst 2733 5 25 3704 2859
= 3699 1
+ 51 42
s 25
s 135
= 1 3709
= 3709 1
+ 42 51
+ 5 112
+ 3713 51
= 3714 1
+ 1 3623
= 3662 3395
spec 34 1 738
spec 33 51 3718
spec 3717 17 3719
+ 1 3642
+ 5 3404
= 3722 8
= 113 2715
spec 15 17 738
spec 3724 51 3725
refl 3721
law 3727
subst 3723 3642 3623 3726 3728
+ 3713 1
= 3730 3668
spec 23 1 738
spec 22 17 3732
spec 3731 51 3733
subst 3715 3721 3716 3729 3734
subst 3715 3716 3707 3720 3735
s 42
= 1 3714
+ 42 0
s 3739
+ 3713 0
s 3741
= 3742 176
add0 42
law 3744
refl 3740
law 3746
subst 3743 3739 42 3745 3747
addS 42 0
law 3749
subst 3715 3740 3737 3748 3750
refl 3712
law 3752
subst 3738 3712 3737 3751 3753
= 3709 176
spec 3724 1 3725
refl 3708
law 3757
subst 3755 25 42 3756 3758
subst 3711 3737 3712 3754 3759
subst 3711 3712 3707 3736 3760
subst 3710 3708 3707 3761 3758
+ 3387 5
= 3763 1
+ 51 135
= 3765 329
refl 3635
law 3767
subst 3766 25 42 3756 3768
= 3388 3335
spec 3397 17 3398
spec 3770 1 3771
subst 3764 3635 3707 3769 3772
= 3699 13
= 234 1
= 1 3404
= 3404 1
= 3410 176
refl 3645
law 3779
subst 3778 3446 17 3448 3780
addS 17 0
law 3782
subst 3777 3645 159 3781 3783
refl 3642
law 3785
subst 3776 3642 159 3784 3786
subst 3775 3642 3623 3726 3787
refl 160
law 3789
subst 3774 159 3623 3788 3790
subst 3706 3634 3707 3773 3791
subst 3706 3707 3708 3762 3792
subst 3700 25 5 3705 3793
mp 161 3698 3794
intro 3795
mp 3697 738 3796
intro 3797
gen 3798
mp 107 738 3799
intro 3800
dne 3801
intro 3802
gen 3803
gen 3804
mp 167 3693 3805
intro 3806
* 213 112
+ 3808 1
= 3809 146
imp 3810 89
all 3811
imp 3812 89
* 458 127
+ 3814 1
= 3815 3808
imp 3816 89
all 3817
imp 3818 89
* 5 112
* 127 1
+ 3820 3821
+ 3808 3822
= 3823 146
spec 3817 3822 738
* 17 127
+ 3826 64
+ 3814 3827
* 1 112
= 3828 3829
+ 213 5
+ 458 17
= 1 3832
refl 3831
law 3834
subst 3833 3831 127 738 3835
subst 2689 127 3831 3836 2691
* 3832 5
+ 3826 3838
+ 3814 3839
* 3832 1
= 3840 3841
= 1 3336
refl 113
law 3844
subst 3843 113 17 738 3845
subst 1166 17 113 3846 1175
= 3840 1
* 1 213
* 112 213
+ 3820 3850
+ 3849 3851
+ 64 3852
* 3831 113
* 3832 3336
= 1 3855
= 3855 1
+ 5 213
* 3858 2715
+ 17 458
+ 5 127
* 3860 3861
= 3862 1
+ 64 3820
+ 3849 3850
+ 3864 3865
* 5 17
+ 3867 3826
* 5 458
* 127 458
+ 3869 3870
+ 3868 3871
= 3872 1
+ 3820 3865
+ 64 3874
+ 3826 3871
+ 3867 3876
+ 3867 1
= 3877 3878
+ 3869 1
+ 3826 3880
+ 3826 1
+ 3869 3882
= 3881 3883
+ 3850 8
+ 3850 1
+ 5 3886
= 3885 3887
all 3888
spec 34 3820 738
spec 3889 3849 3890
spec 3884 3850 3891
refl 3875
law 3893
subst 3879 3874 3852 3892 3894
+ 3868 1
+ 3867 3882
= 3896 3897
* 17 112
+ 3899 5
+ 3900 1
+ 3899 8
= 3901 3902
all 3903
spec 23 64 738
spec 3904 3820 3905
spec 3898 3865 3906
subst 3873 3875 3853 3895 3907
* 5 2715
* 213 2715
+ 3909 3910
* 17 3861
* 458 3861
+ 3912 3913
= 3914 1
+ 3864 3910
+ 3868 3913
= 3917 3896
= 3913 1
* 213 1
+ 3920 3808
* 458 5
+ 3922 3814
= 3923 1
+ 3849 3808
+ 3869 3814
= 3926 3880
* 458 1
* 1 458
= 3928 3929
spec 66 213 738
spec 3930 112 3931
refl 3925
law 3933
subst 3927 3808 3850 3932 3934
+ 1 3814
= 3923 3936
spec 3930 1 3931
refl 3921
law 3939
subst 3937 3920 3849 3938 3940
subst 3924 3925 3865 3935 3941
* 458 8
+ 3922 3928
= 3943 3944
* 349 8
* 349 5
* 349 1
+ 3947 3948
= 3946 3949
all 3950
spec 74 213 738
spec 3951 1 3952
spec 3945 112 3953
subst 3919 3921 3865 3942 3954
refl 3916
law 3956
subst 3918 3910 3865 3955 3957
+ 1 3913
= 3914 3959
= 3912 1
+ 59 3820
+ 69 3826
+ 1 3826
= 3963 3964
* 1 17
= 70 3966
spec 66 5 738
spec 3967 1 3968
refl 3962
law 3970
subst 3965 59 64 3969 3971
* 112 8
* 112 1
+ 148 3974
= 3973 3975
all 3976
spec 74 5 738
spec 3977 1 3978
spec 72 112 3979
subst 3961 3962 3864 3972 3980
refl 3911
law 3982
subst 3960 3909 3864 3981 3983
subst 3915 3916 3866 3958 3984
* 3860 1
+ 70 3928
= 3986 3987
* 135 1
+ 3974 59
= 3989 3990
all 3991
spec 80 5 738
spec 3992 213 3993
spec 3988 2715 3994
subst 3863 3911 3866 3985 3995
subst 3863 3866 3853 3908 3996
* 3858 113
* 3860 3336
= 3999 3986
refl 3998
law 4001
subst 4000 113 2715 3341 4002
* 1 3336
= 3855 4004
+ 458 1
+ 1 458
= 4006 4007
spec 15 213 738
spec 4008 5 4009
refl 3854
law 4011
subst 4005 3831 3858 4010 4012
subst 3857 3998 3859 4003 4013
subst 3857 3859 3853 3997 4014
subst 3856 3854 3853 4015 4012
+ 3849 3820
+ 64 4017
+ 3850 4018
+ 3869 3826
+ 3867 4020
+ 3870 4021
= 4022 1
+ 3850 4017
+ 64 4024
+ 3870 4020
+ 3867 4026
= 4027 3878
= 4026 1
+ 3850 3820
+ 3849 4030
+ 3870 3826
+ 3869 4032
= 4033 3880
+ 3870 1
+ 1 3870
= 4035 4036
spec 15 3850 738
spec 4037 3820 4038
refl 4031
law 4040
subst 4034 4030 3851 4039 4041
+ 3870 3880
+ 3869 4035
= 4043 4044
* 213 349
+ 4046 8
+ 4046 1
+ 5 4048
= 4047 4049
all 4050
spec 34 3850 738
spec 4051 3849 4052
spec 4045 3820 4053
subst 4029 4031 3852 4042 4054
refl 4025
law 4056
subst 4028 4024 3852 4055 4057
+ 3870 3878
+ 3867 4035
= 4059 4060
spec 4051 64 4052
spec 4061 4017 4062
subst 4023 4025 3853 4058 4063
* 3831 1
+ 3820 4065
+ 3850 4066
+ 3870 3839
= 4068 4035
= 3839 1
+ 64 3849
+ 3820 4071
+ 3867 3869
+ 3826 4073
= 4074 1
+ 3820 3849
+ 64 4076
+ 3826 3869
+ 3867 4078
= 4079 3878
= 3882 3964
spec 15 3820 738
spec 4081 3849 4082
refl 4077
law 4084
subst 4080 4076 4017 4083 4085
+ 3826 3878
= 4087 3897
spec 3889 64 3890
spec 4088 3849 4089
subst 4075 4077 4018 4086 4090
= 3839 3882
= 3838 1
* 3858 1
* 3860 5
= 4095 1
+ 59 3920
+ 69 3922
= 4098 1
+ 64 3920
+ 3867 3922
= 4101 3878
refl 4100
law 4103
subst 4102 3920 3849 3938 4104
+ 1 3922
= 4098 4106
refl 4097
law 4108
subst 4107 59 64 3969 4109
subst 4099 4100 4071 4105 4110
spec 3988 1 3994
subst 4096 4097 4071 4111 4112
= 3838 64
refl 4065
law 4115
subst 4114 3831 3858 4010 4116
subst 4093 4094 4071 4113 4117
refl 4066
law 4119
subst 4092 4065 4071 4118 4120
subst 4070 4072 4018 4091 4121
refl 4067
law 4123
subst 4069 4066 4018 4122 4124
+ 1 3839
= 3840 4126
+ 3808 4066
refl 4128
law 4129
subst 4127 3808 3850 3932 4130
subst 3848 4067 4019 4125 4131
subst 3848 4019 3853 4064 4132
subst 3848 3853 3854 4016 4133
subst 3842 113 17 3847 4134
subst 3830 3831 127 3837 4135
mp 3824 3825 4136
intro 4137
mp 3819 738 4138
intro 4139
gen 4140
mp 116 738 4141
intro 4142
dne 4143
mp 3813 738 4144
intro 4145
gen 4146
mp 131 738 4147
intro 4148
dne 4149
intro 4150
intro 4151
gen 4152
gen 4153
gen 4154
gen 4155
mp 158 3807 4156
intro 4157
+ 213 112
+ 4159 1
= 4160 133
imp 4161 89
all 4162
imp 4163 89
+ 458 127
+ 4165 1
= 4166 4159
imp 4167 89
all 4168
imp 4169 89
+ 4159 8
= 4171 133
spec 4168 8 738
+ 4165 18
= 4174 2715
+ 3832 1
= 4174 4176
= 4174 1
+ 112 213
+ 5 4179
+ 1 4180
+ 3831 113
+ 3832 3336
= 1 4183
= 4183 1
+ 3858 2715
+ 3860 3861
= 4187 1
+ 1 4179
+ 5 4189
spec 3670 1 3671
spec 32 4179 4191
+ 213 2715
+ 5 4193
+ 458 3861
+ 17 4195
= 4196 25
= 4195 1
+ 1 4159
+ 5 4165
= 4200 8
spec 4008 112 4009
refl 4199
law 4203
subst 4201 4159 4179 4202 4204
+ 458 8
+ 5 4006
= 4206 4207
+ 349 8
+ 5 1693
= 4209 4210
all 4211
spec 34 213 738
spec 4212 1 4213
spec 4208 112 4214
subst 4198 4199 4189 4205 4215
refl 4194
law 4217
subst 4197 4193 4189 4216 4218
+ 3860 1
+ 17 4006
= 4220 4221
+ 135 1
= 4223 3667
all 4224
spec 23 5 738
spec 4225 213 4226
spec 4222 2715 4227
subst 4188 4194 4190 4219 4228
subst 4188 4190 4181 4192 4229
+ 3858 113
+ 3860 3336
= 4232 4220
refl 4231
law 4234
subst 4233 113 2715 3341 4235
+ 1 3336
= 4183 4237
refl 4182
law 4239
subst 4238 3831 3858 4010 4240
subst 4185 4231 4186 4236 4241
subst 4185 4186 4181 4230 4242
subst 4184 4182 4181 4243 4240
+ 4179 13
+ 127 458
+ 5 17
+ 4246 4247
= 4248 1
+ 1 3858
+ 112 4250
+ 5 3860
+ 127 4252
= 4253 1
+ 112 3858
+ 1 4255
+ 127 3860
+ 5 4257
= 4258 8
+ 127 25
+ 17 128
= 4260 4261
spec 3352 5 3353
spec 4262 213 4263
refl 4256
law 4265
subst 4259 4255 4180 4264 4266
+ 127 8
+ 5 128
= 4268 4269
spec 3352 1 3353
spec 4270 3858 4271
subst 4254 4256 4181 4267 4272
+ 213 13
+ 112 4274
+ 458 4247
+ 127 4276
= 4277 128
= 4276 1
+ 1 3831
+ 5 3832
= 4281 8
refl 4280
law 4283
subst 4282 3831 3858 4010 4284
spec 4208 5 4214
subst 4279 4280 4250 4285 4286
refl 4275
law 4288
subst 4278 4274 4250 4287 4289
+ 4246 1
+ 127 4006
= 4291 4292
+ 3831 1
= 4294 3348
all 4295
spec 23 112 738
spec 4296 213 4297
spec 4293 13 4298
subst 4249 4275 4251 4290 4299
subst 4249 4251 4181 4273 4300
+ 4179 8
+ 4246 18
= 4303 4291
refl 4302
law 4305
subst 4304 8 13 3630 4306
+ 1 18
= 4174 4308
refl 4171
law 4310
subst 4309 4159 4179 4202 4311
subst 4178 4302 4245 4307 4312
subst 4178 4245 4181 4301 4313
subst 4178 4181 4182 4244 4314
subst 4177 113 17 3847 4315
subst 4175 3831 127 3837 4316
mp 4172 4173 4317
intro 4318
mp 4170 738 4319
intro 4320
gen 4321
mp 116 738 4322
intro 4323
dne 4324
mp 4164 738 4325
intro 4326
gen 4327
mp 131 738 4328
intro 4329
dne 4330
intro 4331
intro 4332
gen 4333
gen 4334
gen 4335
gen 4336
mp 145 4158 4337
intro 4338
= 128 17
imp 4340 89
all 4341
imp 4342 89
= 3349 112
imp 4344 89
all 4345
imp 4346 89
= 4268 17
spec 4345 8 738
+ 213 18
= 4350 1
= 4350 13
= 1 127
+ 213 17
= 1 4354
refl 3336
law 4356
subst 4355 3336 112 738 4357
refl 112
law 4359
subst 4353 112 3336 4358 4360
+ 1 3861
+ 3336 1
+ 4354 5
= 1 4364
= 4364 1
+ 3861 1
+ 17 213
+ 4368 5
= 4369 1
+ 5 2714
spec 32 127 4191
+ 17 3831
= 4373 25
= 3349 2719
spec 15 127 738
spec 4375 1 4376
refl 4269
law 4378
subst 4374 128 2714 4377 4379
+ 4368 1
+ 17 3349
= 4381 4382
spec 4225 127 4226
spec 4383 1 4384
subst 4370 4269 4371 4380 4385
subst 4370 4371 4362 4372 4386
= 4364 13
spec 4375 5 4376
refl 4363
law 4390
subst 4388 3336 3861 4389 4391
subst 4366 4367 4362 4387 4392
subst 4365 4363 4362 4393 4391
+ 127 13
+ 213 4247
= 4396 1
+ 5 4354
= 4398 8
refl 4237
law 4400
subst 4399 3336 3861 4389 4401
all 4208
spec 34 127 738
spec 4403 1 4404
spec 3351 5 4405
subst 4397 4237 4362 4402 4406
= 4350 3349
refl 4268
law 4409
subst 4408 8 13 3630 4410
subst 4351 4395 4362 4407 4411
subst 4351 4362 4363 4394 4412
subst 4352 3336 112 4361 4413
subst 4351 113 17 3847 4414
mp 4348 4349 4415
intro 4416
mp 4347 738 4417
intro 4418
gen 4419
mp 116 738 4420
intro 4421
dne 4422
mp 4343 738 4423
intro 4424
gen 4425
mp 116 738 4426
intro 4427
dne 4428
intro 4429
intro 4430
gen 4431
gen 4432
gen 4433
mp 126 4339 4434
intro 4435
= 3367 1
spec 106 0 738
= 3446 1
subst 4439 5 1 738 3616
mp 4437 4438 4440
intro 4441
intro 4442
gen 4443
gen 4444
mp 111 4436 4445
intro 4446
= 3359 176
spec 100 51 738
= 1 6
subst 4450 176 329 3381 3585
subst 3364 329 176 4451 3361
mp 4448 4449 4452
intro 4453
gen 4454
mp 103 4447 4455
intro 4456
spec 95 1 738
spec 3 1 738
mp 3 4458 4459
intro 4460
gen 4461
mp 98 4457 4462
intro 4463
= 3365 1
spec 90 0 738
mp 4465 4466 3371
intro 4467
gen 4468
mp 93 4464 4469
intro 4470
* 69 176
* 5 176
* 17 4473
= 4472 4474
imp 84 4475
all 4476
* 59 0
* 1 0
* 5 4479
= 4478 4480
ind 84
* 69 0
= 4483 1
= 0 1
* 5 0
* 17 0
= 4487 70
= 1 4486
mul0 1
law 4490
refl 4479
law 4492
subst 4489 4479 0 4491 4493
refl 4486
law 4495
subst 4488 0 4479 4494 4496
= 1 4487
mul0 5
law 4499
subst 4498 4486 0 4500 4496
subst 4485 4486 4480 4497 4501
mul0 59
law 4503
subst 4484 0 4480 4502 4504
mp 4481 4482 4505
* 112 17
* 4507 6
= 4508 1
+ 82 69
* 4507 5
+ 4511 4507
= 4512 1
+ 83 69
* 112 69
+ 4515 4507
= 4516 1
+ 59 5
* 17 4518
+ 69 17
* 112 4520
= 4521 3974
* 17 6
= 1 4523
mulS 5 1
law 4525
refl 4473
law 4527
subst 4524 4473 4518 4526 4528
refl 4519
law 4530
subst 4522 4518 4473 4529 4531
= 1 4521
+ 69 1
* 112 4534
+ 4515 3974
= 4535 4536
* 127 8
* 127 5
+ 4539 3821
= 4538 4540
all 4541
spec 74 17 738
spec 4542 59 4543
spec 4537 5 4544
subst 4533 4519 4514 4545 4531
subst 4517 4519 4474 4532 4546
+ 1 4507
= 4512 4548
refl 4510
law 4550
subst 4549 82 83 738 4551
subst 4513 4514 4474 4547 4552
mulS 69 1
law 4554
subst 4509 4510 4474 4553 4555
intro 4556
gen 4557
mp 4477 4506 4558
gen 4559
gen 4560
mp 87 4471 4561
intro 4562
+ 112 17
* 4564 5
= 4565 1
* 1 18
* 5 4564
= 4568 1
+ 3966 64
+ 3820 3867
= 4571 1
+ 70 64
+ 148 3867
+ 148 1
= 4574 4575
spec 66 1 738
spec 65 5 4577
refl 4573
law 4579
subst 4576 64 59 4578 4580
+ 1 3867
= 4571 4582
spec 65 17 4577
refl 4570
law 4585
subst 4583 3966 70 4584 4586
subst 4572 4573 77 4581 4587
* 5 113
+ 3820 59
= 4589 4590
spec 74 1 738
spec 73 17 4592
spec 4591 5 4593
subst 4569 4570 77 4588 4594
* 4564 1
* 1 4564
= 4596 4597
spec 66 18 738
spec 4598 1 4599
subst 4566 4567 77 4595 4600
gen 4601
gen 4602
gen 4603
mp 81 4563 4604
intro 4605
* 17 3596
* 17 176
+ 69 4608
= 4607 4609
imp 72 4610
all 4611
* 5 3365
+ 59 4486
= 4613 4614
ind 72
* 17 3367
= 4617 1
= 69 1
+ 59 0
+ 69 0
= 4621 4534
refl 4620
law 4623
subst 4622 0 4486 4501 4624
= 1 4621
add0 59
law 4627
subst 4626 4620 59 4628 4624
subst 4619 4620 4614 4625 4629
= 4617 70
refl 4613
law 4632
subst 4631 3365 1 3371 4633
subst 4618 59 4614 4630 4634
mp 4615 4616 4635
* 112 3610
= 4637 1
* 17 9
s 18
* 112 4640
= 4641 1
+ 68 17
* 112 18
+ 4644 112
= 4645 1
+ 71 17
+ 4507 148
+ 4648 112
= 4649 1
+ 70 17
+ 69 4651
+ 148 112
+ 4507 4653
+ 4507 1
= 4654 4655
* 112 6
= 1 4657
mulS 17 1
law 4659
refl 4608
law 4661
subst 4658 4608 4651 4660 4662
refl 4652
law 4664
subst 4656 4651 4608 4663 4665
+ 4648 1
+ 4507 4575
= 4667 4668
* 127 112
+ 4670 5
+ 4671 1
+ 4670 8
= 4672 4673
all 4674
spec 23 69 738
spec 4675 70 4676
spec 4669 17 4677
subst 4650 4652 4609 4666 4678
= 4645 2715
refl 4643
law 4681
subst 4680 68 71 738 4682
subst 4646 4647 4609 4679 4683
mulS 17 8
law 4685
subst 4642 4643 4609 4684 4686
= 4637 3974
addS 5 1
law 4689
refl 4607
law 4691
subst 4688 3596 9 4690 4692
subst 4638 4639 4609 4687 4693
intro 4694
gen 4695
mp 4612 4636 4696
gen 4697
gen 4698
mp 75 4606 4699
intro 4700
= 4473 2038
imp 65 4702
all 4703
= 4479 48
ind 65
= 4486 1
* 0 5
= 1 4708
spec 49 1 738
refl 48
law 4711
subst 4709 48 0 4710 4712
subst 4707 0 48 4713 4491
mp 4705 4706 4714
= 4523 1
= 4520 1
+ 64 5
* 6 17
= 1 4719
spec 62 1 738
spec 61 5 4721
refl 2038
law 4723
subst 4720 2038 4718 4722 4724
= 4520 42
refl 4518
law 4727
subst 4726 59 64 738 4728
subst 4717 4718 2038 4725 4729
subst 4716 4518 2038 4730 4526
intro 4731
gen 4732
mp 4704 4715 4733
gen 4734
mp 67 4701 4735
intro 4736
* 6 176
+ 4473 176
= 4738 4739
imp 61 4740
all 4741
+ 4479 0
= 2198 4743
ind 61
= 2202 1
+ 4486 0
= 1 4747
add0 4479
law 4749
refl 4743
law 4751
subst 4748 4743 4479 4750 4752
subst 4485 4479 4743 4753 4494
subst 4746 0 4743 4754 2206
mp 4744 4745 4755
* 159 6
= 4757 1
* 159 5
+ 4759 159
= 4760 1
+ 60 6
+ 69 5
+ 4763 159
= 4764 1
+ 60 5
s 4766
+ 4763 17
s 4768
= 4769 1
+ 4518 1
s 4771
+ 4520 5
s 4773
= 4774 1
+ 4518 176
+ 4520 6
= 4777 3598
refl 4776
law 4779
subst 4778 4518 4473 4529 4780
= 1 4777
addS 4518 1
law 4783
subst 4782 4776 4772 4784 4780
subst 4775 4776 4739 4781 4785
= 4769 176
+ 4763 1
+ 4534 5
= 4788 4789
+ 4507 5
+ 4791 1
+ 4655 5
= 4792 4793
all 4794
spec 29 59 738
spec 4795 1 4796
spec 4790 5 4797
refl 4767
law 4799
subst 4787 4766 4771 4798 4800
subst 4770 4772 4739 4786 4801
addS 60 5
law 4803
subst 4765 4767 4739 4802 4804
= 4760 3602
subst 4806 58 60 738 2346
subst 4761 4762 4739 4805 4807
mulS 6 1
law 4809
subst 4758 2344 4739 4808 4810
intro 4811
gen 4812
mp 4742 4756 4813
gen 4814
mp 63 4737 4815
intro 4816
* 51 176
= 4818 176
imp 56 4819
all 4820
* 51 0
= 4822 0
ind 56
mul0 51
law 4825
mp 4823 4824 4826
* 51 6
= 4828 1
+ 55 51
+ 330 51
= 4831 1
+ 55 0
s 4833
+ 330 0
s 4835
= 4836 1
s 55
= 331 176
refl 4838
law 4840
subst 4839 55 1 738 4841
= 4836 176
add0 55
law 4844
refl 4834
law 4846
subst 4843 4833 55 4845 4847
subst 4837 4838 176 4842 4848
addS 55 0
law 4850
subst 4832 4834 176 4849 4851
mulS 51 1
law 4853
subst 4829 4830 176 4852 4854
intro 4855
gen 4856
mp 4821 4827 4857
mp 57 4817 4858
intro 4859
* 5 51
= 4861 1
+ 4479 1
+ 4486 5
= 4864 1
= 4864 13
refl 4863
law 4867
subst 4866 4479 0 4491 4868
subst 4865 2 1 4459 4869
mulS 1 0
law 4871
subst 4862 4863 1 4870 4872
gen 4873
mp 54 4860 4874
intro 4875
* 0 176
= 4877 0
imp 49 4878
all 4879
* 0 0
= 4881 0
ind 49
mul0 0
law 4884
mp 4882 4883 4885
* 0 6
= 4887 1
+ 48 0
+ 4708 0
= 4890 1
add0 48
law 4892
subst 4891 48 0 738 4893
mulS 0 1
law 4895
subst 4888 4889 0 4894 4896
intro 4897
gen 4898
mp 4880 4886 4899
mp 50 4876 4900
intro 4901
= 113 25
imp 4903 1164
= 128 8
= 127 5
imp 4905 4906
all 4907
spec 40 17 738
spec 4908 5 4909
spec 4904 1 4910
= 135 1
= 3713 1
spec 14 5 3360
subst 4913 13 8 4914 738
subst 4912 42 8 4915 3756
mp 36 4911 4916
intro 4917
gen 4918
gen 4919
gen 4920
mp 47 4902 4921
intro 4922
+ 17 176
= 4924 3596
imp 4925 37
imp 38 4926
all 4927
= 3367 3365
imp 4929 104
ind 38
subst 4439 3365 1 3371 738
subst 721 3367 1 4932 3619
intro 4933
mp 4930 4931 4934
= 3708 9
inj 25 8
law 4937
+ 112 6
= 4939 1
subst 4940 3596 9 4690 738
= 1 4939
addS 17 1
law 4943
refl 4924
law 4945
subst 4942 4924 3708 4944 4946
subst 3711 4924 9 4941 4947
mp 4936 4938 4948
mp 36 738 4949
intro 4950
intro 4951
gen 4952
mp 4928 4935 4953
gen 4954
gen 4955
mp 41 4923 4956
intro 4957
+ 112 18
= 4959 1
+ 4564 5
= 4961 1
+ 4247 1
+ 17 112
+ 4964 1
+ 17 113
= 4965 4966
spec 4225 17 4226
spec 4967 1 4968
= 4961 13
spec 3724 5 3725
refl 19
law 4972
subst 4970 18 4247 4971 4973
subst 4962 4963 31 4969 4974
= 1 4961
+ 4564 1
+ 112 25
= 4977 4978
= 4363 4268
all 4980
spec 23 17 738
spec 4981 5 4982
spec 4979 1 4983
subst 4976 19 20 4984 4973
subst 4960 19 31 4975 4985
gen 4986
gen 4987
gen 4988
mp 35 4958 4989
intro 4990
+ 17 13
+ 135 17
= 1 4993
spec 4981 1 4982
spec 4224 5 4995
refl 26
law 4997
subst 4994 26 4992 4996 4998
= 4959 113
refl 20
law 5001
subst 5000 8 13 3630 5002
subst 4960 4992 26 4999 5003
subst 4962 20 26 5004 4984
gen 5005
gen 5006
gen 5007
mp 30 4991 5008
intro 5009
+ 18 176
+ 17 3596
= 5011 5012
imp 21 5013
all 5014
+ 8 0
+ 5 3365
= 5016 5017
ind 21
+ 18 0
= 5020 1
= 18 25
= 1 3367
refl 3365
law 5024
subst 5023 3365 1 3371 5025
refl 8
law 5027
subst 5022 1 3365 5026 5028
add0 8
law 5030
subst 5021 8 5017 5029 5031
mp 5018 5019 5032
+ 4564 6
= 5034 1
s 19
s 4961
= 5037 1
s 20
s 4959
= 5040 1
+ 17 9
+ 112 4640
= 5043 113
= 1 3610
subst 5045 3596 9 4690 3677
refl 5042
law 5047
subst 5044 9 3596 5046 5048
= 1 5043
addS 17 8
law 5051
subst 5050 5042 5039 5052 5048
subst 5041 5042 5012 5049 5053
= 5037 176
refl 5036
law 5056
subst 5055 19 20 738 5057
subst 5038 5039 5012 5054 5058
addS 18 1
law 5060
subst 5035 5036 5012 5059 5061
intro 5062
gen 5063
mp 5015 5033 5064
gen 5065
gen 5066
mp 24 5010 5067
intro 5068
+ 176 5
= 3596 5070
imp 14 5071
all 5072
= 3365 2
ind 14
+ 0 5
= 1 5076
refl 2
law 5078
subst 5077 2 1 4459 5079
subst 4437 1 2 5080 3371
mp 5074 5075 5081
= 4640 1
s 13
+ 6 17
= 1 5085
spec 11 1 738
spec 10 5 5087
refl 5070
law 5089
subst 5086 5070 5084 5088 5090
= 4640 176
refl 9
law 5093
subst 5092 8 13 738 5094
subst 5083 5084 5070 5091 5095
subst 3611 9 5070 5096 4690
intro 5097
gen 5098
mp 5073 5082 5099
gen 5100
mp 16 5069 5101
intro 5102
+ 6 176
s 3596
= 5104 5105
imp 10 5106
all 5107
+ 176 0
= 5109 3366
ind 10
+ 6 0
= 5112 1
subst 3560 1 3365 5026 3585
add0 176
law 5115
subst 5113 176 3366 5114 5116
mp 5110 5111 5117
+ 159 6
= 5119 1
s 7
s 3612
= 5122 1
s 9
s 4640
= 5125 176
refl 5124
law 5127
subst 5126 9 3596 5046 5128
= 5122 176
refl 5121
law 5131
subst 5130 7 9 738 5132
subst 5123 5124 5105 5129 5133
addS 6 1
law 5135
subst 5120 5121 5105 5134 5136
intro 5137
gen 5138
mp 5108 5118 5139
gen 5140
mp 12 5103 5141
intro 5142
+ 0 176
= 5144 176
imp 3 5145
all 5146
+ 0 0
= 5148 0
ind 3
add0 0
law 5151
mp 5149 5150 5152
+ 0 6
= 5154 1
s 2
s 5076
= 5157 176
refl 5156
law 5159
subst 5158 2 1 738 5160
addS 0 1
law 5162
subst 5155 5156 176 5161 5163
intro 5164
gen 5165
mp 5147 5153 5166
mp 4 5143 5167"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3))))))) :=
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
