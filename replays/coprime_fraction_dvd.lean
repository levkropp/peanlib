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
  peanis_table% "v n1
v n0
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n3
* 20 0
v n2
* 22 1
= 21 23
* 9 1
= 25 0
imp 26 5
all 27
imp 28 5
imp 24 29
imp 19 30
all 31
all 32
all 33
all 34"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
* 5 122
= 469 813
imp 814 89
all 815
imp 816 89
= 469 5
imp 818 89
all 819
imp 820 89
imp 817 821
imp 821 817
imp 823 89
imp 822 824
imp 372 765
imp 507 826
all 827
imp 507 765
imp 249 829
all 830
imp 748 249
imp 249 748
imp 833 89
imp 832 834
imp 835 89
imp 831 836
hyp
spec 811 1 838
spec 810 17 839
spec 837 122 840
mp 828 841 838
mp 822 838 838
intro 843
intro 844
mp 825 842 845
intro 846
dne 847
* 1 17
= 158 849
spec 815 5 838
= 156 1
* 1 122
= 316 853
spec 66 17 838
spec 854 1 855
subst 852 70 849 856 838
mp 850 851 857
intro 858
mp 817 848 859
intro 860
intro 861
gen 862
gen 863
gen 864
gen 865
intro 866
* 17 51
spec 53 17 838
= 59 158
imp 870 89
all 871
imp 872 89
imp 368 776
imp 249 874
all 875
imp 876 89
imp 772 877
imp 878 89
imp 879 89
imp 97 880
imp 881 89
= 55 122
imp 883 89
all 884
imp 885 89
imp 372 776
imp 368 887
all 888
imp 889 89
imp 886 890
imp 891 89
imp 892 89
imp 772 893
imp 894 89
= 59 156
imp 896 89
all 897
imp 898 89
= 59 594
imp 900 89
all 901
imp 902 89
* 137 51
= 59 904
imp 905 89
all 906
imp 907 89
imp 903 908
imp 899 909
imp 895 910
= 55 137
imp 912 89
all 913
imp 914 89
imp 507 776
imp 372 916
all 917
imp 918 89
imp 915 919
imp 920 89
imp 921 89
imp 886 922
imp 923 89
= 59 868
imp 925 89
all 926
imp 927 89
imp 748 928
imp 753 929
imp 924 930
all 931
imp 729 372
imp 507 933
all 934
imp 935 89
imp 720 936
imp 937 89
imp 938 89
imp 724 939
imp 940 89
imp 743 753
imp 748 942
imp 941 943
all 944
all 945
spec 760 1 838
spec 759 5 947
spec 946 51 948
spec 932 17 949
spec 911 1 950
spec 787 1 838
spec 786 5 952
mp 799 953 838
mp 882 951 954
= 849 70
spec 871 17 838
= 1 158
refl 70
law 959
subst 958 70 849 856 960
mp 956 957 961
intro 962
mp 873 955 963
mp 803 964 838
subst 429 868 17 869 965
intro 966
mp 804 838 967
= 70 137
imp 969 89
all 970
imp 971 89
= 70 467
imp 973 89
all 974
imp 975 89
imp 972 976
spec 795 1 838
spec 794 17 978
spec 977 5 979
mp 368 980 838
intro 981
mp 805 968 982
intro 983
intro 984
gen 985
gen 986
gen 987
mp 812 867 988
intro 989
= 469 536
imp 991 89
all 992
imp 993 89
* 122 64
= 995 69
spec 992 64 838
* 5 17
* 137 998
= 999 1
* 316 5
* 467 17
= 1002 849
refl 1001
law 1004
subst 1003 316 17 838 1005
= 1 1002
* 467 1
* 137 59
= 1008 1009
* 434 1
* 433 59
= 1011 1012
all 1013
spec 86 122 838
spec 1014 1 1015
spec 1010 5 1016
subst 1007 1001 995 1017 1005
subst 1000 1001 69 1006 1018
mp 996 997 1019
intro 1020
mp 994 838 1021
intro 1022
gen 1023
mp 397 838 1024
intro 1025
dne 1026
intro 1027
gen 1028
gen 1029
gen 1030
mp 796 990 1031
intro 1032
spec 97 5 838
mp 772 838 1034
spec 97 1 838
mp 97 838 1036
spec 763 1 838
spec 762 51 1038
imp 372 797
spec 1040 1 838
mp 368 1041 838
mp 249 1042 838
mp 765 1039 1043
intro 1044
intro 1045
gen 1046
mp 779 1037 1047
intro 1048
mp 782 1035 1049
intro 1050
intro 1051
gen 1052
gen 1053
mp 788 1033 1054
intro 1055
spec 92 5 838
subst 406 5 1 838 1057
intro 1058
gen 1059
gen 1060
mp 764 1056 1061
intro 1062
imp 334 89
* 122 725
= 59 1065
imp 1066 89
all 1067
imp 1068 89
* 122 433
= 59 1070
imp 1071 89
all 1072
imp 1073 89
v n7
* 137 1075
= 59 1076
imp 1077 89
all 1078
imp 1079 89
* 137 725
= 59 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 249
imp 1080 1086
all 1087
imp 1088 89
imp 1074 1089
imp 1090 89
imp 1091 89
imp 1069 1092
imp 1093 89
imp 1094 89
all 1095
v n8
* 433 1097
= 59 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 373
all 1103
imp 1104 89
imp 249 1105
imp 1106 89
imp 1107 89
imp 1080 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
* 5 137
spec 695 1114 838
spec 1113 813 1115
* 122 137
= 70 1117
imp 1118 89
all 1119
imp 1120 89
= 316 1070
imp 1122 89
all 1123
imp 1124 89
= 316 1065
imp 1126 89
all 1127
imp 1128 89
mp 1091 838 838
intro 1130
intro 1131
mp 1093 838 1132
intro 1133
dne 1134
mp 1088 838 838
intro 1136
intro 1137
mp 1090 1135 1138
intro 1139
dne 1140
spec 1087 17 1141
= 739 739
spec 1127 433 838
refl 739
law 1145
mp 1143 1144 1146
intro 1147
mp 1129 1142 1148
= 744 744
spec 1123 137 838
refl 744
law 1152
mp 1150 1151 1153
intro 1154
mp 1125 1149 1155
* 137 433
= 316 1157
imp 1158 89
all 1159
imp 1160 89
= 70 1157
imp 1162 89
all 1163
imp 1164 89
imp 406 821
imp 494 1166
= 436 17
imp 1168 89
all 1169
imp 1170 89
= 436 5
imp 1172 89
all 1173
imp 1174 89
imp 429 1175
imp 1171 1176
all 1177
spec 700 17 838
spec 1178 5 1179
spec 1167 1117 1180
= 316 1081
imp 1182 89
all 1183
imp 1184 89
= 316 1076
imp 1186 89
all 1187
imp 1188 89
* 433 1075
= 59 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 368
imp 1102 1195
= 70 1081
imp 1197 89
all 1198
imp 1199 89
all 1196
imp 1201 89
imp 1200 1202
= 70 1076
imp 1204 89
all 1205
imp 1206 89
imp 1203 89
imp 1208 89
imp 1207 1209
mp 1208 838 838
intro 1211
intro 1212
mp 1210 838 1213
intro 1214
dne 1215
mp 1201 838 838
intro 1217
intro 1218
mp 1203 1216 1219
intro 1220
dne 1221
spec 1196 17 1222
mp 1189 1223 838
mp 1185 1224 838
mp 398 1181 1225
* 433 725
= 59 1227
imp 1228 89
all 1229
imp 1230 89
* 433 17
* 1232 1
= 1233 434
imp 1234 89
all 1235
imp 1236 89
imp 429 1237
* 725 17
* 1239 1
* 725 5
= 1240 1241
imp 1242 89
all 1243
imp 1244 89
imp 429 1245
all 1246
spec 709 122 838
spec 1247 1 1248
spec 1238 137 1249
= 59 1075
imp 1251 89
all 1252
imp 1253 89
= 59 1097
imp 1255 89
all 1256
imp 1257 89
imp 1254 729
imp 1258 1259
= 436 725
imp 1261 89
all 1262
imp 1263 89
all 1260
imp 1265 89
imp 1264 1266
= 436 1075
imp 1268 89
all 1269
imp 1270 89
imp 1267 89
imp 1272 89
imp 1271 1273
mp 1272 838 838
intro 1275
intro 1276
mp 1274 838 1277
intro 1278
dne 1279
mp 1265 838 838
intro 1281
intro 1282
mp 1267 1280 1283
intro 1284
dne 1285
spec 1260 1 1286
= 1008 1076
imp 1288 89
all 1289
imp 1290 89
imp 647 89
= 137 0
imp 1293 89
imp 1237 429
imp 1294 1295
= 433 0
imp 1297 89
imp 1245 429
imp 1298 1299
all 1300
spec 715 122 838
spec 1301 1 1302
spec 1296 725 1303
mp 1292 1304 838
= 1 467
refl 316
law 1307
subst 1306 316 5 838 1308
mp 1207 838 838
intro 1310
intro 1311
mp 1210 838 1312
intro 1313
dne 1314
subst 1102 5 316 1309 1315
mp 1291 1305 1316
mp 1254 1287 1317
= 1008 1081
imp 1319 89
all 1320
imp 1321 89
spec 1296 433 1303
mp 1292 1323 838
mp 1200 838 838
intro 1325
intro 1326
mp 1203 1216 1327
intro 1328
dne 1329
subst 1194 5 316 1309 1330
mp 1322 1324 1331
mp 729 1318 1332
mp 507 1250 1333
subst 1231 316 5 838 1334
mp 1165 1226 1335
mp 1161 838 1336
intro 1337
gen 1338
mp 405 1156 1339
intro 1340
dne 1341
mp 1121 838 1342
intro 1343
gen 1344
mp 1096 1116 1345
intro 1346
dne 1347
mp 753 838 1348
intro 1349
= 1 749
= 853 0
refl 5
law 1353
subst 335 5 0 838 1354
spec 49 17 838
subst 1352 0 5 1355 1356
refl 998
law 1358
subst 1351 998 0 1357 1359
spec 102 1 838
subst 429 0 998 1360 1361
mp 753 838 1362
intro 1363
mp 1064 1350 1364
intro 1365
dne 1366
intro 1367
intro 1368
intro 1369
gen 1370
gen 1371
gen 1372
gen 1373
gen 1374
mp 761 1063 1375
intro 1376
spec 396 1 838
= 137 203
imp 1379 89
all 1380
spec 208 122 838
mp 1292 1382 838
= 158 17
* 158 203
= 1385 230
* 156 203
* 122 203
= 1387 1388
= 156 122
imp 1389 1390
* 433 122
* 1392 203
= 1393 231
= 1392 5
imp 1394 1395
all 1396
spec 239 158 838
spec 1397 17 1398
spec 1391 1 1399
* 156 1
= 1401 316
* 156 433
= 1403 1
* 594 5
* 433 137
* 1406 17
= 1407 1
* 1 433
= 436 1409
spec 66 137 838
spec 1410 17 1411
subst 1408 156 744 1412 838
* 5 1117
= 1 1407
* 1117 5
* 1157 17
= 1417 1
* 122 1114
* 137 739
= 1420 1
* 813 137
* 744 1
* 17 469
= 1423 1424
* 158 1
* 122 59
= 1426 1427
all 1428
spec 86 5 838
spec 1429 122 1430
spec 1425 137 1431
* 158 137
= 1403 1409
* 1 137
= 469 1435
spec 66 122 838
spec 1436 5 1437
refl 1433
law 1439
subst 1434 158 813 1438 1440
= 1 1403
* 137 70
= 1401 1443
spec 1014 5 1015
spec 1444 137 1445
subst 1442 1433 1419 1446 1440
subst 1421 1433 1422 1441 1447
subst 1421 1422 1414 1432 1448
* 122 467
* 137 1232
= 1451 469
spec 1410 5 1411
refl 1450
law 1454
subst 1452 467 1114 1453 1455
* 1157 1
* 137 436
= 1457 1458
spec 1014 137 1015
spec 1459 5 1460
subst 1418 1450 1419 1456 1461
subst 1418 1419 1414 1449 1462
= 1407 849
spec 1410 122 1411
refl 1405
law 1466
subst 1464 594 1117 1465 1467
subst 1408 1416 1414 1463 1468
subst 1415 1405 1414 1469 1467
subst 1404 1422 1414 1432 1441
subst 1404 1414 1405 1470 1471
subst 1404 1405 744 1413 1472
subst 1402 137 203 838 1473
mp 1386 1400 1474
mp 1384 838 1475
intro 1476
gen 1477
mp 1381 1383 1478
intro 1479
dne 1480
mp 426 1378 1481
intro 1482
mp 398 838 1483
intro 1484
gen 1485
mp 705 838 1486
intro 1487
dne 1488
intro 1489
intro 1490
gen 1491
gen 1492
gen 1493
mp 716 1377 1494
intro 1495
* 594 1
= 1497 156
imp 1498 89
all 1499
imp 1500 89
spec 1499 1 838
= 1405 1
* 122 70
* 137 158
= 1505 469
refl 1504
law 1507
subst 1506 70 5 838 1508
* 1 749
= 1 1505
= 1505 1
* 122 849
* 137 813
= 1514 1
* 1 536
* 5 594
= 1517 59
spec 1436 17 1437
refl 1516
law 1520
subst 1518 536 749 1519 1521
* 853 17
* 1114 1
* 5 469
= 1524 1525
spec 86 1 838
spec 85 122 1527
spec 1526 17 1528
* 316 17
* 467 122
= 1531 853
spec 1436 1 1437
refl 1530
law 1534
subst 1532 316 853 1533 1535
= 1 1531
spec 1010 17 1016
subst 1537 1530 1513 1538 1535
subst 1515 1530 1523 1536 1539
subst 1515 1523 1516 1529 1540
subst 1515 1516 1510 1522 1541
subst 1506 70 849 856 1508
subst 1512 1513 1510 1542 1543
subst 1511 1504 1510 1544 1508
* 749 1
= 1416 1
* 17 853
= 1419 1
* 849 122
* 813 1
* 5 316
= 1551 1552
spec 85 17 1527
spec 1553 122 1554
* 70 122
= 1433 1435
refl 1556
law 1558
subst 1557 70 849 856 1559
= 1 1433
all 1010
spec 86 17 838
spec 1562 1 1563
spec 1428 122 1564
subst 1561 1556 1548 1565 1559
subst 1549 1556 1550 1560 1566
subst 1549 1550 1510 1555 1567
* 17 316
= 1450 316
refl 1569
law 1571
subst 1570 316 853 1533 1572
* 1117 1
* 122 469
= 1574 1575
spec 1562 122 1563
spec 1576 1 1577
subst 1547 1569 1548 1573 1578
subst 1547 1548 1510 1568 1579
= 1405 64
refl 702
law 1582
subst 1581 536 749 1519 1583
subst 1503 1546 1510 1580 1584
subst 1503 1510 1504 1545 1585
subst 1503 1504 158 1509 1586
mp 703 1502 1587
intro 1588
mp 1501 838 1589
intro 1590
gen 1591
mp 428 838 1592
intro 1593
dne 1594
intro 1595
gen 1596
gen 1597
gen 1598
mp 710 1496 1599
intro 1600
= 469 17
imp 1602 89
all 1603
imp 1604 89
= 436 122
imp 1606 89
all 1607
imp 1608 89
= 1009 17
spec 1607 59 838
* 433 69
= 1612 1
* 1232 5
= 1614 1
= 1614 64
refl 1008
law 1617
subst 1616 467 122 838 1618
subst 1615 316 17 838 1619
= 1 1614
* 433 70
= 1233 1622
* 1241 1
* 725 59
= 1624 1625
all 1626
spec 86 137 838
spec 1627 5 1628
spec 1623 1 1629
subst 1621 1008 1009 1630 1618
subst 1613 1008 17 1620 1631
mp 1610 1611 1632
intro 1633
mp 1609 838 1634
intro 1635
gen 1636
mp 397 838 1637
intro 1638
dne 1639
mp 1605 838 1640
intro 1641
gen 1642
mp 397 838 1643
intro 1644
dne 1645
intro 1646
intro 1647
gen 1648
gen 1649
gen 1650
mp 701 1601 1651
intro 1652
= 25 17
imp 1654 89
all 1655
imp 1656 89
= 123 122
imp 1658 89
all 1659
imp 1660 89
imp 507 373
all 1662
imp 1663 89
imp 249 1664
imp 1665 89
imp 1666 89
imp 372 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1661 1672
= 25 137
imp 1674 89
all 1675
imp 1676 89
imp 1677 690
all 1678
spec 693 5 838
spec 1679 5 1680
spec 1673 1 1681
spec 107 5 838
mp 1657 1682 1683
gen 1684
gen 1685
mp 696 1653 1686
intro 1687
= 25 272
imp 1689 89
all 1690
imp 1691 89
imp 1692 690
all 1693
all 1694
imp 693 1695
all 1696
= 25 0
imp 1698 89
all 1699
imp 1700 89
imp 1701 690
all 1702
all 1703
ind 693
imp 368 250
all 1706
imp 1707 89
imp 92 1708
imp 1709 89
imp 1710 89
imp 249 1711
imp 1712 89
spec 688 1 838
= 70 17
imp 1715 89
all 1716
imp 1717 89
imp 368 368
imp 249 1719
all 1720
imp 1721 89
imp 1718 1722
imp 1723 89
imp 1724 89
imp 429 1725
imp 1726 89
spec 244 5 838
mp 1701 1728 838
subst 335 5 0 1729 1354
spec 258 1 838
subst 1727 0 5 1730 1731
mp 1713 1714 1732
intro 1733
intro 1734
gen 1735
gen 1736
mp 1704 1705 1737
= 1 5
imp 309 1739
= 317 17
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 294 1745
imp 1746 89
imp 315 1747
imp 1748 89
imp 1740 1749
imp 1750 89
imp 1751 89
all 1752
spec 360 1 838
spec 359 5 1754
imp 677 89
all 1756
imp 1757 89
imp 524 89
all 1759
= 8 137
imp 1761 89
all 1762
imp 1763 89
= 25 433
imp 1765 89
all 1766
imp 1767 89
imp 1768 690
= 25 725
imp 1770 89
all 1771
imp 1772 89
imp 1773 690
all 1774
spec 1775 1 838
spec 1769 17 1776
= 7 567
imp 1778 89
all 1779
imp 1780 89
spec 363 1 838
spec 362 122 1782
= 123 567
imp 1784 89
all 1785
imp 1786 89
= 138 5
imp 1788 89
all 1789
imp 1790 89
imp 1791 196
imp 657 1792
= 589 17
imp 1794 89
all 1795
imp 1796 89
= 589 5
imp 1798 89
all 1799
imp 1800 89
imp 118 1801
imp 1797 1802
all 1803
spec 135 203 838
spec 1804 17 1805
spec 1793 272 1806
mp 1748 838 838
intro 1808
intro 1809
mp 1750 838 1810
intro 1811
dne 1812
= 0 17
imp 1814 89
= 2 122
imp 1816 89
all 1817
imp 1818 89
= 0 1
imp 1820 89
imp 1821 264
imp 112 1822
spec 220 0 838
spec 1823 17 1824
spec 112 17 838
mp 1819 1825 1826
refl 0
law 1828
subst 201 0 17 838 1829
mp 309 838 1830
intro 1831
mp 1815 1827 1832
mp 315 1813 1833
mp 294 838 838
intro 1835
intro 1836
mp 1746 1834 1837
intro 1838
dne 1839
mp 294 1807 1840
mp 1787 1841 838
mp 1781 1783 1842
mp 1764 1777 1843
imp 729 508
all 1845
imp 1846 89
imp 372 1847
imp 1848 89
imp 1849 89
imp 507 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
spec 1853 1 838
= 17 122
imp 1293 1857
= 260 433
imp 1859 89
all 1860
imp 1861 89
+ 436 122
= 1863 137
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
imp 593 1868
imp 1869 89
imp 1862 1870
imp 1871 89
imp 1858 1872
imp 1873 89
imp 729 249
imp 372 1875
all 1876
imp 1877 89
imp 507 1878
imp 1879 89
imp 1880 89
imp 368 1881
imp 1882 89
imp 1883 1852
imp 1874 1884
= 5 137
imp 1297 1886
= 260 725
imp 1888 89
all 1889
imp 1890 89
= 179 725
imp 1892 89
all 1893
imp 1894 89
* 725 1
+ 1896 17
= 1897 433
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1891 1904
imp 1905 89
imp 1887 1906
imp 1907 89
imp 1254 249
imp 368 1909
all 1910
imp 1911 89
imp 729 1912
imp 1913 89
imp 1914 89
imp 249 1915
imp 1916 89
imp 1254 1875
all 1918
imp 1919 89
imp 507 1920
imp 1921 89
imp 1922 89
imp 729 1923
imp 1924 89
imp 1917 1925
imp 1908 1926
all 1927
= 725 0
imp 1929 648
= 260 1075
imp 1931 89
all 1932
imp 1933 89
= 179 1075
imp 1935 89
all 1936
imp 1937 89
* 1075 1
+ 1939 17
= 1940 122
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1930 1949
imp 1950 89
imp 1258 249
imp 368 1952
all 1953
imp 1954 89
imp 1254 1955
imp 1956 89
imp 1957 89
imp 249 1958
imp 1959 89
imp 1258 382
all 1961
imp 1962 89
imp 368 1963
imp 1964 89
imp 1965 89
imp 1254 1966
imp 1967 89
imp 1960 1968
imp 1951 1969
all 1970
all 1971
spec 682 122 838
spec 1972 17 1973
spec 1928 5 1974
spec 1885 1 1975
mp 669 1976 838
mp 524 1977 838
mp 677 1856 1978
intro 1979
mp 1855 838 1980
intro 1981
gen 1982
mp 1760 1844 1983
intro 1984
dne 1985
mp 1758 838 1986
intro 1987
gen 1988
mp 1753 1755 1989
intro 1990
dne 1991
mp 690 838 1992
intro 1993
subst 1727 0 5 1355 1731
mp 1713 1714 1995
intro 1996
mp 690 838 1997
intro 1998
mp 1064 1994 1999
intro 2000
dne 2001
intro 2002
gen 2003
gen 2004
intro 2005
gen 2006
mp 1697 1738 2007
mp 694 1688 2008
intro 2009
imp 507 1875
all 2011
imp 2012 89
imp 507 2013
imp 2014 89
imp 2015 89
imp 372 2016
imp 2017 89
imp 2018 1852
imp 729 373
all 2020
imp 2021 89
imp 249 2022
imp 2023 89
imp 2024 89
imp 507 2025
imp 2026 89
imp 368 1875
all 2028
imp 2029 89
imp 507 2030
imp 2031 89
imp 2032 89
imp 249 2033
imp 2034 89
imp 2027 2035
all 2036
spec 393 17 838
spec 2037 122 2038
spec 2019 1 2039
+ 137 436
= 445 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
+ 137 1241
+ 433 1896
= 2049 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1883 2018
imp 2057 2058
* 1075 5
+ 433 2060
+ 122 1939
= 2061 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 507 1909
all 2070
imp 2071 89
imp 729 2072
imp 2073 89
imp 2074 89
imp 372 2075
imp 2076 89
imp 2077 1917
imp 2069 2078
all 2079
* 1097 5
+ 137 2081
* 1097 1
+ 122 2083
= 2082 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 372 1952
all 2092
imp 2093 89
imp 1254 2094
imp 2095 89
imp 2096 89
imp 368 2097
imp 2098 89
imp 2099 1960
imp 2091 2100
all 2101
all 2102
spec 529 122 838
spec 2103 5 2104
spec 2080 17 2105
spec 2059 1 2106
imp 1293 310
+ 436 5
= 2109 137
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 603 2114
imp 2115 89
imp 1862 2116
imp 2117 89
imp 2108 2118
imp 2119 89
+ 17 1241
= 2121 2050
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2120 2128
= 1 137
imp 334 2130
= 345 433
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 344 2136
imp 2137 89
imp 340 2138
imp 2139 89
imp 2131 2140
imp 2141 89
+ 725 316
= 417 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2142 2150
all 2151
spec 645 17 838
spec 2152 122 2153
spec 2129 5 2154
mp 669 2155 838
mp 2048 2107 2156
mp 524 2157 838
mp 516 2040 2158
intro 2159
intro 2160
gen 2161
gen 2162
gen 2163
gen 2164
mp 683 2010 2165
intro 2166
imp 309 201
+ 158 1
= 2169 137
imp 2170 89
imp 535 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 315 2176
imp 2177 89
imp 2168 2178
imp 2179 89
imp 2180 89
all 2181
= 295 433
imp 2183 89
imp 294 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 340 2189
imp 2190 89
imp 554 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
spec 562 17 838
spec 2196 5 2197
+ 433 469
= 468 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
spec 2204 1 838
+ 5 70
* 17 0
+ 122 2209
= 2208 2210
spec 637 0 838
= 417 1
+ 158 17
= 2214 1
* 122 0
+ 137 2216
= 1 2217
= 2217 1
+ 122 0
add0 122
law 2221
= 2217 138
mul0 17
law 2224
refl 2210
law 2226
subst 2223 2209 0 2225 2227
subst 2219 2220 122 2222 2228
subst 2218 2210 122 2229 2227
= 5 122
imp 309 2231
= 179 122
imp 2233 89
all 2234
imp 2235 89
+ 316 17
= 2237 137
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 315 2244
imp 2245 89
imp 2232 2246
imp 2247 89
imp 647 334
= 157 433
imp 2250 89
imp 603 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 653 2256
imp 2257 89
imp 2249 2258
imp 2259 89
imp 647 2130
+ 469 5
= 2262 433
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 535 2267
imp 2268 89
imp 653 2269
imp 2270 89
imp 2261 2271
imp 2272 89
imp 2273 2170
imp 2260 2274
imp 1293 334
= 7 725
imp 2277 89
all 2278
imp 2279 89
+ 1232 1
= 2281 725
imp 2282 89
imp 2280 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 1862 2288
imp 2289 89
imp 2276 2290
imp 2291 89
= 1 433
imp 1293 2293
= 2109 725
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 603 2299
imp 2300 89
imp 1862 2301
imp 2302 89
imp 2294 2303
imp 2304 89
imp 2305 605
imp 2292 2306
all 2307
= 537 1075
imp 2309 89
imp 535 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 315 2315
imp 2316 89
imp 531 2317
imp 2318 89
= 1 725
imp 309 2320
= 317 1075
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 294 2326
imp 2327 89
imp 315 2328
imp 2329 89
imp 2321 2330
imp 2331 89
= 295 725
imp 2332 2333
imp 2319 2334
all 2335
all 2336
spec 633 122 838
spec 2337 17 2338
spec 2308 1 2339
spec 2275 5 2340
mp 2180 2341 838
mp 2248 2342 838
subst 2215 122 2210 2230 2343
+ 849 5
= 1 2214
= 2214 42
refl 345
law 2348
subst 2347 70 849 856 2349
subst 2346 345 2345 2350 2349
+ 5 849
= 25 42
spec 15 5 838
spec 2353 849 2354
= 417 25
refl 2208
law 2357
subst 2356 70 849 856 2358
subst 2213 2352 2345 2355 2359
subst 2213 2345 345 2351 2360
subst 2213 345 2210 2344 2361
mp 2211 2212 2362
intro 2363
mp 639 2207 2364
intro 2365
mp 2206 838 2366
intro 2367
gen 2368
mp 2182 2198 2369
intro 2370
dne 2371
intro 2372
gen 2373
gen 2374
gen 2375
mp 646 2167 2376
intro 2377
imp 647 309
+ 594 1
= 2380 433
imp 2381 89
imp 603 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 653 2387
imp 2388 89
imp 2379 2389
imp 2390 89
imp 2273 541
imp 2391 2392
imp 653 2393
imp 2305 608
imp 2292 2395
imp 1862 2396
all 2397
imp 2333 89
imp 294 2399
imp 2400 89
imp 2332 2401
imp 2319 2402
imp 315 2403
all 2404
all 2405
spec 627 122 838
spec 2406 17 2407
spec 2398 5 2408
spec 2394 1 2409
mp 315 2410 1833
mp 548 2411 838
mp 328 2412 838
mp 296 838 838
intro 2414
intro 2415
mp 298 2413 2416
intro 2417
dne 2418
mp 296 838 2419
intro 2420
+ 536 5
= 2422 1
mp 311 838 838
intro 2424
intro 2425
mp 327 838 2426
intro 2427
dne 2428
mp 309 2429 838
spec 3 1 838
= 2422 13
= 536 1
* 0 5
spec 49 5 838
= 536 849
refl 69
law 2437
subst 2436 17 0 838 2438
subst 2433 2434 0 2435 2439
refl 295
law 2441
subst 2432 69 0 2440 2442
subst 2423 2 1 2431 2443
subst 2423 1 122 2430 2444
mp 296 838 2445
intro 2446
mp 711 2421 2447
intro 2448
dne 2449
intro 2450
intro 2451
gen 2452
gen 2453
gen 2454
gen 2455
mp 634 2378 2456
intro 2457
mp 545 838 838
intro 2459
intro 2460
mp 547 838 2461
intro 2462
dne 2463
mp 315 2464 838
= 2422 137
imp 2466 89
imp 657 2467
imp 2468 89
= 658 433
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 657 2474
imp 2475 89
imp 593 2471
imp 2477 89
+ 1406 1
= 2479 725
imp 2480 89
imp 2280 2481
imp 2482 89
= 122 1
imp 648 89
imp 2484 2485
= 179 433
imp 2487 89
all 2488
imp 2489 89
+ 594 5
= 2491 433
imp 2492 89
imp 2490 2493
imp 2494 89
= 589 725
imp 2496 89
all 2497
imp 2498 89
+ 1406 17
= 2500 725
imp 2501 89
imp 2499 2502
imp 2503 89
+ 434 1
= 2505 725
imp 2506 89
imp 2280 2507
imp 2508 89
= 137 5
imp 2510 611
imp 2511 89
imp 2509 2512
imp 2504 2513
= 568 1075
imp 2515 89
all 2516
imp 2517 89
* 725 433
+ 2519 122
= 2520 1075
imp 2521 89
imp 2518 2522
imp 2523 89
= 7 1075
imp 2525 89
all 2526
imp 2527 89
+ 1241 1
= 2529 1075
imp 2530 89
imp 2528 2531
imp 2532 89
= 433 5
imp 2484 89
imp 2534 2535
imp 2536 89
imp 2533 2537
imp 2524 2538
all 2539
= 589 1097
imp 2541 89
all 2542
imp 2543 89
* 1075 725
+ 2545 17
= 2546 1097
imp 2547 89
imp 2544 2548
imp 2549 89
= 7 1097
imp 2551 89
all 2552
imp 2553 89
+ 2060 1
= 2555 1097
imp 2556 89
imp 2554 2557
imp 2558 89
= 725 5
imp 2560 611
imp 2561 89
imp 2559 2562
imp 2550 2563
all 2564
all 2565
v n9
= 589 2567
imp 2568 89
all 2569
imp 2570 89
* 1097 122
+ 2572 17
= 2573 2567
imp 2574 89
imp 2571 2575
imp 2576 89
= 7 2567
imp 2578 89
all 2579
imp 2580 89
+ 2081 1
= 2582 2567
imp 2583 89
imp 2581 2584
imp 2585 89
imp 2586 613
imp 2577 2587
all 2588
all 2589
all 2590
v n10
= 595 2592
imp 2593 89
imp 593 2594
imp 2595 89
= 604 2592
imp 2597 89
imp 603 2598
imp 2599 89
imp 2600 613
imp 2596 2601
all 2602
all 2603
all 2604
all 2605
spec 620 433 838
spec 2606 137 2607
spec 2591 122 2608
spec 2566 5 2609
spec 2540 1 2610
spec 2514 17 2611
mp 2495 2612 838
mp 2478 2613 838
mp 648 838 838
intro 2615
intro 2616
mp 2486 2614 2617
intro 2618
dne 2619
subst 2483 5 17 2620 838
intro 2621
mp 593 838 838
mp 2470 2623 838
intro 2624
mp 2478 2622 2625
mp 599 838 2626
intro 2627
gen 2628
mp 2472 838 2629
intro 2630
dne 2631
intro 2632
mp 2473 838 838
intro 2634
intro 2635
mp 2475 838 2636
intro 2637
dne 2638
mp 2473 2633 2639
intro 2640
mp 657 838 838
intro 2642
intro 2643
mp 2475 838 2644
intro 2645
dne 2646
mp 657 2641 2647
intro 2648
imp 647 1886
imp 653 2476
imp 2651 89
imp 2650 2652
mp 2651 838 838
intro 2654
intro 2655
mp 2653 838 2656
intro 2657
dne 2658
mp 653 2659 838
mp 2476 2649 2660
intro 2661
mp 538 838 838
intro 2663
intro 2664
mp 540 838 2665
intro 2666
dne 2667
mp 538 2662 2668
intro 2669
mp 535 838 838
intro 2671
intro 2672
mp 540 838 2673
intro 2674
dne 2675
mp 535 2670 2676
intro 2677
mp 541 2678 838
mp 2469 838 2679
intro 2680
gen 2681
mp 543 2465 2682
intro 2683
dne 2684
intro 2685
intro 2686
intro 2687
gen 2688
gen 2689
gen 2690
gen 2691
mp 628 2458 2692
intro 2693
= 433 203
imp 2695 89
all 2696
spec 265 137 838
= 260 272
imp 2699 89
all 2700
imp 2701 89
= 260 567
imp 2703 89
all 2704
imp 2705 89
= 568 5
imp 2707 89
all 2708
imp 2709 89
imp 2710 264
imp 2706 2711
imp 118 264
imp 340 2713
all 2714
spec 135 51 838
spec 2715 178 2716
spec 2712 137 2717
imp 112 270
spec 185 0 838
spec 2719 17 2720
mp 1819 2721 1826
mp 2702 2718 2722
intro 2623
intro 2724
mp 598 838 2725
intro 2726
dne 2727
mp 593 2723 2728
mp 1862 2698 2729
= 137 17
imp 609 89
imp 2731 2732
imp 2733 89
= 568 6
imp 2735 89
all 2736
imp 2737 89
* 203 137
+ 2739 122
= 2740 725
imp 2741 89
imp 2738 2742
imp 2743 89
* 203 17
+ 2745 5
= 2746 725
imp 2747 89
imp 183 2748
imp 2749 89
= 123 433
imp 2751 89
all 2752
imp 2753 89
+ 433 1
= 2755 122
imp 2756 89
all 2757
imp 2758 89
+ 725 1
= 2760 5
imp 2761 89
all 2762
imp 2763 89
= 8 725
imp 2765 89
all 2766
imp 2767 89
= 433 1
imp 2768 2769
imp 2764 2770
spec 224 137 838
spec 2771 17 2772
= 589 178
imp 2774 89
all 2775
imp 2776 89
* 6 122
+ 2778 17
= 2779 1075
+ 58 137
= 2781 1075
imp 2782 1764
imp 2780 2783
imp 2777 2784
= 568 272
imp 2786 89
all 2787
imp 2788 89
* 178 5
+ 2790 122
= 2791 1097
* 178 1
+ 2793 433
= 2794 1097
imp 2795 214
imp 2792 2796
imp 2789 2797
all 2798
+ 569 1
= 2800 567
imp 2801 89
all 2802
imp 2803 89
* 272 5
+ 2805 137
= 2806 2567
+ 277 17
= 2808 2567
imp 2809 214
imp 2807 2810
imp 2804 2811
all 2812
all 2813
= 575 2592
= 578 2592
imp 2816 214
imp 2815 2817
imp 573 2818
all 2819
all 2820
all 2821
v n11
= 575 2823
= 578 2823
imp 2825 214
imp 2824 2826
imp 573 2827
all 2828
all 2829
all 2830
all 2831
spec 587 725 838
spec 2832 1 2833
spec 2822 5 2834
spec 2814 122 2835
spec 2799 17 2836
spec 2785 137 2837
mp 183 2838 838
mp 2747 2839 838
mp 2741 2840 838
mp 2759 2773 2841
= 2800 178
imp 2843 89
all 2844
imp 2845 89
* 6 433
+ 2847 137
= 2848 1075
+ 58 17
= 2850 1075
imp 2851 2768
imp 2849 2852
imp 2846 2853
s 725
+ 2855 1
= 2856 272
imp 2857 89
all 2858
imp 2859 89
+ 2790 433
= 2861 1097
+ 2793 122
= 2863 1097
imp 2864 214
imp 2862 2865
imp 2860 2866
all 2867
s 1075
+ 2869 1
= 2870 567
imp 2871 89
all 2872
imp 2873 89
+ 2805 725
= 2875 2567
imp 2876 2810
imp 2874 2877
all 2878
all 2879
spec 2822 122 2834
spec 2880 5 2881
spec 2868 137 2882
spec 2854 17 2883
mp 2738 2884 838
mp 2741 2885 838
mp 2747 2886 838
mp 2754 2842 2887
mp 2731 838 2888
+ 2739 5
= 2740 2890
+ 1 137
= 2892 42
imp 2893 2731
+ 1 433
= 2895 13
imp 2896 2534
all 2897
spec 46 122 838
spec 2898 5 2899
spec 2894 2739 2900
= 2848 1
= 1075 1
= 2779 2850
refl 137
law 2905
subst 2293 137 17 2888 2906
refl 2746
law 2908
subst 2904 17 137 2907 2909
= 1 2779
subst 2911 2746 725 838 2909
subst 2903 2746 2890 2910 2912
subst 2902 725 2890 2913 838
mp 2891 2901 2914
mp 609 2889 2915
intro 2916
intro 2917
mp 2747 838 838
intro 2919
intro 2920
mp 2749 838 2921
intro 2922
dne 2923
mp 2747 2918 2924
intro 2925
mp 183 838 838
intro 2927
intro 2928
mp 2749 838 2929
intro 2930
dne 2931
mp 183 2926 2932
intro 2933
+ 853 17
= 2935 1075
imp 2936 89
imp 1801 2937
imp 2938 89
subst 2939 433 203 838 838
mp 2750 2934 2940
intro 2941
mp 2741 838 838
intro 2943
intro 2944
mp 2743 838 2945
intro 2946
dne 2947
mp 2741 2942 2948
intro 2949
mp 2738 838 838
intro 2951
intro 2952
mp 2743 838 2953
intro 2954
dne 2955
mp 2738 2950 2956
intro 2957
= 2800 5
imp 2959 89
all 2960
imp 2961 89
+ 1409 137
= 2963 1075
imp 2964 89
imp 2962 2965
imp 2966 89
subst 2967 433 203 838 838
mp 2744 2958 2968
mp 2734 838 2969
intro 2970
gen 2971
mp 2697 2730 2972
intro 2973
dne 2974
intro 2975
intro 2976
gen 2977
gen 2978
gen 2979
gen 2980
gen 2981
gen 2982
mp 621 2694 2983
intro 2984
* 569 17
+ 2986 137
s 2987
+ 2988 1
= 2989 2987
imp 2990 89
all 2991
imp 2992 89
spec 191 575 838
* 569 5
+ 2995 122
+ 2996 1
= 2997 2987
imp 2998 89
all 2999
imp 3000 89
= 2989 2996
imp 3002 89
all 3003
imp 3004 89
* 2855 122
+ 3006 433
s 3007
+ 3008 1
* 2855 17
+ 3010 137
= 3009 3011
imp 3012 89
all 3013
imp 3014 89
+ 3011 1
= 3016 5
imp 3017 89
all 3018
imp 3019 89
= 3009 5
imp 3021 89
all 3022
imp 3023 89
imp 3020 3024
imp 3015 3025
* 2869 137
+ 3027 725
s 3028
+ 3029 1
= 3030 17
imp 3031 89
all 3032
imp 3033 89
= 3030 5
imp 3035 89
all 3036
imp 3037 89
imp 118 3038
imp 3034 3039
all 3040
s 575
spec 135 3042 838
spec 3041 578 3043
spec 3026 575 3044
+ 2986 569
+ 3046 1
= 3047 2996
imp 3048 89
all 3049
imp 3050 89
= 2989 3046
imp 3052 89
all 3053
imp 3054 89
+ 3006 2855
= 3009 3056
imp 3057 89
all 3058
imp 3059 89
+ 3056 1
= 3061 5
imp 3062 89
all 3063
imp 3064 89
imp 3065 3024
imp 3060 3066
+ 574 567
spec 3041 3068 3043
spec 3067 578 3069
+ 2986 567
+ 3071 1
= 3072 3046
imp 3073 89
all 3074
imp 3075 89
= 2989 3071
imp 3077 89
all 3078
imp 3079 89
+ 3006 569
= 3009 3081
imp 3082 89
all 3083
imp 3084 89
+ 3081 1
= 3086 5
imp 3087 89
all 3088
imp 3089 89
imp 3090 3024
imp 3085 3091
+ 574 272
spec 3041 3093 3043
spec 3092 3068 3094
= 3042 3093
= 2988 1
imp 3097 3024
spec 120 3042 838
spec 3098 3093 3099
= 1 3071
addS 574 122
law 3102
refl 3093
law 3104
subst 3101 3093 3042 3103 3105
mp 3096 3100 3106
mp 3080 3095 3107
+ 2986 1
= 3109 2986
imp 3110 89
all 3111
imp 3112 89
+ 3006 1
= 3114 3006
imp 3115 89
all 3116
imp 3117 89
+ 3006 5
= 3086 3119
imp 3120 89
all 3121
imp 3122 89
imp 2962 3123
imp 3118 3124
+ 3027 1
= 3126 3027
imp 3127 89
all 3128
imp 3129 89
+ 3027 17
+ 3131 1
+ 3027 5
= 3132 3133
imp 3134 89
all 3135
imp 3136 89
imp 118 3137
imp 3130 3138
all 3139
s 1097
* 3141 433
+ 3142 1
= 3143 122
imp 3144 89
all 3145
imp 3146 89
+ 3142 17
+ 3148 1
= 3149 145
imp 3150 89
all 3151
imp 3152 89
imp 118 3153
imp 3147 3154
all 3155
all 3156
spec 154 574 838
spec 3157 574 3158
spec 3140 272 3159
spec 3125 567 3160
spec 107 574 838
mp 3113 3161 3162
mp 573 3163 838
mp 3076 3108 3164
mp 3055 3070 3165
+ 2995 1
= 3167 2996
imp 3168 89
all 3169
imp 3170 89
= 3047 2995
imp 3172 89
all 3173
imp 3174 89
= 3061 3010
imp 3176 89
all 3177
imp 3178 89
+ 3010 1
= 3180 5
imp 3181 89
all 3182
imp 3183 89
imp 3184 3065
imp 3179 3185
+ 3027 2869
+ 3187 1
= 3188 17
imp 3189 89
all 3190
imp 3191 89
= 3188 5
imp 3193 89
all 3194
imp 3195 89
imp 118 3196
imp 3192 3197
all 3198
spec 135 3068 838
spec 3199 577 3200
spec 3186 578 3201
* 569 178
+ 3203 1
= 3204 2995
imp 3205 89
all 3206
imp 3207 89
= 3047 3203
imp 3209 89
all 3210
imp 3211 89
* 2855 272
= 3061 3213
imp 3214 89
all 3215
imp 3216 89
+ 3213 1
= 3218 5
imp 3219 89
all 3220
imp 3221 89
imp 3222 3065
imp 3217 3223
* 567 6
spec 3199 3225 3200
spec 3224 577 3226
= 3068 3225
= 3046 1
imp 3229 3065
spec 120 3068 838
spec 3230 3225 3231
= 1 3203
mulS 567 5
law 3234
refl 3225
law 3236
subst 3233 3225 3068 3235 3237
mp 3228 3232 3238
mp 3212 3227 3239
= 2800 569
imp 3241 89
all 3242
imp 3243 89
= 2856 2855
imp 3245 89
all 3246
imp 3247 89
* 2855 5
= 3218 3249
imp 3250 89
all 3251
imp 3252 89
imp 1801 3253
imp 3248 3254
= 2870 2869
imp 3256 89
all 3257
imp 3258 89
* 2869 17
+ 3260 1
* 2869 5
= 3261 3262
imp 3263 89
all 3264
imp 3265 89
imp 118 3266
imp 3259 3267
all 3268
+ 3141 1
= 3270 122
imp 3271 89
all 3272
imp 3273 89
* 3141 17
+ 3275 1
= 3276 158
imp 3277 89
all 3278
imp 3279 89
imp 118 3280
imp 3274 3281
all 3282
all 3283
spec 167 567 838
spec 3284 567 3285
spec 3269 6 3286
spec 3255 1 3287
spec 107 567 838
mp 3244 3288 3289
mp 196 3290 838
mp 3208 3240 3291
mp 3175 3202 3292
= 578 578
spec 3169 17 838
refl 578
law 3296
mp 3294 3295 3297
intro 3298
mp 3171 3293 3299
mp 3051 3166 3300
mp 3005 3045 3301
= 578 575
= 2996 1
imp 3304 3020
spec 120 578 838
spec 3305 575 3306
= 1 2987
refl 575
law 3309
subst 3308 575 433 838 3310
subst 3304 433 575 3311 838
mp 3303 3307 3312
mp 3001 3302 3313
mp 2993 2994 3314
intro 3315
imp 214 89
spec 565 1 838
spec 564 5 3318
mp 3317 3319 838
mp 196 3316 3320
intro 3321
dne 3322
intro 3323
intro 3324
intro 3325
gen 3326
gen 3327
gen 3328
gen 3329
gen 3330
gen 3331
mp 588 2985 3332
intro 3333
imp 1739 89
spec 220 1 838
spec 219 5 3336
imp 131 89
= 8 122
imp 3339 89
all 3340
imp 3341 89
imp 3338 3342
spec 216 5 838
spec 3343 1 3344
mp 210 3345 838
mp 214 3337 3346
imp 610 131
spec 120 5 838
spec 3348 1 3349
refl 1
law 3351
subst 1739 1 5 838 3352
mp 114 3350 3353
mp 118 838 3354
intro 3355
mp 3335 3347 3356
intro 3357
gen 3358
gen 3359
mp 566 3334 3360
intro 3361
= 295 137
imp 3363 89
imp 294 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 264 3372
spec 307 5 838
spec 3373 1 3374
spec 1823 1 1824
spec 112 1 838
mp 112 3376 3377
subst 201 0 1 838 1829
mp 201 838 3379
intro 3380
mp 1821 3378 3381
mp 264 3375 3382
imp 2182 89
imp 647 201
imp 608 89
all 3386
imp 3387 89
imp 653 3388
imp 3389 89
imp 3385 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
spec 3393 5 838
imp 541 2391
imp 608 2292
all 3398
imp 2401 2319
all 3400
all 3401
spec 552 122 838
spec 3402 17 3403
spec 3399 5 3404
spec 3397 1 3405
mp 299 3406 838
mp 548 3396 3407
intro 3408
mp 3395 838 3409
intro 3410
gen 3411
mp 301 838 3412
intro 3413
dne 3414
mp 3384 838 3415
intro 3416
gen 3417
mp 304 3383 3418
intro 3419
dne 3420
mp 561 838 3421
intro 3422
= 0 0
imp 201 3424
* 5 0
+ 3426 1
= 3427 17
imp 3428 89
imp 344 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 264 3434
imp 3435 89
imp 3425 3436
imp 3437 89
spec 559 0 838
intro 1829
mp 3425 838 3440
imp 264 1821
spec 199 0 838
spec 3442 1 3443
mp 264 3444 838
subst 1739 1 0 838 3352
mp 1820 3445 3446
intro 3447
dne 3448
intro 3449
mp 3435 3441 3450
intro 3451
mp 3438 3439 3452
intro 3453
mp 561 838 3454
intro 3455
mp 202 3423 3456
intro 3457
dne 3458
gen 3459
gen 3460
mp 563 3362 3461
intro 3462
spec 3442 17 3443
= 260 178
imp 3465 89
all 3466
imp 3467 89
imp 196 264
imp 3468 3469
spec 2715 203 2716
spec 3470 17 3471
spec 2719 1 2720
mp 112 3473 3377
mp 270 3472 3474
mp 298 838 1837
intro 3476
dne 3477
mp 294 3475 3478
mp 315 3464 3479
refl 17
law 3481
subst 310 17 0 838 3482
mp 1814 3480 3483
intro 3484
dne 3485
intro 3486
mp 531 838 3487
spec 542 1 838
mp 299 3489 838
intro 3490
intro 3491
mp 545 3488 3492
intro 3493
intro 3494
gen 3495
gen 3496
gen 3497
gen 3498
mp 553 3463 3499
intro 3500
+ 122 69
+ 0 70
= 3502 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
spec 431 1 838
spec 430 5 3511
+ 137 69
= 3513 3503
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
+ 137 70
= 3502 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
+ 137 158
+ 433 316
= 3529 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
+ 433 158
+ 17 316
= 3538 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
= 3529 3539
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3546 3553
imp 3537 3554
+ 433 467
= 3556 479
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 3556 470
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 477 3570
imp 3563 3571
all 3572
spec 465 1 838
spec 464 5 3574
spec 3573 17 3575
spec 3555 0 3576
+ 122 70
= 3513 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
= 417 3530
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3546 3592
spec 489 1 838
spec 488 17 3594
spec 3593 5 3595
= 70 433
imp 3597 89
all 3598
imp 3599 89
+ 433 1241
+ 17 1896
= 3601 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 3546
imp 3600 3610
= 316 725
imp 3612 89
all 3613
imp 3614 89
+ 122 2060
+ 17 1939
= 3616 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 477
imp 3615 3625
all 3626
spec 499 1 838
spec 498 122 3628
spec 3627 17 3629
spec 3611 5 3630
mp 513 838 838
intro 3632
intro 3633
mp 515 838 3634
intro 3635
dne 3636
mp 372 838 838
intro 3638
intro 3639
mp 512 3637 3640
intro 3641
dne 3642
mp 372 3631 3643
mp 444 3644 838
mp 3585 3596 3645
mp 3528 3577 3646
spec 502 1 838
spec 501 17 3648
mp 368 838 838
intro 3650
intro 3651
mp 515 838 3652
intro 3653
dne 3654
mp 368 3649 3655
mp 3520 3647 3656
mp 3510 3512 3657
mp 249 838 3658
mp 372 838 3643
imp 729 368
imp 507 3661
all 3662
imp 3663 89
imp 3600 3664
imp 3665 89
imp 3666 89
imp 972 3667
mp 3666 838 838
intro 3669
intro 3670
mp 3668 838 3671
intro 3672
dne 3673
mp 3663 838 838
intro 3675
intro 3676
mp 3665 3674 3677
intro 3678
dne 3679
spec 3662 1 3680
+ 433 69
= 3682 3503
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
spec 430 122 3511
= 3682 3521
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
+ 725 158
= 3698 3530
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
= 3698 3539
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3546 3712
imp 3705 3713
+ 1075 467
= 3715 479
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
= 3715 470
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 477 3729
imp 3722 3730
all 3731
spec 464 122 3574
spec 3732 17 3733
spec 3714 0 3734
+ 433 70
= 3513 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
spec 3593 122 3595
= 70 725
imp 3745 89
all 3746
imp 3747 89
= 2061 3617
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 3546
imp 3748 3756
= 316 1075
imp 3758 89
all 3759
imp 3760 89
+ 122 2081
+ 17 2083
= 3762 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 477
imp 3761 3771
all 3772
spec 498 137 3628
spec 3773 17 3774
spec 3757 122 3775
mp 507 3776 838
+ 137 1896
= 3601 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
+ 725 2060
= 3786 3617
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
+ 17 2060
+ 725 1939
= 3794 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3793 3802
+ 17 2081
= 3804 2084
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3770 3811
all 3812
spec 489 137 838
spec 3813 122 3814
spec 3803 17 3815
mp 3785 3816 838
mp 2057 3777 3817
mp 3743 3744 3818
mp 3697 3735 3819
mp 368 3649 838
mp 3520 3820 3821
mp 3689 3690 3822
mp 372 3681 3823
mp 507 3824 838
intro 3825
intro 3826
gen 3827
mp 518 3660 3828
intro 3829
mp 521 3659 3830
intro 3831
intro 3832
intro 3833
gen 3834
gen 3835
gen 3836
gen 3837
mp 530 3501 3838
intro 3839
+ 0 469
= 468 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
+ 17 2216
= 3849 418
imp 3850 89
all 3851
imp 3852 89
spec 3846 0 838
+ 5 2209
= 3855 3503
spec 3851 1 838
= 3849 1
= 158 1
+ 0 158
= 1 3860
= 3860 1
+ 0 849
spec 3 849 838
= 3860 2
refl 3503
law 3866
subst 3865 70 849 856 3867
subst 3862 3863 849 3864 3868
subst 3861 3503 849 3869 3867
subst 3859 849 3503 3870 856
subst 958 70 5 838 960
subst 610 70 3503 3871 3872
+ 5 0
add0 5
law 3875
= 3849 25
refl 3855
law 3878
subst 3877 2209 0 2225 3879
subst 3858 3874 5 3876 3880
subst 3858 5 3503 3873 3881
mp 3856 3857 3882
intro 3883
mp 3853 3854 3884
intro 3885
mp 3848 838 3886
intro 3887
gen 3888
mp 428 838 3889
intro 3890
dne 3891
intro 3892
gen 3893
gen 3894
mp 503 3840 3895
intro 3896
+ 122 1896
= 2049 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
+ 137 1939
= 2061 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 725 2081
+ 433 2083
= 3914 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
* 1075 536
+ 433 3923
= 3924 3906
imp 3925 89
all 3926
imp 3927 89
spec 3920 69 838
* 725 69
+ 137 3930
* 725 70
+ 122 3932
= 3931 3933
spec 3926 70 838
= 3924 1
* 1239 5
+ 137 3937
* 1075 122
* 3939 17
+ 433 3940
= 3941 1
+ 433 1239
= 3943 1
= 2049 1
+ 122 1240
* 3939 5
+ 137 3947
= 3948 1
* 17 725
* 1 3950
+ 3951 122
* 1075 158
+ 137 3953
= 1 3954
= 3954 1
+ 122 3951
= 138 2892
spec 15 122 838
spec 3958 3951 3959
= 3954 138
= 3953 1
* 725 849
* 1075 813
= 3964 1
* 1 1239
* 5 3939
= 3967 59
* 1 1075
= 1939 3969
spec 66 725 838
spec 3970 17 3971
refl 3966
law 3973
subst 3968 1239 3950 3972 3974
* 1 725
* 3976 17
* 5 1075
* 3978 1
* 5 1939
= 3979 3980
spec 85 725 1527
spec 3981 17 3982
* 1896 17
* 2060 122
= 3985 853
spec 3970 1 3971
refl 3984
law 3988
subst 3986 1896 3976 3987 3989
= 1 3985
* 2060 1
* 1075 59
= 3992 3993
* 2081 1
* 1097 59
= 3995 3996
all 3997
spec 86 725 838
spec 3998 1 3999
spec 3994 17 4000
subst 3991 3984 3963 4001 3989
subst 3965 3984 3977 3990 4002
subst 3965 3977 3966 3983 4003
subst 3965 3966 3951 3975 4004
= 3953 1939
refl 3932
law 4007
subst 4006 70 849 856 4008
subst 3962 3963 3951 4005 4009
refl 3933
law 4011
subst 3961 3932 3951 4010 4012
subst 3956 3957 3952 3960 4013
subst 3955 3933 3952 4014 4012
= 3948 138
= 3947 1
* 3950 1
* 122 1075
* 4019 5
= 4020 1
* 17 3976
* 122 3978
= 4023 1
* 849 725
spec 1553 725 1554
* 70 725
* 158 1075
= 4028 3969
refl 4027
law 4030
subst 4029 70 849 856 4031
= 1 4028
spec 1428 725 1564
subst 4033 4027 4022 4034 4031
subst 4024 4027 4025 4032 4035
subst 4024 4025 3951 4026 4036
* 17 1896
* 122 2060
= 4039 316
refl 4038
law 4041
subst 4040 1896 3976 3987 4042
* 4019 1
* 122 1939
= 4044 4045
spec 1562 725 1563
spec 4046 1 4047
subst 4021 4038 4022 4043 4048
subst 4021 4022 3951 4037 4049
= 3947 64
refl 1240
law 4052
subst 4051 1239 3950 3972 4053
subst 4017 4018 3951 4050 4054
refl 3946
law 4056
subst 4016 1240 3951 4055 4057
subst 3949 3957 3952 3960 4058
subst 3949 3952 3933 4015 4059
+ 137 64
= 2049 4061
= 1 3939
refl 1239
law 4064
subst 4063 1239 433 838 4065
refl 437
law 4067
subst 4062 433 1239 4066 4068
subst 3945 3946 3933 4060 4069
subst 3944 437 3933 4070 838
+ 433 849
= 3941 4072
refl 3938
law 4074
subst 4073 1239 433 838 4075
subst 3942 435 3933 4071 4076
* 5 3950
+ 4078 137
= 1 3941
+ 137 4078
= 2755 2895
spec 15 137 838
spec 4082 4078 4083
= 3941 2755
= 3940 1
* 3950 5
* 4019 17
= 4088 1
* 5 725
* 17 4090
* 17 1075
* 122 4092
= 4093 1
* 998 725
= 1546 1569
spec 1429 17 1430
spec 4096 725 4097
* 69 725
* 536 1075
= 4100 3969
spec 854 5 855
refl 4099
law 4103
subst 4101 69 998 4102 4104
= 1 4100
= 702 1504
spec 1562 5 1563
spec 4107 725 4108
subst 4106 4099 4091 4109 4104
subst 4094 4099 4095 4105 4110
subst 4094 4095 4078 4098 4111
* 17 1241
* 1075 17
* 122 4114
= 4115 316
spec 3970 5 3971
refl 4113
law 4118
subst 4116 1241 4090 4117 4119
spec 4046 5 4047
subst 4089 4113 4091 4120 4121
subst 4089 4091 4078 4112 4122
= 3940 849
refl 3937
law 4125
subst 4124 1239 3950 3972 4126
subst 4086 4087 4078 4123 4127
subst 4085 3937 4078 4128 4075
subst 3942 4081 4079 4084 4129
subst 4080 3938 4079 4130 4075
= 3924 2755
= 3923 1
* 725 998
* 1075 749
= 4135 1
* 5 1239
* 17 3939
= 4138 70
refl 4137
law 4140
subst 4139 1239 3950 3972 4141
* 4090 17
* 4092 1
* 17 1939
= 4144 4145
spec 1429 725 1430
spec 4146 17 4147
* 1241 17
* 4114 122
= 4150 853
refl 4149
law 4152
subst 4151 1241 4090 4117 4153
= 1 4150
* 4114 1
* 1075 70
= 4156 4157
spec 3998 5 3999
spec 4158 17 4159
subst 4155 4149 4134 4160 4153
subst 4136 4149 4143 4154 4161
subst 4136 4143 4137 4148 4162
subst 4136 4137 4078 4142 4163
= 3923 1939
refl 3930
law 4166
subst 4165 69 998 4102 4167
subst 4133 4134 4078 4164 4168
refl 3931
law 4170
subst 4132 3930 4078 4169 4171
subst 3936 4081 4079 4084 4172
subst 3936 4079 3938 4131 4173
subst 3936 3938 3933 4077 4174
mp 3934 3935 4175
intro 4176
mp 3928 3929 4177
intro 4178
mp 3922 838 4179
intro 4180
gen 4181
mp 440 838 4182
intro 4183
dne 4184
mp 3913 838 4185
intro 4186
gen 4187
mp 443 838 4188
intro 4189
dne 4190
mp 3905 838 4191
intro 4192
gen 4193
mp 493 838 4194
intro 4195
dne 4196
intro 4197
intro 4198
gen 4199
gen 4200
gen 4201
gen 4202
mp 500 3897 4203
intro 4204
spec 2055 1 838
= 470 468
spec 2043 5 838
+ 137 1232
= 1 4209
refl 468
law 4211
subst 4210 468 470 838 4212
mp 4207 4208 4213
intro 4214
mp 2045 4206 4215
intro 4216
mp 2057 838 4217
intro 4218
gen 4219
mp 473 838 4220
intro 4221
dne 4222
mp 2048 838 4223
intro 4224
gen 4225
mp 476 838 4226
intro 4227
dne 4228
intro 4229
gen 4230
gen 4231
gen 4232
mp 490 4205 4233
intro 4234
= 3601 3898
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
= 3786 3906
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
+ 1075 2081
= 4250 3915
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
* 2567 5
+ 1097 4258
* 2567 1
+ 725 4260
= 4259 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
* 1097 143
+ 1075 4269
= 4270 3915
imp 4271 89
all 4272
imp 4273 89
spec 4266 145 838
* 1075 145
+ 725 4276
* 1075 25
+ 137 4278
= 4277 4279
spec 4272 25 838
= 4270 1
+ 725 3939
+ 4283 2060
* 1097 137
+ 1075 4285
* 1097 17
+ 4286 4287
= 4288 1
+ 433 4114
+ 4290 2060
+ 725 2572
+ 4292 4287
= 4293 1
+ 2061 4114
+ 725 4287
+ 4296 2572
= 4297 1
+ 3906 4114
+ 433 2081
+ 4300 2572
= 4301 1
+ 4092 137
+ 3969 4303
* 1097 145
+ 433 4305
= 1 4306
= 4306 1
+ 3969 4092
+ 137 4309
* 5 1097
* 122 1097
+ 4311 4312
+ 433 4313
= 4314 1
+ 137 4092
+ 3969 4316
+ 433 4312
+ 4311 4318
+ 4311 1
= 4319 4320
spec 4082 4092 4083
refl 4317
law 4323
subst 4321 4316 4303 4322 4324
+ 433 4320
+ 4311 2755
= 4326 4327
+ 725 8
+ 5 2760
= 4329 4330
all 4331
spec 34 137 838
spec 4332 3969 4333
spec 4328 4092 4334
subst 4315 4317 4304 4325 4335
= 4306 2755
= 4305 1
* 1075 42
+ 5 122
* 1097 4340
= 4341 1
+ 1939 4114
+ 2081 2572
= 4344 1
+ 3969 4114
+ 4311 2572
= 4347 4320
* 1 1097
= 2083 4349
spec 66 1075 838
spec 4350 17 4351
refl 4346
law 4353
subst 4348 4114 4092 4352 4354
+ 1 2572
= 4344 4356
spec 4350 1 4351
refl 4343
law 4359
subst 4357 1939 3969 4358 4360
subst 4345 4346 4309 4355 4361
* 1097 8
+ 2081 2083
= 4363 4364
* 2567 8
+ 4258 4260
= 4366 4367
all 4368
spec 74 1075 838
spec 4369 1 4370
spec 4365 17 4371
subst 4342 4343 4309 4362 4372
= 4305 2083
+ 1 122
= 123 4375
spec 15 17 838
spec 4376 1 4377
refl 4278
law 4379
subst 4374 25 42 4378 4380
subst 4338 4339 4309 4373 4381
refl 4279
law 4383
subst 4337 4278 4309 4382 4384
subst 4308 4310 4304 4336 4385
subst 4307 4279 4304 4386 4384
+ 3969 137
+ 4388 4092
+ 4311 433
+ 4390 4312
= 4391 1
+ 4390 1
= 4393 4327
* 17 2567
+ 4395 5
+ 4396 1
+ 4395 8
= 4397 4398
all 4399
spec 23 3969 838
spec 4400 137 4401
spec 4394 4092 4402
subst 4392 4317 4304 4325 4403
+ 4388 4114
+ 4390 2572
= 4406 4393
refl 4405
law 4408
subst 4407 4114 4092 4352 4409
= 4301 4356
= 4300 1
+ 137 3969
spec 4082 3969 4083
= 4300 2755
refl 3906
law 4416
subst 4415 1939 3969 4358 4417
subst 4412 4413 4388 4414 4418
refl 4299
law 4420
subst 4411 3906 4388 4419 4421
subst 4302 4405 4389 4410 4422
subst 4302 4389 4304 4404 4423
subst 4302 4304 4279 4387 4424
= 4297 4356
refl 4295
law 4427
subst 4426 2061 3906 838 4428
subst 4298 4299 4279 4425 4429
+ 4092 433
+ 3978 4431
= 1 4297
+ 3978 433
+ 4434 4092
* 17 1097
+ 4436 725
+ 4437 4312
= 4438 1
+ 433 4092
+ 3978 4440
+ 725 4312
+ 4436 4442
+ 4436 1
= 4443 4444
+ 1 725
= 2760 4446
spec 15 433 838
spec 4447 4092 4448
refl 4441
law 4450
subst 4445 4440 4431 4449 4451
+ 4437 1
+ 4436 2760
= 4453 4454
* 122 2567
+ 4456 5
+ 4457 1
+ 4456 8
= 4458 4459
all 4460
spec 23 3978 838
spec 4461 433 4462
spec 4455 4092 4463
subst 4439 4441 4432 4452 4464
+ 4434 4114
+ 4437 2572
= 4467 4453
refl 4466
law 4469
subst 4468 4114 4092 4352 4470
= 4296 1
+ 433 3978
spec 4447 3978 4448
= 4296 2760
spec 4350 5 4351
refl 2061
law 4477
subst 4475 2060 3978 4476 4478
subst 4472 4473 4434 4474 4479
subst 4426 2061 4434 4480 4428
subst 4298 4466 4435 4471 4481
subst 4298 4435 4432 4465 4482
subst 4433 4295 4432 4483 4428
+ 4431 3978
+ 4312 725
+ 4486 4436
= 4487 1
+ 4092 4434
+ 4312 4444
+ 4312 1
+ 4436 4491
= 4490 4492
* 137 2567
+ 4494 8
+ 4494 1
+ 5 4496
= 4495 4497
all 4498
spec 34 4092 838
spec 4499 3978 4500
spec 4493 433 4501
+ 4092 4473
+ 725 4436
+ 4312 4504
= 4505 4491
refl 4503
law 4507
subst 4506 4473 4434 4474 4508
+ 4486 1
+ 4312 2760
= 4510 4511
+ 4494 5
+ 4513 1
= 4514 4495
all 4515
spec 23 4092 838
spec 4516 433 4517
spec 4512 3978 4518
subst 4488 4503 4489 4509 4519
subst 4488 4489 4432 4502 4520
+ 4431 2060
+ 4486 4287
= 4523 4510
refl 4522
law 4525
subst 4524 2060 3978 4476 4526
+ 1 4287
= 4293 4528
= 4292 1
= 4292 2760
refl 4290
law 4532
subst 4531 4114 4092 4352 4533
subst 4530 4440 4431 4449 4534
refl 4291
law 4536
subst 4529 4290 4431 4535 4537
subst 4294 4522 4485 4527 4538
subst 4294 4485 4432 4521 4539
subst 4294 4432 4295 4484 4540
subst 4294 4295 4279 4430 4541
= 4288 4528
refl 4284
law 4544
subst 4543 4283 4290 838 4545
subst 4289 4291 4279 4542 4546
+ 4019 725
+ 3978 4548
= 1 4288
+ 4548 3978
* 137 1097
+ 4552 1075
+ 4553 4436
= 4554 1
+ 3978 725
+ 4019 4556
+ 4552 4444
+ 4552 1
+ 4436 4559
= 4558 4560
* 433 2567
+ 4562 8
+ 4562 1
+ 5 4564
= 4563 4565
all 4566
spec 34 4019 838
spec 4567 3978 4568
spec 4561 725 4569
+ 725 3978
+ 4019 4571
+ 1075 4436
+ 4552 4573
= 4574 4559
+ 1075 1
+ 1 1075
= 4576 4577
spec 15 725 838
spec 4578 3978 4579
refl 4572
law 4581
subst 4575 4571 4556 4580 4582
+ 4553 1
+ 4552 4576
= 4584 4585
+ 4562 5
+ 4587 1
= 4588 4563
all 4589
spec 23 4019 838
spec 4590 725 4591
spec 4586 3978 4592
subst 4555 4572 4557 4583 4593
subst 4555 4557 4549 4570 4594
+ 4548 2060
+ 4553 4287
= 4597 4584
refl 4596
law 4599
subst 4598 2060 3978 4476 4600
= 4286 1
+ 725 4019
spec 4578 4019 4579
= 4286 4576
spec 4350 122 4351
refl 4283
law 4607
subst 4605 3939 4019 4606 4608
subst 4602 4603 4548 4604 4609
subst 4543 4283 4548 4610 4545
subst 4289 4596 4551 4601 4611
subst 4289 4551 4549 4595 4612
subst 4550 4284 4549 4613 4545
+ 3978 4019
+ 725 4615
+ 4436 4552
+ 1075 4617
= 4618 1
+ 3978 4603
+ 1075 4552
+ 4436 4621
= 4622 4444
refl 4620
law 4624
subst 4623 4603 4548 4604 4625
+ 1075 4444
+ 4436 4576
= 4627 4628
+ 1097 8
+ 1097 1
+ 5 4631
= 4630 4632
all 4633
spec 34 725 838
spec 4634 3978 4635
spec 4629 4019 4636
subst 4619 4620 4549 4626 4637
= 4270 4576
= 4269 1
* 1075 4340
+ 17 137
* 1097 4642
= 4643 1
+ 2060 3939
+ 4287 4285
= 4646 1
+ 3978 3939
+ 4436 4285
= 4649 4444
refl 4648
law 4651
subst 4650 3939 4019 4606 4652
+ 1 4285
= 4646 4654
refl 4645
law 4656
subst 4655 2060 3978 4476 4657
subst 4647 4648 4615 4653 4658
* 1097 25
+ 4287 2083
= 4660 4661
spec 4369 5 4370
spec 4662 122 4663
subst 4644 4645 4615 4659 4664
= 4269 2083
spec 3958 5 3959
refl 4276
law 4668
subst 4666 145 4340 4667 4669
subst 4640 4641 4615 4665 4670
refl 4277
law 4672
subst 4639 4276 4615 4671 4673
subst 4282 4616 4549 4638 4674
subst 4282 4549 4284 4614 4675
subst 4282 4284 4279 4547 4676
mp 4280 4281 4677
intro 4678
mp 4274 4275 4679
intro 4680
mp 4268 838 4681
intro 4682
gen 4683
mp 3909 838 4684
intro 4685
dne 4686
mp 4257 838 4687
intro 4688
gen 4689
mp 3912 838 4690
intro 4691
dne 4692
mp 4249 838 4693
intro 4694
gen 4695
mp 440 838 4696
intro 4697
dne 4698
mp 4242 838 4699
intro 4700
gen 4701
mp 443 838 4702
intro 4703
dne 4704
intro 4705
intro 4706
gen 4707
gen 4708
gen 4709
gen 4710
mp 466 4235 4711
intro 4712
+ 122 156
= 469 4714
imp 4715 89
all 4716
imp 4717 89
= 469 156
imp 4719 89
all 4720
imp 4721 89
+ 137 5
= 436 4723
imp 4724 89
all 4725
imp 4726 89
= 436 137
imp 4728 89
all 4729
imp 4730 89
imp 4727 4731
imp 1175 4732
= 1896 5
imp 4734 89
all 4735
imp 4736 89
= 1896 18
imp 4738 89
all 4739
imp 4740 89
= 1896 17
imp 4742 89
all 4743
imp 4744 89
imp 4741 4745
imp 4737 4746
all 4747
spec 415 122 838
spec 4748 17 4749
spec 4733 158 4750
= 158 158
spec 4720 5 838
refl 158
law 4754
mp 4752 4753 4755
intro 4756
mp 4722 4751 4757
= 316 417
spec 4716 1 838
= 467 1
= 1 4714
refl 417
law 4763
subst 4762 417 418 838 4764
+ 0 467
= 1 4766
= 4766 1
+ 0 853
spec 3 853 838
= 4766 2
refl 418
law 4772
subst 4771 316 853 1533 4773
subst 4768 4769 853 4770 4774
subst 4767 418 853 4775 4773
subst 4761 853 418 4776 1533
subst 4761 418 417 4765 4777
mp 4759 4760 4778
intro 4779
mp 4718 4758 4780
mp 494 838 4781
intro 4782
gen 4783
mp 421 838 4784
intro 4785
dne 4786
mp 398 838 4787
intro 4788
gen 4789
mp 424 838 4790
intro 4791
dne 4792
intro 4793
gen 4794
gen 4795
mp 432 4713 4796
intro 4797
+ 5 17
= 316 4799
imp 4800 89
all 4801
imp 4802 89
= 469 18
imp 4804 89
all 4805
imp 4806 89
imp 4807 821
imp 1605 4808
= 436 18
imp 4810 89
all 4811
imp 4812 89
imp 4813 1175
imp 1171 4814
all 4815
spec 410 17 838
spec 4816 1 4817
spec 4809 5 4818
mp 406 4819 838
spec 2353 1 2354
subst 821 8 13 4821 838
mp 4803 4820 4822
intro 4823
intro 4824
gen 4825
gen 4826
gen 4827
mp 416 4798 4828
intro 4829
+ 122 17
= 469 4831
imp 4832 89
all 4833
+ 137 122
+ 4835 1
= 4836 137
imp 4837 89
all 4838
imp 4839 89
spec 102 137 838
subst 4737 0 17 3483 4841
intro 4842
= 123 0
imp 4844 89
all 4845
imp 4846 89
spec 244 17 838
+ 122 137
+ 4849 1
+ 0 137
= 4850 4851
imp 4852 89
all 4853
imp 4854 89
+ 4723 1
+ 0 5
= 4856 4857
imp 4858 89
all 4859
imp 4860 89
= 138 0
imp 4862 89
all 4863
imp 4864 89
imp 4861 4865
+ 433 5
+ 4867 1
= 4868 18
imp 4869 89
all 4870
imp 4871 89
= 2755 17
imp 4873 89
all 4874
imp 4875 89
imp 4872 4876
all 4877
spec 176 17 838
spec 4878 0 4879
spec 4866 122 4880
= 4836 4851
imp 4882 89
all 4883
imp 4884 89
= 4850 4835
imp 4886 89
all 4887
imp 4888 89
+ 137 433
+ 4890 1
+ 433 137
= 4891 4892
imp 4893 89
all 4894
imp 4895 89
+ 4892 1
= 4897 5
imp 4898 89
all 4899
imp 4900 89
= 4891 5
imp 4902 89
all 4903
imp 4904 89
imp 4901 4905
imp 4896 4906
+ 0 122
+ 433 725
+ 4909 1
= 4910 17
imp 4911 89
all 4912
imp 4913 89
= 4910 5
imp 4915 89
all 4916
imp 4917 89
imp 118 4918
imp 4914 4919
all 4920
+ 17 122
spec 135 4922 838
spec 4921 4831 4923
spec 4907 4908 4924
= 4922 4831
= 4849 1
imp 4927 4905
spec 120 4922 838
spec 4928 4831 4929
= 1 4835
spec 3958 17 3959
refl 4831
law 4933
subst 4931 4831 4922 4932 4934
mp 4926 4930 4935
mp 4889 4925 4936
= 138 4851
imp 4938 89
all 4939
imp 4940 89
= 4897 433
imp 4942 89
all 4943
imp 4944 89
= 2755 5
imp 4946 89
all 4947
imp 4948 89
imp 4949 4901
imp 4945 4950
+ 725 433
+ 4952 1
= 4953 17
imp 4954 89
all 4955
imp 4956 89
= 4953 5
imp 4958 89
all 4959
imp 4960 89
imp 118 4961
imp 4957 4962
all 4963
spec 135 4831 838
spec 4964 122 4965
spec 4951 4908 4966
mp 4840 4967 838
= 122 4908
= 137 1
imp 4970 4949
spec 120 122 838
spec 4971 4908 4972
= 1 4851
spec 3 122 838
refl 4908
law 4976
subst 4974 4908 122 4975 4977
mp 4969 4973 4978
mp 4941 4968 4979
mp 4885 4937 4980
mp 4855 4881 4981
mp 4847 4848 4982
mp 309 4843 4983
intro 4984
= 2505 137
imp 4986 89
all 4987
imp 4988 89
= 4836 434
imp 4990 89
all 4991
imp 4992 89
= 4897 1239
imp 4994 89
all 4995
imp 4996 89
+ 1239 1
= 4998 5
imp 4999 89
all 5000
imp 5001 89
imp 5002 4901
imp 4997 5003
spec 4964 469 4965
spec 5004 122 5005
= 4831 469
= 4835 1
imp 5008 4901
spec 120 4831 838
spec 5009 469 5010
= 1 434
refl 469
law 5013
subst 5012 469 4831 838 5014
mp 5007 5011 5015
mp 4993 5006 5016
= 2281 137
imp 5018 89
all 5019
imp 5020 89
= 2505 1232
imp 5022 89
all 5023
imp 5024 89
* 725 122
= 4998 5026
imp 5027 89
all 5028
imp 5029 89
+ 5026 1
= 5031 5
imp 5032 89
all 5033
imp 5034 89
imp 5035 5002
imp 5030 5036
+ 3939 1
= 5038 17
imp 5039 89
all 5040
imp 5041 89
= 5038 5
imp 5043 89
all 5044
imp 5045 89
imp 118 5046
imp 5042 5047
all 5048
spec 135 469 838
spec 5049 467 5050
spec 5037 122 5051
= 2755 433
imp 5053 89
all 5054
imp 5055 89
= 2760 725
imp 5057 89
all 5058
imp 5059 89
= 4998 1241
imp 5061 89
all 5062
imp 5063 89
imp 118 5064
imp 5060 5065
= 4576 1075
imp 5067 89
all 5068
imp 5069 89
+ 4114 1
= 5071 2060
imp 5072 89
all 5073
imp 5074 89
imp 118 5075
imp 5070 5076
all 5077
= 4631 122
imp 5079 89
all 5080
imp 5081 89
+ 4287 1
= 5083 158
imp 5084 89
all 5085
imp 5086 89
imp 118 5087
imp 5082 5088
all 5089
all 5090
spec 167 137 838
spec 5091 137 5092
spec 5078 1 5093
spec 5066 5 5094
spec 107 137 838
mp 5056 5095 5096
mp 214 5097 3346
mp 5025 5052 5098
= 467 122
= 1232 1
imp 5101 5035
spec 120 467 838
spec 5102 122 5103
mp 5100 5104 838
mp 5021 5099 5105
mp 4989 5017 5106
mp 4840 4985 5107
mp 1609 838 5108
intro 5109
= 1896 137
imp 5111 89
all 5112
imp 5113 89
spec 5112 1 838
= 2041 4835
+ 1 1241
= 5117 2892
= 1241 137
imp 5118 5119
+ 1 4114
= 5121 13
= 4114 5
imp 5122 5123
all 5124
spec 46 436 838
spec 5125 122 5126
spec 5120 137 5127
= 3601 1
+ 1232 436
+ 5026 1241
= 5131 1
* 433 25
* 725 145
= 5134 1
= 5134 1896
refl 5133
law 5137
subst 5136 25 5 838 5138
subst 5135 434 4835 838 5139
= 1 5134
* 725 123
+ 5026 1896
= 5142 5143
* 1075 8
+ 2060 1939
= 5145 5146
all 5147
spec 74 433 838
spec 5148 17 5149
spec 5144 1 5150
subst 5141 5133 5130 5151 5138
subst 5132 5133 4835 5140 5152
= 3601 5117
= 1 5026
refl 1232
law 5156
subst 5155 1232 137 838 5157
refl 2041
law 5159
subst 5154 137 1232 5158 5160
subst 5129 5130 4835 5153 5161
mp 5116 5128 5162
mp 1606 5115 5163
intro 5164
mp 5114 838 5165
intro 5166
gen 5167
mp 117 838 5168
intro 5169
dne 5170
mp 1609 838 5171
intro 5172
mp 210 5110 5173
intro 5174
dne 5175
mp 1609 838 5176
intro 5177
gen 5178
mp 4834 838 5179
intro 5180
dne 5181
mp 1605 838 5182
intro 5183
gen 5184
mp 397 838 5185
intro 5186
dne 5187
intro 5188
intro 5189
gen 5190
gen 5191
gen 5192
mp 411 4830 5193
intro 5194
mp 378 838 838
intro 5196
intro 5197
mp 380 838 5198
intro 5199
dne 5200
mp 249 838 838
intro 5202
intro 5203
mp 377 5201 5204
intro 5205
dne 5206
mp 249 838 5207
mp 380 838 3652
intro 5209
dne 5210
mp 368 838 5211
imp 372 368
imp 507 5213
= 70 122
imp 5215 89
all 5216
imp 5217 89
all 5214
imp 5219 89
imp 5218 5220
imp 5221 89
imp 5222 89
imp 972 5223
mp 5222 838 838
intro 5225
intro 5226
mp 5224 838 5227
intro 5228
dne 5229
mp 5219 838 838
intro 5231
intro 5232
mp 5221 5230 5233
intro 5234
dne 5235
spec 5214 1 5236
mp 372 5237 838
mp 368 5238 838
intro 5239
intro 5240
gen 5241
mp 384 5212 5242
intro 5243
mp 387 5208 5244
intro 5245
intro 5246
gen 5247
gen 5248
gen 5249
mp 394 5195 5250
intro 5251
+ 17 51
+ 5253 1
+ 5 51
= 5254 5255
imp 5256 89
all 5257
imp 5258 89
= 4856 18
imp 5260 89
all 5261
imp 5262 89
= 138 17
imp 5264 89
all 5265
imp 5266 89
imp 5263 5267
all 5268
spec 176 5 838
spec 5269 1 5270
spec 174 51 5271
= 179 5255
imp 5273 89
all 5274
imp 5275 89
= 5254 178
imp 5277 89
all 5278
imp 5279 89
+ 122 51
+ 5281 1
= 5282 272
imp 5283 89
all 5284
imp 5285 89
= 5282 5
imp 5287 89
all 5288
imp 5289 89
imp 1801 5290
imp 5286 5291
+ 1 51
+ 137 51
+ 5294 1
= 5295 17
imp 5296 89
all 5297
imp 5298 89
= 5295 5
imp 5300 89
all 5301
imp 5302 89
imp 118 5303
imp 5299 5304
all 5305
spec 135 5255 838
spec 5306 6 5307
spec 5292 5293 5308
= 5255 6
= 5253 1
imp 5311 5290
spec 120 5255 838
spec 5312 6 5313
+ 51 5
= 1 178
= 178 1
spec 2353 51 2354
= 1 5253
s 3874
+ 17 0
s 5321
= 5322 203
refl 5320
law 5324
subst 5323 3874 5 3876 5325
addS 5 0
law 5327
subst 5311 5320 6 5326 5328
refl 5255
law 5330
subst 5319 5255 6 5329 5331
subst 5317 5255 5315 5318 5332
refl 6
law 5334
subst 5316 6 5315 5333 5335
subst 5311 5315 6 5336 5318
mp 5310 5314 5337
mp 5280 5309 5338
= 7 5255
imp 5340 89
all 5341
imp 5342 89
imp 196 1801
imp 2777 5344
= 568 17
imp 5346 89
all 5347
imp 5348 89
imp 118 2710
imp 5349 5350
all 5351
spec 135 6 838
spec 5352 203 5353
spec 5345 5293 5354
mp 183 5355 838
= 203 5293
= 6 1
imp 5358 196
spec 120 203 838
spec 5359 5293 5360
= 1 5255
spec 15 1 838
spec 14 51 5363
refl 5293
law 5365
subst 5362 5293 260 5364 5366
= 5255 1
+ 1 0
s 5369
= 5320 203
add0 1
law 5372
refl 5370
law 5374
subst 5371 5369 1 5373 5375
addS 1 0
law 5377
subst 5368 5370 203 5376 5378
subst 5362 5293 203 5379 5366
subst 5358 5293 260 5364 5380
subst 5358 260 5293 5367 5381
mp 5357 5361 5382
mp 5343 5356 5383
mp 5276 5339 5384
mp 5259 5272 5385
intro 5386
gen 5387
gen 5388
mp 364 5252 5389
intro 5390
imp 328 89
all 5392
imp 5393 89
imp 2273 89
all 5395
imp 5396 89
spec 5395 1 838
imp 541 2273
imp 608 2305
all 5400
imp 2401 2332
all 5402
all 5403
spec 332 122 838
spec 5404 17 5405
spec 5401 5 5406
spec 5399 1 5407
mp 299 5408 838
mp 328 5398 5409
intro 5410
mp 5397 838 5411
intro 5412
gen 5413
mp 301 838 5414
intro 5415
dne 5416
mp 5394 838 5417
intro 5418
gen 5419
mp 304 3383 5420
intro 5421
dne 5422
mp 359 838 5423
intro 5424
= 5 5
imp 201 5426
+ 59 17
= 5428 17
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 196 5433
imp 5434 89
imp 264 5435
imp 5436 89
imp 5427 5437
imp 5438 89
spec 357 5 838
intro 1354
mp 5427 838 5441
mp 5436 5442 3450
intro 5443
mp 5439 5440 5444
intro 5445
mp 359 838 5446
intro 5447
mp 202 5425 5448
intro 5449
dne 5450
gen 5451
gen 5452
mp 361 5391 5453
intro 5454
mp 311 838 3487
mp 294 838 3478
spec 319 5 838
mp 298 838 2416
intro 5459
dne 5460
mp 296 5458 5461
intro 5462
mp 321 5457 5463
intro 5464
intro 5465
mp 325 5456 5466
intro 5467
intro 5468
gen 5469
gen 5470
gen 5471
gen 5472
mp 333 5455 5473
intro 5474
spec 265 1 838
mp 264 5476 838
imp 2176 89
all 5478
imp 5479 89
imp 2189 89
all 5481
imp 5482 89
subst 335 5 203 838 1354
= 7 178
imp 5485 89
all 5486
imp 5487 89
+ 2793 5
= 5489 137
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
all 5497
spec 289 1 838
spec 288 17 5499
+ 2805 1
= 5501 433
imp 5502 89
imp 1781 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
= 7 569
imp 5512 89
all 5513
imp 5514 89
+ 574 1
= 5516 725
imp 5517 89
imp 5515 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
spec 5524 1 838
= 179 272
imp 5528 89
all 5529
imp 5530 89
imp 5531 5491
imp 5532 89
spec 5506 5 838
mp 5531 838 838
mp 5490 5535 838
intro 5536
mp 5533 5534 5537
intro 5538
mp 5508 5527 5539
intro 5540
mp 5526 838 5541
intro 5542
gen 5543
mp 5492 838 5544
intro 5545
dne 5546
intro 5547
mp 5493 838 838
intro 5549
intro 5550
mp 5495 838 5551
intro 5552
dne 5553
mp 5493 5548 5554
intro 5555
mp 5488 838 838
intro 5557
intro 5558
mp 5495 838 5559
intro 5560
dne 5561
mp 5488 5556 5562
intro 5563
mp 5496 5564 838
mp 5511 838 5565
intro 5566
gen 5567
mp 5498 5500 5568
intro 5569
dne 5570
subst 5483 203 5 5484 5571
mp 5480 838 5572
intro 5573
gen 5574
mp 206 5477 5575
intro 5576
dne 5577
intro 5578
gen 5579
gen 5580
mp 308 5475 5581
intro 5582
= 278 178
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 276 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 288 5593
all 5594
= 5489 0
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5488 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
ind 288
+ 58 0
= 5607 0
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 270 5612
imp 5613 89
spec 5603 0 838
spec 270 1 838
mp 270 838 5616
* 203 0
+ 5618 0
= 5619 0
spec 5609 0 838
* 6 0
+ 5622 0
= 5623 1
mul0 203
law 5625
add0 5618
law 5627
subst 5624 5618 0 5626 5628
mp 5620 5621 5629
intro 5630
mp 5611 5617 5631
intro 5632
mp 5614 5615 5633
intro 5634
mp 5605 5606 5635
+ 577 5
= 5637 272
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 1781 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
mp 282 838 838
intro 5648
intro 5649
mp 284 838 5650
intro 5651
dne 5652
* 569 1
+ 5654 5
= 5655 567
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5515 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
= 6 272
imp 5666 89
s 178
+ 5668 1
= 5669 567
imp 5670 89
all 5671
imp 5672 89
+ 577 178
= 5674 272
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
spec 5663 6 838
= 179 567
imp 5683 89
all 5684
imp 5685 89
imp 5317 89
s 272
+ 5688 1
= 5689 5
imp 5690 89
all 5691
imp 5692 89
imp 5687 5693
imp 1801 5694
spec 220 6 838
spec 5695 272 5696
mp 5686 5697 838
mp 5667 5698 838
mp 5673 838 5699
+ 277 6
= 5701 178
spec 5676 1 838
+ 574 178
= 5704 1
s 278
+ 574 17
s 5707
= 5708 203
refl 5706
law 5710
subst 5709 278 17 838 5711
addS 277 5
law 5713
subst 5705 5706 178 5712 5714
mp 5702 5703 5715
intro 5716
mp 5678 5700 5717
intro 5718
mp 5681 5682 5719
intro 5720
mp 5665 838 5721
intro 5722
+ 577 0
= 5724 272
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 2706 5729
imp 5730 89
spec 5663 0 838
spec 270 122 838
mp 2706 838 5733
* 272 203
+ 5735 0
= 5736 178
spec 5726 203 838
+ 3225 0
= 5739 1
+ 277 272
= 3068 1
+ 64 1
+ 64 178
= 5743 5744
= 1 567
subst 5316 6 272 838 5335
refl 272
law 5748
subst 5746 272 6 5747 5749
+ 58 6
refl 5751
law 5752
subst 5745 6 272 5750 5753
subst 5742 5701 178 5715 5754
mulS 272 1
law 5756
add0 5735
law 5758
subst 5740 5735 5741 5757 5759
subst 5740 5741 178 5755 5760
mp 5737 5738 5761
intro 5762
mp 5728 5734 5763
intro 5764
mp 5731 5732 5765
intro 5766
mp 5665 838 5767
intro 5768
mp 5667 5723 5769
intro 5770
dne 5771
mp 5665 838 5772
intro 5773
gen 5774
mp 281 5653 5775
intro 5776
dne 5777
intro 5778
mp 276 838 838
intro 5780
intro 5781
mp 284 838 5782
intro 5783
dne 5784
mp 276 5779 5785
mp 5647 838 5786
intro 5787
gen 5788
mp 287 838 5789
intro 5790
dne 5791
intro 5792
gen 5793
mp 5595 5636 5794
gen 5795
mp 290 5583 5796
intro 5797
gen 3474
mp 271 5798 5799
intro 5800
spec 208 1 838
mp 202 5802 3448
intro 5803
gen 5804
mp 266 5801 5805
intro 5806
mp 102 838 1361
spec 92 1 838
mp 92 838 5809
intro 838
intro 5811
gen 5812
mp 252 5810 5813
intro 5814
mp 255 5808 5815
intro 5816
gen 5817
mp 259 5807 5818
intro 5819
spec 224 1 838
spec 223 0 5821
mp 243 5822 838
mp 112 5823 3377
intro 5824
gen 5825
mp 245 5820 5826
intro 5827
imp 127 89
= 231 230
= 123 137
imp 5831 89
all 5832
imp 5833 89
= 230 1388
imp 5835 1857
imp 5834 5836
= 1388 231
imp 5838 609
imp 5267 5839
all 5840
spec 236 5 838
spec 5841 17 5842
spec 5837 1 5843
imp 1791 89
imp 5845 1764
spec 216 17 838
spec 5846 5 5847
mp 5829 5848 838
mp 687 5844 5849
* 122 6
= 1 5851
refl 230
law 5853
subst 5852 230 231 838 5854
mp 5830 5850 5855
subst 335 5 17 5856 1354
mp 37 838 5857
intro 5858
= 1388 230
= 122 17
imp 5860 5861
imp 142 5862
* 137 203
= 5864 231
imp 5865 2510
imp 4876 5866
all 5867
spec 236 17 838
spec 5868 5 5869
spec 5863 1 5870
mp 127 5871 838
mp 232 5872 838
mp 37 838 5873
intro 5874
mp 5829 5859 5875
intro 5876
dne 5877
intro 5878
gen 5879
gen 5880
gen 5881
mp 240 5828 5882
intro 5883
* 1 6
= 5885 0
= 137 138
+ 137 0
= 1 5888
refl 2220
law 5890
subst 5889 2220 122 2222 5891
subst 5887 0 1 3446 5892
subst 4970 123 17 838 5893
intro 5894
= 5743 0
+ 998 1
= 5897 0
imp 5898 201
spec 228 64 838
spec 5899 1 5900
+ 998 5
= 5902 1
* 5 178
= 1 5904
mulS 1 5
law 5906
refl 5885
law 5908
subst 5905 5885 5743 5907 5909
subst 5903 5885 0 838 5910
mp 5896 5901 5911
mp 201 5895 5912
intro 5913
+ 5851 5885
+ 5851 0
= 5915 5916
+ 1 5904
= 5918 5369
= 5904 0
imp 5919 5920
* 17 272
+ 1 5922
= 5923 13
= 5922 5
imp 5924 5925
all 5926
spec 46 5885 838
spec 5927 0 5928
spec 5921 5851 5929
* 137 178
+ 5931 5904
= 5932 1
* 123 6
* 4723 178
= 5935 1
* 17 6
* 122 178
= 5938 1
+ 5931 0
= 1 5940
add0 5851
law 5942
refl 5916
law 5944
subst 5941 5916 5851 5943 5945
= 1 5931
refl 5851
law 5948
subst 5947 5851 5937 838 5949
subst 5939 5851 5916 5946 5950
* 1 178
= 5935 5952
refl 5934
law 5954
subst 5953 123 17 838 5955
subst 5936 5937 5916 5951 5956
+ 813 122
+ 64 5958
+ 1 5959
= 1 5935
* 4375 5315
+ 5 137
+ 51 17
* 5963 5964
= 5965 1
+ 1 64
+ 5967 5958
+ 5 998
+ 5969 1
+ 5 5897
= 5970 5971
spec 23 1 838
spec 22 64 5973
spec 5972 5958 5974
* 1 5315
* 122 5315
+ 5976 5977
* 5 5964
* 137 5964
+ 5979 5980
= 5981 1
+ 5967 5977
+ 5969 5980
= 5984 5970
= 5980 1
+ 122 813
spec 3958 813 3959
* 122 51
+ 5989 158
+ 904 156
= 5991 1
+ 122 158
+ 137 156
= 5994 138
refl 5993
law 5996
subst 5995 158 813 1438 5997
+ 1 156
= 5991 5999
spec 53 122 838
refl 5990
law 6002
subst 6000 5989 122 6001 6003
subst 5992 5993 5987 5998 6004
* 137 260
+ 904 469
= 6006 6007
* 433 8
+ 434 436
= 6009 6010
all 6011
spec 74 122 838
spec 6012 51 6013
spec 6008 5 6014
subst 5986 5990 5987 6005 6015
subst 5986 5987 5958 5988 6016
refl 5983
law 6018
subst 5985 5977 5958 6017 6019
+ 1 5980
= 5981 6021
= 5979 1
+ 52 64
* 5 51
+ 6025 998
+ 1 998
= 6026 6027
spec 53 1 838
refl 6024
law 6030
subst 6028 52 1 6029 6031
* 5 260
+ 6025 59
= 6033 6034
spec 74 1 838
spec 73 51 6036
spec 6035 5 6037
subst 6023 6024 5967 6032 6038
refl 5978
law 6040
subst 6022 5976 5967 6039 6041
subst 5982 5983 5968 6020 6042
* 5963 1
+ 59 469
= 6044 6045
spec 80 1 838
spec 79 122 6047
spec 6046 5315 6048
subst 5966 5978 5968 6043 6049
subst 5966 5968 5960 5975 6050
* 4375 6
* 5963 178
= 6053 6044
refl 6052
law 6055
subst 6054 6 5315 5333 6056
spec 3958 1 3959
subst 5953 123 4375 6058 5955
subst 5936 6052 5962 6057 6059
subst 5936 5962 5960 6051 6060
subst 5961 5934 5960 6061 5955
+ 5958 5967
+ 744 137
+ 6064 5969
= 6065 1
+ 64 122
+ 1 6067
+ 813 6068
+ 998 137
+ 5 6070
+ 744 6071
= 6072 1
+ 813 6067
+ 1 6074
+ 744 6070
+ 5 6076
= 6077 8
+ 744 5897
+ 744 1
+ 998 6080
= 6079 6081
+ 1070 8
+ 1070 1
+ 5 6084
= 6083 6085
all 6086
spec 34 813 838
spec 6087 64 6088
spec 6082 122 6089
refl 6075
law 6091
subst 6078 6074 5959 6090 6092
+ 744 8
+ 5 6080
= 6094 6095
spec 6087 1 6088
spec 6096 6067 6097
subst 6073 6075 5960 6093 6098
+ 122 5967
+ 813 6100
+ 137 5969
+ 744 6102
= 6103 6080
= 6102 1
+ 122 64
+ 1 6106
+ 137 998
+ 5 6108
= 6109 8
spec 3958 64 3959
refl 6107
law 6112
subst 6110 6106 6067 6111 6113
+ 137 8
+ 5 138
= 6115 6116
+ 433 8
+ 5 2755
= 6118 6119
all 6120
spec 34 122 838
spec 6121 1 6122
spec 6117 64 6123
subst 6105 6107 6068 6114 6124
refl 6101
law 6126
subst 6104 6100 6068 6125 6127
+ 6064 1
+ 744 138
= 6129 6130
+ 1070 5
+ 6132 1
= 6133 6083
all 6134
spec 23 813 838
spec 6135 122 6136
spec 6131 5967 6137
subst 6066 6101 6069 6128 6138
subst 6066 6069 5960 6099 6139
+ 5958 5885
+ 6064 5904
= 6142 6129
= 5904 1
= 5904 59
subst 6145 6 5315 5333 5909
subst 6144 5976 5967 6039 6146
refl 6141
law 6148
subst 6143 5885 5967 6147 6149
= 5932 5918
= 5931 1
= 5931 469
subst 6153 6 5315 5333 5949
subst 6152 5977 5958 6017 6154
refl 5915
law 6156
subst 6151 5851 5958 6155 6157
subst 5933 6141 6063 6150 6158
subst 5933 6063 5960 6140 6159
subst 5933 5960 5934 6062 6160
subst 5933 5934 5916 5957 6161
mp 5917 5930 6162
mp 5886 5914 6163
mp 5861 838 6164
intro 6165
gen 6166
mp 126 838 6167
intro 6168
dne 6169
intro 6170
intro 6171
gen 6172
gen 6173
gen 6174
mp 237 5884 6175
intro 6176
+ 5 203
= 6178 0
= 203 0
imp 6179 6180
imp 227 6181
all 6182
= 5369 0
imp 6184 3424
ind 227
mp 6185 6186 3440
= 9 0
nz 8
law 6189
s 18
= 6191 1
+ 17 6
= 1 6193
addS 5 1
law 6195
refl 6178
law 6197
subst 6194 6178 9 6196 6198
subst 6192 6178 0 838 6199
mp 6188 6190 6200
intro 6201
dne 6202
intro 6203
intro 6204
gen 6205
mp 6183 6187 6206
gen 6207
mp 229 6177 6208
intro 6209
= 179 17
imp 6211 89
all 6212
imp 6213 89
spec 191 5 838
spec 5352 1 5353
spec 1803 5 6216
imp 611 1801
imp 131 6218
spec 220 5 838
spec 6219 1 6220
mp 118 6221 838
mp 197 6222 838
mp 196 6217 6223
mp 214 6224 838
mp 6214 6215 6225
intro 6226
dne 6227
intro 6228
intro 6229
gen 6230
gen 6231
mp 225 6210 6232
intro 6233
mp 202 5802 838
= 568 122
imp 6236 89
all 6237
imp 6238 89
spec 6237 1 838
+ 567 5
= 6241 1
= 1 143
refl 145
law 6244
subst 6243 145 17 838 6245
subst 310 17 145 6246 3482
= 6241 138
+ 51 4375
+ 122 203
+ 137 6
= 1 6251
= 6251 1
+ 122 260
+ 137 5315
= 6255 1
+ 51 123
+ 51 4723
= 6258 260
refl 6257
law 6260
subst 6259 123 4375 6058 6261
+ 137 260
+ 51 138
= 6263 6264
spec 6121 51 6122
spec 6265 1 6266
subst 6256 6257 6249 6262 6267
= 6251 138
refl 6250
law 6270
subst 6269 203 260 5381 6271
subst 6253 6254 6249 6268 6272
subst 6252 6250 6249 6273 6271
+ 51 122
+ 6275 1
+ 51 137
+ 6277 5
= 6278 1
+ 6277 1
= 6280 6264
+ 5315 1
+ 51 8
= 6282 6283
all 6284
spec 23 51 838
spec 6285 122 6286
spec 6281 1 6287
subst 6279 6257 6249 6262 6288
= 6241 13
= 567 1
spec 3958 51 3959
= 1 5294
= 5294 1
s 2220
s 5888
= 6296 203
refl 6295
law 6298
subst 6297 2220 122 2222 6299
addS 122 0
law 6301
subst 6294 6295 272 6300 6302
refl 5281
law 6304
subst 6293 5281 272 6303 6305
subst 6291 5281 6275 6292 6306
refl 589
law 6308
subst 6290 272 6275 6307 6309
subst 6242 6276 6249 6289 6310
subst 6242 6249 6250 6274 6311
subst 6248 203 5 5484 6312
subst 6242 145 17 6247 6313
mp 1794 6240 6314
intro 6315
mp 6239 838 6316
intro 6317
gen 6318
mp 206 6235 6319
intro 6320
dne 6321
mp 1797 838 6322
intro 6323
= 122 123
= 1 2220
add0 17
law 6327
refl 5321
law 6329
subst 6326 5321 17 6328 6330
subst 6325 0 1 3446 6331
subst 2484 25 5 838 6332
mp 37 838 6333
intro 6334
dne 6335
mp 1797 838 6336
intro 6337
mp 202 6324 6338
intro 6339
dne 6340
mp 1797 838 6341
intro 6342
gen 6343
mp 117 838 6344
intro 6345
dne 6346
intro 6347
intro 6348
gen 6349
gen 6350
mp 221 6234 6351
intro 6352
imp 196 89
= 8 178
imp 6355 89
all 6356
imp 6357 89
imp 6354 6358
all 6359
imp 216 6360
all 6361
imp 112 89
imp 6363 243
all 6364
ind 216
mp 112 838 3377
intro 6367
dne 6368
intro 6369
gen 6370
mp 6365 6366 6371
= 8 567
imp 6373 89
all 6374
imp 6375 89
spec 185 1 838
spec 184 17 6377
spec 5846 1 838
imp 1791 2738
spec 185 17 838
spec 6380 1 6381
mp 131 6382 838
subst 2710 203 5 5484 6383
mp 1797 838 6384
intro 6385
mp 3338 6379 6386
mp 3342 6378 6387
subst 6376 203 5 5484 6388
mp 1692 838 6389
intro 6390
gen 6391
mp 206 6235 6392
intro 6393
dne 6394
mp 6358 838 6395
intro 6396
= 8 272
imp 6398 89
all 6399
imp 6400 89
spec 112 6 838
subst 6401 0 1 3446 6402
mp 6358 838 6403
intro 6404
mp 202 6397 6405
intro 6406
dne 6407
intro 6408
gen 6409
intro 6410
gen 6411
mp 6362 6372 6412
mp 217 6353 6413
intro 6414
imp 6180 89
= 6 203
imp 6417 89
all 6418
imp 6419 89
imp 6416 6420
imp 208 6421
all 6422
imp 3424 89
= 0 203
imp 6425 89
all 6426
imp 6427 89
imp 6424 6428
ind 208
mp 3424 838 1829
intro 6431
dne 6432
intro 6433
mp 6429 6430 6434
= 203 203
spec 6418 1 838
refl 203
law 6438
mp 6436 6437 6439
intro 6440
intro 6441
intro 6442
gen 6443
mp 6423 6435 6444
mp 209 6415 6445
intro 6446
mp 196 6217 838
spec 120 1 838
spec 119 5 6449
subst 335 5 1 838 1354
mp 1739 6450 6451
mp 214 6448 6452
mp 6214 6215 6453
intro 6454
intro 6455
gen 6456
gen 6457
mp 200 6447 6458
intro 6459
nz 1
law 6461
= 6178 3874
+ 1 6
= 6464 5369
= 6 0
imp 6465 6466
+ 1 178
= 6468 13
= 178 5
imp 6469 6470
all 6471
spec 46 203 838
spec 6472 0 6473
spec 6467 5 6474
= 6193 1
+ 178 5
= 6477 1
= 1 5321
refl 3874
law 6480
subst 6479 3874 5 3876 6481
subst 6478 5 3874 6482 838
+ 51 13
= 1 6477
+ 5964 5
= 6486 1
+ 51 18
= 6488 260
refl 6283
law 6490
subst 6489 8 13 4821 6491
+ 5964 1
+ 51 25
= 6493 6494
spec 6285 5 6286
spec 6495 1 6496
subst 6487 6283 6484 6492 6497
= 6477 13
refl 7
law 6500
subst 6499 6 5315 5333 6501
subst 6478 6282 6484 6498 6502
subst 6485 7 6484 6503 6501
+ 5 260
+ 17 5315
= 6506 1
+ 17 260
= 6508 6494
+ 122 8
+ 5 123
= 6510 6511
all 6512
spec 34 5 838
spec 6513 51 6514
spec 6509 1 6515
subst 6507 6283 6484 6492 6516
= 6193 25
subst 6518 203 260 5381 6198
subst 6476 6505 6484 6517 6519
subst 6476 6484 7 6504 6520
subst 6476 7 3874 6483 6521
mp 6463 6475 6522
mp 6180 6462 6523
mp 89 838 6524
intro 6525
gen 6526
mp 189 838 6527
intro 6528
dne 6529
intro 6530
gen 6531
mp 192 6460 6532
intro 6533
spec 2775 1 838
+ 272 5
= 6536 203
= 1 145
refl 25
law 6539
subst 6538 25 5 838 6540
subst 335 5 25 6541 1354
= 6536 1
+ 51 42
s 25
s 145
= 1 6546
= 6546 1
+ 42 51
+ 4340 51
= 6550 1
+ 1 5964
= 6505 6283
spec 34 1 838
spec 33 51 6554
spec 6553 17 6555
+ 1 5253
+ 5 5281
= 6558 8
spec 4376 51 4377
refl 6557
law 6561
subst 6559 5253 5964 6560 6562
+ 4340 1
= 6564 6511
spec 22 17 5973
spec 6565 51 6566
subst 6551 6557 6552 6563 6567
subst 6551 6552 6544 6556 6568
s 42
= 1 6550
+ 42 0
s 6572
+ 4340 0
s 6574
= 6575 203
add0 42
law 6577
refl 6573
law 6579
subst 6576 6572 42 6578 6580
addS 42 0
law 6582
subst 6551 6573 6570 6581 6583
refl 6549
law 6585
subst 6571 6549 6570 6584 6586
= 6546 203
refl 6545
law 6589
subst 6588 25 42 4378 6590
subst 6548 6570 6549 6587 6591
subst 6548 6549 6544 6569 6592
subst 6547 6545 6544 6593 6590
+ 6275 5
= 6595 1
+ 51 145
= 6597 260
refl 6494
law 6599
subst 6598 25 42 4378 6600
= 6276 6257
spec 6285 17 6286
spec 6602 1 6603
subst 6596 6494 6544 6601 6604
= 6536 13
= 272 1
= 1 5281
= 5281 1
= 6295 203
refl 5322
law 6611
subst 6610 5321 17 6328 6612
addS 17 0
law 6614
subst 6609 5322 178 6613 6615
refl 5253
law 6617
subst 6608 5253 178 6616 6618
subst 6607 5253 5964 6560 6619
refl 179
law 6621
subst 6606 178 5964 6620 6622
subst 6543 6493 6544 6605 6623
subst 6543 6544 6545 6594 6624
subst 6537 25 5 6542 6625
mp 180 6535 6626
intro 6627
mp 2777 838 6628
intro 6629
gen 6630
mp 117 838 6631
intro 6632
dne 6633
intro 6634
gen 6635
gen 6636
mp 186 6534 6637
intro 6638
spec 140 1 838
+ 123 5
= 6641 18
= 4856 123
= 4723 122
imp 6643 6644
+ 433 17
+ 6646 1
= 6647 8
= 6646 5
imp 6648 6649
all 6650
spec 40 123 838
spec 6651 17 6652
spec 6645 5 6653
+ 4723 17
= 6655 1
+ 1 4340
+ 143 5
= 1 6658
= 6658 1
+ 4642 5
= 6661 1
+ 5 4375
spec 6513 1 6514
spec 32 122 6664
+ 17 4723
= 6666 25
refl 6511
law 6668
subst 6667 123 4375 6058 6669
+ 4642 1
+ 17 138
= 6671 6672
= 169 6510
all 6674
spec 23 5 838
spec 6675 122 6676
spec 6673 1 6677
subst 6662 6511 6663 6670 6678
subst 6662 6663 6657 6665 6679
= 6658 13
refl 169
law 6682
subst 6681 145 4340 4667 6683
subst 6660 6564 6657 6680 6684
subst 6659 169 6657 6685 6683
+ 4375 5
+ 5963 17
= 6688 1
+ 1 145
+ 5 143
= 6691 8
refl 6690
law 6693
subst 6692 145 4340 4667 6694
+ 5963 1
= 6696 6116
spec 22 122 5973
spec 6697 5 6698
subst 6689 6690 6657 6695 6699
= 6655 42
refl 6641
law 6702
subst 6701 123 4375 6058 6703
subst 6656 6687 6657 6700 6704
subst 6656 6657 169 6686 6705
subst 6656 169 18 838 6706
mp 6642 6654 6707
mp 124 6640 6708
intro 6709
mp 142 838 6710
intro 6711
gen 6712
mp 172 838 6713
intro 6714
dne 6715
intro 6716
gen 6717
gen 6718
gen 6719
mp 177 6639 6720
intro 6721
+ 1392 1
= 6723 156
imp 6724 89
all 6725
imp 6726 89
* 725 137
+ 6728 1
= 6729 1392
imp 6730 89
all 6731
imp 6732 89
+ 813 469
+ 1392 6734
= 6735 156
spec 6731 6734 838
+ 744 64
+ 6728 6738
= 6739 853
+ 725 17
= 1 6741
refl 4867
law 6743
subst 6742 4867 137 838 6744
subst 2293 137 4867 6745 2906
* 6741 5
+ 744 6747
+ 6728 6748
* 6741 1
= 6749 6750
= 1 4723
refl 123
law 6753
subst 6752 123 17 838 6754
subst 310 17 123 6755 3482
= 6749 1
+ 813 1070
+ 1409 6758
+ 64 6759
* 4867 123
* 6741 4723
= 1 6762
= 6762 1
+ 5 433
* 6765 4375
+ 17 725
* 6767 5963
= 6768 1
+ 64 813
+ 1409 1070
+ 6770 6771
+ 998 744
+ 4090 1081
+ 6773 6774
= 6775 1
+ 813 6771
+ 64 6777
+ 744 6774
+ 998 6779
= 6780 5897
+ 4090 1
+ 744 6782
+ 4090 6080
= 6783 6784
spec 6087 1409 6088
spec 6785 1070 6786
refl 6778
law 6788
subst 6781 6777 6759 6787 6789
+ 6773 1
= 6791 6081
+ 749 5
+ 6793 1
+ 749 8
= 6794 6795
all 6796
spec 23 64 838
spec 6797 813 6798
spec 6792 6771 6799
subst 6776 6778 6760 6790 6800
* 5 4375
* 433 4375
+ 6802 6803
* 17 5963
* 725 5963
+ 6805 6806
= 6807 1
+ 6770 6803
+ 6773 6806
= 6810 6791
= 6806 1
+ 436 1392
+ 1241 6728
= 6814 1
+ 1409 1392
+ 4090 6728
= 6817 6782
= 1896 3976
spec 66 433 838
spec 6819 122 6820
refl 6816
law 6822
subst 6818 1392 1070 6821 6823
+ 1 6728
= 6814 6825
spec 6819 1 6820
refl 6813
law 6828
subst 6826 436 1409 6827 6829
subst 6815 6816 6771 6824 6830
* 725 8
+ 1241 1896
= 6832 6833
spec 5148 1 5149
spec 6834 122 6835
subst 6812 6813 6771 6831 6836
refl 6809
law 6838
subst 6811 6803 6771 6837 6839
+ 1 6806
= 6807 6841
= 6805 1
+ 59 813
+ 69 744
+ 1 744
= 6845 6846
= 70 849
spec 66 5 838
spec 6848 1 6849
refl 6844
law 6851
subst 6847 59 64 6850 6852
* 122 8
+ 158 316
= 6854 6855
all 6856
spec 74 5 838
spec 6857 1 6858
spec 72 122 6859
subst 6843 6844 6770 6853 6860
refl 6804
law 6862
subst 6842 6802 6770 6861 6863
subst 6808 6809 6772 6840 6864
* 6767 1
+ 70 1896
= 6866 6867
* 145 1
+ 316 59
= 6869 6870
all 6871
spec 80 5 838
spec 6872 433 6873
spec 6868 4375 6874
subst 6769 6804 6772 6865 6875
subst 6769 6772 6760 6801 6876
* 6765 123
* 6767 4723
= 6879 6866
refl 6878
law 6881
subst 6880 123 4375 6058 6882
* 1 4723
= 6762 6884
spec 4447 5 4448
refl 6761
law 6887
subst 6885 4867 6765 6886 6888
subst 6764 6878 6766 6883 6889
subst 6764 6766 6760 6877 6890
subst 6763 6761 6760 6891 6888
+ 1409 813
+ 64 6893
+ 1070 6894
+ 4090 744
+ 998 6896
+ 1081 6897
= 6898 1
+ 1070 6893
+ 64 6900
+ 1081 6896
+ 998 6902
= 6903 5897
= 6902 1
+ 1070 813
+ 1409 6906
+ 1081 744
+ 4090 6908
= 6909 6782
+ 1081 1
+ 1 1081
= 6911 6912
spec 15 1070 838
spec 6913 813 6914
refl 6907
law 6916
subst 6910 6906 6758 6915 6917
+ 1081 6782
+ 4090 6911
= 6919 6920
+ 1190 8
+ 1190 1
+ 5 6923
= 6922 6924
all 6925
spec 34 1070 838
spec 6926 1409 6927
spec 6921 813 6928
subst 6905 6907 6759 6918 6929
refl 6901
law 6931
subst 6904 6900 6759 6930 6932
+ 1081 5897
+ 998 6911
= 6934 6935
spec 6926 64 6927
spec 6936 6893 6937
subst 6899 6901 6760 6933 6938
* 4867 1
+ 813 6940
+ 1070 6941
+ 1081 6748
= 6943 6911
= 6748 1
+ 64 1409
+ 813 6946
+ 998 4090
+ 744 6948
= 6949 1
+ 813 1409
+ 64 6951
+ 744 4090
+ 998 6953
= 6954 5897
= 6080 6846
spec 15 813 838
spec 6956 1409 6957
refl 6952
law 6959
subst 6955 6951 6893 6958 6960
spec 6082 1409 6089
subst 6950 6952 6894 6961 6962
= 6748 6080
= 6747 1
* 6765 1
* 6767 5
= 6967 1
+ 59 436
+ 69 1241
= 6970 1
+ 64 436
+ 998 1241
= 6973 5897
refl 6972
law 6975
subst 6974 436 1409 6827 6976
= 6970 5117
refl 6969
law 6979
subst 6978 59 64 6850 6980
subst 6971 6972 6946 6977 6981
spec 6868 1 6874
subst 6968 6969 6946 6982 6983
= 6747 64
refl 6940
law 6986
subst 6985 4867 6765 6886 6987
subst 6965 6966 6946 6984 6988
refl 6941
law 6990
subst 6964 6940 6946 6989 6991
subst 6945 6947 6894 6963 6992
refl 6942
law 6994
subst 6944 6941 6894 6993 6995
+ 1 6748
= 6749 6997
+ 1392 6941
refl 6999
law 7000
subst 6998 1392 1070 6821 7001
subst 6757 6942 6895 6996 7002
subst 6757 6895 6760 6939 7003
subst 6757 6760 6761 6892 7004
subst 6751 123 17 6756 7005
subst 6740 4867 137 6746 7006
mp 6736 6737 7007
intro 7008
mp 6733 838 7009
intro 7010
gen 7011
mp 126 838 7012
intro 7013
dne 7014
mp 6727 838 7015
intro 7016
gen 7017
mp 141 838 7018
intro 7019
dne 7020
intro 7021
intro 7022
gen 7023
gen 7024
gen 7025
gen 7026
mp 168 6722 7027
intro 7028
+ 433 122
+ 7030 1
= 7031 143
imp 7032 89
all 7033
imp 7034 89
+ 725 137
+ 7036 1
= 7037 7030
imp 7038 89
all 7039
imp 7040 89
+ 7030 8
= 7042 143
spec 7039 8 838
+ 7036 18
= 7045 4375
+ 6741 1
= 7045 7047
= 7045 1
+ 122 433
+ 5 7050
+ 1 7051
+ 4867 123
+ 6741 4723
= 1 7054
= 7054 1
+ 6765 4375
+ 6767 5963
= 7058 1
+ 1 7050
+ 5 7060
spec 32 7050 6664
+ 433 4375
+ 5 7063
+ 725 5963
+ 17 7065
= 7066 25
= 7065 1
+ 1 7030
+ 5 7036
= 7070 8
spec 4447 122 4448
refl 7069
law 7073
subst 7071 7030 7050 7072 7074
+ 1075 8
+ 5 4576
= 7076 7077
all 7078
spec 34 433 838
spec 7079 1 7080
spec 4331 122 7081
subst 7068 7069 7060 7075 7082
refl 7064
law 7084
subst 7067 7063 7060 7083 7085
+ 6767 1
+ 17 2760
= 7087 7088
spec 6675 433 6676
spec 7089 4375 7090
subst 7059 7064 7061 7086 7091
subst 7059 7061 7052 7062 7092
+ 6765 123
+ 6767 4723
= 7095 7087
refl 7094
law 7097
subst 7096 123 4375 6058 7098
+ 1 4723
= 7054 7100
refl 7053
law 7102
subst 7101 4867 6765 6886 7103
subst 7056 7094 7057 7099 7104
subst 7056 7057 7052 7093 7105
subst 7055 7053 7052 7106 7103
+ 7050 13
+ 137 725
+ 7109 4799
= 7110 1
+ 1 6765
+ 122 7112
+ 5 6767
+ 137 7114
= 7115 1
+ 122 6765
+ 1 7117
+ 137 6767
+ 5 7119
= 7120 8
+ 137 25
= 7122 6672
spec 6121 5 6122
spec 7123 433 7124
refl 7118
law 7126
subst 7121 7117 7051 7125 7127
spec 6117 6765 6123
subst 7116 7118 7052 7128 7129
+ 433 13
+ 122 7131
+ 725 4799
+ 137 7133
= 7134 138
= 7133 1
+ 1 4867
+ 5 6741
= 7138 8
refl 7137
law 7140
subst 7139 4867 6765 6886 7141
spec 4331 5 7081
subst 7136 7137 7112 7142 7143
refl 7132
law 7145
subst 7135 7131 7112 7144 7146
+ 7109 1
+ 137 2760
= 7148 7149
= 4868 6118
all 7151
spec 23 122 838
spec 7152 433 7153
spec 7150 13 7154
subst 7111 7132 7113 7147 7155
subst 7111 7113 7052 7130 7156
+ 7050 8
+ 7109 18
= 7159 7148
refl 7158
law 7161
subst 7160 8 13 4821 7162
+ 1 18
= 7045 7164
refl 7042
law 7166
subst 7165 7030 7050 7072 7167
subst 7049 7158 7108 7163 7168
subst 7049 7108 7052 7157 7169
subst 7049 7052 7053 7107 7170
subst 7048 123 17 6756 7171
subst 7046 4867 137 6746 7172
mp 7043 7044 7173
intro 7174
mp 7041 838 7175
intro 7176
gen 7177
mp 126 838 7178
intro 7179
dne 7180
mp 7035 838 7181
intro 7182
gen 7183
mp 141 838 7184
intro 7185
dne 7186
intro 7187
intro 7188
gen 7189
gen 7190
gen 7191
gen 7192
mp 155 7029 7193
intro 7194
= 6115 17
spec 2757 8 838
+ 433 18
= 7198 1
= 7198 13
= 1 6646
refl 4723
law 7202
subst 7201 4723 122 838 7203
refl 122
law 7205
subst 2130 122 4723 7204 7206
+ 1 5963
+ 6646 5
= 1 7209
= 7209 1
+ 17 433
+ 7212 5
= 7213 1
+ 5 2892
spec 32 137 6664
+ 17 4867
= 7217 25
spec 4082 1 4083
refl 6116
law 7220
subst 7218 138 2892 7219 7221
+ 7212 1
+ 17 2755
= 7223 7224
spec 6675 137 6676
spec 7225 1 7226
subst 7214 6116 7215 7222 7227
subst 7214 7215 7208 7216 7228
= 7209 13
spec 4082 5 4083
refl 4856
law 7232
subst 7230 4723 5963 7231 7233
subst 7211 6696 7208 7229 7234
subst 7210 4856 7208 7235 7233
+ 137 13
+ 433 4799
= 7238 1
+ 5 6646
= 7240 8
refl 7100
law 7242
subst 7241 4723 5963 7231 7243
spec 4332 1 4333
spec 6120 5 7245
subst 7239 7100 7208 7244 7246
= 7198 2755
refl 6115
law 7249
subst 7248 8 13 4821 7250
subst 7199 7237 7208 7247 7251
subst 7199 7208 4856 7236 7252
subst 7200 4723 122 7207 7253
subst 7199 123 17 6756 7254
mp 7196 7197 7255
intro 7256
mp 2759 838 7257
intro 7258
gen 7259
mp 126 838 7260
intro 7261
dne 7262
mp 5267 838 7263
intro 7264
gen 7265
mp 126 838 7266
intro 7267
dne 7268
intro 7269
intro 7270
gen 7271
gen 7272
gen 7273
mp 136 7195 7274
intro 7275
= 3874 1
spec 116 0 838
= 5321 1
subst 7279 5 1 838 3876
mp 7277 7278 7280
intro 7281
intro 7282
gen 7283
gen 7284
mp 121 7276 7285
intro 7286
spec 110 1 838
mp 3 7288 2431
intro 7289
gen 7290
mp 113 7287 7291
intro 7292
= 5369 1
spec 105 0 838
mp 7294 7295 5373
intro 7296
gen 7297
mp 108 7293 7298
intro 7299
* 1 0
= 7301 0
spec 100 0 838
mul0 1
law 7304
mp 7302 7303 7305
intro 7306
gen 7307
mp 103 7300 7308
intro 7309
spec 95 1 838
spec 56 1 838
mp 56 7311 7312
intro 7313
gen 7314
mp 98 7310 7315
intro 7316
spec 90 51 838
mp 53 7318 6029
intro 7319
gen 7320
mp 93 7317 7321
intro 7322
* 69 203
* 17 231
= 7324 7325
imp 84 7326
all 7327
* 59 0
* 5 7301
= 7329 7330
ind 84
* 69 0
= 7333 1
= 2209 70
= 1 3426
refl 7301
law 7337
subst 7336 7301 0 7305 7338
refl 3426
law 7340
subst 7335 0 7301 7339 7341
= 1 2209
mul0 5
law 7344
subst 7343 3426 0 7345 7341
subst 1820 3426 7330 7342 7346
mul0 59
law 7348
subst 7334 0 7330 7347 7349
mp 7331 7332 7350
* 536 6
= 7352 1
+ 82 69
* 536 5
+ 7355 536
= 7356 1
+ 83 69
* 122 69
+ 7359 536
= 7360 1
+ 59 5
* 17 7362
+ 69 17
* 122 7364
= 7365 316
= 1 5937
mulS 5 1
law 7368
refl 231
law 7370
subst 7367 231 7362 7369 7371
refl 7363
law 7373
subst 7366 7362 231 7372 7374
= 1 7365
* 122 295
+ 7359 316
= 7377 7378
* 137 8
+ 467 469
= 7380 7381
all 7382
spec 74 17 838
spec 7383 59 7384
spec 7379 5 7385
subst 7376 7363 7358 7386 7374
subst 7361 7363 7325 7375 7387
+ 1 536
= 7356 7389
refl 7354
law 7391
subst 7390 82 83 838 7392
subst 7357 7358 7325 7388 7393
mulS 69 1
law 7395
subst 7353 7354 7325 7394 7396
intro 7397
gen 7398
mp 7328 7351 7399
gen 7400
gen 7401
mp 87 7323 7402
intro 7403
* 4831 5
= 7405 1
* 1 18
* 5 4831
= 7408 1
+ 849 64
+ 813 998
= 7411 1
+ 70 64
+ 158 998
= 7414 2169
spec 66 1 838
spec 65 5 7416
refl 7413
law 7418
subst 7415 64 59 7417 7419
= 7411 6027
spec 65 17 7416
refl 7410
law 7423
subst 7421 849 70 7422 7424
subst 7412 7413 77 7420 7425
* 5 123
+ 813 59
= 7427 7428
spec 73 17 6036
spec 7429 5 7430
subst 7409 7410 77 7426 7431
* 4831 1
* 1 4831
= 7433 7434
spec 66 18 838
spec 7435 1 7436
subst 7406 7407 77 7432 7437
gen 7438
gen 7439
gen 7440
mp 81 7404 7441
intro 7442
* 17 6178
+ 69 230
= 7444 7445
imp 72 7446
all 7447
* 5 5369
+ 59 3426
= 7449 7450
ind 72
* 17 3874
= 7453 1
= 69 1
+ 59 0
+ 69 0
= 7457 295
refl 7456
law 7459
subst 7458 0 3426 7346 7460
= 1 7457
add0 59
law 7463
subst 7462 7456 59 7464 7460
subst 7455 7456 7450 7461 7465
= 7453 70
refl 7449
law 7468
subst 7467 5369 1 5373 7469
subst 7454 59 7450 7466 7470
mp 7451 7452 7471
* 122 6193
= 7473 1
* 17 9
* 122 6191
= 7476 1
+ 68 17
* 122 18
+ 7479 122
= 7480 1
+ 71 17
+ 536 158
+ 7483 122
= 7484 1
+ 70 17
+ 69 7486
+ 158 122
+ 536 7488
= 7489 537
mulS 17 1
law 7491
subst 5852 230 7486 7492 5854
refl 7487
law 7494
subst 7490 7486 230 7493 7495
+ 7483 1
+ 536 2169
= 7497 7498
+ 2491 1
+ 594 8
= 7500 7501
all 7502
spec 23 69 838
spec 7503 70 7504
spec 7499 17 7505
subst 7485 7487 7445 7496 7506
= 7480 4375
refl 7478
law 7509
subst 7508 68 71 838 7510
subst 7481 7482 7445 7507 7511
mulS 17 8
law 7513
subst 7477 7478 7445 7512 7514
= 7473 316
refl 7444
law 7517
subst 7516 6178 9 6196 7518
subst 7474 7475 7445 7515 7519
intro 7520
gen 7521
mp 7448 7472 7522
gen 7523
gen 7524
mp 75 7443 7525
intro 7526
* 203 5
= 231 7528
imp 65 7529
all 7530
= 7301 48
ind 65
= 3426 1
= 1 2434
spec 49 1 838
refl 48
law 7537
subst 7535 48 0 7536 7538
subst 7534 0 48 7539 7305
mp 7532 7533 7540
= 5937 1
= 7364 1
+ 64 5
* 6 17
= 1 7545
spec 62 1 838
spec 61 5 7547
refl 7528
law 7549
subst 7546 7528 7544 7548 7550
= 7364 42
refl 7362
law 7553
subst 7552 59 64 838 7554
subst 7543 7544 7528 7551 7555
subst 7542 7362 7528 7556 7369
intro 7557
gen 7558
mp 7531 7541 7559
gen 7560
mp 67 7527 7561
intro 7562
* 6 203
+ 231 203
= 7564 7565
imp 61 7566
all 7567
+ 7301 0
= 5618 7569
ind 61
= 5622 1
+ 3426 0
= 1 7573
add0 7301
law 7575
refl 7569
law 7577
subst 7574 7569 7301 7576 7578
subst 1820 7301 7569 7579 7339
subst 7572 0 7569 7580 5626
mp 7570 7571 7581
* 178 6
= 7583 1
+ 2790 178
= 7585 1
+ 60 6
+ 69 5
+ 7588 178
= 7589 1
+ 60 5
s 7591
+ 7588 17
s 7593
= 7594 1
+ 7362 1
s 7596
+ 7364 5
s 7598
= 7599 1
+ 7362 203
+ 7364 6
= 7602 6464
refl 7601
law 7604
subst 7603 7362 231 7372 7605
= 1 7602
addS 7362 1
law 7608
subst 7607 7601 7597 7609 7605
subst 7600 7601 7565 7606 7610
= 7594 203
+ 7588 1
+ 295 5
= 7613 7614
+ 2422 1
+ 537 5
= 7616 7617
all 7618
spec 29 59 838
spec 7619 1 7620
spec 7615 5 7621
refl 7592
law 7623
subst 7612 7591 7596 7622 7624
subst 7595 7597 7565 7611 7625
addS 60 5
law 7627
subst 7590 7592 7565 7626 7628
= 7585 6468
subst 7630 58 60 838 5753
subst 7586 7587 7565 7629 7631
mulS 6 1
law 7633
subst 7584 5751 7565 7632 7634
intro 7635
gen 7636
mp 7568 7582 7637
gen 7638
mp 63 7563 7639
intro 7640
* 51 203
= 7642 203
imp 56 7643
all 7644
* 51 0
= 7646 0
ind 56
mul0 51
law 7649
mp 7647 7648 7650
* 51 6
= 7652 1
+ 55 51
* 51 5
+ 7655 51
= 7656 1
+ 55 0
s 7658
+ 7655 0
s 7660
= 7661 1
s 55
s 7655
= 7664 203
refl 7663
law 7666
subst 7665 55 1 838 7667
= 7661 203
add0 55
law 7670
refl 7659
law 7672
subst 7669 7658 55 7671 7673
subst 7662 7663 203 7668 7674
addS 55 0
law 7676
subst 7657 7659 203 7675 7677
mulS 51 1
law 7679
subst 7653 7654 203 7678 7680
intro 7681
gen 7682
mp 7645 7651 7683
mp 57 7641 7684
intro 7685
= 6025 1
+ 7301 1
+ 3426 5
= 7689 1
= 7689 13
refl 7688
law 7692
subst 7691 7301 0 7305 7693
subst 7690 2 1 2431 7694
mulS 1 0
law 7696
subst 7687 7688 1 7695 7697
gen 7698
mp 54 7686 7699
intro 7700
* 0 203
= 7702 0
imp 49 7703
all 7704
* 0 0
= 7706 0
ind 49
mul0 0
law 7709
mp 7707 7708 7710
* 0 6
= 7712 1
+ 48 0
+ 2434 0
= 7715 1
add0 48
law 7717
subst 7716 48 0 838 7718
mulS 0 1
law 7720
subst 7713 7714 0 7719 7721
intro 7722
gen 7723
mp 7705 7711 7724
mp 50 7701 7725
intro 7726
= 123 25
imp 7728 5861
= 138 8
imp 7730 2510
all 7731
spec 40 17 838
spec 7732 5 7733
spec 7729 1 7734
= 145 1
= 4340 1
spec 14 5 5363
subst 7737 13 8 7738 838
subst 7736 42 8 7739 4378
mp 36 7735 7740
intro 7741
gen 7742
gen 7743
gen 7744
mp 47 7727 7745
intro 7746
+ 17 203
= 7748 6178
imp 7749 37
imp 38 7750
all 7751
= 3874 5369
imp 7753 114
ind 38
subst 7279 5369 1 5373 838
subst 610 3874 1 7756 6482
intro 7757
mp 7754 7755 7758
= 6545 9
inj 25 8
law 7761
+ 122 6
= 7763 1
subst 7764 6178 9 6196 838
= 1 7763
addS 17 1
law 7767
refl 7748
law 7769
subst 7766 7748 6545 7768 7770
subst 6548 7748 9 7765 7771
mp 7760 7762 7772
mp 36 838 7773
intro 7774
intro 7775
gen 7776
mp 7752 7759 7777
gen 7778
gen 7779
mp 41 7747 7780
intro 7781
+ 122 18
= 7783 1
+ 4831 5
= 7785 1
+ 4799 1
+ 4922 1
+ 17 123
= 7788 7789
spec 6675 17 6676
spec 7790 1 7791
= 7785 13
spec 4376 5 4377
refl 19
law 7795
subst 7793 18 4799 7794 7796
subst 7786 7787 31 7792 7797
= 1 7785
+ 4831 1
+ 122 25
= 7800 7801
= 4856 6115
all 7803
spec 23 17 838
spec 7804 5 7805
spec 7802 1 7806
subst 7799 19 20 7807 7796
subst 7784 19 31 7798 7808
gen 7809
gen 7810
gen 7811
mp 35 7782 7812
intro 7813
+ 17 13
+ 145 17
= 1 7816
spec 7804 1 7805
spec 6674 5 7818
refl 26
law 7820
subst 7817 26 7815 7819 7821
= 7783 123
refl 20
law 7824
subst 7823 8 13 4821 7825
subst 7784 7815 26 7822 7826
subst 7786 20 26 7827 7807
gen 7828
gen 7829
gen 7830
mp 30 7814 7831
intro 7832
+ 18 203
+ 17 6178
= 7834 7835
imp 21 7836
all 7837
+ 8 0
+ 5 5369
= 7839 7840
ind 21
+ 18 0
= 7843 1
= 18 25
= 1 3874
refl 5369
law 7847
subst 7846 5369 1 5373 7848
refl 8
law 7850
subst 7845 1 5369 7849 7851
add0 8
law 7853
subst 7844 8 7840 7852 7854
mp 7841 7842 7855
+ 4831 6
= 7857 1
s 19
s 7785
= 7860 1
s 20
s 7783
= 7863 1
+ 17 9
+ 122 6191
= 7866 123
refl 7865
law 7868
subst 7867 9 6178 6199 7869
= 1 7866
addS 17 8
law 7872
subst 7871 7865 7862 7873 7869
subst 7864 7865 7835 7870 7874
= 7860 203
refl 7859
law 7877
subst 7876 19 20 838 7878
subst 7861 7862 7835 7875 7879
addS 18 1
law 7881
subst 7858 7859 7835 7880 7882
intro 7883
gen 7884
mp 7838 7856 7885
gen 7886
gen 7887
mp 24 7833 7888
intro 7889
+ 203 5
= 6178 7891
imp 14 7892
all 7893
= 5369 2
ind 14
= 1 4857
refl 2
law 7898
subst 7897 2 1 2431 7899
subst 7277 1 2 7900 5373
mp 7895 7896 7901
s 13
+ 6 17
= 1 7904
spec 11 1 838
spec 10 5 7906
refl 7891
law 7908
subst 7905 7891 7903 7907 7909
= 6191 203
refl 9
law 7912
subst 7911 8 13 838 7913
subst 6192 7903 7891 7910 7914
subst 6476 9 7891 7915 6196
intro 7916
gen 7917
mp 7894 7902 7918
gen 7919
mp 16 7890 7920
intro 7921
+ 6 203
s 6178
= 7923 7924
imp 10 7925
all 7926
+ 203 0
= 7928 5370
ind 10
+ 6 0
= 7931 1
subst 6417 1 5369 7849 6439
add0 203
law 7934
subst 7932 203 5370 7933 7935
mp 7929 7930 7936
+ 178 6
= 7938 1
s 7
s 6477
= 7941 1
s 9
s 6191
= 7944 203
refl 7943
law 7946
subst 7945 9 6178 6199 7947
= 7941 203
refl 7940
law 7950
subst 7949 7 9 838 7951
subst 7942 7943 7924 7948 7952
addS 6 1
law 7954
subst 7939 7940 7924 7953 7955
intro 7956
gen 7957
mp 7927 7937 7958
gen 7959
mp 12 7922 7960
intro 7961
+ 0 203
= 7963 203
imp 3 7964
all 7965
+ 0 0
= 7967 0
ind 3
add0 0
law 7970
mp 7968 7969 7971
+ 0 6
= 7973 1
s 2
s 4857
= 7976 203
refl 7975
law 7978
subst 7977 2 1 838 7979
addS 0 1
law 7981
subst 7974 7975 203 7980 7982
intro 7983
gen 7984
mp 7966 7972 7985
mp 4 7962 7986"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 12
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 12 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((n0 * n2) = (n1 * n3)) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → (((n0 * n2) = (n1 * n3)) → (∃ n4 : Nat, ((n0 * n4) = n3)))))))) :=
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
