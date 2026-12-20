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
= 2 20
imp 21 5
all 22
imp 23 5
v n2
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
* 20 0
* 25 1
= 33 34
= 20 1
imp 35 36
imp 32 37
imp 19 38
all 39
all 40
all 41
all 42"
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
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
= 25 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
= 70 5
imp 253 89
all 254
imp 255 89
imp 202 118
imp 256 257
all 258
all 259
= 48 5
imp 261 89
all 262
imp 263 89
imp 264 201
all 265
= 59 17
imp 267 89
all 268
imp 269 89
imp 270 114
imp 256 271
all 272
all 273
imp 226 89
all 275
imp 276 89
imp 277 201
all 278
imp 270 270
imp 102 280
all 281
imp 282 89
imp 92 283
imp 284 89
imp 285 89
imp 102 286
imp 287 89
all 288
imp 245 207
all 290
= 241 6
imp 292 89
all 293
imp 294 89
all 295
s 122
= 7 297
imp 298 89
all 299
imp 300 89
* 297 1
+ 302 5
= 303 17
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
all 311
imp 312 89
all 313
all 314
= 7 122
imp 316 89
all 317
imp 318 89
+ 69 1
= 320 122
imp 321 89
imp 319 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
imp 245 330
all 331
all 332
= 17 0
= 1 122
imp 334 335
= 241 122
imp 337 89
all 338
imp 339 89
* 122 1
+ 341 5
= 342 137
imp 343 89
all 344
imp 345 89
imp 346 89
imp 319 347
imp 348 89
imp 340 349
imp 350 89
imp 336 351
imp 352 89
imp 324 353
all 354
all 355
all 356
all 357
= 5 0
= 1 17
imp 359 360
= 241 17
imp 362 89
all 363
imp 364 89
= 7 17
imp 366 89
all 367
imp 368 89
+ 70 5
= 370 122
imp 371 89
all 372
imp 373 89
imp 374 89
imp 369 375
imp 376 89
imp 365 377
imp 378 89
imp 361 379
imp 380 89
imp 381 89
all 382
imp 383 89
all 384
all 385
imp 183 118
all 387
all 388
= 59 122
imp 390 89
all 391
imp 392 89
= 59 137
imp 394 89
all 395
imp 396 89
imp 393 270
imp 397 398
all 399
imp 400 89
imp 270 401
imp 402 89
imp 403 89
imp 393 404
imp 405 89
imp 397 270
imp 393 407
all 408
imp 409 89
imp 393 410
imp 411 89
imp 412 89
imp 270 413
imp 414 89
imp 406 415
all 416
all 417
all 418
= 341 17
imp 420 89
all 421
imp 422 89
= 341 18
imp 424 89
all 425
imp 426 89
= 341 5
imp 428 89
all 429
imp 430 89
imp 427 431
imp 423 432
all 433
all 434
all 435
imp 427 423
imp 431 437
all 438
all 439
all 440
+ 17 158
+ 0 341
= 442 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 256
all 451
all 452
v n5
* 454 5
+ 137 455
* 454 1
+ 122 457
= 456 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
+ 122 455
+ 17 457
= 466 467
imp 468 89
all 469
imp 470 89
imp 471 89
all 472
imp 473 89
= 456 467
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 474 481
imp 465 482
all 483
all 484
all 485
all 486
* 137 5
+ 122 488
* 137 1
+ 17 490
= 489 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
+ 17 488
+ 122 490
= 499 500
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 498 507
all 508
all 509
all 510
= 490 122
imp 512 89
all 513
imp 514 89
imp 498 474
imp 515 516
all 517
all 518
all 519
all 520
imp 256 450
all 522
all 523
= 59 454
imp 525 89
all 526
imp 527 89
imp 528 270
imp 397 529
all 530
imp 531 89
imp 397 532
imp 533 89
imp 534 89
imp 393 535
imp 536 89
imp 393 529
all 538
imp 539 89
imp 397 540
imp 541 89
imp 542 89
imp 270 543
imp 544 89
imp 537 545
imp 465 546
all 547
all 548
all 549
all 550
imp 334 359
= 7 137
imp 553 89
all 554
imp 555 89
* 122 17
+ 557 1
= 558 137
imp 559 89
imp 556 560
imp 561 89
imp 562 89
all 563
imp 564 89
imp 340 565
imp 566 89
imp 552 567
imp 568 89
imp 324 569
all 570
all 571
all 572
all 573
imp 359 201
imp 365 327
imp 576 89
imp 575 577
imp 578 89
imp 579 89
all 580
imp 581 89
all 582
all 583
imp 210 369
all 585
all 586
s 137
+ 588 1
s 454
= 589 590
imp 591 89
all 592
imp 593 89
* 588 5
+ 595 122
= 596 454
* 588 1
+ 598 17
= 599 454
imp 600 214
imp 597 601
imp 594 602
all 603
all 604
all 605
all 606
all 607
all 608
+ 297 1
= 610 454
imp 611 89
all 612
imp 613 89
* 137 122
+ 615 17
= 616 454
imp 617 89
imp 614 618
imp 619 89
= 7 454
imp 621 89
all 622
imp 623 89
+ 488 1
= 625 454
imp 626 89
imp 624 627
imp 628 89
= 122 5
= 17 1
imp 631 89
imp 630 632
imp 633 89
imp 629 634
imp 620 635
all 636
all 637
all 638
all 639
all 640
all 641
imp 353 324
imp 569 643
imp 340 644
all 645
all 646
all 647
all 648
imp 353 321
imp 569 650
all 651
all 652
all 653
all 654
+ 137 341
= 442 656
imp 657 89
all 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 381 663
all 664
all 665
all 666
= 122 0
= 5 17
imp 668 669
= 241 137
imp 671 89
all 672
imp 673 89
= 179 137
imp 675 89
all 676
imp 677 89
+ 490 17
= 679 122
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 674 686
imp 687 89
imp 670 688
imp 689 89
imp 528 407
all 691
imp 692 89
imp 393 693
imp 694 89
imp 695 89
imp 397 696
imp 697 89
imp 545 698
imp 690 699
all 700
all 701
all 702
all 703
= 25 122
imp 705 89
all 706
imp 707 89
imp 406 89
all 709
imp 710 89
imp 708 711
all 712
all 713
all 714
all 711
all 716
imp 256 431
imp 423 718
all 719
all 720
all 721
* 557 1
= 723 158
imp 724 89
all 725
imp 726 89
imp 256 727
all 728
all 729
all 730
imp 334 89
imp 727 256
imp 732 733
all 734
all 735
all 736
= 341 454
imp 738 89
all 739
imp 740 89
= 341 137
imp 742 89
all 743
imp 744 89
v n6
= 59 746
imp 747 89
all 748
imp 749 89
imp 528 397
imp 750 751
all 752
imp 753 89
imp 745 754
imp 755 89
imp 756 89
imp 741 757
imp 758 89
* 17 454
= 59 760
imp 761 89
all 762
imp 763 89
* 17 137
= 59 765
imp 766 89
all 767
imp 768 89
* 17 122
= 59 770
imp 771 89
all 772
imp 773 89
imp 769 774
imp 764 775
imp 759 776
all 777
all 778
all 779
all 780
all 781
imp 114 256
all 783
all 784
= 1 51
imp 270 786
imp 393 787
all 788
= 55 17
imp 790 89
all 791
imp 792 89
= 59 51
imp 794 89
all 795
imp 796 89
imp 270 797
imp 393 798
all 799
imp 800 89
imp 97 801
imp 802 89
imp 803 89
imp 793 804
imp 805 89
imp 789 806
all 807
all 808
= 341 69
imp 810 89
all 811
imp 812 89
imp 423 813
all 814
all 815
all 816
imp 393 786
imp 270 818
all 819
= 59 557
imp 821 89
all 822
imp 823 89
imp 824 393
imp 393 824
imp 826 89
imp 825 827
imp 828 89
imp 820 829
all 830
all 831
all 832
imp 397 786
imp 528 834
all 835
= 158 70
= 490 5
imp 838 89
all 839
imp 840 89
imp 837 841
imp 836 842
all 843
all 844
all 845
all 846
imp 789 820
all 848
all 849
= 457 5
imp 851 89
all 852
imp 853 89
= 137 1
imp 528 855
imp 854 856
hyp
spec 273 122 858
spec 857 1 859
imp 528 786
imp 750 861
all 862
= 156 341
imp 864 854
imp 863 865
v n7
= 59 867
imp 868 89
all 869
imp 870 89
imp 750 786
imp 871 872
all 873
= 455 490
* 746 1
= 876 5
imp 877 89
all 878
imp 879 89
imp 875 880
imp 874 881
all 882
v n8
= 59 884
imp 885 89
all 886
imp 887 89
imp 888 834
all 889
* 746 5
= 891 70
* 867 1
= 893 5
imp 894 89
all 895
imp 896 89
imp 892 897
imp 890 898
all 899
all 900
spec 846 122 858
spec 901 17 902
spec 883 5 903
spec 866 1 904
mp 836 905 858
mp 837 906 858
mp 841 860 907
* 1 17
* 5 122
= 909 910
imp 393 834
all 912
= 910 70
imp 914 256
imp 913 915
imp 397 861
all 917
= 69 341
imp 919 431
imp 918 920
all 921
spec 846 1 858
spec 845 5 923
spec 922 17 924
spec 916 122 925
imp 397 787
all 927
imp 270 834
all 929
imp 928 930
spec 849 5 858
spec 931 1 932
mp 789 933 858
mp 820 926 934
= 910 1
= 158 1
* 1 137
= 490 938
spec 66 122 858
spec 939 5 940
= 1 156
refl 158
law 943
subst 942 158 70 858 944
subst 937 158 910 941 945
= 1 158
* 1 122
= 341 948
spec 66 17 858
spec 949 1 950
refl 70
law 952
subst 947 70 909 951 953
subst 936 70 910 946 954
mp 911 935 955
mp 397 908 956
intro 957
intro 958
intro 959
gen 960
gen 961
gen 962
gen 963
intro 964
imp 397 818
spec 966 1 858
mp 393 967 858
mp 270 968 858
intro 969
intro 970
gen 971
intro 972
gen 973
gen 974
mp 850 965 975
intro 976
= 490 910
imp 978 89
all 979
imp 980 89
imp 981 841
imp 841 981
imp 983 89
imp 982 984
imp 270 861
all 986
imp 769 270
imp 270 769
imp 989 89
imp 988 990
imp 991 89
imp 987 992
spec 832 1 858
spec 831 17 994
spec 993 122 995
mp 836 996 858
mp 982 858 858
intro 998
intro 999
mp 985 997 1000
intro 1001
dne 1002
= 158 909
spec 979 5 858
= 156 1
subst 1006 70 909 951 858
mp 1004 1005 1007
intro 1008
mp 981 1003 1009
intro 1010
intro 1011
gen 1012
gen 1013
gen 1014
gen 1015
mp 847 977 1016
intro 1017
* 17 51
spec 53 17 858
= 59 158
imp 1021 89
all 1022
imp 1023 89
imp 393 797
imp 270 1025
all 1026
imp 1027 89
imp 793 1028
imp 1029 89
imp 1030 89
imp 97 1031
imp 1032 89
= 55 122
imp 1034 89
all 1035
imp 1036 89
imp 397 797
imp 393 1038
all 1039
imp 1040 89
imp 1037 1041
imp 1042 89
imp 1043 89
imp 793 1044
imp 1045 89
= 59 156
imp 1047 89
all 1048
imp 1049 89
= 59 615
imp 1051 89
all 1052
imp 1053 89
* 137 51
= 59 1055
imp 1056 89
all 1057
imp 1058 89
imp 1054 1059
imp 1050 1060
imp 1046 1061
= 55 137
imp 1063 89
all 1064
imp 1065 89
imp 528 797
imp 397 1067
all 1068
imp 1069 89
imp 1066 1070
imp 1071 89
imp 1072 89
imp 1037 1073
imp 1074 89
= 59 1019
imp 1076 89
all 1077
imp 1078 89
imp 769 1079
imp 774 1080
imp 1075 1081
all 1082
imp 750 397
imp 528 1084
all 1085
imp 1086 89
imp 741 1087
imp 1088 89
imp 1089 89
imp 745 1090
imp 1091 89
imp 764 774
imp 769 1093
imp 1092 1094
all 1095
all 1096
spec 781 1 858
spec 780 5 1098
spec 1097 51 1099
spec 1083 17 1100
spec 1062 1 1101
spec 808 1 858
spec 807 5 1103
mp 820 1104 858
mp 1033 1102 1105
= 909 70
spec 1022 17 858
mp 1107 1108 954
intro 1109
mp 1024 1106 1110
mp 824 1111 858
subst 256 1019 17 1020 1112
intro 1113
mp 825 858 1114
= 70 137
imp 1116 89
all 1117
imp 1118 89
= 70 488
imp 1120 89
all 1121
imp 1122 89
imp 1119 1123
spec 816 1 858
spec 815 17 1125
spec 1124 5 1126
mp 393 1127 858
intro 1128
mp 826 1115 1129
intro 1130
intro 1131
gen 1132
gen 1133
gen 1134
mp 833 1018 1135
intro 1136
= 490 557
imp 1138 89
all 1139
imp 1140 89
* 122 64
= 1142 69
spec 1139 64 858
* 5 17
* 137 1145
= 1146 1
* 341 5
* 488 17
= 1149 909
refl 1148
law 1151
subst 1150 341 17 858 1152
= 1 1149
* 488 1
* 137 59
= 1155 1156
* 455 1
* 454 59
= 1158 1159
all 1160
spec 86 122 858
spec 1161 1 1162
spec 1157 5 1163
subst 1154 1148 1142 1164 1152
subst 1147 1148 69 1153 1165
mp 1143 1144 1166
intro 1167
mp 1141 858 1168
intro 1169
gen 1170
mp 422 858 1171
intro 1172
dne 1173
intro 1174
gen 1175
gen 1176
gen 1177
mp 817 1137 1178
intro 1179
spec 97 5 858
mp 793 858 1181
spec 97 1 858
mp 97 858 1183
spec 784 1 858
spec 783 51 1185
mp 786 1186 969
intro 1187
intro 1188
gen 1189
mp 800 1184 1190
intro 1191
mp 803 1182 1192
intro 1193
intro 1194
gen 1195
gen 1196
mp 809 1180 1197
intro 1198
spec 92 5 858
subst 431 5 1 858 1200
intro 1201
gen 1202
gen 1203
mp 785 1199 1204
intro 1205
imp 359 89
* 122 746
= 59 1208
imp 1209 89
all 1210
imp 1211 89
* 122 454
= 59 1213
imp 1214 89
all 1215
imp 1216 89
* 137 867
= 59 1218
imp 1219 89
all 1220
imp 1221 89
* 137 746
= 59 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 270
imp 1222 1228
all 1229
imp 1230 89
imp 1217 1231
imp 1232 89
imp 1233 89
imp 1212 1234
imp 1235 89
imp 1236 89
all 1237
* 454 884
= 59 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 398
all 1244
imp 1245 89
imp 270 1246
imp 1247 89
imp 1248 89
imp 1222 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
* 5 137
spec 716 1255 858
spec 1254 910 1256
* 122 137
= 70 1258
imp 1259 89
all 1260
imp 1261 89
= 341 1213
imp 1263 89
all 1264
imp 1265 89
= 341 1208
imp 1267 89
all 1268
imp 1269 89
mp 1233 858 858
intro 1271
intro 1272
mp 1235 858 1273
intro 1274
dne 1275
mp 1230 858 858
intro 1277
intro 1278
mp 1232 1276 1279
intro 1280
dne 1281
spec 1229 17 1282
= 760 760
spec 1268 454 858
refl 760
law 1286
mp 1284 1285 1287
intro 1288
mp 1270 1283 1289
= 765 765
spec 1264 137 858
refl 765
law 1293
mp 1291 1292 1294
intro 1295
mp 1266 1290 1296
* 137 454
= 341 1298
imp 1299 89
all 1300
imp 1301 89
= 70 1298
imp 1303 89
all 1304
imp 1305 89
imp 431 841
imp 515 1307
= 457 17
imp 1309 89
all 1310
imp 1311 89
imp 256 854
imp 1312 1313
all 1314
spec 721 17 858
spec 1315 5 1316
spec 1308 1258 1317
= 341 1223
imp 1319 89
all 1320
imp 1321 89
= 341 1218
imp 1323 89
all 1324
imp 1325 89
* 454 867
= 59 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 393
imp 1243 1332
= 70 1223
imp 1334 89
all 1335
imp 1336 89
all 1333
imp 1338 89
imp 1337 1339
= 70 1218
imp 1341 89
all 1342
imp 1343 89
imp 1340 89
imp 1345 89
imp 1344 1346
mp 1345 858 858
intro 1348
intro 1349
mp 1347 858 1350
intro 1351
dne 1352
mp 1338 858 858
intro 1354
intro 1355
mp 1340 1353 1356
intro 1357
dne 1358
spec 1333 17 1359
mp 1326 1360 858
mp 1322 1361 858
mp 423 1318 1362
* 454 746
= 59 1364
imp 1365 89
all 1366
imp 1367 89
* 454 17
* 1369 1
= 1370 455
imp 1371 89
all 1372
imp 1373 89
imp 256 1374
* 746 17
* 1376 1
= 1377 891
imp 1378 89
all 1379
imp 1380 89
imp 256 1381
all 1382
spec 730 122 858
spec 1383 1 1384
spec 1375 137 1385
imp 871 750
imp 888 1387
= 457 746
imp 1389 89
all 1390
imp 1391 89
all 1388
imp 1393 89
imp 1392 1394
= 457 867
imp 1396 89
all 1397
imp 1398 89
imp 1395 89
imp 1400 89
imp 1399 1401
mp 1400 858 858
intro 1403
intro 1404
mp 1402 858 1405
intro 1406
dne 1407
mp 1393 858 858
intro 1409
intro 1410
mp 1395 1408 1411
intro 1412
dne 1413
spec 1388 1 1414
= 1155 1218
imp 1416 89
all 1417
imp 1418 89
imp 668 89
= 137 0
imp 1421 89
imp 1374 256
imp 1422 1423
= 454 0
imp 1425 89
imp 1381 256
imp 1426 1427
all 1428
spec 736 122 858
spec 1429 1 1430
spec 1424 746 1431
mp 1420 1432 858
= 1 488
refl 341
law 1435
subst 1434 341 5 858 1436
mp 1344 858 858
intro 1438
intro 1439
mp 1347 858 1440
intro 1441
dne 1442
subst 1243 5 341 1437 1443
mp 1419 1433 1444
mp 871 1415 1445
= 1155 1223
imp 1447 89
all 1448
imp 1449 89
spec 1424 454 1431
mp 1420 1451 858
mp 1337 858 858
intro 1453
intro 1454
mp 1340 1353 1455
intro 1456
dne 1457
subst 1331 5 341 1437 1458
mp 1450 1452 1459
mp 750 1446 1460
mp 528 1386 1461
subst 1368 341 5 858 1462
mp 1306 1363 1463
mp 1302 858 1464
intro 1465
gen 1466
mp 430 1297 1467
intro 1468
dne 1469
mp 1262 858 1470
intro 1471
gen 1472
mp 1238 1257 1473
intro 1474
dne 1475
mp 774 858 1476
intro 1477
= 1 770
= 948 0
refl 5
law 1481
subst 360 5 0 858 1482
spec 49 17 858
subst 1480 0 5 1483 1484
refl 1145
law 1486
subst 1479 1145 0 1485 1487
spec 102 1 858
subst 256 0 1145 1488 1489
mp 774 858 1490
intro 1491
mp 1207 1478 1492
intro 1493
dne 1494
intro 1495
intro 1496
intro 1497
gen 1498
gen 1499
gen 1500
gen 1501
gen 1502
mp 782 1206 1503
intro 1504
spec 421 1 858
= 137 203
imp 1507 89
all 1508
spec 208 122 858
mp 1420 1510 858
= 158 17
* 158 203
= 1513 230
* 156 203
* 122 203
= 1515 1516
= 156 122
imp 1517 1518
* 454 122
* 1520 203
= 1521 231
= 1520 5
imp 1522 1523
all 1524
spec 239 158 858
spec 1525 17 1526
spec 1519 1 1527
* 156 1
= 1529 341
* 156 454
= 1531 1
* 615 5
* 454 137
* 1534 17
= 1535 1
* 1 454
= 457 1537
spec 66 137 858
spec 1538 17 1539
subst 1536 156 765 1540 858
* 5 1258
= 1 1535
* 1258 5
* 1298 17
= 1545 1
* 122 1255
* 137 760
= 1548 1
* 910 137
* 765 1
* 17 490
= 1551 1552
* 158 1
* 122 59
= 1554 1555
all 1556
spec 86 5 858
spec 1557 122 1558
spec 1553 137 1559
* 158 137
= 1531 1537
refl 1561
law 1563
subst 1562 158 910 941 1564
= 1 1531
* 137 70
= 1529 1567
spec 1161 5 1162
spec 1568 137 1569
subst 1566 1561 1547 1570 1564
subst 1549 1561 1550 1565 1571
subst 1549 1550 1542 1560 1572
* 122 488
* 137 1369
= 1575 490
spec 1538 5 1539
refl 1574
law 1578
subst 1576 488 1255 1577 1579
* 1298 1
* 137 457
= 1581 1582
spec 1161 137 1162
spec 1583 5 1584
subst 1546 1574 1547 1580 1585
subst 1546 1547 1542 1573 1586
= 1535 909
spec 1538 122 1539
refl 1533
law 1590
subst 1588 615 1258 1589 1591
subst 1536 1544 1542 1587 1592
subst 1543 1533 1542 1593 1591
subst 1532 1550 1542 1560 1565
subst 1532 1542 1533 1594 1595
subst 1532 1533 765 1541 1596
subst 1530 137 203 858 1597
mp 1514 1528 1598
mp 1512 858 1599
intro 1600
gen 1601
mp 1509 1511 1602
intro 1603
dne 1604
mp 253 1506 1605
intro 1606
mp 423 858 1607
intro 1608
gen 1609
mp 726 858 1610
intro 1611
dne 1612
intro 1613
intro 1614
gen 1615
gen 1616
gen 1617
mp 737 1505 1618
intro 1619
* 615 1
= 1621 156
imp 1622 89
all 1623
imp 1624 89
spec 1623 1 858
= 1533 1
* 122 70
* 137 158
= 1629 490
refl 1628
law 1631
subst 1630 70 5 858 1632
* 1 770
= 1 1629
= 1629 1
* 122 909
* 137 910
= 1638 1
* 1 557
* 5 615
= 1641 59
spec 939 17 940
refl 1640
law 1644
subst 1642 557 770 1643 1645
* 948 17
* 1255 1
* 5 490
= 1648 1649
spec 86 1 858
spec 85 122 1651
spec 1650 17 1652
* 341 17
* 488 122
= 1655 948
spec 939 1 940
refl 1654
law 1658
subst 1656 341 948 1657 1659
= 1 1655
spec 1157 17 1163
subst 1661 1654 1637 1662 1659
subst 1639 1654 1647 1660 1663
subst 1639 1647 1640 1653 1664
subst 1639 1640 1634 1646 1665
subst 1630 70 909 951 1632
subst 1636 1637 1634 1666 1667
subst 1635 1628 1634 1668 1632
* 770 1
= 1544 1
* 17 948
= 1547 1
* 909 122
* 910 1
* 5 341
= 1675 1676
spec 85 17 1651
spec 1677 122 1678
* 70 122
= 1561 938
refl 1680
law 1682
subst 1681 70 909 951 1683
= 1 1561
all 1157
spec 86 17 858
spec 1686 1 1687
spec 1556 122 1688
subst 1685 1680 1672 1689 1683
subst 1673 1680 1674 1684 1690
subst 1673 1674 1634 1679 1691
* 17 341
= 1574 341
refl 1693
law 1695
subst 1694 341 948 1657 1696
* 1258 1
* 122 490
= 1698 1699
spec 1686 122 1687
spec 1700 1 1701
subst 1671 1693 1672 1697 1702
subst 1671 1672 1634 1692 1703
= 1533 64
refl 723
law 1706
subst 1705 557 770 1643 1707
subst 1627 1670 1634 1704 1708
subst 1627 1634 1628 1669 1709
subst 1627 1628 158 1633 1710
mp 724 1626 1711
intro 1712
mp 1625 858 1713
intro 1714
gen 1715
mp 255 858 1716
intro 1717
dne 1718
intro 1719
gen 1720
gen 1721
gen 1722
mp 731 1620 1723
intro 1724
= 490 17
imp 1726 89
all 1727
imp 1728 89
= 457 122
imp 1730 89
all 1731
imp 1732 89
= 1156 17
spec 1731 59 858
* 454 69
= 1736 1
* 1369 5
= 1738 1
= 1738 64
refl 1155
law 1741
subst 1740 488 122 858 1742
subst 1739 341 17 858 1743
= 1 1738
* 454 70
= 1370 1746
* 891 1
* 746 59
= 1748 1749
all 1750
spec 86 137 858
spec 1751 5 1752
spec 1747 1 1753
subst 1745 1155 1156 1754 1742
subst 1737 1155 17 1744 1755
mp 1734 1735 1756
intro 1757
mp 1733 858 1758
intro 1759
gen 1760
mp 422 858 1761
intro 1762
dne 1763
mp 1729 858 1764
intro 1765
gen 1766
mp 422 858 1767
intro 1768
dne 1769
intro 1770
intro 1771
gen 1772
gen 1773
gen 1774
mp 722 1725 1775
intro 1776
= 25 17
imp 1778 89
all 1779
imp 1780 89
= 123 122
imp 1782 89
all 1783
imp 1784 89
imp 528 398
all 1786
imp 1787 89
imp 270 1788
imp 1789 89
imp 1790 89
imp 397 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1785 1796
= 25 137
imp 1798 89
all 1799
imp 1800 89
imp 1801 711
all 1802
spec 714 5 858
spec 1803 5 1804
spec 1797 1 1805
spec 107 5 858
mp 1781 1806 1807
gen 1808
gen 1809
mp 717 1777 1810
intro 1811
= 25 297
imp 1813 89
all 1814
imp 1815 89
imp 1816 711
all 1817
all 1818
imp 714 1819
all 1820
= 25 0
imp 1822 89
all 1823
imp 1824 89
imp 1825 711
all 1826
all 1827
ind 714
imp 393 280
all 1830
imp 1831 89
imp 92 1832
imp 1833 89
imp 1834 89
imp 270 1835
imp 1836 89
spec 709 1 858
= 70 17
imp 1839 89
all 1840
imp 1841 89
imp 393 393
imp 270 1843
all 1844
imp 1845 89
imp 1842 1846
imp 1847 89
imp 1848 89
imp 256 1849
imp 1850 89
spec 278 5 858
mp 1825 1852 858
subst 360 5 0 1853 1482
spec 288 1 858
subst 1851 0 5 1854 1855
mp 1837 1838 1856
intro 1857
intro 1858
gen 1859
gen 1860
mp 1828 1829 1861
= 1 5
imp 334 1863
= 342 17
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 319 1869
imp 1870 89
imp 340 1871
imp 1872 89
imp 1864 1873
imp 1874 89
imp 1875 89
all 1876
spec 385 1 858
spec 384 5 1878
imp 698 89
all 1880
imp 1881 89
imp 545 89
all 1883
= 8 137
imp 1885 89
all 1886
imp 1887 89
= 25 454
imp 1889 89
all 1890
imp 1891 89
imp 1892 711
= 25 746
imp 1894 89
all 1895
imp 1896 89
imp 1897 711
all 1898
spec 1899 1 858
spec 1893 17 1900
= 7 588
imp 1902 89
all 1903
imp 1904 89
spec 388 1 858
spec 387 122 1906
= 123 588
imp 1908 89
all 1909
imp 1910 89
= 138 5
imp 1912 89
all 1913
imp 1914 89
imp 1915 196
imp 678 1916
= 610 17
imp 1918 89
all 1919
imp 1920 89
= 610 5
imp 1922 89
all 1923
imp 1924 89
imp 118 1925
imp 1921 1926
all 1927
spec 135 203 858
spec 1928 17 1929
spec 1917 297 1930
mp 1872 858 858
intro 1932
intro 1933
mp 1874 858 1934
intro 1935
dne 1936
= 0 17
imp 1938 89
= 2 122
imp 1940 89
all 1941
imp 1942 89
= 0 1
imp 1944 89
imp 1945 245
imp 112 1946
spec 220 0 858
spec 1947 17 1948
spec 112 17 858
mp 1943 1949 1950
refl 0
law 1952
subst 201 0 17 858 1953
mp 334 858 1954
intro 1955
mp 1939 1951 1956
mp 340 1937 1957
mp 319 858 858
intro 1959
intro 1960
mp 1870 1958 1961
intro 1962
dne 1963
mp 319 1931 1964
mp 1911 1965 858
mp 1905 1907 1966
mp 1888 1901 1967
imp 750 529
all 1969
imp 1970 89
imp 397 1971
imp 1972 89
imp 1973 89
imp 528 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
spec 1977 1 858
= 17 122
imp 1421 1981
= 241 454
imp 1983 89
all 1984
imp 1985 89
+ 457 122
= 1987 137
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 614 1992
imp 1993 89
imp 1986 1994
imp 1995 89
imp 1982 1996
imp 1997 89
imp 750 270
imp 397 1999
all 2000
imp 2001 89
imp 528 2002
imp 2003 89
imp 2004 89
imp 393 2005
imp 2006 89
imp 2007 1976
imp 1998 2008
= 5 137
imp 1425 2010
= 241 746
imp 2012 89
all 2013
imp 2014 89
= 179 746
imp 2016 89
all 2017
imp 2018 89
+ 876 17
= 2020 454
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
imp 2015 2027
imp 2028 89
imp 2011 2029
imp 2030 89
imp 871 270
imp 393 2032
all 2033
imp 2034 89
imp 750 2035
imp 2036 89
imp 2037 89
imp 270 2038
imp 2039 89
imp 871 1999
all 2041
imp 2042 89
imp 528 2043
imp 2044 89
imp 2045 89
imp 750 2046
imp 2047 89
imp 2040 2048
imp 2031 2049
all 2050
= 746 0
imp 2052 669
= 241 867
imp 2054 89
all 2055
imp 2056 89
= 179 867
imp 2058 89
all 2059
imp 2060 89
+ 893 17
= 2062 122
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2057 2069
imp 2070 89
imp 2053 2071
imp 2072 89
imp 888 270
imp 393 2074
all 2075
imp 2076 89
imp 871 2077
imp 2078 89
imp 2079 89
imp 270 2080
imp 2081 89
imp 888 407
all 2083
imp 2084 89
imp 393 2085
imp 2086 89
imp 2087 89
imp 871 2088
imp 2089 89
imp 2082 2090
imp 2073 2091
all 2092
all 2093
spec 703 122 858
spec 2094 17 2095
spec 2051 5 2096
spec 2009 1 2097
mp 690 2098 858
mp 545 2099 858
mp 698 1980 2100
intro 2101
mp 1979 858 2102
intro 2103
gen 2104
mp 1884 1968 2105
intro 2106
dne 2107
mp 1882 858 2108
intro 2109
gen 2110
mp 1877 1879 2111
intro 2112
dne 2113
mp 711 858 2114
intro 2115
subst 1851 0 5 1483 1855
mp 1837 1838 2117
intro 2118
mp 711 858 2119
intro 2120
mp 1207 2116 2121
intro 2122
dne 2123
intro 2124
gen 2125
gen 2126
intro 2127
gen 2128
mp 1821 1862 2129
mp 715 1812 2130
intro 2131
imp 528 1999
all 2133
imp 2134 89
imp 528 2135
imp 2136 89
imp 2137 89
imp 397 2138
imp 2139 89
imp 2140 1976
imp 750 398
all 2142
imp 2143 89
imp 270 2144
imp 2145 89
imp 2146 89
imp 528 2147
imp 2148 89
imp 393 1999
all 2150
imp 2151 89
imp 528 2152
imp 2153 89
imp 2154 89
imp 270 2155
imp 2156 89
imp 2149 2157
all 2158
spec 418 17 858
spec 2159 122 2160
spec 2141 1 2161
+ 137 457
= 466 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
+ 137 891
+ 454 876
= 2171 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2007 2140
imp 2179 2180
* 867 5
+ 454 2182
+ 122 893
= 2183 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 528 2032
all 2192
imp 2193 89
imp 750 2194
imp 2195 89
imp 2196 89
imp 397 2197
imp 2198 89
imp 2199 2040
imp 2191 2200
all 2201
* 884 5
+ 137 2203
* 884 1
+ 122 2205
= 2204 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 397 2074
all 2214
imp 2215 89
imp 871 2216
imp 2217 89
imp 2218 89
imp 393 2219
imp 2220 89
imp 2221 2082
imp 2213 2222
all 2223
all 2224
spec 550 122 858
spec 2225 5 2226
spec 2202 17 2227
spec 2181 1 2228
imp 1421 335
+ 457 5
= 2231 137
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 624 2236
imp 2237 89
imp 1986 2238
imp 2239 89
imp 2230 2240
imp 2241 89
+ 17 891
= 2243 2172
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2242 2250
= 1 137
imp 359 2252
= 370 454
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 369 2258
imp 2259 89
imp 365 2260
imp 2261 89
imp 2253 2262
imp 2263 89
+ 746 341
= 442 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2264 2272
all 2273
spec 666 17 858
spec 2274 122 2275
spec 2251 5 2276
mp 690 2277 858
mp 2170 2229 2278
mp 545 2279 858
mp 537 2162 2280
intro 2281
intro 2282
gen 2283
gen 2284
gen 2285
gen 2286
mp 704 2132 2287
intro 2288
imp 334 201
+ 158 1
= 2291 137
imp 2292 89
imp 556 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 340 2298
imp 2299 89
imp 2290 2300
imp 2301 89
imp 2302 89
all 2303
= 320 454
imp 2305 89
imp 319 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 365 2311
imp 2312 89
imp 575 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
spec 583 17 858
spec 2318 5 2319
+ 454 490
= 489 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
spec 2326 1 858
+ 5 70
* 17 0
+ 122 2331
= 2330 2332
spec 658 0 858
= 442 1
+ 158 17
= 2336 1
* 122 0
+ 137 2338
= 1 2339
= 2339 1
+ 122 0
add0 122
law 2343
= 2339 138
mul0 17
law 2346
refl 2332
law 2348
subst 2345 2331 0 2347 2349
subst 2341 2342 122 2344 2350
subst 2340 2332 122 2351 2349
= 5 122
imp 334 2353
= 179 122
imp 2355 89
all 2356
imp 2357 89
+ 341 17
= 2359 137
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 340 2366
imp 2367 89
imp 2354 2368
imp 2369 89
imp 668 359
= 157 454
imp 2372 89
imp 624 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 674 2378
imp 2379 89
imp 2371 2380
imp 2381 89
imp 668 2252
+ 490 5
= 2384 454
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 556 2389
imp 2390 89
imp 674 2391
imp 2392 89
imp 2383 2393
imp 2394 89
imp 2395 2292
imp 2382 2396
imp 1421 359
= 7 746
imp 2399 89
all 2400
imp 2401 89
+ 1369 1
= 2403 746
imp 2404 89
imp 2402 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 1986 2410
imp 2411 89
imp 2398 2412
imp 2413 89
= 1 454
imp 1421 2415
= 2231 746
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 624 2421
imp 2422 89
imp 1986 2423
imp 2424 89
imp 2416 2425
imp 2426 89
imp 2427 626
imp 2414 2428
all 2429
= 558 867
imp 2431 89
imp 556 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 340 2437
imp 2438 89
imp 552 2439
imp 2440 89
= 1 746
imp 334 2442
= 342 867
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 319 2448
imp 2449 89
imp 340 2450
imp 2451 89
imp 2443 2452
imp 2453 89
= 320 746
imp 2454 2455
imp 2441 2456
all 2457
all 2458
spec 654 122 858
spec 2459 17 2460
spec 2430 1 2461
spec 2397 5 2462
mp 2302 2463 858
mp 2370 2464 858
subst 2337 122 2332 2352 2465
+ 909 5
= 1 2336
= 2336 42
refl 370
law 2470
subst 2469 70 909 951 2471
subst 2468 370 2467 2472 2471
+ 5 909
= 25 42
spec 15 5 858
spec 2475 909 2476
= 442 25
refl 2330
law 2479
subst 2478 70 909 951 2480
subst 2335 2474 2467 2477 2481
subst 2335 2467 370 2473 2482
subst 2335 370 2332 2466 2483
mp 2333 2334 2484
intro 2485
mp 660 2329 2486
intro 2487
mp 2328 858 2488
intro 2489
gen 2490
mp 2304 2320 2491
intro 2492
dne 2493
intro 2494
gen 2495
gen 2496
gen 2497
mp 667 2289 2498
intro 2499
imp 668 334
+ 615 1
= 2502 454
imp 2503 89
imp 624 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 674 2509
imp 2510 89
imp 2501 2511
imp 2512 89
imp 2395 562
imp 2513 2514
imp 674 2515
imp 2427 629
imp 2414 2517
imp 1986 2518
all 2519
imp 2455 89
imp 319 2521
imp 2522 89
imp 2454 2523
imp 2441 2524
imp 340 2525
all 2526
all 2527
spec 648 122 858
spec 2528 17 2529
spec 2520 5 2530
spec 2516 1 2531
mp 340 2532 1957
mp 569 2533 858
mp 353 2534 858
mp 321 858 858
intro 2536
intro 2537
mp 323 2535 2538
intro 2539
dne 2540
mp 321 858 2541
intro 2542
+ 557 5
= 2544 1
mp 336 858 858
intro 2546
intro 2547
mp 352 858 2548
intro 2549
dne 2550
mp 334 2551 858
spec 3 1 858
= 2544 13
= 557 1
* 0 5
spec 49 5 858
= 557 909
refl 69
law 2559
subst 2558 17 0 858 2560
subst 2555 2556 0 2557 2561
refl 320
law 2563
subst 2554 69 0 2562 2564
subst 2545 2 1 2553 2565
subst 2545 1 122 2552 2566
mp 321 858 2567
intro 2568
mp 732 2543 2569
intro 2570
dne 2571
intro 2572
intro 2573
gen 2574
gen 2575
gen 2576
gen 2577
mp 655 2500 2578
intro 2579
mp 566 858 858
intro 2581
intro 2582
mp 568 858 2583
intro 2584
dne 2585
mp 340 2586 858
= 2544 137
imp 2588 89
imp 678 2589
imp 2590 89
= 679 454
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 678 2596
imp 2597 89
imp 614 2593
imp 2599 89
+ 1534 1
= 2601 746
imp 2602 89
imp 2402 2603
imp 2604 89
= 122 1
imp 669 89
imp 2606 2607
= 179 454
imp 2609 89
all 2610
imp 2611 89
+ 615 5
= 2613 454
imp 2614 89
imp 2612 2615
imp 2616 89
= 610 746
imp 2618 89
all 2619
imp 2620 89
+ 1534 17
= 2622 746
imp 2623 89
imp 2621 2624
imp 2625 89
+ 455 1
= 2627 746
imp 2628 89
imp 2402 2629
imp 2630 89
= 137 5
imp 2632 632
imp 2633 89
imp 2631 2634
imp 2626 2635
= 589 867
imp 2637 89
all 2638
imp 2639 89
* 746 454
+ 2641 122
= 2642 867
imp 2643 89
imp 2640 2644
imp 2645 89
= 7 867
imp 2647 89
all 2648
imp 2649 89
+ 891 1
= 2651 867
imp 2652 89
imp 2650 2653
imp 2654 89
= 454 5
imp 2606 89
imp 2656 2657
imp 2658 89
imp 2655 2659
imp 2646 2660
all 2661
= 610 884
imp 2663 89
all 2664
imp 2665 89
* 867 746
+ 2667 17
= 2668 884
imp 2669 89
imp 2666 2670
imp 2671 89
= 7 884
imp 2673 89
all 2674
imp 2675 89
+ 2182 1
= 2677 884
imp 2678 89
imp 2676 2679
imp 2680 89
= 746 5
imp 2682 632
imp 2683 89
imp 2681 2684
imp 2672 2685
all 2686
all 2687
v n9
= 610 2689
imp 2690 89
all 2691
imp 2692 89
* 884 122
+ 2694 17
= 2695 2689
imp 2696 89
imp 2693 2697
imp 2698 89
= 7 2689
imp 2700 89
all 2701
imp 2702 89
+ 2203 1
= 2704 2689
imp 2705 89
imp 2703 2706
imp 2707 89
imp 2708 634
imp 2699 2709
all 2710
all 2711
all 2712
v n10
= 616 2714
imp 2715 89
imp 614 2716
imp 2717 89
= 625 2714
imp 2719 89
imp 624 2720
imp 2721 89
imp 2722 634
imp 2718 2723
all 2724
all 2725
all 2726
all 2727
spec 641 454 858
spec 2728 137 2729
spec 2713 122 2730
spec 2688 5 2731
spec 2662 1 2732
spec 2636 17 2733
mp 2617 2734 858
mp 2600 2735 858
mp 669 858 858
intro 2737
intro 2738
mp 2608 2736 2739
intro 2740
dne 2741
subst 2605 5 17 2742 858
intro 2743
mp 614 858 858
mp 2592 2745 858
intro 2746
mp 2600 2744 2747
mp 620 858 2748
intro 2749
gen 2750
mp 2594 858 2751
intro 2752
dne 2753
intro 2754
mp 2595 858 858
intro 2756
intro 2757
mp 2597 858 2758
intro 2759
dne 2760
mp 2595 2755 2761
intro 2762
mp 678 858 858
intro 2764
intro 2765
mp 2597 858 2766
intro 2767
dne 2768
mp 678 2763 2769
intro 2770
imp 668 2010
imp 674 2598
imp 2773 89
imp 2772 2774
mp 2773 858 858
intro 2776
intro 2777
mp 2775 858 2778
intro 2779
dne 2780
mp 674 2781 858
mp 2598 2771 2782
intro 2783
mp 559 858 858
intro 2785
intro 2786
mp 561 858 2787
intro 2788
dne 2789
mp 559 2784 2790
intro 2791
mp 556 858 858
intro 2793
intro 2794
mp 561 858 2795
intro 2796
dne 2797
mp 556 2792 2798
intro 2799
mp 562 2800 858
mp 2591 858 2801
intro 2802
gen 2803
mp 564 2587 2804
intro 2805
dne 2806
intro 2807
intro 2808
intro 2809
gen 2810
gen 2811
gen 2812
gen 2813
mp 649 2580 2814
intro 2815
= 454 203
imp 2817 89
all 2818
spec 290 137 858
= 241 297
imp 2821 89
all 2822
imp 2823 89
= 241 588
imp 2825 89
all 2826
imp 2827 89
= 589 5
imp 2829 89
all 2830
imp 2831 89
imp 2832 245
imp 2828 2833
imp 118 245
imp 365 2835
all 2836
spec 135 51 858
spec 2837 178 2838
spec 2834 137 2839
imp 112 295
spec 185 0 858
spec 2841 17 2842
mp 1943 2843 1950
mp 2824 2840 2844
intro 2745
intro 2846
mp 619 858 2847
intro 2848
dne 2849
mp 614 2845 2850
mp 1986 2820 2851
= 137 17
imp 630 89
imp 2853 2854
imp 2855 89
= 589 6
imp 2857 89
all 2858
imp 2859 89
* 203 137
+ 2861 122
= 2862 746
imp 2863 89
imp 2860 2864
imp 2865 89
* 203 17
+ 2867 5
= 2868 746
imp 2869 89
imp 183 2870
imp 2871 89
= 123 454
imp 2873 89
all 2874
imp 2875 89
+ 454 1
= 2877 122
imp 2878 89
all 2879
imp 2880 89
+ 746 1
= 2882 5
imp 2883 89
all 2884
imp 2885 89
= 8 746
imp 2887 89
all 2888
imp 2889 89
= 454 1
imp 2890 2891
imp 2886 2892
spec 224 137 858
spec 2893 17 2894
= 610 178
imp 2896 89
all 2897
imp 2898 89
* 6 122
+ 2900 17
= 2901 867
+ 58 137
= 2903 867
imp 2904 1888
imp 2902 2905
imp 2899 2906
= 589 297
imp 2908 89
all 2909
imp 2910 89
* 178 5
+ 2912 122
= 2913 884
* 178 1
+ 2915 454
= 2916 884
imp 2917 214
imp 2914 2918
imp 2911 2919
all 2920
+ 590 1
= 2922 588
imp 2923 89
all 2924
imp 2925 89
* 297 5
+ 2927 137
= 2928 2689
+ 302 17
= 2930 2689
imp 2931 214
imp 2929 2932
imp 2926 2933
all 2934
all 2935
= 596 2714
= 599 2714
imp 2938 214
imp 2937 2939
imp 594 2940
all 2941
all 2942
all 2943
v n11
= 596 2945
= 599 2945
imp 2947 214
imp 2946 2948
imp 594 2949
all 2950
all 2951
all 2952
all 2953
spec 608 746 858
spec 2954 1 2955
spec 2944 5 2956
spec 2936 122 2957
spec 2921 17 2958
spec 2907 137 2959
mp 183 2960 858
mp 2869 2961 858
mp 2863 2962 858
mp 2881 2895 2963
= 2922 178
imp 2965 89
all 2966
imp 2967 89
* 6 454
+ 2969 137
= 2970 867
+ 58 17
= 2972 867
imp 2973 2890
imp 2971 2974
imp 2968 2975
s 746
+ 2977 1
= 2978 297
imp 2979 89
all 2980
imp 2981 89
+ 2912 454
= 2983 884
+ 2915 122
= 2985 884
imp 2986 214
imp 2984 2987
imp 2982 2988
all 2989
s 867
+ 2991 1
= 2992 588
imp 2993 89
all 2994
imp 2995 89
+ 2927 746
= 2997 2689
imp 2998 2932
imp 2996 2999
all 3000
all 3001
spec 2944 122 2956
spec 3002 5 3003
spec 2990 137 3004
spec 2976 17 3005
mp 2860 3006 858
mp 2863 3007 858
mp 2869 3008 858
mp 2876 2964 3009
mp 2853 858 3010
+ 2861 5
= 2862 3012
+ 1 137
= 3014 42
imp 3015 2853
+ 1 454
= 3017 13
imp 3018 2656
all 3019
spec 46 122 858
spec 3020 5 3021
spec 3016 2861 3022
= 2970 1
= 867 1
= 2901 2972
refl 137
law 3027
subst 2415 137 17 3010 3028
refl 2868
law 3030
subst 3026 17 137 3029 3031
= 1 2901
subst 3033 2868 746 858 3031
subst 3025 2868 3012 3032 3034
subst 3024 746 3012 3035 858
mp 3013 3023 3036
mp 630 3011 3037
intro 3038
intro 3039
mp 2869 858 858
intro 3041
intro 3042
mp 2871 858 3043
intro 3044
dne 3045
mp 2869 3040 3046
intro 3047
mp 183 858 858
intro 3049
intro 3050
mp 2871 858 3051
intro 3052
dne 3053
mp 183 3048 3054
intro 3055
+ 948 17
= 3057 867
imp 3058 89
imp 1925 3059
imp 3060 89
subst 3061 454 203 858 858
mp 2872 3056 3062
intro 3063
mp 2863 858 858
intro 3065
intro 3066
mp 2865 858 3067
intro 3068
dne 3069
mp 2863 3064 3070
intro 3071
mp 2860 858 858
intro 3073
intro 3074
mp 2865 858 3075
intro 3076
dne 3077
mp 2860 3072 3078
intro 3079
= 2922 5
imp 3081 89
all 3082
imp 3083 89
+ 1537 137
= 3085 867
imp 3086 89
imp 3084 3087
imp 3088 89
subst 3089 454 203 858 858
mp 2866 3080 3090
mp 2856 858 3091
intro 3092
gen 3093
mp 2819 2852 3094
intro 3095
dne 3096
intro 3097
intro 3098
gen 3099
gen 3100
gen 3101
gen 3102
gen 3103
gen 3104
mp 642 2816 3105
intro 3106
* 590 17
+ 3108 137
s 3109
+ 3110 1
= 3111 3109
imp 3112 89
all 3113
imp 3114 89
spec 191 596 858
* 590 5
+ 3117 122
+ 3118 1
= 3119 3109
imp 3120 89
all 3121
imp 3122 89
= 3111 3118
imp 3124 89
all 3125
imp 3126 89
* 2977 122
+ 3128 454
s 3129
+ 3130 1
* 2977 17
+ 3132 137
= 3131 3133
imp 3134 89
all 3135
imp 3136 89
+ 3133 1
= 3138 5
imp 3139 89
all 3140
imp 3141 89
= 3131 5
imp 3143 89
all 3144
imp 3145 89
imp 3142 3146
imp 3137 3147
* 2991 137
+ 3149 746
s 3150
+ 3151 1
= 3152 17
imp 3153 89
all 3154
imp 3155 89
= 3152 5
imp 3157 89
all 3158
imp 3159 89
imp 118 3160
imp 3156 3161
all 3162
s 596
spec 135 3164 858
spec 3163 599 3165
spec 3148 596 3166
+ 3108 590
+ 3168 1
= 3169 3118
imp 3170 89
all 3171
imp 3172 89
= 3111 3168
imp 3174 89
all 3175
imp 3176 89
+ 3128 2977
= 3131 3178
imp 3179 89
all 3180
imp 3181 89
+ 3178 1
= 3183 5
imp 3184 89
all 3185
imp 3186 89
imp 3187 3146
imp 3182 3188
+ 595 588
spec 3163 3190 3165
spec 3189 599 3191
+ 3108 588
+ 3193 1
= 3194 3168
imp 3195 89
all 3196
imp 3197 89
= 3111 3193
imp 3199 89
all 3200
imp 3201 89
+ 3128 590
= 3131 3203
imp 3204 89
all 3205
imp 3206 89
+ 3203 1
= 3208 5
imp 3209 89
all 3210
imp 3211 89
imp 3212 3146
imp 3207 3213
+ 595 297
spec 3163 3215 3165
spec 3214 3190 3216
= 3164 3215
= 3110 1
imp 3219 3146
spec 120 3164 858
spec 3220 3215 3221
= 1 3193
addS 595 122
law 3224
refl 3215
law 3226
subst 3223 3215 3164 3225 3227
mp 3218 3222 3228
mp 3202 3217 3229
+ 3108 1
= 3231 3108
imp 3232 89
all 3233
imp 3234 89
+ 3128 1
= 3236 3128
imp 3237 89
all 3238
imp 3239 89
+ 3128 5
= 3208 3241
imp 3242 89
all 3243
imp 3244 89
imp 3084 3245
imp 3240 3246
+ 3149 1
= 3248 3149
imp 3249 89
all 3250
imp 3251 89
+ 3149 17
+ 3253 1
+ 3149 5
= 3254 3255
imp 3256 89
all 3257
imp 3258 89
imp 118 3259
imp 3252 3260
all 3261
s 884
* 3263 454
+ 3264 1
= 3265 122
imp 3266 89
all 3267
imp 3268 89
+ 3264 17
+ 3270 1
= 3271 145
imp 3272 89
all 3273
imp 3274 89
imp 118 3275
imp 3269 3276
all 3277
all 3278
spec 154 595 858
spec 3279 595 3280
spec 3262 297 3281
spec 3247 588 3282
spec 107 595 858
mp 3235 3283 3284
mp 594 3285 858
mp 3198 3230 3286
mp 3177 3192 3287
+ 3117 1
= 3289 3118
imp 3290 89
all 3291
imp 3292 89
= 3169 3117
imp 3294 89
all 3295
imp 3296 89
= 3183 3132
imp 3298 89
all 3299
imp 3300 89
+ 3132 1
= 3302 5
imp 3303 89
all 3304
imp 3305 89
imp 3306 3187
imp 3301 3307
+ 3149 2991
+ 3309 1
= 3310 17
imp 3311 89
all 3312
imp 3313 89
= 3310 5
imp 3315 89
all 3316
imp 3317 89
imp 118 3318
imp 3314 3319
all 3320
spec 135 3190 858
spec 3321 598 3322
spec 3308 599 3323
* 590 178
+ 3325 1
= 3326 3117
imp 3327 89
all 3328
imp 3329 89
= 3169 3325
imp 3331 89
all 3332
imp 3333 89
* 2977 297
= 3183 3335
imp 3336 89
all 3337
imp 3338 89
+ 3335 1
= 3340 5
imp 3341 89
all 3342
imp 3343 89
imp 3344 3187
imp 3339 3345
* 588 6
spec 3321 3347 3322
spec 3346 598 3348
= 3190 3347
= 3168 1
imp 3351 3187
spec 120 3190 858
spec 3352 3347 3353
= 1 3325
mulS 588 5
law 3356
refl 3347
law 3358
subst 3355 3347 3190 3357 3359
mp 3350 3354 3360
mp 3334 3349 3361
= 2922 590
imp 3363 89
all 3364
imp 3365 89
= 2978 2977
imp 3367 89
all 3368
imp 3369 89
* 2977 5
= 3340 3371
imp 3372 89
all 3373
imp 3374 89
imp 1925 3375
imp 3370 3376
= 2992 2991
imp 3378 89
all 3379
imp 3380 89
* 2991 17
+ 3382 1
* 2991 5
= 3383 3384
imp 3385 89
all 3386
imp 3387 89
imp 118 3388
imp 3381 3389
all 3390
+ 3263 1
= 3392 122
imp 3393 89
all 3394
imp 3395 89
* 3263 17
+ 3397 1
= 3398 158
imp 3399 89
all 3400
imp 3401 89
imp 118 3402
imp 3396 3403
all 3404
all 3405
spec 167 588 858
spec 3406 588 3407
spec 3391 6 3408
spec 3377 1 3409
spec 107 588 858
mp 3366 3410 3411
mp 196 3412 858
mp 3330 3362 3413
mp 3297 3324 3414
= 599 599
spec 3291 17 858
refl 599
law 3418
mp 3416 3417 3419
intro 3420
mp 3293 3415 3421
mp 3173 3288 3422
mp 3127 3167 3423
= 599 596
= 3118 1
imp 3426 3142
spec 120 599 858
spec 3427 596 3428
= 1 3109
refl 596
law 3431
subst 3430 596 454 858 3432
subst 3426 454 596 3433 858
mp 3425 3429 3434
mp 3123 3424 3435
mp 3115 3116 3436
intro 3437
imp 214 89
spec 586 1 858
spec 585 5 3440
mp 3439 3441 858
mp 196 3438 3442
intro 3443
dne 3444
intro 3445
intro 3446
intro 3447
gen 3448
gen 3449
gen 3450
gen 3451
gen 3452
gen 3453
mp 609 3107 3454
intro 3455
imp 1863 89
spec 220 1 858
spec 219 5 3458
imp 131 89
= 8 122
imp 3461 89
all 3462
imp 3463 89
imp 3460 3464
spec 216 5 858
spec 3465 1 3466
mp 210 3467 858
mp 214 3459 3468
imp 631 131
spec 120 5 858
spec 3470 1 3471
refl 1
law 3473
subst 1863 1 5 858 3474
mp 114 3472 3475
mp 118 858 3476
intro 3477
mp 3457 3469 3478
intro 3479
gen 3480
gen 3481
mp 587 3456 3482
intro 3483
= 320 137
imp 3485 89
imp 319 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 245 3494
spec 332 5 858
spec 3495 1 3496
spec 1947 1 1948
spec 112 1 858
mp 112 3498 3499
subst 201 0 1 858 1953
mp 201 858 3501
intro 3502
mp 1945 3500 3503
mp 245 3497 3504
imp 2304 89
imp 668 201
imp 629 89
all 3508
imp 3509 89
imp 674 3510
imp 3511 89
imp 3507 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
spec 3515 5 858
imp 562 2513
imp 629 2414
all 3520
imp 2523 2441
all 3522
all 3523
spec 573 122 858
spec 3524 17 3525
spec 3521 5 3526
spec 3519 1 3527
mp 324 3528 858
mp 569 3518 3529
intro 3530
mp 3517 858 3531
intro 3532
gen 3533
mp 326 858 3534
intro 3535
dne 3536
mp 3506 858 3537
intro 3538
gen 3539
mp 329 3505 3540
intro 3541
dne 3542
mp 582 858 3543
intro 3544
= 0 0
imp 201 3546
* 5 0
+ 3548 1
= 3549 17
imp 3550 89
imp 369 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 245 3556
imp 3557 89
imp 3547 3558
imp 3559 89
spec 580 0 858
intro 1953
mp 3547 858 3562
imp 245 1945
spec 199 0 858
spec 3564 1 3565
mp 245 3566 858
subst 1863 1 0 858 3474
mp 1944 3567 3568
intro 3569
dne 3570
intro 3571
mp 3557 3563 3572
intro 3573
mp 3560 3561 3574
intro 3575
mp 582 858 3576
intro 3577
mp 202 3545 3578
intro 3579
dne 3580
gen 3581
gen 3582
mp 584 3484 3583
intro 3584
spec 3564 17 3565
= 241 178
imp 3587 89
all 3588
imp 3589 89
imp 196 245
imp 3590 3591
spec 2837 203 2838
spec 3592 17 3593
spec 2841 1 2842
mp 112 3595 3499
mp 295 3594 3596
mp 323 858 1961
intro 3598
dne 3599
mp 319 3597 3600
mp 340 3586 3601
refl 17
law 3603
subst 335 17 0 858 3604
mp 1938 3602 3605
intro 3606
dne 3607
intro 3608
mp 552 858 3609
spec 563 1 858
mp 324 3611 858
intro 3612
intro 3613
mp 566 3610 3614
intro 3615
intro 3616
gen 3617
gen 3618
gen 3619
gen 3620
mp 574 3585 3621
intro 3622
+ 122 69
+ 0 70
= 3624 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
spec 452 1 858
spec 451 5 3633
+ 137 69
= 3635 3625
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
+ 137 70
= 3624 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
+ 137 158
+ 454 341
= 3651 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
+ 454 158
+ 17 341
= 3660 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 3651 3661
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3668 3675
imp 3659 3676
+ 454 488
= 3678 500
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 3678 491
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 498 3692
imp 3685 3693
all 3694
spec 486 1 858
spec 485 5 3696
spec 3695 17 3697
spec 3677 0 3698
+ 122 70
= 3635 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
= 442 3652
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3668 3714
spec 510 1 858
spec 509 17 3716
spec 3715 5 3717
= 70 454
imp 3719 89
all 3720
imp 3721 89
+ 454 891
+ 17 876
= 3723 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 3668
imp 3722 3732
= 341 746
imp 3734 89
all 3735
imp 3736 89
+ 122 2182
+ 17 893
= 3738 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 498
imp 3737 3747
all 3748
spec 520 1 858
spec 519 122 3750
spec 3749 17 3751
spec 3733 5 3752
mp 534 858 858
intro 3754
intro 3755
mp 536 858 3756
intro 3757
dne 3758
mp 397 858 858
intro 3760
intro 3761
mp 533 3759 3762
intro 3763
dne 3764
mp 397 3753 3765
mp 465 3766 858
mp 3707 3718 3767
mp 3650 3699 3768
spec 523 1 858
spec 522 17 3770
mp 393 858 858
intro 3772
intro 3773
mp 536 858 3774
intro 3775
dne 3776
mp 393 3771 3777
mp 3642 3769 3778
mp 3632 3634 3779
mp 270 858 3780
mp 397 858 3765
imp 750 393
imp 528 3783
all 3784
imp 3785 89
imp 3722 3786
imp 3787 89
imp 3788 89
imp 1119 3789
mp 3788 858 858
intro 3791
intro 3792
mp 3790 858 3793
intro 3794
dne 3795
mp 3785 858 858
intro 3797
intro 3798
mp 3787 3796 3799
intro 3800
dne 3801
spec 3784 1 3802
+ 454 69
= 3804 3625
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
spec 451 122 3633
= 3804 3643
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
+ 746 158
= 3820 3652
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
= 3820 3661
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3668 3834
imp 3827 3835
+ 867 488
= 3837 500
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
= 3837 491
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 498 3851
imp 3844 3852
all 3853
spec 485 122 3696
spec 3854 17 3855
spec 3836 0 3856
+ 454 70
= 3635 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
spec 3715 122 3717
= 70 746
imp 3867 89
all 3868
imp 3869 89
= 2183 3739
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 3668
imp 3870 3878
= 341 867
imp 3880 89
all 3881
imp 3882 89
+ 122 2203
+ 17 2205
= 3884 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 498
imp 3883 3893
all 3894
spec 519 137 3750
spec 3895 17 3896
spec 3879 122 3897
mp 528 3898 858
+ 137 876
= 3723 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
+ 746 2182
= 3908 3739
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
+ 17 2182
+ 746 893
= 3916 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3915 3924
+ 17 2203
= 3926 2206
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3892 3933
all 3934
spec 510 137 858
spec 3935 122 3936
spec 3925 17 3937
mp 3907 3938 858
mp 2179 3899 3939
mp 3865 3866 3940
mp 3819 3857 3941
mp 393 3771 858
mp 3642 3942 3943
mp 3811 3812 3944
mp 397 3803 3945
mp 528 3946 858
intro 3947
intro 3948
gen 3949
mp 539 3782 3950
intro 3951
mp 542 3781 3952
intro 3953
intro 3954
intro 3955
gen 3956
gen 3957
gen 3958
gen 3959
mp 551 3623 3960
intro 3961
+ 0 490
= 489 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
+ 17 2338
= 3971 443
imp 3972 89
all 3973
imp 3974 89
spec 3968 0 858
+ 5 2331
= 3977 3625
spec 3973 1 858
= 3971 1
+ 0 158
= 1 3981
= 3981 1
+ 0 909
spec 3 909 858
= 3981 2
refl 3625
law 3987
subst 3986 70 909 951 3988
subst 3983 3984 909 3985 3989
subst 3982 3625 909 3990 3988
subst 937 909 3625 3991 951
subst 947 70 5 858 953
subst 631 70 3625 3992 3993
+ 5 0
add0 5
law 3996
= 3971 25
refl 3977
law 3999
subst 3998 2331 0 2347 4000
subst 3980 3995 5 3997 4001
subst 3980 5 3625 3994 4002
mp 3978 3979 4003
intro 4004
mp 3975 3976 4005
intro 4006
mp 3970 858 4007
intro 4008
gen 4009
mp 255 858 4010
intro 4011
dne 4012
intro 4013
gen 4014
gen 4015
mp 524 3962 4016
intro 4017
+ 122 876
= 2171 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
+ 137 893
= 2183 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
+ 746 2203
+ 454 2205
= 4035 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
* 867 557
+ 454 4044
= 4045 4027
imp 4046 89
all 4047
imp 4048 89
spec 4041 69 858
* 746 69
+ 137 4051
* 746 70
+ 122 4053
= 4052 4054
spec 4047 70 858
= 4045 1
* 1376 5
+ 137 4058
* 867 122
* 4060 17
+ 454 4061
= 4062 1
+ 454 1376
= 4064 1
= 2171 1
+ 122 1377
* 4060 5
+ 137 4068
= 4069 1
* 17 746
* 1 4071
+ 4072 122
* 867 158
+ 137 4074
= 1 4075
= 4075 1
+ 122 4072
= 138 3014
spec 15 122 858
spec 4079 4072 4080
= 4075 138
= 4074 1
* 746 909
* 867 910
= 4085 1
* 1 1376
* 5 4060
= 4088 59
* 1 867
= 893 4090
spec 66 746 858
spec 4091 17 4092
refl 4087
law 4094
subst 4089 1376 4071 4093 4095
* 1 746
* 4097 17
* 5 867
* 4099 1
* 5 893
= 4100 4101
spec 85 746 1651
spec 4102 17 4103
* 876 17
* 2182 122
= 4106 948
spec 4091 1 4092
refl 4105
law 4109
subst 4107 876 4097 4108 4110
= 1 4106
* 2182 1
* 867 59
= 4113 4114
* 2203 1
* 884 59
= 4116 4117
all 4118
spec 86 746 858
spec 4119 1 4120
spec 4115 17 4121
subst 4112 4105 4084 4122 4110
subst 4086 4105 4098 4111 4123
subst 4086 4098 4087 4104 4124
subst 4086 4087 4072 4096 4125
= 4074 893
refl 4053
law 4128
subst 4127 70 909 951 4129
subst 4083 4084 4072 4126 4130
refl 4054
law 4132
subst 4082 4053 4072 4131 4133
subst 4077 4078 4073 4081 4134
subst 4076 4054 4073 4135 4133
= 4069 138
= 4068 1
* 4071 1
* 122 867
* 4140 5
= 4141 1
* 17 4097
* 122 4099
= 4144 1
* 909 746
spec 1677 746 1678
* 70 746
* 158 867
= 4149 4090
refl 4148
law 4151
subst 4150 70 909 951 4152
= 1 4149
spec 1556 746 1688
subst 4154 4148 4143 4155 4152
subst 4145 4148 4146 4153 4156
subst 4145 4146 4072 4147 4157
* 17 876
* 122 2182
= 4160 341
refl 4159
law 4162
subst 4161 876 4097 4108 4163
* 4140 1
* 122 893
= 4165 4166
spec 1686 746 1687
spec 4167 1 4168
subst 4142 4159 4143 4164 4169
subst 4142 4143 4072 4158 4170
= 4068 64
refl 1377
law 4173
subst 4172 1376 4071 4093 4174
subst 4138 4139 4072 4171 4175
refl 4067
law 4177
subst 4137 1377 4072 4176 4178
subst 4070 4078 4073 4081 4179
subst 4070 4073 4054 4136 4180
+ 137 64
= 2171 4182
= 1 4060
refl 1376
law 4185
subst 4184 1376 454 858 4186
refl 458
law 4188
subst 4183 454 1376 4187 4189
subst 4066 4067 4054 4181 4190
subst 4065 458 4054 4191 858
+ 454 909
= 4062 4193
refl 4059
law 4195
subst 4194 1376 454 858 4196
subst 4063 456 4054 4192 4197
* 5 4071
+ 4199 137
= 1 4062
+ 137 4199
= 2877 3017
spec 15 137 858
spec 4203 4199 4204
= 4062 2877
= 4061 1
* 4071 5
* 4140 17
= 4209 1
* 5 746
* 17 4211
* 17 867
* 122 4213
= 4214 1
* 1145 746
= 1670 1693
spec 1557 17 1558
spec 4217 746 4218
* 69 746
* 557 867
= 4221 4090
spec 949 5 950
refl 4220
law 4224
subst 4222 69 1145 4223 4225
= 1 4221
= 723 1628
spec 1686 5 1687
spec 4228 746 4229
subst 4227 4220 4212 4230 4225
subst 4215 4220 4216 4226 4231
subst 4215 4216 4199 4219 4232
* 17 891
* 867 17
* 122 4235
= 4236 341
spec 4091 5 4092
refl 4234
law 4239
subst 4237 891 4211 4238 4240
spec 4167 5 4168
subst 4210 4234 4212 4241 4242
subst 4210 4212 4199 4233 4243
= 4061 909
refl 4058
law 4246
subst 4245 1376 4071 4093 4247
subst 4207 4208 4199 4244 4248
subst 4206 4058 4199 4249 4196
subst 4063 4202 4200 4205 4250
subst 4201 4059 4200 4251 4196
= 4045 2877
= 4044 1
* 746 1145
* 867 770
= 4256 1
* 5 1376
* 17 4060
= 4259 70
refl 4258
law 4261
subst 4260 1376 4071 4093 4262
* 4211 17
* 4213 1
* 17 893
= 4265 4266
spec 1557 746 1558
spec 4267 17 4268
* 891 17
* 4235 122
= 4271 948
refl 4270
law 4273
subst 4272 891 4211 4238 4274
= 1 4271
* 4235 1
* 867 70
= 4277 4278
spec 4119 5 4120
spec 4279 17 4280
subst 4276 4270 4255 4281 4274
subst 4257 4270 4264 4275 4282
subst 4257 4264 4258 4269 4283
subst 4257 4258 4199 4263 4284
= 4044 893
refl 4051
law 4287
subst 4286 69 1145 4223 4288
subst 4254 4255 4199 4285 4289
refl 4052
law 4291
subst 4253 4051 4199 4290 4292
subst 4057 4202 4200 4205 4293
subst 4057 4200 4059 4252 4294
subst 4057 4059 4054 4198 4295
mp 4055 4056 4296
intro 4297
mp 4049 4050 4298
intro 4299
mp 4043 858 4300
intro 4301
gen 4302
mp 461 858 4303
intro 4304
dne 4305
mp 4034 858 4306
intro 4307
gen 4308
mp 464 858 4309
intro 4310
dne 4311
mp 4026 858 4312
intro 4313
gen 4314
mp 514 858 4315
intro 4316
dne 4317
intro 4318
intro 4319
gen 4320
gen 4321
gen 4322
gen 4323
mp 521 4018 4324
intro 4325
spec 2177 1 858
= 491 489
spec 2165 5 858
+ 137 1369
= 1 4330
refl 489
law 4332
subst 4331 489 491 858 4333
mp 4328 4329 4334
intro 4335
mp 2167 4327 4336
intro 4337
mp 2179 858 4338
intro 4339
gen 4340
mp 494 858 4341
intro 4342
dne 4343
mp 2170 858 4344
intro 4345
gen 4346
mp 497 858 4347
intro 4348
dne 4349
intro 4350
gen 4351
gen 4352
gen 4353
mp 511 4326 4354
intro 4355
= 3723 4019
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
= 3908 4027
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
+ 867 2203
= 4371 4036
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
* 2689 5
+ 884 4379
* 2689 1
+ 746 4381
= 4380 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
* 884 143
+ 867 4390
= 4391 4036
imp 4392 89
all 4393
imp 4394 89
spec 4387 145 858
* 867 145
+ 746 4397
* 867 25
+ 137 4399
= 4398 4400
spec 4393 25 858
= 4391 1
+ 746 4060
+ 4404 2182
* 884 137
+ 867 4406
* 884 17
+ 4407 4408
= 4409 1
+ 454 4235
+ 4411 2182
+ 746 2694
+ 4413 4408
= 4414 1
+ 2183 4235
+ 746 4408
+ 4417 2694
= 4418 1
+ 4027 4235
+ 454 2203
+ 4421 2694
= 4422 1
+ 4213 137
+ 4090 4424
* 884 145
+ 454 4426
= 1 4427
= 4427 1
+ 4090 4213
+ 137 4430
* 5 884
* 122 884
+ 4432 4433
+ 454 4434
= 4435 1
+ 137 4213
+ 4090 4437
+ 454 4433
+ 4432 4439
+ 4432 1
= 4440 4441
spec 4203 4213 4204
refl 4438
law 4444
subst 4442 4437 4424 4443 4445
+ 454 4441
+ 4432 2877
= 4447 4448
+ 746 8
+ 5 2882
= 4450 4451
all 4452
spec 34 137 858
spec 4453 4090 4454
spec 4449 4213 4455
subst 4436 4438 4425 4446 4456
= 4427 2877
= 4426 1
* 867 42
+ 5 122
* 884 4461
= 4462 1
+ 893 4235
+ 2203 2694
= 4465 1
+ 4090 4235
+ 4432 2694
= 4468 4441
* 1 884
= 2205 4470
spec 66 867 858
spec 4471 17 4472
refl 4467
law 4474
subst 4469 4235 4213 4473 4475
+ 1 2694
= 4465 4477
spec 4471 1 4472
refl 4464
law 4480
subst 4478 893 4090 4479 4481
subst 4466 4467 4430 4476 4482
* 884 8
+ 2203 2205
= 4484 4485
* 2689 8
+ 4379 4381
= 4487 4488
all 4489
spec 74 867 858
spec 4490 1 4491
spec 4486 17 4492
subst 4463 4464 4430 4483 4493
= 4426 2205
+ 1 122
= 123 4496
spec 15 17 858
spec 4497 1 4498
refl 4399
law 4500
subst 4495 25 42 4499 4501
subst 4459 4460 4430 4494 4502
refl 4400
law 4504
subst 4458 4399 4430 4503 4505
subst 4429 4431 4425 4457 4506
subst 4428 4400 4425 4507 4505
+ 4090 137
+ 4509 4213
+ 4432 454
+ 4511 4433
= 4512 1
+ 4511 1
= 4514 4448
* 17 2689
+ 4516 5
+ 4517 1
+ 4516 8
= 4518 4519
all 4520
spec 23 4090 858
spec 4521 137 4522
spec 4515 4213 4523
subst 4513 4438 4425 4446 4524
+ 4509 4235
+ 4511 2694
= 4527 4514
refl 4526
law 4529
subst 4528 4235 4213 4473 4530
= 4422 4477
= 4421 1
+ 137 4090
spec 4203 4090 4204
= 4421 2877
refl 4027
law 4537
subst 4536 893 4090 4479 4538
subst 4533 4534 4509 4535 4539
refl 4420
law 4541
subst 4532 4027 4509 4540 4542
subst 4423 4526 4510 4531 4543
subst 4423 4510 4425 4525 4544
subst 4423 4425 4400 4508 4545
= 4418 4477
refl 4416
law 4548
subst 4547 2183 4027 858 4549
subst 4419 4420 4400 4546 4550
+ 4213 454
+ 4099 4552
= 1 4418
+ 4099 454
+ 4555 4213
* 17 884
+ 4557 746
+ 4558 4433
= 4559 1
+ 454 4213
+ 4099 4561
+ 746 4433
+ 4557 4563
+ 4557 1
= 4564 4565
+ 1 746
= 2882 4567
spec 15 454 858
spec 4568 4213 4569
refl 4562
law 4571
subst 4566 4561 4552 4570 4572
+ 4558 1
+ 4557 2882
= 4574 4575
* 122 2689
+ 4577 5
+ 4578 1
+ 4577 8
= 4579 4580
all 4581
spec 23 4099 858
spec 4582 454 4583
spec 4576 4213 4584
subst 4560 4562 4553 4573 4585
+ 4555 4235
+ 4558 2694
= 4588 4574
refl 4587
law 4590
subst 4589 4235 4213 4473 4591
= 4417 1
+ 454 4099
spec 4568 4099 4569
= 4417 2882
spec 4471 5 4472
refl 2183
law 4598
subst 4596 2182 4099 4597 4599
subst 4593 4594 4555 4595 4600
subst 4547 2183 4555 4601 4549
subst 4419 4587 4556 4592 4602
subst 4419 4556 4553 4586 4603
subst 4554 4416 4553 4604 4549
+ 4552 4099
+ 4433 746
+ 4607 4557
= 4608 1
+ 4213 4555
+ 4433 4565
+ 4433 1
+ 4557 4612
= 4611 4613
* 137 2689
+ 4615 8
+ 4615 1
+ 5 4617
= 4616 4618
all 4619
spec 34 4213 858
spec 4620 4099 4621
spec 4614 454 4622
+ 4213 4594
+ 746 4557
+ 4433 4625
= 4626 4612
refl 4624
law 4628
subst 4627 4594 4555 4595 4629
+ 4607 1
+ 4433 2882
= 4631 4632
+ 4615 5
+ 4634 1
= 4635 4616
all 4636
spec 23 4213 858
spec 4637 454 4638
spec 4633 4099 4639
subst 4609 4624 4610 4630 4640
subst 4609 4610 4553 4623 4641
+ 4552 2182
+ 4607 4408
= 4644 4631
refl 4643
law 4646
subst 4645 2182 4099 4597 4647
+ 1 4408
= 4414 4649
= 4413 1
= 4413 2882
refl 4411
law 4653
subst 4652 4235 4213 4473 4654
subst 4651 4561 4552 4570 4655
refl 4412
law 4657
subst 4650 4411 4552 4656 4658
subst 4415 4643 4606 4648 4659
subst 4415 4606 4553 4642 4660
subst 4415 4553 4416 4605 4661
subst 4415 4416 4400 4551 4662
= 4409 4649
refl 4405
law 4665
subst 4664 4404 4411 858 4666
subst 4410 4412 4400 4663 4667
+ 4140 746
+ 4099 4669
= 1 4409
+ 4669 4099
* 137 884
+ 4673 867
+ 4674 4557
= 4675 1
+ 4099 746
+ 4140 4677
+ 4673 4565
+ 4673 1
+ 4557 4680
= 4679 4681
* 454 2689
+ 4683 8
+ 4683 1
+ 5 4685
= 4684 4686
all 4687
spec 34 4140 858
spec 4688 4099 4689
spec 4682 746 4690
+ 746 4099
+ 4140 4692
+ 867 4557
+ 4673 4694
= 4695 4680
+ 867 1
+ 1 867
= 4697 4698
spec 15 746 858
spec 4699 4099 4700
refl 4693
law 4702
subst 4696 4692 4677 4701 4703
+ 4674 1
+ 4673 4697
= 4705 4706
+ 4683 5
+ 4708 1
= 4709 4684
all 4710
spec 23 4140 858
spec 4711 746 4712
spec 4707 4099 4713
subst 4676 4693 4678 4704 4714
subst 4676 4678 4670 4691 4715
+ 4669 2182
+ 4674 4408
= 4718 4705
refl 4717
law 4720
subst 4719 2182 4099 4597 4721
= 4407 1
+ 746 4140
spec 4699 4140 4700
= 4407 4697
spec 4471 122 4472
refl 4404
law 4728
subst 4726 4060 4140 4727 4729
subst 4723 4724 4669 4725 4730
subst 4664 4404 4669 4731 4666
subst 4410 4717 4672 4722 4732
subst 4410 4672 4670 4716 4733
subst 4671 4405 4670 4734 4666
+ 4099 4140
+ 746 4736
+ 4557 4673
+ 867 4738
= 4739 1
+ 4099 4724
+ 867 4673
+ 4557 4742
= 4743 4565
refl 4741
law 4745
subst 4744 4724 4669 4725 4746
+ 867 4565
+ 4557 4697
= 4748 4749
+ 884 8
+ 884 1
+ 5 4752
= 4751 4753
all 4754
spec 34 746 858
spec 4755 4099 4756
spec 4750 4140 4757
subst 4740 4741 4670 4747 4758
= 4391 4697
= 4390 1
* 867 4461
+ 17 137
* 884 4763
= 4764 1
+ 2182 4060
+ 4408 4406
= 4767 1
+ 4099 4060
+ 4557 4406
= 4770 4565
refl 4769
law 4772
subst 4771 4060 4140 4727 4773
+ 1 4406
= 4767 4775
refl 4766
law 4777
subst 4776 2182 4099 4597 4778
subst 4768 4769 4736 4774 4779
* 884 25
+ 4408 2205
= 4781 4782
spec 4490 5 4491
spec 4783 122 4784
subst 4765 4766 4736 4780 4785
= 4390 2205
spec 4079 5 4080
refl 4397
law 4789
subst 4787 145 4461 4788 4790
subst 4761 4762 4736 4786 4791
refl 4398
law 4793
subst 4760 4397 4736 4792 4794
subst 4403 4737 4670 4759 4795
subst 4403 4670 4405 4735 4796
subst 4403 4405 4400 4668 4797
mp 4401 4402 4798
intro 4799
mp 4395 4396 4800
intro 4801
mp 4389 858 4802
intro 4803
gen 4804
mp 4030 858 4805
intro 4806
dne 4807
mp 4378 858 4808
intro 4809
gen 4810
mp 4033 858 4811
intro 4812
dne 4813
mp 4370 858 4814
intro 4815
gen 4816
mp 461 858 4817
intro 4818
dne 4819
mp 4363 858 4820
intro 4821
gen 4822
mp 464 858 4823
intro 4824
dne 4825
intro 4826
intro 4827
gen 4828
gen 4829
gen 4830
gen 4831
mp 487 4356 4832
intro 4833
+ 122 156
= 490 4835
imp 4836 89
all 4837
imp 4838 89
= 490 156
imp 4840 89
all 4841
imp 4842 89
+ 137 5
= 457 4844
imp 4845 89
all 4846
imp 4847 89
= 457 137
imp 4849 89
all 4850
imp 4851 89
imp 4848 4852
imp 854 4853
= 876 18
imp 4855 89
all 4856
imp 4857 89
= 876 17
imp 4859 89
all 4860
imp 4861 89
imp 4858 4862
imp 880 4863
all 4864
spec 440 122 858
spec 4865 17 4866
spec 4854 158 4867
= 158 158
spec 4841 5 858
mp 4869 4870 944
intro 4871
mp 4843 4868 4872
= 341 442
spec 4837 1 858
= 488 1
= 1 4835
refl 442
law 4878
subst 4877 442 443 858 4879
+ 0 488
= 1 4881
= 4881 1
+ 0 948
spec 3 948 858
= 4881 2
refl 443
law 4887
subst 4886 341 948 1657 4888
subst 4883 4884 948 4885 4889
subst 4882 443 948 4890 4888
subst 4876 948 443 4891 1657
subst 4876 443 442 4880 4892
mp 4874 4875 4893
intro 4894
mp 4839 4873 4895
mp 515 858 4896
intro 4897
gen 4898
mp 446 858 4899
intro 4900
dne 4901
mp 423 858 4902
intro 4903
gen 4904
mp 449 858 4905
intro 4906
dne 4907
intro 4908
gen 4909
gen 4910
mp 453 4834 4911
intro 4912
+ 5 17
= 341 4914
imp 4915 89
all 4916
imp 4917 89
= 490 18
imp 4919 89
all 4920
imp 4921 89
imp 4922 841
imp 1729 4923
= 457 18
imp 4925 89
all 4926
imp 4927 89
imp 4928 854
imp 1312 4929
all 4930
spec 435 17 858
spec 4931 1 4932
spec 4924 5 4933
mp 431 4934 858
spec 2475 1 2476
subst 841 8 13 4936 858
mp 4918 4935 4937
intro 4938
intro 4939
gen 4940
gen 4941
gen 4942
mp 441 4913 4943
intro 4944
+ 122 17
= 490 4946
imp 4947 89
all 4948
+ 137 122
+ 4950 1
= 4951 137
imp 4952 89
all 4953
imp 4954 89
spec 102 137 858
subst 880 0 17 3605 4956
intro 4957
= 123 0
imp 4959 89
all 4960
imp 4961 89
spec 278 17 858
+ 122 137
+ 4964 1
+ 0 137
= 4965 4966
imp 4967 89
all 4968
imp 4969 89
+ 4844 1
+ 0 5
= 4971 4972
imp 4973 89
all 4974
imp 4975 89
= 138 0
imp 4977 89
all 4978
imp 4979 89
imp 4976 4980
+ 454 5
+ 4982 1
= 4983 18
imp 4984 89
all 4985
imp 4986 89
= 2877 17
imp 4988 89
all 4989
imp 4990 89
imp 4987 4991
all 4992
spec 176 17 858
spec 4993 0 4994
spec 4981 122 4995
= 4951 4966
imp 4997 89
all 4998
imp 4999 89
= 4965 4950
imp 5001 89
all 5002
imp 5003 89
+ 137 454
+ 5005 1
+ 454 137
= 5006 5007
imp 5008 89
all 5009
imp 5010 89
+ 5007 1
= 5012 5
imp 5013 89
all 5014
imp 5015 89
= 5006 5
imp 5017 89
all 5018
imp 5019 89
imp 5016 5020
imp 5011 5021
+ 0 122
+ 454 746
+ 5024 1
= 5025 17
imp 5026 89
all 5027
imp 5028 89
= 5025 5
imp 5030 89
all 5031
imp 5032 89
imp 118 5033
imp 5029 5034
all 5035
+ 17 122
spec 135 5037 858
spec 5036 4946 5038
spec 5022 5023 5039
= 5037 4946
= 4964 1
imp 5042 5020
spec 120 5037 858
spec 5043 4946 5044
= 1 4950
spec 4079 17 4080
refl 4946
law 5048
subst 5046 4946 5037 5047 5049
mp 5041 5045 5050
mp 5004 5040 5051
= 138 4966
imp 5053 89
all 5054
imp 5055 89
= 5012 454
imp 5057 89
all 5058
imp 5059 89
= 2877 5
imp 5061 89
all 5062
imp 5063 89
imp 5064 5016
imp 5060 5065
+ 746 454
+ 5067 1
= 5068 17
imp 5069 89
all 5070
imp 5071 89
= 5068 5
imp 5073 89
all 5074
imp 5075 89
imp 118 5076
imp 5072 5077
all 5078
spec 135 4946 858
spec 5079 122 5080
spec 5066 5023 5081
mp 4955 5082 858
= 122 5023
imp 855 5064
spec 120 122 858
spec 5085 5023 5086
= 1 4966
spec 3 122 858
refl 5023
law 5090
subst 5088 5023 122 5089 5091
mp 5084 5087 5092
mp 5056 5083 5093
mp 5000 5052 5094
mp 4970 4996 5095
mp 4962 4963 5096
mp 334 4958 5097
intro 5098
= 2627 137
imp 5100 89
all 5101
imp 5102 89
= 4951 455
imp 5104 89
all 5105
imp 5106 89
= 5012 1376
imp 5108 89
all 5109
imp 5110 89
+ 1376 1
= 5112 5
imp 5113 89
all 5114
imp 5115 89
imp 5116 5016
imp 5111 5117
spec 5079 490 5080
spec 5118 122 5119
= 4946 490
= 4950 1
imp 5122 5016
spec 120 4946 858
spec 5123 490 5124
= 1 455
refl 490
law 5127
subst 5126 490 4946 858 5128
mp 5121 5125 5129
mp 5107 5120 5130
= 2403 137
imp 5132 89
all 5133
imp 5134 89
= 2627 1369
imp 5136 89
all 5137
imp 5138 89
* 746 122
= 5112 5140
imp 5141 89
all 5142
imp 5143 89
+ 5140 1
= 5145 5
imp 5146 89
all 5147
imp 5148 89
imp 5149 5116
imp 5144 5150
+ 4060 1
= 5152 17
imp 5153 89
all 5154
imp 5155 89
= 5152 5
imp 5157 89
all 5158
imp 5159 89
imp 118 5160
imp 5156 5161
all 5162
spec 135 490 858
spec 5163 488 5164
spec 5151 122 5165
= 2877 454
imp 5167 89
all 5168
imp 5169 89
= 2882 746
imp 5171 89
all 5172
imp 5173 89
= 5112 891
imp 5175 89
all 5176
imp 5177 89
imp 118 5178
imp 5174 5179
= 4697 867
imp 5181 89
all 5182
imp 5183 89
+ 4235 1
= 5185 2182
imp 5186 89
all 5187
imp 5188 89
imp 118 5189
imp 5184 5190
all 5191
= 4752 122
imp 5193 89
all 5194
imp 5195 89
+ 4408 1
= 5197 158
imp 5198 89
all 5199
imp 5200 89
imp 118 5201
imp 5196 5202
all 5203
all 5204
spec 167 137 858
spec 5205 137 5206
spec 5192 1 5207
spec 5180 5 5208
spec 107 137 858
mp 5170 5209 5210
mp 214 5211 3468
mp 5139 5166 5212
= 488 122
= 1369 1
imp 5215 5149
spec 120 488 858
spec 5216 122 5217
mp 5214 5218 858
mp 5135 5213 5219
mp 5103 5131 5220
mp 4955 5099 5221
mp 1733 858 5222
intro 5223
= 876 137
imp 5225 89
all 5226
imp 5227 89
spec 5226 1 858
= 2163 4950
+ 1 891
= 5231 3014
= 891 137
imp 5232 5233
+ 1 4235
= 5235 13
= 4235 5
imp 5236 5237
all 5238
spec 46 457 858
spec 5239 122 5240
spec 5234 137 5241
= 3723 1
+ 1369 457
+ 5140 891
= 5245 1
* 454 25
* 746 145
= 5248 1
= 5248 876
refl 5247
law 5251
subst 5250 25 5 858 5252
subst 5249 455 4950 858 5253
= 1 5248
* 746 123
+ 5140 876
= 5256 5257
* 867 8
+ 2182 893
= 5259 5260
all 5261
spec 74 454 858
spec 5262 17 5263
spec 5258 1 5264
subst 5255 5247 5244 5265 5252
subst 5246 5247 4950 5254 5266
= 3723 5231
= 1 5140
refl 1369
law 5270
subst 5269 1369 137 858 5271
refl 2163
law 5273
subst 5268 137 1369 5272 5274
subst 5243 5244 4950 5267 5275
mp 5230 5242 5276
mp 1730 5229 5277
intro 5278
mp 5228 858 5279
intro 5280
gen 5281
mp 117 858 5282
intro 5283
dne 5284
mp 1733 858 5285
intro 5286
mp 210 5224 5287
intro 5288
dne 5289
mp 1733 858 5290
intro 5291
gen 5292
mp 4949 858 5293
intro 5294
dne 5295
mp 1729 858 5296
intro 5297
gen 5298
mp 422 858 5299
intro 5300
dne 5301
intro 5302
intro 5303
gen 5304
gen 5305
gen 5306
mp 436 4945 5307
intro 5308
mp 403 858 858
intro 5310
intro 5311
mp 405 858 5312
intro 5313
dne 5314
mp 270 858 858
intro 5316
intro 5317
mp 402 5315 5318
intro 5319
dne 5320
mp 270 858 5321
mp 405 858 3774
intro 5323
dne 5324
mp 393 858 5325
imp 397 393
imp 528 5327
= 70 122
imp 5329 89
all 5330
imp 5331 89
all 5328
imp 5333 89
imp 5332 5334
imp 5335 89
imp 5336 89
imp 1119 5337
mp 5336 858 858
intro 5339
intro 5340
mp 5338 858 5341
intro 5342
dne 5343
mp 5333 858 858
intro 5345
intro 5346
mp 5335 5344 5347
intro 5348
dne 5349
spec 5328 1 5350
mp 397 5351 858
mp 393 5352 858
intro 5353
intro 5354
gen 5355
mp 409 5326 5356
intro 5357
mp 412 5322 5358
intro 5359
intro 5360
gen 5361
gen 5362
gen 5363
mp 419 5309 5364
intro 5365
+ 17 51
+ 5367 1
+ 5 51
= 5368 5369
imp 5370 89
all 5371
imp 5372 89
= 4971 18
imp 5374 89
all 5375
imp 5376 89
= 138 17
imp 5378 89
all 5379
imp 5380 89
imp 5377 5381
all 5382
spec 176 5 858
spec 5383 1 5384
spec 174 51 5385
= 179 5369
imp 5387 89
all 5388
imp 5389 89
= 5368 178
imp 5391 89
all 5392
imp 5393 89
+ 122 51
+ 5395 1
= 5396 297
imp 5397 89
all 5398
imp 5399 89
= 5396 5
imp 5401 89
all 5402
imp 5403 89
imp 1925 5404
imp 5400 5405
+ 1 51
+ 137 51
+ 5408 1
= 5409 17
imp 5410 89
all 5411
imp 5412 89
= 5409 5
imp 5414 89
all 5415
imp 5416 89
imp 118 5417
imp 5413 5418
all 5419
spec 135 5369 858
spec 5420 6 5421
spec 5406 5407 5422
= 5369 6
= 5367 1
imp 5425 5404
spec 120 5369 858
spec 5426 6 5427
+ 51 5
= 1 178
= 178 1
spec 2475 51 2476
= 1 5367
s 3995
+ 17 0
s 5435
= 5436 203
refl 5434
law 5438
subst 5437 3995 5 3997 5439
addS 5 0
law 5441
subst 5425 5434 6 5440 5442
refl 5369
law 5444
subst 5433 5369 6 5443 5445
subst 5431 5369 5429 5432 5446
refl 6
law 5448
subst 5430 6 5429 5447 5449
subst 5425 5429 6 5450 5432
mp 5424 5428 5451
mp 5394 5423 5452
= 7 5369
imp 5454 89
all 5455
imp 5456 89
imp 196 1925
imp 2899 5458
= 589 17
imp 5460 89
all 5461
imp 5462 89
imp 118 2832
imp 5463 5464
all 5465
spec 135 6 858
spec 5466 203 5467
spec 5459 5407 5468
mp 183 5469 858
= 203 5407
= 6 1
imp 5472 196
spec 120 203 858
spec 5473 5407 5474
= 1 5369
spec 15 1 858
spec 14 51 5477
refl 5407
law 5479
subst 5476 5407 241 5478 5480
= 5369 1
+ 1 0
s 5483
= 5434 203
add0 1
law 5486
refl 5484
law 5488
subst 5485 5483 1 5487 5489
addS 1 0
law 5491
subst 5482 5484 203 5490 5492
subst 5476 5407 203 5493 5480
subst 5472 5407 241 5478 5494
subst 5472 241 5407 5481 5495
mp 5471 5475 5496
mp 5457 5470 5497
mp 5390 5453 5498
mp 5373 5386 5499
intro 5500
gen 5501
gen 5502
mp 389 5366 5503
intro 5504
imp 353 89
all 5506
imp 5507 89
imp 2395 89
all 5509
imp 5510 89
spec 5509 1 858
imp 562 2395
imp 629 2427
all 5514
imp 2523 2454
all 5516
all 5517
spec 357 122 858
spec 5518 17 5519
spec 5515 5 5520
spec 5513 1 5521
mp 324 5522 858
mp 353 5512 5523
intro 5524
mp 5511 858 5525
intro 5526
gen 5527
mp 326 858 5528
intro 5529
dne 5530
mp 5508 858 5531
intro 5532
gen 5533
mp 329 3505 5534
intro 5535
dne 5536
mp 384 858 5537
intro 5538
= 5 5
imp 201 5540
+ 59 17
= 5542 17
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 196 5547
imp 5548 89
imp 245 5549
imp 5550 89
imp 5541 5551
imp 5552 89
spec 382 5 858
intro 1482
mp 5541 858 5555
mp 5550 5556 3572
intro 5557
mp 5553 5554 5558
intro 5559
mp 384 858 5560
intro 5561
mp 202 5539 5562
intro 5563
dne 5564
gen 5565
gen 5566
mp 386 5505 5567
intro 5568
mp 336 858 3609
mp 319 858 3600
spec 344 5 858
mp 323 858 2538
intro 5573
dne 5574
mp 321 5572 5575
intro 5576
mp 346 5571 5577
intro 5578
intro 5579
mp 350 5570 5580
intro 5581
intro 5582
gen 5583
gen 5584
gen 5585
gen 5586
mp 358 5569 5587
intro 5588
spec 290 1 858
mp 245 5590 858
imp 2298 89
all 5592
imp 5593 89
imp 2311 89
all 5595
imp 5596 89
subst 360 5 203 858 1482
= 7 178
imp 5599 89
all 5600
imp 5601 89
+ 2915 5
= 5603 137
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
imp 5610 89
all 5611
spec 314 1 858
spec 313 17 5613
+ 2927 1
= 5615 454
imp 5616 89
imp 1905 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
= 7 590
imp 5626 89
all 5627
imp 5628 89
+ 595 1
= 5630 746
imp 5631 89
imp 5629 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
spec 5638 1 858
= 179 297
imp 5642 89
all 5643
imp 5644 89
imp 5645 5605
imp 5646 89
spec 5620 5 858
mp 5645 858 858
mp 5604 5649 858
intro 5650
mp 5647 5648 5651
intro 5652
mp 5622 5641 5653
intro 5654
mp 5640 858 5655
intro 5656
gen 5657
mp 5606 858 5658
intro 5659
dne 5660
intro 5661
mp 5607 858 858
intro 5663
intro 5664
mp 5609 858 5665
intro 5666
dne 5667
mp 5607 5662 5668
intro 5669
mp 5602 858 858
intro 5671
intro 5672
mp 5609 858 5673
intro 5674
dne 5675
mp 5602 5670 5676
intro 5677
mp 5610 5678 858
mp 5625 858 5679
intro 5680
gen 5681
mp 5612 5614 5682
intro 5683
dne 5684
subst 5597 203 5 5598 5685
mp 5594 858 5686
intro 5687
gen 5688
mp 206 5591 5689
intro 5690
dne 5691
intro 5692
gen 5693
gen 5694
mp 333 5589 5695
intro 5696
= 303 178
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 301 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 313 5707
all 5708
= 5603 0
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5602 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
ind 313
+ 58 0
= 5721 0
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 295 5726
imp 5727 89
spec 5717 0 858
spec 295 1 858
mp 295 858 5730
* 203 0
+ 5732 0
= 5733 0
spec 5723 0 858
* 6 0
+ 5736 0
= 5737 1
mul0 203
law 5739
add0 5732
law 5741
subst 5738 5732 0 5740 5742
mp 5734 5735 5743
intro 5744
mp 5725 5731 5745
intro 5746
mp 5728 5729 5747
intro 5748
mp 5719 5720 5749
+ 598 5
= 5751 297
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 1905 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
mp 307 858 858
intro 5762
intro 5763
mp 309 858 5764
intro 5765
dne 5766
* 590 1
+ 5768 5
= 5769 588
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5629 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
= 6 297
imp 5780 89
s 178
+ 5782 1
= 5783 588
imp 5784 89
all 5785
imp 5786 89
+ 598 178
= 5788 297
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5787 5793
imp 5794 89
spec 5777 6 858
= 179 588
imp 5797 89
all 5798
imp 5799 89
imp 5431 89
s 297
+ 5802 1
= 5803 5
imp 5804 89
all 5805
imp 5806 89
imp 5801 5807
imp 1925 5808
spec 220 6 858
spec 5809 297 5810
mp 5800 5811 858
mp 5781 5812 858
mp 5787 858 5813
+ 302 6
= 5815 178
spec 5790 1 858
+ 595 178
= 5818 1
s 303
+ 595 17
s 5821
= 5822 203
refl 5820
law 5824
subst 5823 303 17 858 5825
addS 302 5
law 5827
subst 5819 5820 178 5826 5828
mp 5816 5817 5829
intro 5830
mp 5792 5814 5831
intro 5832
mp 5795 5796 5833
intro 5834
mp 5779 858 5835
intro 5836
+ 598 0
= 5838 297
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 2828 5843
imp 5844 89
spec 5777 0 858
spec 295 122 858
mp 2828 858 5847
* 297 203
+ 5849 0
= 5850 178
spec 5840 203 858
+ 3347 0
= 5853 1
+ 302 297
= 3190 1
+ 64 1
+ 64 178
= 5857 5858
= 1 588
subst 5430 6 297 858 5449
refl 297
law 5862
subst 5860 297 6 5861 5863
+ 58 6
refl 5865
law 5866
subst 5859 6 297 5864 5867
subst 5856 5815 178 5829 5868
mulS 297 1
law 5870
add0 5849
law 5872
subst 5854 5849 5855 5871 5873
subst 5854 5855 178 5869 5874
mp 5851 5852 5875
intro 5876
mp 5842 5848 5877
intro 5878
mp 5845 5846 5879
intro 5880
mp 5779 858 5881
intro 5882
mp 5781 5837 5883
intro 5884
dne 5885
mp 5779 858 5886
intro 5887
gen 5888
mp 306 5767 5889
intro 5890
dne 5891
intro 5892
mp 301 858 858
intro 5894
intro 5895
mp 309 858 5896
intro 5897
dne 5898
mp 301 5893 5899
mp 5761 858 5900
intro 5901
gen 5902
mp 312 858 5903
intro 5904
dne 5905
intro 5906
gen 5907
mp 5709 5750 5908
gen 5909
mp 315 5697 5910
intro 5911
gen 3596
mp 296 5912 5913
intro 5914
spec 208 1 858
mp 202 5916 3570
intro 5917
gen 5918
mp 291 5915 5919
intro 5920
mp 102 858 1489
spec 92 1 858
mp 92 858 5923
intro 858
intro 5925
gen 5926
mp 282 5924 5927
intro 5928
mp 285 5922 5929
intro 5930
gen 5931
mp 289 5921 5932
intro 5933
spec 224 1 858
spec 223 0 5935
mp 277 5936 858
mp 112 5937 3499
intro 5938
gen 5939
mp 279 5934 5940
intro 5941
imp 3464 631
imp 131 5943
spec 224 5 858
spec 5944 1 5945
imp 202 131
imp 431 5947
spec 259 5 858
spec 5948 1 5949
mp 256 5950 858
mp 202 5951 858
mp 118 5946 5952
spec 259 1 858
spec 258 5 5954
mp 270 5955 858
mp 1207 5956 858
mp 214 5953 5957
mp 114 858 5958
intro 5959
subst 114 0 5 1483 858
intro 5961
= 48 17
imp 5963 89
all 5964
imp 5965 89
spec 265 5 858
subst 393 1 0 858 858
mp 5966 5967 5968
mp 359 5962 5969
subst 1863 1 5 5970 3474
mp 114 858 5971
intro 5972
mp 202 5960 5973
intro 5974
dne 5975
mp 114 858 5976
intro 5977
subst 631 0 1 3568 858
intro 5979
spec 265 1 858
subst 270 5 0 858 858
mp 264 5981 5982
mp 201 5980 5983
mp 114 858 5984
intro 5985
mp 1207 5978 5986
intro 5987
dne 5988
intro 5989
intro 5990
gen 5991
gen 5992
mp 274 5942 5993
intro 5994
spec 49 1 858
= 1 2556
refl 48
law 5998
subst 5997 48 5 858 5999
subst 631 48 0 5996 6000
mp 359 858 6001
intro 6002
gen 6003
mp 263 858 6004
intro 6005
dne 6006
intro 6007
gen 6008
mp 266 5995 6009
intro 6010
= 2291 17
imp 6012 89
all 6013
imp 6014 89
= 123 158
imp 6016 89
all 6017
imp 6018 89
= 138 156
imp 6020 89
all 6021
imp 6022 89
= 157 5
imp 6024 89
all 6025
imp 6026 89
imp 6027 1915
imp 6023 6028
imp 118 5064
imp 4991 6030
all 6031
spec 135 17 858
spec 6032 70 6033
spec 6029 5 6034
= 138 488
imp 6036 89
all 6037
imp 6038 89
imp 245 6039
spec 251 17 858
spec 6040 1 6041
mp 245 6042 3504
mp 6019 6035 6043
imp 937 6027
spec 120 70 858
spec 6045 5 6046
mp 253 6047 858
mp 6015 6044 6048
intro 6049
= 158 341
subst 6051 1 0 858 953
subst 937 2331 0 2347 6052
subst 631 70 0 6053 3993
mp 359 858 6054
intro 6055
mp 202 6050 6056
mp 127 858 6057
intro 6058
gen 6059
mp 255 858 6060
intro 6061
dne 6062
intro 6063
intro 6064
gen 6065
gen 6066
mp 260 6011 6067
intro 6068
+ 1019 1
= 6070 69
imp 6071 89
all 6072
imp 6073 89
= 25 1019
imp 6075 89
all 6076
imp 6077 89
* 122 51
= 123 6079
imp 6080 89
all 6081
imp 6082 89
+ 6079 1
= 6084 5
imp 6085 89
all 6086
imp 6087 89
imp 6088 131
imp 6083 6089
imp 118 1915
imp 5381 6091
all 6092
* 5 51
spec 135 5 858
spec 6093 6094 6095
spec 6090 59 6096
= 5 6094
spec 3470 6094 3471
= 1 1019
spec 53 5 858
refl 6094
law 6102
subst 6100 6094 5 6101 6103
mp 6098 6099 6104
mp 6078 6097 6105
= 6084 158
imp 6107 89
all 6108
imp 6109 89
imp 245 6110
imp 1785 6111
= 138 137
imp 6113 89
all 6114
imp 6115 89
= 157 488
imp 6117 89
all 6118
imp 6119 89
imp 118 6120
imp 6116 6121
all 6122
= 2403 158
imp 6124 89
all 6125
imp 6126 89
imp 118 6127
imp 2881 6128
all 6129
all 6130
spec 167 5 858
spec 6131 5 6132
spec 6123 51 6133
spec 6112 1 6134
mp 1781 6135 1807
mp 245 6136 858
mp 6074 6106 6137
intro 6138
gen 6139
gen 6140
mp 252 6069 6141
intro 6142
imp 127 89
= 231 230
= 123 137
imp 6146 89
all 6147
imp 6148 89
= 230 1516
imp 6150 1981
imp 6149 6151
= 1516 231
imp 6153 630
imp 5381 6154
all 6155
spec 236 5 858
spec 6156 17 6157
spec 6152 1 6158
imp 1915 89
imp 6160 1888
spec 216 17 858
spec 6161 5 6162
mp 6144 6163 858
mp 708 6159 6164
* 122 6
= 1 6166
refl 230
law 6168
subst 6167 230 231 858 6169
mp 6145 6165 6170
subst 360 5 17 6171 1482
mp 37 858 6172
intro 6173
= 1516 230
= 122 17
imp 6175 6176
imp 142 6177
* 137 203
= 6179 231
imp 6180 2632
imp 4991 6181
all 6182
spec 236 17 858
spec 6183 5 6184
spec 6178 1 6185
mp 127 6186 858
mp 232 6187 858
mp 37 858 6188
intro 6189
mp 6144 6174 6190
intro 6191
dne 6192
intro 6193
gen 6194
gen 6195
gen 6196
mp 240 6143 6197
intro 6198
* 1 6
= 6200 0
= 137 138
+ 137 0
= 1 6203
refl 2342
law 6205
subst 6204 2342 122 2344 6206
subst 6202 0 1 3568 6207
subst 855 123 17 858 6208
intro 6209
= 5857 0
+ 1145 1
= 6212 0
imp 6213 201
spec 228 64 858
spec 6214 1 6215
+ 1145 5
= 6217 1
* 5 178
= 1 6219
mulS 1 5
law 6221
refl 6200
law 6223
subst 6220 6200 5857 6222 6224
subst 6218 6200 0 858 6225
mp 6211 6216 6226
mp 201 6210 6227
intro 6228
+ 6166 6200
+ 6166 0
= 6230 6231
+ 1 6219
= 6233 5483
= 6219 0
imp 6234 6235
* 17 297
+ 1 6237
= 6238 13
= 6237 5
imp 6239 6240
all 6241
spec 46 6200 858
spec 6242 0 6243
spec 6236 6166 6244
* 137 178
+ 6246 6219
= 6247 1
* 123 6
* 4844 178
= 6250 1
* 17 6
* 122 178
= 6253 1
+ 6246 0
= 1 6255
add0 6166
law 6257
refl 6231
law 6259
subst 6256 6231 6166 6258 6260
= 1 6246
refl 6166
law 6263
subst 6262 6166 6252 858 6264
subst 6254 6166 6231 6261 6265
* 1 178
= 6250 6267
refl 6249
law 6269
subst 6268 123 17 858 6270
subst 6251 6252 6231 6266 6271
+ 910 122
+ 64 6273
+ 1 6274
= 1 6250
* 4496 5429
+ 5 137
+ 51 17
* 6278 6279
= 6280 1
+ 1 64
+ 6282 6273
+ 5 1145
+ 6284 1
+ 5 6212
= 6285 6286
spec 23 1 858
spec 22 64 6288
spec 6287 6273 6289
* 1 5429
* 122 5429
+ 6291 6292
* 5 6279
* 137 6279
+ 6294 6295
= 6296 1
+ 6282 6292
+ 6284 6295
= 6299 6285
= 6295 1
+ 122 910
spec 4079 910 4080
+ 6079 158
+ 1055 156
= 6305 1
+ 122 158
+ 137 156
= 6308 138
refl 6307
law 6310
subst 6309 158 910 941 6311
+ 1 156
= 6305 6313
spec 53 122 858
refl 6304
law 6316
subst 6314 6079 122 6315 6317
subst 6306 6307 6302 6312 6318
* 137 241
+ 1055 490
= 6320 6321
* 454 8
+ 455 457
= 6323 6324
all 6325
spec 74 122 858
spec 6326 51 6327
spec 6322 5 6328
subst 6301 6304 6302 6319 6329
subst 6301 6302 6273 6303 6330
refl 6298
law 6332
subst 6300 6292 6273 6331 6333
+ 1 6295
= 6296 6335
= 6294 1
+ 52 64
+ 6094 1145
+ 1 1145
= 6339 6340
spec 53 1 858
refl 6338
law 6343
subst 6341 52 1 6342 6344
* 5 241
+ 6094 59
= 6346 6347
spec 74 1 858
spec 73 51 6349
spec 6348 5 6350
subst 6337 6338 6282 6345 6351
refl 6293
law 6353
subst 6336 6291 6282 6352 6354
subst 6297 6298 6283 6334 6355
* 6278 1
+ 59 490
= 6357 6358
spec 80 1 858
spec 79 122 6360
spec 6359 5429 6361
subst 6281 6293 6283 6356 6362
subst 6281 6283 6275 6290 6363
* 4496 6
* 6278 178
= 6366 6357
refl 6365
law 6368
subst 6367 6 5429 5447 6369
spec 4079 1 4080
subst 6268 123 4496 6371 6270
subst 6251 6365 6277 6370 6372
subst 6251 6277 6275 6364 6373
subst 6276 6249 6275 6374 6270
+ 6273 6282
+ 765 137
+ 6377 6284
= 6378 1
+ 64 122
+ 1 6380
+ 910 6381
+ 1145 137
+ 5 6383
+ 765 6384
= 6385 1
+ 910 6380
+ 1 6387
+ 765 6383
+ 5 6389
= 6390 8
+ 765 6212
+ 765 1
+ 1145 6393
= 6392 6394
+ 1213 8
+ 1213 1
+ 5 6397
= 6396 6398
all 6399
spec 34 910 858
spec 6400 64 6401
spec 6395 122 6402
refl 6388
law 6404
subst 6391 6387 6274 6403 6405
+ 765 8
+ 5 6393
= 6407 6408
spec 6400 1 6401
spec 6409 6380 6410
subst 6386 6388 6275 6406 6411
+ 122 6282
+ 910 6413
+ 137 6284
+ 765 6415
= 6416 6393
= 6415 1
+ 122 64
+ 1 6419
+ 137 1145
+ 5 6421
= 6422 8
spec 4079 64 4080
refl 6420
law 6425
subst 6423 6419 6380 6424 6426
+ 137 8
+ 5 138
= 6428 6429
+ 454 8
+ 5 2877
= 6431 6432
all 6433
spec 34 122 858
spec 6434 1 6435
spec 6430 64 6436
subst 6418 6420 6381 6427 6437
refl 6414
law 6439
subst 6417 6413 6381 6438 6440
+ 6377 1
+ 765 138
= 6442 6443
+ 1213 5
+ 6445 1
= 6446 6396
all 6447
spec 23 910 858
spec 6448 122 6449
spec 6444 6282 6450
subst 6379 6414 6382 6441 6451
subst 6379 6382 6275 6412 6452
+ 6273 6200
+ 6377 6219
= 6455 6442
= 6219 1
= 6219 59
subst 6458 6 5429 5447 6224
subst 6457 6291 6282 6352 6459
refl 6454
law 6461
subst 6456 6200 6282 6460 6462
= 6247 6233
= 6246 1
= 6246 490
subst 6466 6 5429 5447 6264
subst 6465 6292 6273 6331 6467
refl 6230
law 6469
subst 6464 6166 6273 6468 6470
subst 6248 6454 6376 6463 6471
subst 6248 6376 6275 6453 6472
subst 6248 6275 6249 6375 6473
subst 6248 6249 6231 6272 6474
mp 6232 6245 6475
mp 6201 6229 6476
mp 6176 858 6477
intro 6478
gen 6479
mp 126 858 6480
intro 6481
dne 6482
intro 6483
intro 6484
gen 6485
gen 6486
gen 6487
mp 237 6199 6488
intro 6489
+ 5 203
= 6491 0
= 203 0
imp 6492 6493
imp 227 6494
all 6495
= 5483 0
imp 6497 3546
ind 227
mp 6498 6499 3562
= 9 0
nz 8
law 6502
s 18
= 6504 1
+ 17 6
= 1 6506
addS 5 1
law 6508
refl 6491
law 6510
subst 6507 6491 9 6509 6511
subst 6505 6491 0 858 6512
mp 6501 6503 6513
intro 6514
dne 6515
intro 6516
intro 6517
gen 6518
mp 6496 6500 6519
gen 6520
mp 229 6490 6521
intro 6522
= 179 17
imp 6524 89
all 6525
imp 6526 89
spec 191 5 858
spec 5466 1 5467
spec 1927 5 6529
imp 632 1925
imp 131 6531
spec 220 5 858
spec 6532 1 6533
mp 118 6534 858
mp 197 6535 858
mp 196 6530 6536
mp 214 6537 858
mp 6527 6528 6538
intro 6539
dne 6540
intro 6541
intro 6542
gen 6543
gen 6544
mp 225 6523 6545
intro 6546
mp 202 5916 858
= 589 122
imp 6549 89
all 6550
imp 6551 89
spec 6550 1 858
+ 588 5
= 6554 1
= 1 143
refl 145
law 6557
subst 6556 145 17 858 6558
subst 335 17 145 6559 3604
= 6554 138
+ 51 4496
+ 122 203
+ 137 6
= 1 6564
= 6564 1
+ 122 241
+ 137 5429
= 6568 1
+ 51 123
+ 51 4844
= 6571 241
refl 6570
law 6573
subst 6572 123 4496 6371 6574
+ 137 241
+ 51 138
= 6576 6577
spec 6434 51 6435
spec 6578 1 6579
subst 6569 6570 6562 6575 6580
= 6564 138
refl 6563
law 6583
subst 6582 203 241 5495 6584
subst 6566 6567 6562 6581 6585
subst 6565 6563 6562 6586 6584
+ 51 122
+ 6588 1
+ 51 137
+ 6590 5
= 6591 1
+ 6590 1
= 6593 6577
+ 5429 1
+ 51 8
= 6595 6596
all 6597
spec 23 51 858
spec 6598 122 6599
spec 6594 1 6600
subst 6592 6570 6562 6575 6601
= 6554 13
= 588 1
spec 4079 51 4080
= 1 5408
= 5408 1
s 2342
s 6203
= 6609 203
refl 6608
law 6611
subst 6610 2342 122 2344 6612
addS 122 0
law 6614
subst 6607 6608 297 6613 6615
refl 5395
law 6617
subst 6606 5395 297 6616 6618
subst 6604 5395 6588 6605 6619
refl 610
law 6621
subst 6603 297 6588 6620 6622
subst 6555 6589 6562 6602 6623
subst 6555 6562 6563 6587 6624
subst 6561 203 5 5598 6625
subst 6555 145 17 6560 6626
mp 1918 6553 6627
intro 6628
mp 6552 858 6629
intro 6630
gen 6631
mp 206 6548 6632
intro 6633
dne 6634
mp 1921 858 6635
intro 6636
= 122 123
= 1 2342
add0 17
law 6640
refl 5435
law 6642
subst 6639 5435 17 6641 6643
subst 6638 0 1 3568 6644
subst 2606 25 5 858 6645
mp 37 858 6646
intro 6647
dne 6648
mp 1921 858 6649
intro 6650
mp 202 6637 6651
intro 6652
dne 6653
mp 1921 858 6654
intro 6655
gen 6656
mp 117 858 6657
intro 6658
dne 6659
intro 6660
intro 6661
gen 6662
gen 6663
mp 221 6547 6664
intro 6665
imp 196 89
= 8 178
imp 6668 89
all 6669
imp 6670 89
imp 6667 6671
all 6672
imp 216 6673
all 6674
imp 112 89
imp 6676 277
all 6677
ind 216
mp 112 858 3499
intro 6680
dne 6681
intro 6682
gen 6683
mp 6678 6679 6684
= 8 588
imp 6686 89
all 6687
imp 6688 89
spec 185 1 858
spec 184 17 6690
spec 6161 1 858
imp 1915 2860
spec 185 17 858
spec 6693 1 6694
mp 131 6695 858
subst 2832 203 5 5598 6696
mp 1921 858 6697
intro 6698
mp 3460 6692 6699
mp 3464 6691 6700
subst 6689 203 5 5598 6701
mp 1816 858 6702
intro 6703
gen 6704
mp 206 6548 6705
intro 6706
dne 6707
mp 6671 858 6708
intro 6709
= 8 297
imp 6711 89
all 6712
imp 6713 89
spec 112 6 858
subst 6714 0 1 3568 6715
mp 6671 858 6716
intro 6717
mp 202 6710 6718
intro 6719
dne 6720
intro 6721
gen 6722
intro 6723
gen 6724
mp 6675 6685 6725
mp 217 6666 6726
intro 6727
imp 6493 89
= 6 203
imp 6730 89
all 6731
imp 6732 89
imp 6729 6733
imp 208 6734
all 6735
imp 3546 89
= 0 203
imp 6738 89
all 6739
imp 6740 89
imp 6737 6741
ind 208
mp 3546 858 1953
intro 6744
dne 6745
intro 6746
mp 6742 6743 6747
= 203 203
spec 6731 1 858
refl 203
law 6751
mp 6749 6750 6752
intro 6753
intro 6754
intro 6755
gen 6756
mp 6736 6748 6757
mp 209 6728 6758
intro 6759
mp 196 6530 858
spec 120 1 858
spec 119 5 6762
subst 360 5 1 858 1482
mp 1863 6763 6764
mp 214 6761 6765
mp 6527 6528 6766
intro 6767
intro 6768
gen 6769
gen 6770
mp 200 6760 6771
intro 6772
nz 1
law 6774
= 6491 3995
+ 1 6
= 6777 5483
= 6 0
imp 6778 6779
+ 1 178
= 6781 13
= 178 5
imp 6782 6783
all 6784
spec 46 203 858
spec 6785 0 6786
spec 6780 5 6787
= 6506 1
+ 178 5
= 6790 1
= 1 5435
refl 3995
law 6793
subst 6792 3995 5 3997 6794
subst 6791 5 3995 6795 858
+ 51 13
= 1 6790
+ 6279 5
= 6799 1
+ 51 18
= 6801 241
refl 6596
law 6803
subst 6802 8 13 4936 6804
+ 6279 1
+ 51 25
= 6806 6807
spec 6598 5 6599
spec 6808 1 6809
subst 6800 6596 6797 6805 6810
= 6790 13
refl 7
law 6813
subst 6812 6 5429 5447 6814
subst 6791 6595 6797 6811 6815
subst 6798 7 6797 6816 6814
+ 5 241
+ 17 5429
= 6819 1
+ 17 241
= 6821 6807
+ 122 8
+ 5 123
= 6823 6824
all 6825
spec 34 5 858
spec 6826 51 6827
spec 6822 1 6828
subst 6820 6596 6797 6805 6829
= 6506 25
subst 6831 203 241 5495 6511
subst 6789 6818 6797 6830 6832
subst 6789 6797 7 6817 6833
subst 6789 7 3995 6796 6834
mp 6776 6788 6835
mp 6493 6775 6836
mp 89 858 6837
intro 6838
gen 6839
mp 189 858 6840
intro 6841
dne 6842
intro 6843
gen 6844
mp 192 6773 6845
intro 6846
spec 2897 1 858
+ 297 5
= 6849 203
= 1 145
refl 25
law 6852
subst 6851 25 5 858 6853
subst 360 5 25 6854 1482
= 6849 1
+ 51 42
s 25
s 145
= 1 6859
= 6859 1
+ 42 51
+ 4461 51
= 6863 1
+ 1 6279
= 6818 6596
spec 34 1 858
spec 33 51 6867
spec 6866 17 6868
+ 1 5367
+ 5 5395
= 6871 8
spec 4497 51 4498
refl 6870
law 6874
subst 6872 5367 6279 6873 6875
+ 4461 1
= 6877 6824
spec 22 17 6288
spec 6878 51 6879
subst 6864 6870 6865 6876 6880
subst 6864 6865 6857 6869 6881
s 42
= 1 6863
+ 42 0
s 6885
+ 4461 0
s 6887
= 6888 203
add0 42
law 6890
refl 6886
law 6892
subst 6889 6885 42 6891 6893
addS 42 0
law 6895
subst 6864 6886 6883 6894 6896
refl 6862
law 6898
subst 6884 6862 6883 6897 6899
= 6859 203
refl 6858
law 6902
subst 6901 25 42 4499 6903
subst 6861 6883 6862 6900 6904
subst 6861 6862 6857 6882 6905
subst 6860 6858 6857 6906 6903
+ 6588 5
= 6908 1
+ 51 145
= 6910 241
refl 6807
law 6912
subst 6911 25 42 4499 6913
= 6589 6570
spec 6598 17 6599
spec 6915 1 6916
subst 6909 6807 6857 6914 6917
= 6849 13
= 297 1
= 1 5395
= 5395 1
= 6608 203
refl 5436
law 6924
subst 6923 5435 17 6641 6925
addS 17 0
law 6927
subst 6922 5436 178 6926 6928
refl 5367
law 6930
subst 6921 5367 178 6929 6931
subst 6920 5367 6279 6873 6932
refl 179
law 6934
subst 6919 178 6279 6933 6935
subst 6856 6806 6857 6918 6936
subst 6856 6857 6858 6907 6937
subst 6850 25 5 6855 6938
mp 180 6848 6939
intro 6940
mp 2899 858 6941
intro 6942
gen 6943
mp 117 858 6944
intro 6945
dne 6946
intro 6947
gen 6948
gen 6949
mp 186 6847 6950
intro 6951
spec 140 1 858
+ 123 5
= 6954 18
= 4971 123
= 4844 122
imp 6956 6957
+ 454 17
+ 6959 1
= 6960 8
= 6959 5
imp 6961 6962
all 6963
spec 40 123 858
spec 6964 17 6965
spec 6958 5 6966
+ 4844 17
= 6968 1
+ 1 4461
+ 143 5
= 1 6971
= 6971 1
+ 4763 5
= 6974 1
+ 5 4496
spec 6826 1 6827
spec 32 122 6977
+ 17 4844
= 6979 25
refl 6824
law 6981
subst 6980 123 4496 6371 6982
+ 4763 1
+ 17 138
= 6984 6985
= 169 6823
all 6987
spec 23 5 858
spec 6988 122 6989
spec 6986 1 6990
subst 6975 6824 6976 6983 6991
subst 6975 6976 6970 6978 6992
= 6971 13
refl 169
law 6995
subst 6994 145 4461 4788 6996
subst 6973 6877 6970 6993 6997
subst 6972 169 6970 6998 6996
+ 4496 5
+ 6278 17
= 7001 1
+ 1 145
+ 5 143
= 7004 8
refl 7003
law 7006
subst 7005 145 4461 4788 7007
+ 6278 1
= 7009 6429
spec 22 122 6288
spec 7010 5 7011
subst 7002 7003 6970 7008 7012
= 6968 42
refl 6954
law 7015
subst 7014 123 4496 6371 7016
subst 6969 7000 6970 7013 7017
subst 6969 6970 169 6999 7018
subst 6969 169 18 858 7019
mp 6955 6967 7020
mp 124 6953 7021
intro 7022
mp 142 858 7023
intro 7024
gen 7025
mp 172 858 7026
intro 7027
dne 7028
intro 7029
gen 7030
gen 7031
gen 7032
mp 177 6952 7033
intro 7034
+ 1520 1
= 7036 156
imp 7037 89
all 7038
imp 7039 89
* 746 137
+ 7041 1
= 7042 1520
imp 7043 89
all 7044
imp 7045 89
+ 910 490
+ 1520 7047
= 7048 156
spec 7044 7047 858
+ 765 64
+ 7041 7051
= 7052 948
+ 746 17
= 1 7054
refl 4982
law 7056
subst 7055 4982 137 858 7057
subst 2415 137 4982 7058 3028
* 7054 5
+ 765 7060
+ 7041 7061
* 7054 1
= 7062 7063
= 1 4844
refl 123
law 7066
subst 7065 123 17 858 7067
subst 335 17 123 7068 3604
= 7062 1
+ 910 1213
+ 1537 7071
+ 64 7072
* 4982 123
* 7054 4844
= 1 7075
= 7075 1
+ 5 454
* 7078 4496
+ 17 746
* 7080 6278
= 7081 1
+ 64 910
+ 1537 1213
+ 7083 7084
+ 1145 765
+ 4211 1223
+ 7086 7087
= 7088 1
+ 910 7084
+ 64 7090
+ 765 7087
+ 1145 7092
= 7093 6212
+ 4211 1
+ 765 7095
+ 4211 6393
= 7096 7097
spec 6400 1537 6401
spec 7098 1213 7099
refl 7091
law 7101
subst 7094 7090 7072 7100 7102
+ 7086 1
= 7104 6394
+ 770 5
+ 7106 1
+ 770 8
= 7107 7108
all 7109
spec 23 64 858
spec 7110 910 7111
spec 7105 7084 7112
subst 7089 7091 7073 7103 7113
* 5 4496
* 454 4496
+ 7115 7116
* 17 6278
* 746 6278
+ 7118 7119
= 7120 1
+ 7083 7116
+ 7086 7119
= 7123 7104
= 7119 1
+ 457 1520
+ 891 7041
= 7127 1
+ 1537 1520
+ 4211 7041
= 7130 7095
= 876 4097
spec 66 454 858
spec 7132 122 7133
refl 7129
law 7135
subst 7131 1520 1213 7134 7136
+ 1 7041
= 7127 7138
spec 7132 1 7133
refl 7126
law 7141
subst 7139 457 1537 7140 7142
subst 7128 7129 7084 7137 7143
* 746 8
+ 891 876
= 7145 7146
spec 5262 1 5263
spec 7147 122 7148
subst 7125 7126 7084 7144 7149
refl 7122
law 7151
subst 7124 7116 7084 7150 7152
+ 1 7119
= 7120 7154
= 7118 1
+ 59 910
+ 69 765
+ 1 765
= 7158 7159
= 70 909
spec 66 5 858
spec 7161 1 7162
refl 7157
law 7164
subst 7160 59 64 7163 7165
* 122 8
+ 158 341
= 7167 7168
all 7169
spec 74 5 858
spec 7170 1 7171
spec 72 122 7172
subst 7156 7157 7083 7166 7173
refl 7117
law 7175
subst 7155 7115 7083 7174 7176
subst 7121 7122 7085 7153 7177
* 7080 1
+ 70 876
= 7179 7180
* 145 1
+ 341 59
= 7182 7183
all 7184
spec 80 5 858
spec 7185 454 7186
spec 7181 4496 7187
subst 7082 7117 7085 7178 7188
subst 7082 7085 7073 7114 7189
* 7078 123
* 7080 4844
= 7192 7179
refl 7191
law 7194
subst 7193 123 4496 6371 7195
* 1 4844
= 7075 7197
spec 4568 5 4569
refl 7074
law 7200
subst 7198 4982 7078 7199 7201
subst 7077 7191 7079 7196 7202
subst 7077 7079 7073 7190 7203
subst 7076 7074 7073 7204 7201
+ 1537 910
+ 64 7206
+ 1213 7207
+ 4211 765
+ 1145 7209
+ 1223 7210
= 7211 1
+ 1213 7206
+ 64 7213
+ 1223 7209
+ 1145 7215
= 7216 6212
= 7215 1
+ 1213 910
+ 1537 7219
+ 1223 765
+ 4211 7221
= 7222 7095
+ 1223 1
+ 1 1223
= 7224 7225
spec 15 1213 858
spec 7226 910 7227
refl 7220
law 7229
subst 7223 7219 7071 7228 7230
+ 1223 7095
+ 4211 7224
= 7232 7233
+ 1327 8
+ 1327 1
+ 5 7236
= 7235 7237
all 7238
spec 34 1213 858
spec 7239 1537 7240
spec 7234 910 7241
subst 7218 7220 7072 7231 7242
refl 7214
law 7244
subst 7217 7213 7072 7243 7245
+ 1223 6212
+ 1145 7224
= 7247 7248
spec 7239 64 7240
spec 7249 7206 7250
subst 7212 7214 7073 7246 7251
* 4982 1
+ 910 7253
+ 1213 7254
+ 1223 7061
= 7256 7224
= 7061 1
+ 64 1537
+ 910 7259
+ 1145 4211
+ 765 7261
= 7262 1
+ 910 1537
+ 64 7264
+ 765 4211
+ 1145 7266
= 7267 6212
= 6393 7159
spec 15 910 858
spec 7269 1537 7270
refl 7265
law 7272
subst 7268 7264 7206 7271 7273
spec 6395 1537 6402
subst 7263 7265 7207 7274 7275
= 7061 6393
= 7060 1
* 7078 1
* 7080 5
= 7280 1
+ 59 457
+ 69 891
= 7283 1
+ 64 457
+ 1145 891
= 7286 6212
refl 7285
law 7288
subst 7287 457 1537 7140 7289
= 7283 5231
refl 7282
law 7292
subst 7291 59 64 7163 7293
subst 7284 7285 7259 7290 7294
spec 7181 1 7187
subst 7281 7282 7259 7295 7296
= 7060 64
refl 7253
law 7299
subst 7298 4982 7078 7199 7300
subst 7278 7279 7259 7297 7301
refl 7254
law 7303
subst 7277 7253 7259 7302 7304
subst 7258 7260 7207 7276 7305
refl 7255
law 7307
subst 7257 7254 7207 7306 7308
+ 1 7061
= 7062 7310
+ 1520 7254
refl 7312
law 7313
subst 7311 1520 1213 7134 7314
subst 7070 7255 7208 7309 7315
subst 7070 7208 7073 7252 7316
subst 7070 7073 7074 7205 7317
subst 7064 123 17 7069 7318
subst 7053 4982 137 7059 7319
mp 7049 7050 7320
intro 7321
mp 7046 858 7322
intro 7323
gen 7324
mp 126 858 7325
intro 7326
dne 7327
mp 7040 858 7328
intro 7329
gen 7330
mp 141 858 7331
intro 7332
dne 7333
intro 7334
intro 7335
gen 7336
gen 7337
gen 7338
gen 7339
mp 168 7035 7340
intro 7341
+ 454 122
+ 7343 1
= 7344 143
imp 7345 89
all 7346
imp 7347 89
+ 746 137
+ 7349 1
= 7350 7343
imp 7351 89
all 7352
imp 7353 89
+ 7343 8
= 7355 143
spec 7352 8 858
+ 7349 18
= 7358 4496
+ 7054 1
= 7358 7360
= 7358 1
+ 122 454
+ 5 7363
+ 1 7364
+ 4982 123
+ 7054 4844
= 1 7367
= 7367 1
+ 7078 4496
+ 7080 6278
= 7371 1
+ 1 7363
+ 5 7373
spec 32 7363 6977
+ 454 4496
+ 5 7376
+ 746 6278
+ 17 7378
= 7379 25
= 7378 1
+ 1 7343
+ 5 7349
= 7383 8
spec 4568 122 4569
refl 7382
law 7386
subst 7384 7343 7363 7385 7387
+ 867 8
+ 5 4697
= 7389 7390
all 7391
spec 34 454 858
spec 7392 1 7393
spec 4452 122 7394
subst 7381 7382 7373 7388 7395
refl 7377
law 7397
subst 7380 7376 7373 7396 7398
+ 7080 1
+ 17 2882
= 7400 7401
spec 6988 454 6989
spec 7402 4496 7403
subst 7372 7377 7374 7399 7404
subst 7372 7374 7365 7375 7405
+ 7078 123
+ 7080 4844
= 7408 7400
refl 7407
law 7410
subst 7409 123 4496 6371 7411
+ 1 4844
= 7367 7413
refl 7366
law 7415
subst 7414 4982 7078 7199 7416
subst 7369 7407 7370 7412 7417
subst 7369 7370 7365 7406 7418
subst 7368 7366 7365 7419 7416
+ 7363 13
+ 137 746
+ 7422 4914
= 7423 1
+ 1 7078
+ 122 7425
+ 5 7080
+ 137 7427
= 7428 1
+ 122 7078
+ 1 7430
+ 137 7080
+ 5 7432
= 7433 8
+ 137 25
= 7435 6985
spec 6434 5 6435
spec 7436 454 7437
refl 7431
law 7439
subst 7434 7430 7364 7438 7440
spec 6430 7078 6436
subst 7429 7431 7365 7441 7442
+ 454 13
+ 122 7444
+ 746 4914
+ 137 7446
= 7447 138
= 7446 1
+ 1 4982
+ 5 7054
= 7451 8
refl 7450
law 7453
subst 7452 4982 7078 7199 7454
spec 4452 5 7394
subst 7449 7450 7425 7455 7456
refl 7445
law 7458
subst 7448 7444 7425 7457 7459
+ 7422 1
+ 137 2882
= 7461 7462
= 4983 6431
all 7464
spec 23 122 858
spec 7465 454 7466
spec 7463 13 7467
subst 7424 7445 7426 7460 7468
subst 7424 7426 7365 7443 7469
+ 7363 8
+ 7422 18
= 7472 7461
refl 7471
law 7474
subst 7473 8 13 4936 7475
+ 1 18
= 7358 7477
refl 7355
law 7479
subst 7478 7343 7363 7385 7480
subst 7362 7471 7421 7476 7481
subst 7362 7421 7365 7470 7482
subst 7362 7365 7366 7420 7483
subst 7361 123 17 7069 7484
subst 7359 4982 137 7059 7485
mp 7356 7357 7486
intro 7487
mp 7354 858 7488
intro 7489
gen 7490
mp 126 858 7491
intro 7492
dne 7493
mp 7348 858 7494
intro 7495
gen 7496
mp 141 858 7497
intro 7498
dne 7499
intro 7500
intro 7501
gen 7502
gen 7503
gen 7504
gen 7505
mp 155 7342 7506
intro 7507
= 6428 17
spec 2879 8 858
+ 454 18
= 7511 1
= 7511 13
= 1 6959
refl 4844
law 7515
subst 7514 4844 122 858 7516
refl 122
law 7518
subst 2252 122 4844 7517 7519
+ 1 6278
+ 6959 5
= 1 7522
= 7522 1
+ 17 454
+ 7525 5
= 7526 1
+ 5 3014
spec 32 137 6977
+ 17 4982
= 7530 25
spec 4203 1 4204
refl 6429
law 7533
subst 7531 138 3014 7532 7534
+ 7525 1
+ 17 2877
= 7536 7537
spec 6988 137 6989
spec 7538 1 7539
subst 7527 6429 7528 7535 7540
subst 7527 7528 7521 7529 7541
= 7522 13
spec 4203 5 4204
refl 4971
law 7545
subst 7543 4844 6278 7544 7546
subst 7524 7009 7521 7542 7547
subst 7523 4971 7521 7548 7546
+ 137 13
+ 454 4914
= 7551 1
+ 5 6959
= 7553 8
refl 7413
law 7555
subst 7554 4844 6278 7544 7556
spec 4453 1 4454
spec 6433 5 7558
subst 7552 7413 7521 7557 7559
= 7511 2877
refl 6428
law 7562
subst 7561 8 13 4936 7563
subst 7512 7550 7521 7560 7564
subst 7512 7521 4971 7549 7565
subst 7513 4844 122 7520 7566
subst 7512 123 17 7069 7567
mp 7509 7510 7568
intro 7569
mp 2881 858 7570
intro 7571
gen 7572
mp 126 858 7573
intro 7574
dne 7575
mp 5381 858 7576
intro 7577
gen 7578
mp 126 858 7579
intro 7580
dne 7581
intro 7582
intro 7583
gen 7584
gen 7585
gen 7586
mp 136 7508 7587
intro 7588
= 3995 1
spec 116 0 858
= 5435 1
subst 7592 5 1 858 3997
mp 7590 7591 7593
intro 7594
intro 7595
gen 7596
gen 7597
mp 121 7589 7598
intro 7599
spec 110 1 858
mp 3 7601 2553
intro 7602
gen 7603
mp 113 7600 7604
intro 7605
= 5483 1
spec 105 0 858
mp 7607 7608 5487
intro 7609
gen 7610
mp 108 7606 7611
intro 7612
* 1 0
= 7614 0
spec 100 0 858
mul0 1
law 7617
mp 7615 7616 7618
intro 7619
gen 7620
mp 103 7613 7621
intro 7622
spec 95 1 858
spec 56 1 858
mp 56 7624 7625
intro 7626
gen 7627
mp 98 7623 7628
intro 7629
spec 90 51 858
mp 53 7631 6342
intro 7632
gen 7633
mp 93 7630 7634
intro 7635
* 69 203
* 17 231
= 7637 7638
imp 84 7639
all 7640
* 59 0
* 5 7614
= 7642 7643
ind 84
* 69 0
= 7646 1
= 2331 70
= 1 3548
refl 7614
law 7650
subst 7649 7614 0 7618 7651
refl 3548
law 7653
subst 7648 0 7614 7652 7654
= 1 2331
mul0 5
law 7657
subst 7656 3548 0 7658 7654
subst 1944 3548 7643 7655 7659
mul0 59
law 7661
subst 7647 0 7643 7660 7662
mp 7644 7645 7663
* 557 6
= 7665 1
+ 82 69
* 557 5
+ 7668 557
= 7669 1
+ 83 69
* 122 69
+ 7672 557
= 7673 1
+ 59 5
* 17 7675
+ 69 17
* 122 7677
= 7678 341
= 1 6252
mulS 5 1
law 7681
refl 231
law 7683
subst 7680 231 7675 7682 7684
refl 7676
law 7686
subst 7679 7675 231 7685 7687
= 1 7678
* 122 320
+ 7672 341
= 7690 7691
* 137 8
+ 488 490
= 7693 7694
all 7695
spec 74 17 858
spec 7696 59 7697
spec 7692 5 7698
subst 7689 7676 7671 7699 7687
subst 7674 7676 7638 7688 7700
+ 1 557
= 7669 7702
refl 7667
law 7704
subst 7703 82 83 858 7705
subst 7670 7671 7638 7701 7706
mulS 69 1
law 7708
subst 7666 7667 7638 7707 7709
intro 7710
gen 7711
mp 7641 7664 7712
gen 7713
gen 7714
mp 87 7636 7715
intro 7716
* 4946 5
= 7718 1
* 1 18
* 5 4946
= 7721 1
+ 909 64
+ 910 1145
= 7724 1
+ 70 64
+ 158 1145
= 7727 2291
spec 66 1 858
spec 65 5 7729
refl 7726
law 7731
subst 7728 64 59 7730 7732
= 7724 6340
spec 65 17 7729
refl 7723
law 7736
subst 7734 909 70 7735 7737
subst 7725 7726 77 7733 7738
* 5 123
+ 910 59
= 7740 7741
spec 73 17 6349
spec 7742 5 7743
subst 7722 7723 77 7739 7744
* 4946 1
* 1 4946
= 7746 7747
spec 66 18 858
spec 7748 1 7749
subst 7719 7720 77 7745 7750
gen 7751
gen 7752
gen 7753
mp 81 7717 7754
intro 7755
* 17 6491
+ 69 230
= 7757 7758
imp 72 7759
all 7760
* 5 5483
+ 59 3548
= 7762 7763
ind 72
* 17 3995
= 7766 1
= 69 1
+ 59 0
+ 69 0
= 7770 320
refl 7769
law 7772
subst 7771 0 3548 7659 7773
= 1 7770
add0 59
law 7776
subst 7775 7769 59 7777 7773
subst 7768 7769 7763 7774 7778
= 7766 70
refl 7762
law 7781
subst 7780 5483 1 5487 7782
subst 7767 59 7763 7779 7783
mp 7764 7765 7784
* 122 6506
= 7786 1
* 17 9
* 122 6504
= 7789 1
+ 68 17
* 122 18
+ 7792 122
= 7793 1
+ 71 17
+ 557 158
+ 7796 122
= 7797 1
+ 70 17
+ 69 7799
+ 158 122
+ 557 7801
= 7802 558
mulS 17 1
law 7804
subst 6167 230 7799 7805 6169
refl 7800
law 7807
subst 7803 7799 230 7806 7808
+ 7796 1
+ 557 2291
= 7810 7811
+ 2613 1
+ 615 8
= 7813 7814
all 7815
spec 23 69 858
spec 7816 70 7817
spec 7812 17 7818
subst 7798 7800 7758 7809 7819
= 7793 4496
refl 7791
law 7822
subst 7821 68 71 858 7823
subst 7794 7795 7758 7820 7824
mulS 17 8
law 7826
subst 7790 7791 7758 7825 7827
= 7786 341
refl 7757
law 7830
subst 7829 6491 9 6509 7831
subst 7787 7788 7758 7828 7832
intro 7833
gen 7834
mp 7761 7785 7835
gen 7836
gen 7837
mp 75 7756 7838
intro 7839
* 203 5
= 231 7841
imp 65 7842
all 7843
= 7614 48
ind 65
= 3548 1
subst 5997 48 0 5996 5999
subst 7847 0 48 7848 7618
mp 7845 7846 7849
= 6252 1
= 7677 1
+ 64 5
* 6 17
= 1 7854
spec 62 1 858
spec 61 5 7856
refl 7841
law 7858
subst 7855 7841 7853 7857 7859
= 7677 42
refl 7675
law 7862
subst 7861 59 64 858 7863
subst 7852 7853 7841 7860 7864
subst 7851 7675 7841 7865 7682
intro 7866
gen 7867
mp 7844 7850 7868
gen 7869
mp 67 7840 7870
intro 7871
* 6 203
+ 231 203
= 7873 7874
imp 61 7875
all 7876
+ 7614 0
= 5732 7878
ind 61
= 5736 1
+ 3548 0
= 1 7882
add0 7614
law 7884
refl 7878
law 7886
subst 7883 7878 7614 7885 7887
subst 1944 7614 7878 7888 7652
subst 7881 0 7878 7889 5740
mp 7879 7880 7890
* 178 6
= 7892 1
+ 2912 178
= 7894 1
+ 60 6
+ 69 5
+ 7897 178
= 7898 1
+ 60 5
s 7900
+ 7897 17
s 7902
= 7903 1
+ 7675 1
s 7905
+ 7677 5
s 7907
= 7908 1
+ 7675 203
+ 7677 6
= 7911 6777
refl 7910
law 7913
subst 7912 7675 231 7685 7914
= 1 7911
addS 7675 1
law 7917
subst 7916 7910 7906 7918 7914
subst 7909 7910 7874 7915 7919
= 7903 203
+ 7897 1
+ 320 5
= 7922 7923
+ 2544 1
+ 558 5
= 7925 7926
all 7927
spec 29 59 858
spec 7928 1 7929
spec 7924 5 7930
refl 7901
law 7932
subst 7921 7900 7905 7931 7933
subst 7904 7906 7874 7920 7934
addS 60 5
law 7936
subst 7899 7901 7874 7935 7937
= 7894 6781
subst 7939 58 60 858 5867
subst 7895 7896 7874 7938 7940
mulS 6 1
law 7942
subst 7893 5865 7874 7941 7943
intro 7944
gen 7945
mp 7877 7891 7946
gen 7947
mp 63 7872 7948
intro 7949
* 51 203
= 7951 203
imp 56 7952
all 7953
* 51 0
= 7955 0
ind 56
mul0 51
law 7958
mp 7956 7957 7959
* 51 6
= 7961 1
+ 55 51
* 51 5
+ 7964 51
= 7965 1
+ 55 0
s 7967
+ 7964 0
s 7969
= 7970 1
s 55
s 7964
= 7973 203
refl 7972
law 7975
subst 7974 55 1 858 7976
= 7970 203
add0 55
law 7979
refl 7968
law 7981
subst 7978 7967 55 7980 7982
subst 7971 7972 203 7977 7983
addS 55 0
law 7985
subst 7966 7968 203 7984 7986
mulS 51 1
law 7988
subst 7962 7963 203 7987 7989
intro 7990
gen 7991
mp 7954 7960 7992
mp 57 7950 7993
intro 7994
= 6094 1
+ 7614 1
+ 3548 5
= 7998 1
= 7998 13
refl 7997
law 8001
subst 8000 7614 0 7618 8002
subst 7999 2 1 2553 8003
mulS 1 0
law 8005
subst 7996 7997 1 8004 8006
gen 8007
mp 54 7995 8008
intro 8009
* 0 203
= 8011 0
imp 49 8012
all 8013
* 0 0
= 8015 0
ind 49
mul0 0
law 8018
mp 8016 8017 8019
* 0 6
= 8021 1
+ 48 0
+ 2556 0
= 8024 1
add0 48
law 8026
subst 8025 48 0 858 8027
mulS 0 1
law 8029
subst 8022 8023 0 8028 8030
intro 8031
gen 8032
mp 8014 8020 8033
mp 50 8010 8034
intro 8035
= 123 25
imp 8037 6176
= 138 8
imp 8039 2632
all 8040
spec 40 17 858
spec 8041 5 8042
spec 8038 1 8043
= 145 1
= 4461 1
spec 14 5 5477
subst 8046 13 8 8047 858
subst 8045 42 8 8048 4499
mp 36 8044 8049
intro 8050
gen 8051
gen 8052
gen 8053
mp 47 8036 8054
intro 8055
+ 17 203
= 8057 6491
imp 8058 37
imp 38 8059
all 8060
= 3995 5483
imp 8062 114
ind 38
subst 7592 5483 1 5487 858
subst 631 3995 1 8065 6795
intro 8066
mp 8063 8064 8067
= 6858 9
inj 25 8
law 8070
+ 122 6
= 8072 1
subst 8073 6491 9 6509 858
= 1 8072
addS 17 1
law 8076
refl 8057
law 8078
subst 8075 8057 6858 8077 8079
subst 6861 8057 9 8074 8080
mp 8069 8071 8081
mp 36 858 8082
intro 8083
intro 8084
gen 8085
mp 8061 8068 8086
gen 8087
gen 8088
mp 41 8056 8089
intro 8090
+ 122 18
= 8092 1
+ 4946 5
= 8094 1
+ 4914 1
+ 5037 1
+ 17 123
= 8097 8098
spec 6988 17 6989
spec 8099 1 8100
= 8094 13
spec 4497 5 4498
refl 19
law 8104
subst 8102 18 4914 8103 8105
subst 8095 8096 31 8101 8106
= 1 8094
+ 4946 1
+ 122 25
= 8109 8110
= 4971 6428
all 8112
spec 23 17 858
spec 8113 5 8114
spec 8111 1 8115
subst 8108 19 20 8116 8105
subst 8093 19 31 8107 8117
gen 8118
gen 8119
gen 8120
mp 35 8091 8121
intro 8122
+ 17 13
+ 145 17
= 1 8125
spec 8113 1 8114
spec 6987 5 8127
refl 26
law 8129
subst 8126 26 8124 8128 8130
= 8092 123
refl 20
law 8133
subst 8132 8 13 4936 8134
subst 8093 8124 26 8131 8135
subst 8095 20 26 8136 8116
gen 8137
gen 8138
gen 8139
mp 30 8123 8140
intro 8141
+ 18 203
+ 17 6491
= 8143 8144
imp 21 8145
all 8146
+ 8 0
+ 5 5483
= 8148 8149
ind 21
+ 18 0
= 8152 1
= 18 25
= 1 3995
refl 5483
law 8156
subst 8155 5483 1 5487 8157
refl 8
law 8159
subst 8154 1 5483 8158 8160
add0 8
law 8162
subst 8153 8 8149 8161 8163
mp 8150 8151 8164
+ 4946 6
= 8166 1
s 19
s 8094
= 8169 1
s 20
s 8092
= 8172 1
+ 17 9
+ 122 6504
= 8175 123
refl 8174
law 8177
subst 8176 9 6491 6512 8178
= 1 8175
addS 17 8
law 8181
subst 8180 8174 8171 8182 8178
subst 8173 8174 8144 8179 8183
= 8169 203
refl 8168
law 8186
subst 8185 19 20 858 8187
subst 8170 8171 8144 8184 8188
addS 18 1
law 8190
subst 8167 8168 8144 8189 8191
intro 8192
gen 8193
mp 8147 8165 8194
gen 8195
gen 8196
mp 24 8142 8197
intro 8198
+ 203 5
= 6491 8200
imp 14 8201
all 8202
= 5483 2
ind 14
= 1 4972
refl 2
law 8207
subst 8206 2 1 2553 8208
subst 7590 1 2 8209 5487
mp 8204 8205 8210
s 13
+ 6 17
= 1 8213
spec 11 1 858
spec 10 5 8215
refl 8200
law 8217
subst 8214 8200 8212 8216 8218
= 6504 203
refl 9
law 8221
subst 8220 8 13 858 8222
subst 6505 8212 8200 8219 8223
subst 6789 9 8200 8224 6509
intro 8225
gen 8226
mp 8203 8211 8227
gen 8228
mp 16 8199 8229
intro 8230
+ 6 203
s 6491
= 8232 8233
imp 10 8234
all 8235
+ 203 0
= 8237 5484
ind 10
+ 6 0
= 8240 1
subst 6730 1 5483 8158 6752
add0 203
law 8243
subst 8241 203 5484 8242 8244
mp 8238 8239 8245
+ 178 6
= 8247 1
s 7
s 6790
= 8250 1
s 9
s 6504
= 8253 203
refl 8252
law 8255
subst 8254 9 6491 6512 8256
= 8250 203
refl 8249
law 8259
subst 8258 7 9 858 8260
subst 8251 8252 8233 8257 8261
addS 6 1
law 8263
subst 8248 8249 8233 8262 8264
intro 8265
gen 8266
mp 8236 8246 8267
gen 8268
mp 12 8231 8269
intro 8270
+ 0 203
= 8272 203
imp 3 8273
all 8274
+ 0 0
= 8276 0
ind 3
add0 0
law 8279
mp 8277 8278 8280
+ 0 6
= 8282 1
s 2
s 4972
= 8285 203
refl 8284
law 8287
subst 8286 2 1 858 8288
addS 0 1
law 8290
subst 8283 8284 203 8289 8291
intro 8292
gen 8293
mp 8275 8281 8294
mp 4 8271 8295"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 7 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → (((n0 * n2) = (n1 * n3)) → (n0 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → (((n0 * n2) = (n1 * n3)) → (n0 = n3)))))))) :=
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
