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
+ 0 1
v n1
= 2 3
* 3 1
v n4
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n3
= 5 12
imp 13 8
all 14
imp 15 8
z
s 17
= 1 18
imp 16 19
imp 11 20
all 21
= 5 0
imp 23 8
all 24
imp 25 8
imp 26 20
all 27
imp 22 28
imp 4 29
all 30
all 31
all 32"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
= 52 99
imp 217 76
all 218
imp 219 76
= 52 114
imp 221 76
all 222
imp 223 76
v n5
= 52 225
imp 226 76
all 227
imp 228 76
s 0
= 1 230
imp 224 231
imp 229 232
hyp
spec 233 1 234
+ 114 17
= 52 236
imp 237 76
all 238
imp 239 76
= 52 17
imp 241 76
all 242
imp 243 76
= 63 5
imp 245 76
all 246
imp 247 76
+ 225 5
= 63 249
imp 250 76
all 251
imp 252 76
= 63 225
imp 254 76
all 255
imp 256 76
imp 253 257
imp 248 258
spec 215 1 234
spec 214 99 260
spec 259 5 261
mp 244 262 234
= 1 236
refl 133
law 265
subst 264 133 17 234 266
subst 248 17 133 267 234
mp 240 263 268
mp 224 235 269
mp 220 270 234
intro 271
intro 272
gen 273
intro 274
intro 275
gen 276
gen 277
gen 278
intro 279
+ 5 17
= 194 281
imp 282 76
all 283
imp 284 76
* 114 1
= 286 17
imp 287 76
all 288
imp 289 76
= 286 18
imp 291 76
all 292
imp 293 76
= 286 5
imp 295 76
all 296
imp 297 76
imp 294 298
imp 290 299
* 225 1
= 301 17
imp 302 76
all 303
imp 304 76
= 301 18
imp 306 76
all 307
imp 308 76
= 301 5
imp 310 76
all 311
imp 312 76
imp 309 313
imp 305 314
all 315
spec 210 17 234
spec 316 1 317
spec 300 5 318
mp 206 319 234
= 25 42
spec 15 5 234
spec 321 1 322
subst 298 8 13 323 234
mp 285 320 324
intro 325
intro 326
gen 327
gen 328
gen 329
mp 216 280 330
intro 331
+ 99 17
= 286 333
imp 334 76
all 335
= 301 99
imp 337 76
all 338
imp 339 76
+ 114 99
+ 341 1
= 342 114
imp 343 76
all 344
imp 345 76
= 17 0
v n6
* 348 1
= 349 5
imp 350 76
all 351
imp 352 76
= 1 99
refl 17
law 355
subst 354 17 0 234 356
spec 79 114 234
subst 353 0 17 357 358
intro 359
= 100 0
imp 361 76
all 362
imp 363 76
spec 192 17 234
+ 99 114
+ 366 1
+ 0 114
= 367 368
imp 369 76
all 370
imp 371 76
+ 114 5
+ 373 1
+ 0 5
= 374 375
imp 376 76
all 377
imp 378 76
= 115 0
imp 380 76
all 381
imp 382 76
imp 379 383
+ 249 1
= 385 18
imp 386 76
all 387
imp 388 76
+ 225 1
= 390 17
imp 391 76
all 392
imp 393 76
imp 389 394
all 395
spec 141 17 234
spec 396 0 397
spec 384 99 398
= 342 368
imp 400 76
all 401
imp 402 76
= 367 341
imp 404 76
all 405
imp 406 76
+ 114 225
+ 408 1
+ 225 114
= 409 410
imp 411 76
all 412
imp 413 76
+ 410 1
= 415 5
imp 416 76
all 417
imp 418 76
= 409 5
imp 420 76
all 421
imp 422 76
imp 419 423
imp 414 424
+ 0 99
+ 225 348
+ 427 1
= 428 17
imp 429 76
all 430
imp 431 76
= 428 5
imp 433 76
all 434
imp 435 76
imp 95 436
imp 432 437
all 438
+ 17 99
spec 112 440 234
spec 439 333 441
spec 425 426 442
= 440 333
= 366 1
imp 445 423
spec 97 440 234
spec 446 333 447
= 1 341
+ 1 114
= 115 450
spec 15 99 234
spec 451 17 452
refl 333
law 454
subst 449 333 440 453 455
mp 444 448 456
mp 407 443 457
= 115 368
imp 459 76
all 460
imp 461 76
= 415 225
imp 463 76
all 464
imp 465 76
= 390 5
imp 467 76
all 468
imp 469 76
imp 470 419
imp 466 471
+ 348 225
+ 473 1
= 474 17
imp 475 76
all 476
imp 477 76
= 474 5
imp 479 76
all 480
imp 481 76
imp 95 482
imp 478 483
all 484
spec 112 333 234
spec 485 99 486
spec 472 426 487
mp 346 488 234
= 99 426
= 114 1
imp 491 470
spec 97 99 234
spec 492 426 493
= 1 368
spec 3 99 234
refl 426
law 497
subst 495 426 99 496 498
mp 490 494 499
mp 462 489 500
mp 403 458 501
mp 372 399 502
mp 364 365 503
mp 347 360 504
intro 505
* 225 5
+ 507 1
= 508 114
imp 509 76
all 510
imp 511 76
= 342 507
imp 513 76
all 514
imp 515 76
* 348 17
= 415 517
imp 518 76
all 519
imp 520 76
+ 517 1
= 522 5
imp 523 76
all 524
imp 525 76
imp 526 419
imp 521 527
spec 485 286 486
spec 528 99 529
= 333 286
= 341 1
imp 532 419
spec 97 333 234
spec 533 286 534
= 1 507
refl 286
law 537
subst 536 286 333 234 538
mp 531 535 539
mp 516 530 540
* 225 17
+ 542 1
= 543 114
imp 544 76
all 545
imp 546 76
= 508 542
imp 548 76
all 549
imp 550 76
* 348 99
= 522 552
imp 553 76
all 554
imp 555 76
+ 552 1
= 557 5
imp 558 76
all 559
imp 560 76
imp 561 526
imp 556 562
v n7
* 564 99
+ 565 1
= 566 17
imp 567 76
all 568
imp 569 76
= 566 5
imp 571 76
all 572
imp 573 76
imp 95 574
imp 570 575
all 576
* 114 5
spec 112 286 234
spec 577 578 579
spec 563 99 580
= 390 225
imp 582 76
all 583
imp 584 76
+ 348 1
= 586 348
imp 587 76
all 588
imp 589 76
* 348 5
= 522 591
imp 592 76
all 593
imp 594 76
imp 95 595
imp 590 596
+ 564 1
= 598 564
imp 599 76
all 600
imp 601 76
* 564 17
+ 603 1
* 564 5
= 604 605
imp 606 76
all 607
imp 608 76
imp 95 609
imp 602 610
all 611
v n8
+ 613 1
= 614 99
imp 615 76
all 616
imp 617 76
* 613 17
+ 619 1
= 620 122
imp 621 76
all 622
imp 623 76
imp 95 624
imp 618 625
all 626
all 627
spec 131 114 234
spec 628 114 629
spec 612 1 630
spec 597 5 631
spec 84 114 234
mp 585 632 633
imp 108 76
= 8 99
imp 636 76
all 637
imp 638 76
imp 635 639
spec 173 5 234
spec 640 1 641
mp 167 642 234
mp 171 634 643
mp 551 581 644
= 578 99
= 542 1
imp 647 561
spec 97 578 234
spec 648 99 649
mp 646 650 234
mp 547 645 651
mp 512 541 652
mp 346 506 653
mp 340 234 654
intro 655
= 349 114
imp 657 76
all 658
imp 659 76
spec 658 1 234
+ 114 301
= 662 341
+ 1 591
= 664 450
= 591 114
imp 665 666
+ 1 603
= 668 13
= 603 5
imp 669 670
all 671
spec 46 301 234
spec 672 99 673
spec 667 114 674
+ 225 591
= 676 1
+ 542 301
+ 552 591
= 679 1
* 225 25
* 348 133
= 682 1
= 682 349
refl 681
law 685
subst 684 25 5 234 686
subst 683 507 341 234 687
= 1 682
* 348 100
+ 552 349
= 690 691
* 564 8
* 564 1
+ 605 694
= 693 695
all 696
spec 67 225 234
spec 697 17 698
spec 692 1 699
subst 689 681 678 700 686
subst 680 681 341 688 701
= 676 664
= 1 552
refl 542
law 705
subst 704 542 114 234 706
refl 662
law 708
subst 703 114 542 707 709
subst 677 678 341 702 710
mp 663 675 711
mp 337 661 712
intro 713
mp 660 234 714
intro 715
gen 716
mp 94 234 717
intro 718
dne 719
mp 340 234 720
intro 721
mp 167 656 722
intro 723
dne 724
mp 340 234 725
intro 726
gen 727
mp 336 234 728
intro 729
dne 730
mp 290 234 731
intro 732
gen 733
mp 197 234 734
intro 735
dne 736
intro 737
intro 738
gen 739
gen 740
gen 741
mp 211 332 742
intro 743
spec 186 1 234
spec 185 0 745
mp 191 746 234
spec 89 1 234
mp 89 747 748
intro 749
gen 750
mp 193 744 751
intro 752
= 144 17
imp 754 76
all 755
imp 756 76
spec 156 5 234
s 99
+ 759 1
= 760 17
imp 761 76
all 762
imp 763 76
= 760 5
imp 765 76
all 766
imp 767 76
imp 95 768
imp 764 769
s 114
+ 771 1
= 772 17
imp 773 76
all 774
imp 775 76
= 772 5
imp 777 76
all 778
imp 779 76
imp 95 780
imp 776 781
all 782
spec 112 6 234
spec 783 1 784
spec 770 5 785
= 17 1
imp 787 76
imp 788 768
imp 108 789
spec 182 5 234
spec 790 1 791
mp 95 792 234
mp 175 793 234
mp 179 786 794
mp 171 795 234
mp 757 758 796
intro 797
dne 798
intro 799
intro 800
gen 801
gen 802
mp 187 753 803
intro 804
spec 165 1 234
mp 159 806 234
= 772 99
imp 808 76
all 809
imp 810 76
spec 809 1 234
+ 771 5
= 813 1
subst 354 17 133 267 356
= 813 115
= 1 17
refl 5
law 818
subst 817 5 160 234 819
+ 1 99
+ 230 821
+ 99 160
+ 114 6
= 1 824
= 824 1
+ 230 1
+ 99 827
+ 230 5
+ 114 829
= 830 1
+ 230 100
+ 230 373
= 833 827
spec 451 1 452
refl 832
law 836
subst 834 100 821 835 837
+ 114 827
+ 230 115
= 839 840
+ 225 8
+ 5 390
= 842 843
all 844
spec 34 99 234
spec 845 230 846
spec 841 1 847
subst 831 832 822 838 848
= 824 115
= 6 1
+ 1 230
spec 15 1 234
spec 14 230 853
+ 5 230
= 1 855
= 855 1
+ 1 0
s 858
+ 5 0
s 860
= 861 160
add0 1
law 863
refl 859
law 865
subst 862 858 1 864 866
addS 1 0
law 868
subst 857 859 160 867 869
refl 852
law 871
subst 856 852 160 870 872
subst 851 852 827 854 873
refl 823
law 875
subst 850 160 827 874 876
subst 826 828 822 849 877
subst 825 823 822 878 876
+ 230 99
+ 880 1
+ 230 114
+ 882 5
= 883 1
+ 882 1
= 885 840
+ 829 1
+ 230 8
= 887 888
all 889
spec 23 230 234
spec 890 99 891
spec 886 1 892
subst 884 832 822 838 893
= 813 13
= 771 1
+ 99 230
spec 451 230 452
+ 114 230
= 1 899
= 899 1
+ 99 0
s 902
+ 114 0
s 904
= 905 160
add0 99
law 907
refl 903
law 909
subst 906 902 99 908 910
addS 99 0
law 912
subst 901 903 759 911 913
refl 897
law 915
subst 900 897 759 914 916
subst 896 897 880 898 917
refl 760
law 919
subst 895 759 880 918 920
subst 814 881 822 894 921
subst 814 822 823 879 922
subst 816 160 5 820 923
subst 814 133 17 815 924
mp 761 812 925
intro 926
mp 811 234 927
intro 928
gen 929
mp 163 807 930
intro 931
dne 932
mp 764 234 933
intro 934
= 99 1
= 99 100
= 1 5
refl 1
law 939
subst 938 1 0 234 940
= 1 902
+ 17 0
add0 17
law 944
refl 943
law 946
subst 942 943 17 945 947
subst 937 0 1 941 948
subst 936 25 5 234 949
mp 37 234 950
intro 951
dne 952
mp 764 234 953
intro 954
mp 159 935 955
intro 956
dne 957
mp 764 234 958
intro 959
gen 960
mp 94 234 961
intro 962
dne 963
intro 964
intro 965
gen 966
gen 967
mp 183 805 968
intro 969
imp 179 76
= 8 143
imp 972 76
all 973
imp 974 76
imp 971 975
all 976
imp 173 977
all 978
imp 89 76
imp 980 191
all 981
ind 173
mp 89 234 748
intro 984
dne 985
intro 986
gen 987
mp 982 983 988
= 25 759
imp 990 76
all 991
imp 992 76
= 8 771
imp 994 76
all 995
imp 996 76
spec 150 1 234
spec 149 17 998
= 115 5
imp 1000 76
all 1001
imp 1002 76
imp 1003 76
= 8 114
imp 1005 76
all 1006
imp 1007 76
imp 1004 1008
spec 1009 1 234
= 772 6
imp 1011 76
all 1012
imp 1013 76
imp 1003 1014
spec 150 17 234
spec 1015 1 1016
mp 108 1017 234
subst 780 160 5 820 1018
mp 764 234 1019
intro 1020
mp 635 1010 1021
mp 639 999 1022
subst 997 160 5 820 1023
mp 993 234 1024
intro 1025
gen 1026
mp 163 807 1027
intro 1028
dne 1029
mp 975 234 1030
intro 1031
= 8 759
imp 1033 76
all 1034
imp 1035 76
spec 89 6 234
subst 1036 0 1 941 1037
mp 975 234 1038
intro 1039
mp 159 1032 1040
intro 1041
dne 1042
intro 1043
gen 1044
intro 1045
gen 1046
mp 979 989 1047
mp 174 970 1048
intro 1049
= 160 0
imp 1051 76
= 6 160
imp 1053 76
all 1054
imp 1055 76
imp 1052 1056
imp 165 1057
all 1058
= 0 0
imp 1060 76
= 0 160
imp 1062 76
all 1063
imp 1064 76
imp 1061 1065
ind 165
refl 0
law 1068
mp 1060 234 1069
intro 1070
dne 1071
intro 1072
mp 1066 1067 1073
= 160 160
spec 1054 1 234
refl 160
law 1077
mp 1075 1076 1078
intro 1079
intro 1080
intro 1081
gen 1082
mp 1059 1074 1083
mp 166 1050 1084
intro 1085
nz 1
law 1087
+ 5 160
= 1089 860
+ 1 6
= 1091 858
= 6 0
imp 1092 1093
+ 1 143
= 1095 13
= 143 5
imp 1096 1097
all 1098
spec 46 160 234
spec 1099 0 1100
spec 1094 5 1101
+ 17 6
= 1103 1
+ 143 5
= 1105 1
= 1 943
add0 5
law 1108
refl 860
law 1110
subst 1107 860 5 1109 1111
subst 1106 5 860 1112 234
+ 230 13
= 1 1105
+ 230 17
+ 1116 5
= 1117 1
+ 230 18
= 1119 827
refl 888
law 1121
subst 1120 8 13 323 1122
+ 1116 1
+ 230 25
= 1124 1125
spec 890 5 891
spec 1126 1 1127
subst 1118 888 1114 1123 1128
= 1105 13
= 143 1
spec 321 230 322
+ 17 230
= 1 1133
= 1133 1
s 943
= 1136 160
refl 861
law 1138
subst 1137 860 5 1109 1139
addS 5 0
law 1141
subst 1135 861 6 1140 1142
refl 855
law 1144
subst 1134 855 6 1143 1145
subst 1131 855 829 1132 1146
refl 7
law 1148
subst 1130 6 829 1147 1149
subst 1106 887 1114 1129 1150
subst 1115 7 1114 1151 1149
+ 5 827
+ 17 829
= 1154 1
+ 17 827
= 1156 1125
+ 99 8
+ 5 100
= 1158 1159
all 1160
spec 34 5 234
spec 1161 230 1162
spec 1157 1 1163
subst 1155 888 1114 1123 1164
= 1103 25
refl 1089
law 1167
subst 1166 160 827 874 1168
subst 1104 1153 1114 1165 1169
subst 1104 1114 7 1152 1170
subst 1104 7 860 1113 1171
mp 1090 1102 1172
mp 1051 1088 1173
mp 76 234 1174
intro 1175
gen 1176
mp 154 234 1177
intro 1178
dne 1179
intro 1180
gen 1181
mp 157 1086 1182
intro 1183
= 760 143
imp 1185 76
all 1186
imp 1187 76
spec 1186 1 234
+ 759 5
= 1190 160
= 1 133
refl 25
law 1193
subst 1192 25 5 234 1194
subst 817 5 25 1195 819
= 1190 1
+ 230 42
s 25
s 133
= 1 1200
= 1200 1
+ 42 230
+ 5 99
+ 1204 230
= 1205 1
+ 1 1116
= 1153 888
spec 34 1 234
spec 33 230 1209
spec 1208 17 1210
+ 1 1133
+ 5 897
= 1213 8
= 100 821
spec 15 17 234
spec 1215 230 1216
refl 1212
law 1218
subst 1214 1133 1116 1217 1219
+ 1204 1
= 1221 1159
spec 23 1 234
spec 22 17 1223
spec 1222 230 1224
subst 1206 1212 1207 1220 1225
subst 1206 1207 1198 1211 1226
s 42
= 1 1205
+ 42 0
s 1230
+ 1204 0
s 1232
= 1233 160
add0 42
law 1235
refl 1231
law 1237
subst 1234 1230 42 1236 1238
addS 42 0
law 1240
subst 1206 1231 1228 1239 1241
refl 1203
law 1243
subst 1229 1203 1228 1242 1244
= 1200 160
spec 1215 1 1216
refl 1199
law 1248
subst 1246 25 42 1247 1249
subst 1202 1228 1203 1245 1250
subst 1202 1203 1198 1227 1251
subst 1201 1199 1198 1252 1249
+ 880 5
= 1254 1
+ 230 133
= 1256 827
refl 1125
law 1258
subst 1257 25 42 1247 1259
= 881 832
spec 890 17 891
spec 1261 1 1262
subst 1255 1125 1198 1260 1263
= 1190 13
= 759 1
= 1 897
= 897 1
= 903 160
refl 1136
law 1270
subst 1269 943 17 945 1271
addS 17 0
law 1273
subst 1268 1136 143 1272 1274
refl 1133
law 1276
subst 1267 1133 143 1275 1277
subst 1266 1133 1116 1217 1278
refl 144
law 1280
subst 1265 143 1116 1279 1281
subst 1197 1124 1198 1264 1282
subst 1197 1198 1199 1253 1283
subst 1191 25 5 1196 1284
mp 145 1189 1285
intro 1286
mp 1188 234 1287
intro 1288
gen 1289
mp 94 234 1290
intro 1291
dne 1292
intro 1293
gen 1294
gen 1295
mp 151 1184 1296
intro 1297
spec 117 1 234
+ 100 5
= 1300 18
= 374 100
= 373 99
imp 1302 1303
+ 225 17
+ 1305 1
= 1306 8
= 1305 5
imp 1307 1308
all 1309
spec 40 100 234
spec 1310 17 1311
spec 1304 5 1312
+ 373 17
= 1314 1
+ 1 1204
+ 236 5
= 1 1317
= 1317 1
+ 17 114
+ 1320 5
= 1321 1
+ 5 821
spec 1161 1 1162
spec 32 99 1324
+ 17 373
= 1326 25
refl 1159
law 1328
subst 1327 100 821 835 1329
+ 1320 1
+ 17 115
= 1331 1332
= 134 1158
all 1334
spec 23 5 234
spec 1335 99 1336
spec 1333 1 1337
subst 1322 1159 1323 1330 1338
subst 1322 1323 1316 1325 1339
= 1317 13
spec 451 5 452
refl 134
law 1343
subst 1341 133 1204 1342 1344
subst 1319 1221 1316 1340 1345
subst 1318 134 1316 1346 1344
+ 821 5
+ 5 114
+ 1349 17
= 1350 1
+ 1 133
+ 5 236
= 1353 8
refl 1352
law 1355
subst 1354 133 1204 1342 1356
+ 1349 1
+ 5 115
= 1358 1359
spec 22 99 1223
spec 1360 5 1361
subst 1351 1352 1316 1357 1362
= 1314 42
refl 1300
law 1365
subst 1364 100 821 835 1366
subst 1315 1348 1316 1363 1367
subst 1315 1316 134 1347 1368
subst 1315 134 18 234 1369
mp 1301 1313 1370
mp 101 1299 1371
intro 1372
mp 119 234 1373
intro 1374
gen 1375
mp 137 234 1376
intro 1377
dne 1378
intro 1379
gen 1380
gen 1381
gen 1382
mp 142 1298 1383
intro 1384
* 225 99
+ 1386 1
= 1387 120
imp 1388 76
all 1389
imp 1390 76
* 348 114
+ 1392 1
= 1393 1386
imp 1394 76
all 1395
imp 1396 76
* 5 99
+ 1398 286
+ 1386 1399
= 1400 120
spec 1395 1399 234
* 17 114
+ 1403 57
+ 1392 1404
* 1 99
= 1405 1406
= 1 225
+ 348 17
= 1 1409
refl 249
law 1411
subst 1410 249 114 234 1412
refl 114
law 1414
subst 1408 114 249 1413 1415
* 1409 5
+ 1403 1417
+ 1392 1418
* 1409 1
= 1419 1420
= 1 373
refl 100
law 1423
subst 1422 100 17 234 1424
subst 354 17 100 1425 356
= 1419 1
* 1 225
* 99 225
+ 1398 1429
+ 1428 1430
+ 57 1431
* 249 100
* 1409 373
= 1 1434
= 1434 1
+ 5 225
* 1437 821
+ 17 348
* 1439 1349
= 1440 1
+ 57 1398
+ 1428 1429
+ 1442 1443
* 5 17
+ 1445 1403
* 5 348
* 114 348
+ 1447 1448
+ 1446 1449
= 1450 1
+ 1398 1443
+ 57 1452
+ 1403 1449
+ 1445 1454
+ 1445 1
= 1455 1456
+ 1447 1
+ 1403 1458
+ 1403 1
+ 1447 1460
= 1459 1461
+ 1429 8
+ 1429 1
+ 5 1464
= 1463 1465
all 1466
spec 34 1398 234
spec 1467 1428 1468
spec 1462 1429 1469
refl 1453
law 1471
subst 1457 1452 1431 1470 1472
+ 1446 1
+ 1445 1460
= 1474 1475
* 17 99
+ 1477 5
+ 1478 1
+ 1477 8
= 1479 1480
all 1481
spec 23 57 234
spec 1482 1398 1483
spec 1476 1443 1484
subst 1451 1453 1432 1473 1485
* 5 821
* 225 821
+ 1487 1488
* 17 1349
* 348 1349
+ 1490 1491
= 1492 1
+ 1442 1488
+ 1446 1491
= 1495 1474
= 1491 1
+ 301 1386
+ 591 1392
= 1499 1
+ 1428 1386
+ 1447 1392
= 1502 1458
* 1 348
= 349 1504
spec 59 225 234
spec 1505 99 1506
refl 1501
law 1508
subst 1503 1386 1429 1507 1509
+ 1 1392
= 1499 1511
spec 1505 1 1506
refl 1498
law 1514
subst 1512 301 1428 1513 1515
subst 1500 1501 1443 1510 1516
* 348 8
+ 591 349
= 1518 1519
spec 697 1 698
spec 1520 99 1521
subst 1497 1498 1443 1517 1522
refl 1494
law 1524
subst 1496 1488 1443 1523 1525
+ 1 1491
= 1492 1527
= 1490 1
+ 52 1398
+ 62 1403
+ 1 1403
= 1531 1532
* 1 17
= 63 1534
spec 59 5 234
spec 1535 1 1536
refl 1530
law 1538
subst 1533 52 57 1537 1539
* 99 8
+ 122 194
= 1541 1542
all 1543
spec 67 5 234
spec 1544 1 1545
spec 65 99 1546
subst 1529 1530 1442 1540 1547
refl 1489
law 1549
subst 1528 1487 1442 1548 1550
subst 1493 1494 1444 1526 1551
* 1439 1
+ 63 349
= 1553 1554
* 133 1
+ 194 52
= 1556 1557
all 1558
spec 73 5 234
spec 1559 225 1560
spec 1555 821 1561
subst 1441 1489 1444 1552 1562
subst 1441 1444 1432 1486 1563
* 1437 100
* 1439 373
= 1566 1553
refl 1565
law 1568
subst 1567 100 821 835 1569
* 1 373
= 1434 1571
+ 1 348
= 586 1573
spec 15 225 234
spec 1574 5 1575
refl 1433
law 1577
subst 1572 249 1437 1576 1578
subst 1436 1565 1438 1570 1579
subst 1436 1438 1432 1564 1580
subst 1435 1433 1432 1581 1578
+ 1428 1398
+ 57 1583
+ 1429 1584
+ 1447 1403
+ 1445 1586
+ 1448 1587
= 1588 1
+ 1429 1583
+ 57 1590
+ 1448 1586
+ 1445 1592
= 1593 1456
= 1592 1
+ 1429 1398
+ 1428 1596
+ 1448 1403
+ 1447 1598
= 1599 1458
+ 1448 1
+ 1 1448
= 1601 1602
spec 15 1429 234
spec 1603 1398 1604
refl 1597
law 1606
subst 1600 1596 1430 1605 1607
+ 1448 1458
+ 1447 1601
= 1609 1610
* 225 564
+ 1612 8
+ 1612 1
+ 5 1614
= 1613 1615
all 1616
spec 34 1429 234
spec 1617 1428 1618
spec 1611 1398 1619
subst 1595 1597 1431 1608 1620
refl 1591
law 1622
subst 1594 1590 1431 1621 1623
+ 1448 1456
+ 1445 1601
= 1625 1626
spec 1617 57 1618
spec 1627 1583 1628
subst 1589 1591 1432 1624 1629
* 249 1
+ 1398 1631
+ 1429 1632
+ 1448 1418
= 1634 1601
= 1418 1
+ 57 1428
+ 1398 1637
+ 1445 1447
+ 1403 1639
= 1640 1
+ 1398 1428
+ 57 1642
+ 1403 1447
+ 1445 1644
= 1645 1456
= 1460 1532
spec 15 1398 234
spec 1647 1428 1648
refl 1643
law 1650
subst 1646 1642 1583 1649 1651
+ 1403 1456
= 1653 1475
spec 1467 57 1468
spec 1654 1428 1655
subst 1641 1643 1584 1652 1656
= 1418 1460
= 1417 1
* 1437 1
* 1439 5
= 1661 1
+ 52 301
+ 62 591
= 1664 1
+ 57 301
+ 1445 591
= 1667 1456
refl 1666
law 1669
subst 1668 301 1428 1513 1670
= 1664 664
refl 1663
law 1673
subst 1672 52 57 1537 1674
subst 1665 1666 1637 1671 1675
spec 1555 1 1561
subst 1662 1663 1637 1676 1677
= 1417 57
refl 1631
law 1680
subst 1679 249 1437 1576 1681
subst 1659 1660 1637 1678 1682
refl 1632
law 1684
subst 1658 1631 1637 1683 1685
subst 1636 1638 1584 1657 1686
refl 1633
law 1688
subst 1635 1632 1584 1687 1689
+ 1 1418
= 1419 1691
+ 1386 1632
refl 1693
law 1694
subst 1692 1386 1429 1507 1695
subst 1427 1633 1585 1690 1696
subst 1427 1585 1432 1630 1697
subst 1427 1432 1433 1582 1698
subst 1421 100 17 1426 1699
subst 1407 249 114 1416 1700
mp 1401 1402 1701
intro 1702
mp 1397 234 1703
intro 1704
gen 1705
mp 103 234 1706
intro 1707
dne 1708
mp 1391 234 1709
intro 1710
gen 1711
mp 118 234 1712
intro 1713
dne 1714
intro 1715
intro 1716
gen 1717
gen 1718
gen 1719
gen 1720
mp 132 1385 1721
intro 1722
= 115 17
imp 1724 76
all 1725
imp 1726 76
= 390 99
imp 1728 76
all 1729
imp 1730 76
+ 114 8
= 1732 17
spec 1729 8 234
+ 225 18
= 1735 1
= 1735 13
= 1 114
= 1 1305
refl 373
law 1740
subst 1739 373 99 234 1741
refl 99
law 1743
subst 1738 99 373 1742 1744
+ 1 1349
+ 1305 5
= 1 1747
= 1747 1
+ 17 225
+ 1750 5
= 1751 1
+ 5 450
spec 32 114 1324
+ 17 249
= 1755 25
+ 1 225
= 390 1757
spec 15 114 234
spec 1758 1 1759
refl 1359
law 1761
subst 1756 115 450 1760 1762
+ 1750 1
+ 17 390
= 1764 1765
spec 1335 114 1336
spec 1766 1 1767
subst 1752 1359 1753 1763 1768
subst 1752 1753 1746 1754 1769
= 1747 13
spec 1758 5 1759
refl 374
law 1773
subst 1771 373 1349 1772 1774
subst 1749 1358 1746 1770 1775
subst 1748 374 1746 1776 1774
+ 114 13
+ 225 281
= 1779 1
+ 1 373
+ 5 1305
= 1782 8
refl 1781
law 1784
subst 1783 373 1349 1772 1785
+ 348 8
+ 5 586
= 1787 1788
all 1789
spec 34 114 234
spec 1790 1 1791
spec 844 5 1792
subst 1780 1781 1746 1786 1793
= 1735 390
refl 1732
law 1796
subst 1795 8 13 323 1797
subst 1736 1778 1746 1794 1798
subst 1736 1746 374 1777 1799
subst 1737 373 99 1745 1800
subst 1736 100 17 1426 1801
mp 1733 1734 1802
intro 1803
mp 1731 234 1804
intro 1805
gen 1806
mp 103 234 1807
intro 1808
dne 1809
mp 1727 234 1810
intro 1811
gen 1812
mp 103 234 1813
intro 1814
dne 1815
intro 1816
intro 1817
gen 1818
gen 1819
gen 1820
mp 113 1723 1821
intro 1822
= 860 1
spec 93 0 234
= 943 1
subst 1826 5 1 234 1109
mp 1824 1825 1827
intro 1828
intro 1829
gen 1830
gen 1831
mp 98 1823 1832
intro 1833
spec 87 1 234
spec 3 1 234
mp 3 1835 1836
intro 1837
gen 1838
mp 90 1834 1839
intro 1840
= 858 1
spec 82 0 234
mp 1842 1843 864
intro 1844
gen 1845
mp 85 1841 1846
intro 1847
* 1 0
= 1849 0
spec 77 0 234
mul0 1
law 1852
mp 1850 1851 1853
intro 1854
gen 1855
mp 80 1848 1856
intro 1857
* 333 5
= 1859 1
* 1 18
* 5 333
= 1862 1
+ 1534 57
+ 1398 1445
= 1865 1
+ 63 57
+ 122 1445
+ 122 1
= 1868 1869
spec 59 1 234
spec 58 5 1871
refl 1867
law 1873
subst 1870 57 52 1872 1874
+ 1 1445
= 1865 1876
spec 58 17 1871
refl 1864
law 1879
subst 1877 1534 63 1878 1880
subst 1866 1867 70 1875 1881
* 5 100
+ 1398 52
= 1883 1884
spec 67 1 234
spec 66 17 1886
spec 1885 5 1887
subst 1863 1864 70 1882 1888
* 333 1
* 1 333
= 1890 1891
spec 59 18 234
spec 1892 1 1893
subst 1860 1861 70 1889 1894
gen 1895
gen 1896
gen 1897
mp 74 1858 1898
intro 1899
* 17 1089
* 17 160
+ 62 1902
= 1901 1903
imp 65 1904
all 1905
* 5 858
* 5 0
+ 52 1908
= 1907 1909
ind 65
* 17 860
= 1912 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1916 1917
* 17 0
= 1 1919
mul0 5
law 1921
refl 1908
law 1923
subst 1920 1908 0 1922 1924
refl 1915
law 1926
subst 1918 0 1908 1925 1927
= 1 1916
add0 52
law 1930
subst 1929 1915 52 1931 1927
subst 1914 1915 1909 1928 1932
= 1912 63
refl 1907
law 1935
subst 1934 858 1 864 1936
subst 1913 52 1909 1933 1937
mp 1910 1911 1938
* 99 1103
= 1940 1
* 17 9
s 18
* 99 1943
= 1944 1
+ 61 17
* 99 18
+ 1947 99
= 1948 1
+ 64 17
* 99 17
+ 1951 122
+ 1952 99
= 1953 1
+ 63 17
+ 62 1955
+ 122 99
+ 1951 1957
+ 1951 1
= 1958 1959
* 99 6
= 1 1961
mulS 17 1
law 1963
refl 1902
law 1965
subst 1962 1902 1955 1964 1966
refl 1956
law 1968
subst 1960 1955 1902 1967 1969
+ 1952 1
+ 1951 1869
= 1971 1972
* 114 99
+ 1974 5
+ 1975 1
+ 1974 8
= 1976 1977
all 1978
spec 23 62 234
spec 1979 63 1980
spec 1973 17 1981
subst 1954 1956 1903 1970 1982
= 1948 821
refl 1946
law 1985
subst 1984 61 64 234 1986
subst 1949 1950 1903 1983 1987
mulS 17 8
law 1989
subst 1945 1946 1903 1988 1990
= 1940 194
addS 5 1
law 1993
refl 1901
law 1995
subst 1992 1089 9 1994 1996
subst 1941 1942 1903 1991 1997
intro 1998
gen 1999
mp 1906 1939 2000
gen 2001
gen 2002
mp 68 1900 2003
intro 2004
* 5 160
* 160 5
= 2006 2007
imp 58 2008
all 2009
= 1849 48
ind 58
= 1908 1
* 0 5
= 1 2014
spec 49 1 234
refl 48
law 2017
subst 2015 48 0 2016 2018
subst 2013 0 48 2019 1853
mp 2011 2012 2020
* 17 6
= 2022 1
+ 52 5
+ 62 17
= 2025 1
+ 57 5
* 6 17
= 1 2028
spec 55 1 234
spec 54 5 2030
refl 2007
law 2032
subst 2029 2007 2027 2031 2033
= 2025 42
refl 2024
law 2036
subst 2035 52 57 234 2037
subst 2026 2027 2007 2034 2038
mulS 5 1
law 2040
subst 2023 2024 2007 2039 2041
intro 2042
gen 2043
mp 2010 2021 2044
gen 2045
mp 60 2005 2046
intro 2047
* 6 160
+ 2006 160
= 2049 2050
imp 54 2051
all 2052
* 160 0
+ 1849 0
= 2054 2055
ind 54
* 6 0
= 2058 1
= 0 1
+ 1908 0
= 1 2061
add0 1849
law 2063
refl 2055
law 2065
subst 2062 2055 1849 2064 2066
= 1 1908
refl 1849
law 2069
subst 2068 1849 0 1853 2070
subst 2060 1849 2055 2067 2071
mul0 160
law 2073
subst 2059 0 2055 2072 2074
mp 2056 2057 2075
* 143 6
= 2077 1
+ 51 6
* 143 5
+ 2080 143
= 2081 1
+ 53 6
+ 62 5
+ 2084 143
= 2085 1
+ 53 5
s 2087
+ 2084 17
s 2089
= 2090 1
+ 2024 1
s 2092
+ 2025 5
s 2094
= 2095 1
+ 2024 160
+ 2025 6
= 2098 1091
= 1 2022
refl 2006
law 2101
subst 2100 2006 2024 2041 2102
refl 2097
law 2104
subst 2099 2024 2006 2103 2105
= 1 2098
addS 2024 1
law 2108
subst 2107 2097 2093 2109 2105
subst 2096 2097 2050 2106 2110
= 2090 160
+ 2084 1
+ 1917 5
= 2113 2114
+ 1951 5
+ 2116 1
+ 1959 5
= 2117 2118
all 2119
spec 29 52 234
spec 2120 1 2121
spec 2115 5 2122
refl 2088
law 2124
subst 2112 2087 2092 2123 2125
subst 2091 2093 2050 2111 2126
addS 53 5
law 2128
subst 2086 2088 2050 2127 2129
= 2081 1095
refl 2079
law 2132
subst 2131 51 53 234 2133
subst 2082 2083 2050 2130 2134
mulS 6 1
law 2136
subst 2078 2079 2050 2135 2137
intro 2138
gen 2139
mp 2053 2076 2140
gen 2141
mp 56 2048 2142
intro 2143
* 0 160
= 2145 0
imp 49 2146
all 2147
* 0 0
= 2149 0
ind 49
mul0 0
law 2152
mp 2150 2151 2153
* 0 6
= 2155 1
+ 48 0
+ 2014 0
= 2158 1
add0 48
law 2160
subst 2159 48 0 234 2161
mulS 0 1
law 2163
subst 2156 2157 0 2162 2164
intro 2165
gen 2166
mp 2148 2154 2167
mp 50 2144 2168
intro 2169
= 100 25
= 99 17
imp 2171 2172
= 115 8
= 114 5
imp 2174 2175
all 2176
spec 40 17 234
spec 2177 5 2178
spec 2173 1 2179
= 133 1
= 1204 1
spec 14 5 853
subst 2182 13 8 2183 234
subst 2181 42 8 2184 1247
mp 36 2180 2185
intro 2186
gen 2187
gen 2188
gen 2189
mp 47 2170 2190
intro 2191
+ 17 160
= 2193 1089
imp 2194 37
imp 38 2195
all 2196
= 860 858
imp 2198 91
ind 38
subst 1826 858 1 864 234
subst 787 860 1 2201 1112
intro 2202
mp 2199 2200 2203
= 1199 9
inj 25 8
law 2206
+ 99 6
= 2208 1
subst 2209 1089 9 1994 234
= 1 2208
addS 17 1
law 2212
refl 2193
law 2214
subst 2211 2193 1199 2213 2215
subst 1202 2193 9 2210 2216
mp 2205 2207 2217
mp 36 234 2218
intro 2219
intro 2220
gen 2221
mp 2197 2204 2222
gen 2223
gen 2224
mp 41 2192 2225
intro 2226
+ 99 18
= 2228 1
+ 333 5
= 2230 1
+ 281 1
+ 440 1
+ 17 100
= 2233 2234
spec 1335 17 1336
spec 2235 1 2236
= 2230 13
spec 1215 5 1216
refl 19
law 2240
subst 2238 18 281 2239 2241
subst 2231 2232 31 2237 2242
= 1 2230
+ 333 1
+ 99 25
= 2245 2246
= 374 1732
all 2248
spec 23 17 234
spec 2249 5 2250
spec 2247 1 2251
subst 2244 19 20 2252 2241
subst 2229 19 31 2243 2253
gen 2254
gen 2255
gen 2256
mp 35 2227 2257
intro 2258
+ 17 13
+ 133 17
= 1 2261
spec 2249 1 2250
spec 1334 5 2263
refl 26
law 2265
subst 2262 26 2260 2264 2266
= 2228 100
refl 20
law 2269
subst 2268 8 13 323 2270
subst 2229 2260 26 2267 2271
subst 2231 20 26 2272 2252
gen 2273
gen 2274
gen 2275
mp 30 2259 2276
intro 2277
+ 18 160
+ 17 1089
= 2279 2280
imp 21 2281
all 2282
+ 8 0
+ 5 858
= 2284 2285
ind 21
+ 18 0
= 2288 1
= 18 25
= 1 860
refl 858
law 2292
subst 2291 858 1 864 2293
refl 8
law 2295
subst 2290 1 858 2294 2296
add0 8
law 2298
subst 2289 8 2285 2297 2299
mp 2286 2287 2300
+ 333 6
= 2302 1
s 19
s 2230
= 2305 1
s 20
s 2228
= 2308 1
+ 17 9
+ 99 1943
= 2311 100
= 1 1103
subst 2313 1089 9 1994 1168
refl 2310
law 2315
subst 2312 9 1089 2314 2316
= 1 2311
addS 17 8
law 2319
subst 2318 2310 2307 2320 2316
subst 2309 2310 2280 2317 2321
= 2305 160
refl 2304
law 2324
subst 2323 19 20 234 2325
subst 2306 2307 2280 2322 2326
addS 18 1
law 2328
subst 2303 2304 2280 2327 2329
intro 2330
gen 2331
mp 2283 2301 2332
gen 2333
gen 2334
mp 24 2278 2335
intro 2336
+ 160 5
= 1089 2338
imp 14 2339
all 2340
= 858 2
ind 14
= 1 375
refl 2
law 2345
subst 2344 2 1 1836 2346
subst 1824 1 2 2347 864
mp 2342 2343 2348
= 1943 1
s 13
+ 6 17
= 1 2352
spec 11 1 234
spec 10 5 2354
refl 2338
law 2356
subst 2353 2338 2351 2355 2357
= 1943 160
refl 9
law 2360
subst 2359 8 13 234 2361
subst 2350 2351 2338 2358 2362
subst 1104 9 2338 2363 1994
intro 2364
gen 2365
mp 2341 2349 2366
gen 2367
mp 16 2337 2368
intro 2369
+ 6 160
s 1089
= 2371 2372
imp 10 2373
all 2374
+ 160 0
= 2376 859
ind 10
+ 6 0
= 2379 1
subst 1053 1 858 2294 1078
add0 160
law 2382
subst 2380 160 859 2381 2383
mp 2377 2378 2384
+ 143 6
= 2386 1
s 7
s 1105
= 2389 1
s 9
s 1943
= 2392 160
refl 2391
law 2394
subst 2393 9 1089 2314 2395
= 2389 160
refl 2388
law 2398
subst 2397 7 9 234 2399
subst 2390 2391 2372 2396 2400
addS 6 1
law 2402
subst 2387 2388 2372 2401 2403
intro 2404
gen 2405
mp 2375 2385 2406
gen 2407
mp 12 2370 2408
intro 2409
+ 0 160
= 2411 160
imp 3 2412
all 2413
+ 0 0
= 2415 0
ind 3
add0 0
law 2418
mp 2416 2417 2419
+ 0 6
= 2421 1
s 2
s 375
= 2424 160
refl 2423
law 2426
subst 2425 2 1 234 2427
addS 0 1
law 2429
subst 2422 2423 160 2428 2430
intro 2431
gen 2432
mp 2414 2420 2433
mp 4 2410 2434"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
