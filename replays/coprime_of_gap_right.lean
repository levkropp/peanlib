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
= 5 0
bot
imp 6 7
all 8
imp 9 7
v n3
= 5 11
imp 12 7
all 13
imp 14 7
z
s 16
= 1 17
imp 15 18
imp 10 19
all 20
v n4
= 5 22
imp 23 7
all 24
imp 25 7
imp 26 19
all 27
imp 21 28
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
= 52 99
imp 212 76
all 213
imp 214 76
= 52 17
imp 216 76
all 217
imp 218 76
= 52 114
imp 220 76
all 221
imp 222 76
s 0
= 1 224
imp 223 225
imp 215 226
hyp
spec 227 1 228
+ 114 17
= 52 230
imp 231 76
all 232
imp 233 76
v n5
= 63 235
imp 236 76
all 237
imp 238 76
+ 235 5
= 63 240
imp 241 76
all 242
imp 243 76
= 63 5
imp 245 76
all 246
imp 247 76
imp 244 248
imp 239 249
spec 210 1 228
spec 209 99 251
spec 250 5 252
mp 223 253 228
= 1 230
refl 133
law 256
subst 255 133 17 228 257
subst 248 17 133 258 228
mp 234 254 259
mp 219 229 260
mp 215 261 228
intro 262
intro 263
gen 264
intro 265
intro 266
gen 267
gen 268
gen 269
intro 270
* 114 1
= 272 17
imp 273 76
all 274
imp 275 76
+ 99 17
= 272 277
imp 278 76
all 279
* 235 1
= 281 99
imp 282 76
all 283
imp 284 76
+ 114 99
+ 286 1
= 287 114
imp 288 76
all 289
imp 290 76
= 17 0
v n6
* 293 1
= 294 5
imp 295 76
all 296
imp 297 76
= 1 99
refl 17
law 300
subst 299 17 0 228 301
spec 79 114 228
subst 298 0 17 302 303
intro 304
= 100 0
imp 306 76
all 307
imp 308 76
spec 192 17 228
+ 99 114
+ 311 1
+ 0 114
= 312 313
imp 314 76
all 315
imp 316 76
+ 114 5
+ 318 1
+ 0 5
= 319 320
imp 321 76
all 322
imp 323 76
= 115 0
imp 325 76
all 326
imp 327 76
imp 324 328
+ 240 1
= 330 18
imp 331 76
all 332
imp 333 76
+ 235 1
= 335 17
imp 336 76
all 337
imp 338 76
imp 334 339
all 340
spec 141 17 228
spec 341 0 342
spec 329 99 343
= 287 313
imp 345 76
all 346
imp 347 76
= 312 286
imp 349 76
all 350
imp 351 76
+ 114 235
+ 353 1
+ 235 114
= 354 355
imp 356 76
all 357
imp 358 76
+ 355 1
= 360 5
imp 361 76
all 362
imp 363 76
= 354 5
imp 365 76
all 366
imp 367 76
imp 364 368
imp 359 369
+ 0 99
+ 235 293
+ 372 1
= 373 17
imp 374 76
all 375
imp 376 76
= 373 5
imp 378 76
all 379
imp 380 76
imp 95 381
imp 377 382
all 383
+ 17 99
spec 112 385 228
spec 384 277 386
spec 370 371 387
= 385 277
= 311 1
imp 390 368
spec 97 385 228
spec 391 277 392
= 1 286
+ 1 114
= 115 395
spec 15 99 228
spec 396 17 397
refl 277
law 399
subst 394 277 385 398 400
mp 389 393 401
mp 352 388 402
= 115 313
imp 404 76
all 405
imp 406 76
= 360 235
imp 408 76
all 409
imp 410 76
= 335 5
imp 412 76
all 413
imp 414 76
imp 415 364
imp 411 416
+ 293 235
+ 418 1
= 419 17
imp 420 76
all 421
imp 422 76
= 419 5
imp 424 76
all 425
imp 426 76
imp 95 427
imp 423 428
all 429
spec 112 277 228
spec 430 99 431
spec 417 371 432
mp 291 433 228
= 99 371
= 114 1
imp 436 415
spec 97 99 228
spec 437 371 438
= 1 313
spec 3 99 228
refl 371
law 442
subst 440 371 99 441 443
mp 435 439 444
mp 407 434 445
mp 348 403 446
mp 317 344 447
mp 309 310 448
mp 292 305 449
intro 450
* 235 5
+ 452 1
= 453 114
imp 454 76
all 455
imp 456 76
= 287 452
imp 458 76
all 459
imp 460 76
* 293 17
= 360 462
imp 463 76
all 464
imp 465 76
+ 462 1
= 467 5
imp 468 76
all 469
imp 470 76
imp 471 364
imp 466 472
spec 430 272 431
spec 473 99 474
= 277 272
= 286 1
imp 477 364
spec 97 277 228
spec 478 272 479
= 1 452
refl 272
law 482
subst 481 272 277 228 483
mp 476 480 484
mp 461 475 485
* 235 17
+ 487 1
= 488 114
imp 489 76
all 490
imp 491 76
= 453 487
imp 493 76
all 494
imp 495 76
* 293 99
= 467 497
imp 498 76
all 499
imp 500 76
+ 497 1
= 502 5
imp 503 76
all 504
imp 505 76
imp 506 471
imp 501 507
v n7
* 509 99
+ 510 1
= 511 17
imp 512 76
all 513
imp 514 76
= 511 5
imp 516 76
all 517
imp 518 76
imp 95 519
imp 515 520
all 521
* 114 5
spec 112 272 228
spec 522 523 524
spec 508 99 525
= 335 235
imp 527 76
all 528
imp 529 76
+ 293 1
= 531 293
imp 532 76
all 533
imp 534 76
* 293 5
= 467 536
imp 537 76
all 538
imp 539 76
imp 95 540
imp 535 541
+ 509 1
= 543 509
imp 544 76
all 545
imp 546 76
* 509 17
+ 548 1
* 509 5
= 549 550
imp 551 76
all 552
imp 553 76
imp 95 554
imp 547 555
all 556
v n8
+ 558 1
= 559 99
imp 560 76
all 561
imp 562 76
* 558 17
+ 564 1
= 565 122
imp 566 76
all 567
imp 568 76
imp 95 569
imp 563 570
all 571
all 572
spec 131 114 228
spec 573 114 574
spec 557 1 575
spec 542 5 576
spec 84 114 228
mp 530 577 578
imp 108 76
= 8 99
imp 581 76
all 582
imp 583 76
imp 580 584
spec 173 5 228
spec 585 1 586
mp 167 587 228
mp 171 579 588
mp 496 526 589
= 523 99
= 487 1
imp 592 506
spec 97 523 228
spec 593 99 594
mp 591 595 228
mp 492 590 596
mp 457 486 597
mp 291 451 598
mp 285 228 599
intro 600
= 294 114
imp 602 76
all 603
imp 604 76
spec 603 1 228
+ 114 281
= 607 286
+ 1 536
= 609 395
= 536 114
imp 610 611
+ 1 548
= 613 13
= 548 5
imp 614 615
all 616
spec 46 281 228
spec 617 99 618
spec 612 114 619
+ 235 536
= 621 1
+ 487 281
+ 497 536
= 624 1
* 235 25
* 293 133
= 627 1
= 627 294
refl 626
law 630
subst 629 25 5 228 631
subst 628 452 286 228 632
= 1 627
* 293 100
+ 497 294
= 635 636
* 509 8
* 509 1
+ 550 639
= 638 640
all 641
spec 67 235 228
spec 642 17 643
spec 637 1 644
subst 634 626 623 645 631
subst 625 626 286 633 646
= 621 609
= 1 497
refl 487
law 650
subst 649 487 114 228 651
refl 607
law 653
subst 648 114 487 652 654
subst 622 623 286 647 655
mp 608 620 656
mp 282 606 657
intro 658
mp 605 228 659
intro 660
gen 661
mp 94 228 662
intro 663
dne 664
mp 285 228 665
intro 666
mp 167 601 667
intro 668
dne 669
mp 285 228 670
intro 671
gen 672
mp 280 228 673
intro 674
dne 675
mp 276 228 676
intro 677
gen 678
mp 197 228 679
intro 680
dne 681
intro 682
intro 683
gen 684
gen 685
gen 686
mp 211 271 687
intro 688
spec 186 1 228
spec 185 0 690
mp 191 691 228
spec 89 1 228
mp 89 692 693
intro 694
gen 695
mp 193 689 696
intro 697
= 144 17
imp 699 76
all 700
imp 701 76
spec 156 5 228
s 99
+ 704 1
= 705 17
imp 706 76
all 707
imp 708 76
= 705 5
imp 710 76
all 711
imp 712 76
imp 95 713
imp 709 714
s 114
+ 716 1
= 717 17
imp 718 76
all 719
imp 720 76
= 717 5
imp 722 76
all 723
imp 724 76
imp 95 725
imp 721 726
all 727
spec 112 6 228
spec 728 1 729
spec 715 5 730
= 17 1
imp 732 76
imp 733 713
imp 108 734
spec 182 5 228
spec 735 1 736
mp 95 737 228
mp 175 738 228
mp 179 731 739
mp 171 740 228
mp 702 703 741
intro 742
dne 743
intro 744
intro 745
gen 746
gen 747
mp 187 698 748
intro 749
spec 165 1 228
mp 159 751 228
= 717 99
imp 753 76
all 754
imp 755 76
spec 754 1 228
+ 716 5
= 758 1
subst 299 17 133 258 301
= 758 115
= 1 17
refl 5
law 763
subst 762 5 160 228 764
+ 1 99
+ 224 766
+ 99 160
+ 114 6
= 1 769
= 769 1
+ 224 1
+ 99 772
+ 224 5
+ 114 774
= 775 1
+ 224 100
+ 224 318
= 778 772
spec 396 1 397
refl 777
law 781
subst 779 100 766 780 782
+ 114 772
+ 224 115
= 784 785
+ 235 8
+ 5 335
= 787 788
all 789
spec 34 99 228
spec 790 224 791
spec 786 1 792
subst 776 777 767 783 793
= 769 115
= 6 1
+ 1 224
spec 15 1 228
spec 14 224 798
+ 5 224
= 1 800
= 800 1
+ 1 0
s 803
+ 5 0
s 805
= 806 160
add0 1
law 808
refl 804
law 810
subst 807 803 1 809 811
addS 1 0
law 813
subst 802 804 160 812 814
refl 797
law 816
subst 801 797 160 815 817
subst 796 797 772 799 818
refl 768
law 820
subst 795 160 772 819 821
subst 771 773 767 794 822
subst 770 768 767 823 821
+ 224 99
+ 825 1
+ 224 114
+ 827 5
= 828 1
+ 827 1
= 830 785
+ 774 1
+ 224 8
= 832 833
all 834
spec 23 224 228
spec 835 99 836
spec 831 1 837
subst 829 777 767 783 838
= 758 13
= 716 1
+ 99 224
spec 396 224 397
+ 114 224
= 1 844
= 844 1
+ 99 0
s 847
+ 114 0
s 849
= 850 160
add0 99
law 852
refl 848
law 854
subst 851 847 99 853 855
addS 99 0
law 857
subst 846 848 704 856 858
refl 842
law 860
subst 845 842 704 859 861
subst 841 842 825 843 862
refl 705
law 864
subst 840 704 825 863 865
subst 759 826 767 839 866
subst 759 767 768 824 867
subst 761 160 5 765 868
subst 759 133 17 760 869
mp 706 757 870
intro 871
mp 756 228 872
intro 873
gen 874
mp 163 752 875
intro 876
dne 877
mp 709 228 878
intro 879
= 99 1
= 99 100
= 1 5
refl 1
law 884
subst 883 1 0 228 885
= 1 847
+ 17 0
add0 17
law 889
refl 888
law 891
subst 887 888 17 890 892
subst 882 0 1 886 893
subst 881 25 5 228 894
mp 37 228 895
intro 896
dne 897
mp 709 228 898
intro 899
mp 159 880 900
intro 901
dne 902
mp 709 228 903
intro 904
gen 905
mp 94 228 906
intro 907
dne 908
intro 909
intro 910
gen 911
gen 912
mp 183 750 913
intro 914
imp 179 76
= 8 143
imp 917 76
all 918
imp 919 76
imp 916 920
all 921
imp 173 922
all 923
imp 89 76
imp 925 191
all 926
ind 173
mp 89 228 693
intro 929
dne 930
intro 931
gen 932
mp 927 928 933
= 25 704
imp 935 76
all 936
imp 937 76
= 8 716
imp 939 76
all 940
imp 941 76
spec 150 1 228
spec 149 17 943
= 115 5
imp 945 76
all 946
imp 947 76
imp 948 76
= 8 114
imp 950 76
all 951
imp 952 76
imp 949 953
spec 954 1 228
= 717 6
imp 956 76
all 957
imp 958 76
imp 948 959
spec 150 17 228
spec 960 1 961
mp 108 962 228
subst 725 160 5 765 963
mp 709 228 964
intro 965
mp 580 955 966
mp 584 944 967
subst 942 160 5 765 968
mp 938 228 969
intro 970
gen 971
mp 163 752 972
intro 973
dne 974
mp 920 228 975
intro 976
= 8 704
imp 978 76
all 979
imp 980 76
spec 89 6 228
subst 981 0 1 886 982
mp 920 228 983
intro 984
mp 159 977 985
intro 986
dne 987
intro 988
gen 989
intro 990
gen 991
mp 924 934 992
mp 174 915 993
intro 994
= 160 0
imp 996 76
= 6 160
imp 998 76
all 999
imp 1000 76
imp 997 1001
imp 165 1002
all 1003
= 0 0
imp 1005 76
= 0 160
imp 1007 76
all 1008
imp 1009 76
imp 1006 1010
ind 165
refl 0
law 1013
mp 1005 228 1014
intro 1015
dne 1016
intro 1017
mp 1011 1012 1018
= 160 160
spec 999 1 228
refl 160
law 1022
mp 1020 1021 1023
intro 1024
intro 1025
intro 1026
gen 1027
mp 1004 1019 1028
mp 166 995 1029
intro 1030
nz 1
law 1032
+ 5 160
= 1034 805
+ 1 6
= 1036 803
= 6 0
imp 1037 1038
+ 1 143
= 1040 13
= 143 5
imp 1041 1042
all 1043
spec 46 160 228
spec 1044 0 1045
spec 1039 5 1046
+ 17 6
= 1048 1
+ 143 5
= 1050 1
= 1 888
add0 5
law 1053
refl 805
law 1055
subst 1052 805 5 1054 1056
subst 1051 5 805 1057 228
+ 224 13
= 1 1050
+ 224 17
+ 1061 5
= 1062 1
+ 224 18
= 1064 772
= 25 42
spec 15 5 228
spec 1066 1 1067
refl 833
law 1069
subst 1065 8 13 1068 1070
+ 1061 1
+ 224 25
= 1072 1073
spec 835 5 836
spec 1074 1 1075
subst 1063 833 1059 1071 1076
= 1050 13
= 143 1
spec 1066 224 1067
+ 17 224
= 1 1081
= 1081 1
s 888
= 1084 160
refl 806
law 1086
subst 1085 805 5 1054 1087
addS 5 0
law 1089
subst 1083 806 6 1088 1090
refl 800
law 1092
subst 1082 800 6 1091 1093
subst 1079 800 774 1080 1094
refl 7
law 1096
subst 1078 6 774 1095 1097
subst 1051 832 1059 1077 1098
subst 1060 7 1059 1099 1097
+ 5 772
+ 17 774
= 1102 1
+ 17 772
= 1104 1073
+ 99 8
+ 5 100
= 1106 1107
all 1108
spec 34 5 228
spec 1109 224 1110
spec 1105 1 1111
subst 1103 833 1059 1071 1112
= 1048 25
refl 1034
law 1115
subst 1114 160 772 819 1116
subst 1049 1101 1059 1113 1117
subst 1049 1059 7 1100 1118
subst 1049 7 805 1058 1119
mp 1035 1047 1120
mp 996 1033 1121
mp 76 228 1122
intro 1123
gen 1124
mp 154 228 1125
intro 1126
dne 1127
intro 1128
gen 1129
mp 157 1031 1130
intro 1131
= 705 143
imp 1133 76
all 1134
imp 1135 76
spec 1134 1 228
+ 704 5
= 1138 160
= 1 133
refl 25
law 1141
subst 1140 25 5 228 1142
subst 762 5 25 1143 764
= 1138 1
+ 224 42
s 25
s 133
= 1 1148
= 1148 1
+ 42 224
+ 5 99
+ 1152 224
= 1153 1
+ 1 1061
= 1101 833
spec 34 1 228
spec 33 224 1157
spec 1156 17 1158
+ 1 1081
+ 5 842
= 1161 8
= 100 766
spec 15 17 228
spec 1163 224 1164
refl 1160
law 1166
subst 1162 1081 1061 1165 1167
+ 1152 1
= 1169 1107
spec 23 1 228
spec 22 17 1171
spec 1170 224 1172
subst 1154 1160 1155 1168 1173
subst 1154 1155 1146 1159 1174
s 42
= 1 1153
+ 42 0
s 1178
+ 1152 0
s 1180
= 1181 160
add0 42
law 1183
refl 1179
law 1185
subst 1182 1178 42 1184 1186
addS 42 0
law 1188
subst 1154 1179 1176 1187 1189
refl 1151
law 1191
subst 1177 1151 1176 1190 1192
= 1148 160
spec 1163 1 1164
refl 1147
law 1196
subst 1194 25 42 1195 1197
subst 1150 1176 1151 1193 1198
subst 1150 1151 1146 1175 1199
subst 1149 1147 1146 1200 1197
+ 825 5
= 1202 1
+ 224 133
= 1204 772
refl 1073
law 1206
subst 1205 25 42 1195 1207
= 826 777
spec 835 17 836
spec 1209 1 1210
subst 1203 1073 1146 1208 1211
= 1138 13
= 704 1
= 1 842
= 842 1
= 848 160
refl 1084
law 1218
subst 1217 888 17 890 1219
addS 17 0
law 1221
subst 1216 1084 143 1220 1222
refl 1081
law 1224
subst 1215 1081 143 1223 1225
subst 1214 1081 1061 1165 1226
refl 144
law 1228
subst 1213 143 1061 1227 1229
subst 1145 1072 1146 1212 1230
subst 1145 1146 1147 1201 1231
subst 1139 25 5 1144 1232
mp 145 1137 1233
intro 1234
mp 1136 228 1235
intro 1236
gen 1237
mp 94 228 1238
intro 1239
dne 1240
intro 1241
gen 1242
gen 1243
mp 151 1132 1244
intro 1245
spec 117 1 228
+ 100 5
= 1248 18
= 319 100
= 318 99
imp 1250 1251
+ 235 17
+ 1253 1
= 1254 8
= 1253 5
imp 1255 1256
all 1257
spec 40 100 228
spec 1258 17 1259
spec 1252 5 1260
+ 318 17
= 1262 1
+ 1 1152
+ 230 5
= 1 1265
= 1265 1
+ 17 114
+ 1268 5
= 1269 1
+ 5 766
spec 1109 1 1110
spec 32 99 1272
+ 17 318
= 1274 25
refl 1107
law 1276
subst 1275 100 766 780 1277
+ 1268 1
+ 17 115
= 1279 1280
= 134 1106
all 1282
spec 23 5 228
spec 1283 99 1284
spec 1281 1 1285
subst 1270 1107 1271 1278 1286
subst 1270 1271 1264 1273 1287
= 1265 13
spec 396 5 397
refl 134
law 1291
subst 1289 133 1152 1290 1292
subst 1267 1169 1264 1288 1293
subst 1266 134 1264 1294 1292
+ 766 5
+ 5 114
+ 1297 17
= 1298 1
+ 1 133
+ 5 230
= 1301 8
refl 1300
law 1303
subst 1302 133 1152 1290 1304
+ 1297 1
+ 5 115
= 1306 1307
spec 22 99 1171
spec 1308 5 1309
subst 1299 1300 1264 1305 1310
= 1262 42
refl 1248
law 1313
subst 1312 100 766 780 1314
subst 1263 1296 1264 1311 1315
subst 1263 1264 134 1295 1316
subst 1263 134 18 228 1317
mp 1249 1261 1318
mp 101 1247 1319
intro 1320
mp 119 228 1321
intro 1322
gen 1323
mp 137 228 1324
intro 1325
dne 1326
intro 1327
gen 1328
gen 1329
gen 1330
mp 142 1246 1331
intro 1332
* 235 99
+ 1334 1
= 1335 120
imp 1336 76
all 1337
imp 1338 76
* 293 114
+ 1340 1
= 1341 1334
imp 1342 76
all 1343
imp 1344 76
* 5 99
+ 1346 272
+ 1334 1347
= 1348 120
spec 1343 1347 228
* 17 114
+ 1351 57
+ 1340 1352
* 1 99
= 1353 1354
= 1 235
+ 293 17
= 1 1357
refl 240
law 1359
subst 1358 240 114 228 1360
refl 114
law 1362
subst 1356 114 240 1361 1363
* 1357 5
+ 1351 1365
+ 1340 1366
* 1357 1
= 1367 1368
= 1 318
refl 100
law 1371
subst 1370 100 17 228 1372
subst 299 17 100 1373 301
= 1367 1
* 1 235
* 99 235
+ 1346 1377
+ 1376 1378
+ 57 1379
* 240 100
* 1357 318
= 1 1382
= 1382 1
+ 5 235
* 1385 766
+ 17 293
* 1387 1297
= 1388 1
+ 57 1346
+ 1376 1377
+ 1390 1391
* 5 17
+ 1393 1351
* 5 293
* 114 293
+ 1395 1396
+ 1394 1397
= 1398 1
+ 1346 1391
+ 57 1400
+ 1351 1397
+ 1393 1402
+ 1393 1
= 1403 1404
+ 1395 1
+ 1351 1406
+ 1351 1
+ 1395 1408
= 1407 1409
+ 1377 8
+ 1377 1
+ 5 1412
= 1411 1413
all 1414
spec 34 1346 228
spec 1415 1376 1416
spec 1410 1377 1417
refl 1401
law 1419
subst 1405 1400 1379 1418 1420
+ 1394 1
+ 1393 1408
= 1422 1423
* 17 99
+ 1425 5
+ 1426 1
+ 1425 8
= 1427 1428
all 1429
spec 23 57 228
spec 1430 1346 1431
spec 1424 1391 1432
subst 1399 1401 1380 1421 1433
* 5 766
* 235 766
+ 1435 1436
* 17 1297
* 293 1297
+ 1438 1439
= 1440 1
+ 1390 1436
+ 1394 1439
= 1443 1422
= 1439 1
+ 281 1334
+ 536 1340
= 1447 1
+ 1376 1334
+ 1395 1340
= 1450 1406
* 1 293
= 294 1452
spec 59 235 228
spec 1453 99 1454
refl 1449
law 1456
subst 1451 1334 1377 1455 1457
+ 1 1340
= 1447 1459
spec 1453 1 1454
refl 1446
law 1462
subst 1460 281 1376 1461 1463
subst 1448 1449 1391 1458 1464
* 293 8
+ 536 294
= 1466 1467
spec 642 1 643
spec 1468 99 1469
subst 1445 1446 1391 1465 1470
refl 1442
law 1472
subst 1444 1436 1391 1471 1473
+ 1 1439
= 1440 1475
= 1438 1
+ 52 1346
+ 62 1351
+ 1 1351
= 1479 1480
* 1 17
= 63 1482
spec 59 5 228
spec 1483 1 1484
refl 1478
law 1486
subst 1481 52 57 1485 1487
* 99 8
+ 122 194
= 1489 1490
all 1491
spec 67 5 228
spec 1492 1 1493
spec 65 99 1494
subst 1477 1478 1390 1488 1495
refl 1437
law 1497
subst 1476 1435 1390 1496 1498
subst 1441 1442 1392 1474 1499
* 1387 1
+ 63 294
= 1501 1502
* 133 1
+ 194 52
= 1504 1505
all 1506
spec 73 5 228
spec 1507 235 1508
spec 1503 766 1509
subst 1389 1437 1392 1500 1510
subst 1389 1392 1380 1434 1511
* 1385 100
* 1387 318
= 1514 1501
refl 1513
law 1516
subst 1515 100 766 780 1517
* 1 318
= 1382 1519
+ 1 293
= 531 1521
spec 15 235 228
spec 1522 5 1523
refl 1381
law 1525
subst 1520 240 1385 1524 1526
subst 1384 1513 1386 1518 1527
subst 1384 1386 1380 1512 1528
subst 1383 1381 1380 1529 1526
+ 1376 1346
+ 57 1531
+ 1377 1532
+ 1395 1351
+ 1393 1534
+ 1396 1535
= 1536 1
+ 1377 1531
+ 57 1538
+ 1396 1534
+ 1393 1540
= 1541 1404
= 1540 1
+ 1377 1346
+ 1376 1544
+ 1396 1351
+ 1395 1546
= 1547 1406
+ 1396 1
+ 1 1396
= 1549 1550
spec 15 1377 228
spec 1551 1346 1552
refl 1545
law 1554
subst 1548 1544 1378 1553 1555
+ 1396 1406
+ 1395 1549
= 1557 1558
* 235 509
+ 1560 8
+ 1560 1
+ 5 1562
= 1561 1563
all 1564
spec 34 1377 228
spec 1565 1376 1566
spec 1559 1346 1567
subst 1543 1545 1379 1556 1568
refl 1539
law 1570
subst 1542 1538 1379 1569 1571
+ 1396 1404
+ 1393 1549
= 1573 1574
spec 1565 57 1566
spec 1575 1531 1576
subst 1537 1539 1380 1572 1577
* 240 1
+ 1346 1579
+ 1377 1580
+ 1396 1366
= 1582 1549
= 1366 1
+ 57 1376
+ 1346 1585
+ 1393 1395
+ 1351 1587
= 1588 1
+ 1346 1376
+ 57 1590
+ 1351 1395
+ 1393 1592
= 1593 1404
= 1408 1480
spec 15 1346 228
spec 1595 1376 1596
refl 1591
law 1598
subst 1594 1590 1531 1597 1599
+ 1351 1404
= 1601 1423
spec 1415 57 1416
spec 1602 1376 1603
subst 1589 1591 1532 1600 1604
= 1366 1408
= 1365 1
* 1385 1
* 1387 5
= 1609 1
+ 52 281
+ 62 536
= 1612 1
+ 57 281
+ 1393 536
= 1615 1404
refl 1614
law 1617
subst 1616 281 1376 1461 1618
= 1612 609
refl 1611
law 1621
subst 1620 52 57 1485 1622
subst 1613 1614 1585 1619 1623
spec 1503 1 1509
subst 1610 1611 1585 1624 1625
= 1365 57
refl 1579
law 1628
subst 1627 240 1385 1524 1629
subst 1607 1608 1585 1626 1630
refl 1580
law 1632
subst 1606 1579 1585 1631 1633
subst 1584 1586 1532 1605 1634
refl 1581
law 1636
subst 1583 1580 1532 1635 1637
+ 1 1366
= 1367 1639
+ 1334 1580
refl 1641
law 1642
subst 1640 1334 1377 1455 1643
subst 1375 1581 1533 1638 1644
subst 1375 1533 1380 1578 1645
subst 1375 1380 1381 1530 1646
subst 1369 100 17 1374 1647
subst 1355 240 114 1364 1648
mp 1349 1350 1649
intro 1650
mp 1345 228 1651
intro 1652
gen 1653
mp 103 228 1654
intro 1655
dne 1656
mp 1339 228 1657
intro 1658
gen 1659
mp 118 228 1660
intro 1661
dne 1662
intro 1663
intro 1664
gen 1665
gen 1666
gen 1667
gen 1668
mp 132 1333 1669
intro 1670
= 115 17
imp 1672 76
all 1673
imp 1674 76
= 335 99
imp 1676 76
all 1677
imp 1678 76
+ 114 8
= 1680 17
spec 1677 8 228
+ 235 18
= 1683 1
= 1683 13
= 1 114
= 1 1253
refl 318
law 1688
subst 1687 318 99 228 1689
refl 99
law 1691
subst 1686 99 318 1690 1692
+ 1 1297
+ 1253 5
= 1 1695
= 1695 1
+ 17 235
+ 1698 5
= 1699 1
+ 5 395
spec 32 114 1272
+ 17 240
= 1703 25
+ 1 235
= 335 1705
spec 15 114 228
spec 1706 1 1707
refl 1307
law 1709
subst 1704 115 395 1708 1710
+ 1698 1
+ 17 335
= 1712 1713
spec 1283 114 1284
spec 1714 1 1715
subst 1700 1307 1701 1711 1716
subst 1700 1701 1694 1702 1717
= 1695 13
spec 1706 5 1707
refl 319
law 1721
subst 1719 318 1297 1720 1722
subst 1697 1306 1694 1718 1723
subst 1696 319 1694 1724 1722
+ 114 13
+ 5 17
+ 235 1727
= 1728 1
+ 1 318
+ 5 1253
= 1731 8
refl 1730
law 1733
subst 1732 318 1297 1720 1734
+ 293 8
+ 5 531
= 1736 1737
all 1738
spec 34 114 228
spec 1739 1 1740
spec 789 5 1741
subst 1729 1730 1694 1735 1742
= 1683 335
refl 1680
law 1745
subst 1744 8 13 1068 1746
subst 1684 1726 1694 1743 1747
subst 1684 1694 319 1725 1748
subst 1685 318 99 1693 1749
subst 1684 100 17 1374 1750
mp 1681 1682 1751
intro 1752
mp 1679 228 1753
intro 1754
gen 1755
mp 103 228 1756
intro 1757
dne 1758
mp 1675 228 1759
intro 1760
gen 1761
mp 103 228 1762
intro 1763
dne 1764
intro 1765
intro 1766
gen 1767
gen 1768
gen 1769
mp 113 1671 1770
intro 1771
= 805 1
spec 93 0 228
= 888 1
subst 1775 5 1 228 1054
mp 1773 1774 1776
intro 1777
intro 1778
gen 1779
gen 1780
mp 98 1772 1781
intro 1782
spec 87 1 228
spec 3 1 228
mp 3 1784 1785
intro 1786
gen 1787
mp 90 1783 1788
intro 1789
= 803 1
spec 82 0 228
mp 1791 1792 809
intro 1793
gen 1794
mp 85 1790 1795
intro 1796
* 1 0
= 1798 0
spec 77 0 228
mul0 1
law 1801
mp 1799 1800 1802
intro 1803
gen 1804
mp 80 1797 1805
intro 1806
* 277 5
= 1808 1
* 1 18
* 5 277
= 1811 1
+ 1482 57
+ 1346 1393
= 1814 1
+ 63 57
+ 122 1393
+ 122 1
= 1817 1818
spec 59 1 228
spec 58 5 1820
refl 1816
law 1822
subst 1819 57 52 1821 1823
+ 1 1393
= 1814 1825
spec 58 17 1820
refl 1813
law 1828
subst 1826 1482 63 1827 1829
subst 1815 1816 70 1824 1830
* 5 100
+ 1346 52
= 1832 1833
spec 67 1 228
spec 66 17 1835
spec 1834 5 1836
subst 1812 1813 70 1831 1837
* 277 1
* 1 277
= 1839 1840
spec 59 18 228
spec 1841 1 1842
subst 1809 1810 70 1838 1843
gen 1844
gen 1845
gen 1846
mp 74 1807 1847
intro 1848
* 17 1034
* 17 160
+ 62 1851
= 1850 1852
imp 65 1853
all 1854
* 5 803
* 5 0
+ 52 1857
= 1856 1858
ind 65
* 17 805
= 1861 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1865 1866
* 17 0
= 1 1868
mul0 5
law 1870
refl 1857
law 1872
subst 1869 1857 0 1871 1873
refl 1864
law 1875
subst 1867 0 1857 1874 1876
= 1 1865
add0 52
law 1879
subst 1878 1864 52 1880 1876
subst 1863 1864 1858 1877 1881
= 1861 63
refl 1856
law 1884
subst 1883 803 1 809 1885
subst 1862 52 1858 1882 1886
mp 1859 1860 1887
* 99 1048
= 1889 1
* 17 9
s 18
* 99 1892
= 1893 1
+ 61 17
* 99 18
+ 1896 99
= 1897 1
+ 64 17
* 99 17
+ 1900 122
+ 1901 99
= 1902 1
+ 63 17
+ 62 1904
+ 122 99
+ 1900 1906
+ 1900 1
= 1907 1908
* 99 6
= 1 1910
mulS 17 1
law 1912
refl 1851
law 1914
subst 1911 1851 1904 1913 1915
refl 1905
law 1917
subst 1909 1904 1851 1916 1918
+ 1901 1
+ 1900 1818
= 1920 1921
* 114 99
+ 1923 5
+ 1924 1
+ 1923 8
= 1925 1926
all 1927
spec 23 62 228
spec 1928 63 1929
spec 1922 17 1930
subst 1903 1905 1852 1919 1931
= 1897 766
refl 1895
law 1934
subst 1933 61 64 228 1935
subst 1898 1899 1852 1932 1936
mulS 17 8
law 1938
subst 1894 1895 1852 1937 1939
= 1889 194
addS 5 1
law 1942
refl 1850
law 1944
subst 1941 1034 9 1943 1945
subst 1890 1891 1852 1940 1946
intro 1947
gen 1948
mp 1855 1888 1949
gen 1950
gen 1951
mp 68 1849 1952
intro 1953
* 5 160
* 160 5
= 1955 1956
imp 58 1957
all 1958
= 1798 48
ind 58
= 1857 1
* 0 5
= 1 1963
spec 49 1 228
refl 48
law 1966
subst 1964 48 0 1965 1967
subst 1962 0 48 1968 1802
mp 1960 1961 1969
* 17 6
= 1971 1
+ 52 5
+ 62 17
= 1974 1
+ 57 5
* 6 17
= 1 1977
spec 55 1 228
spec 54 5 1979
refl 1956
law 1981
subst 1978 1956 1976 1980 1982
= 1974 42
refl 1973
law 1985
subst 1984 52 57 228 1986
subst 1975 1976 1956 1983 1987
mulS 5 1
law 1989
subst 1972 1973 1956 1988 1990
intro 1991
gen 1992
mp 1959 1970 1993
gen 1994
mp 60 1954 1995
intro 1996
* 6 160
+ 1955 160
= 1998 1999
imp 54 2000
all 2001
* 160 0
+ 1798 0
= 2003 2004
ind 54
* 6 0
= 2007 1
= 0 1
+ 1857 0
= 1 2010
add0 1798
law 2012
refl 2004
law 2014
subst 2011 2004 1798 2013 2015
= 1 1857
refl 1798
law 2018
subst 2017 1798 0 1802 2019
subst 2009 1798 2004 2016 2020
mul0 160
law 2022
subst 2008 0 2004 2021 2023
mp 2005 2006 2024
* 143 6
= 2026 1
+ 51 6
* 143 5
+ 2029 143
= 2030 1
+ 53 6
+ 62 5
+ 2033 143
= 2034 1
+ 53 5
s 2036
+ 2033 17
s 2038
= 2039 1
+ 1973 1
s 2041
+ 1974 5
s 2043
= 2044 1
+ 1973 160
+ 1974 6
= 2047 1036
= 1 1971
refl 1955
law 2050
subst 2049 1955 1973 1990 2051
refl 2046
law 2053
subst 2048 1973 1955 2052 2054
= 1 2047
addS 1973 1
law 2057
subst 2056 2046 2042 2058 2054
subst 2045 2046 1999 2055 2059
= 2039 160
+ 2033 1
+ 1866 5
= 2062 2063
+ 1900 5
+ 2065 1
+ 1908 5
= 2066 2067
all 2068
spec 29 52 228
spec 2069 1 2070
spec 2064 5 2071
refl 2037
law 2073
subst 2061 2036 2041 2072 2074
subst 2040 2042 1999 2060 2075
addS 53 5
law 2077
subst 2035 2037 1999 2076 2078
= 2030 1040
refl 2028
law 2081
subst 2080 51 53 228 2082
subst 2031 2032 1999 2079 2083
mulS 6 1
law 2085
subst 2027 2028 1999 2084 2086
intro 2087
gen 2088
mp 2002 2025 2089
gen 2090
mp 56 1997 2091
intro 2092
* 0 160
= 2094 0
imp 49 2095
all 2096
* 0 0
= 2098 0
ind 49
mul0 0
law 2101
mp 2099 2100 2102
* 0 6
= 2104 1
+ 48 0
+ 1963 0
= 2107 1
add0 48
law 2109
subst 2108 48 0 228 2110
mulS 0 1
law 2112
subst 2105 2106 0 2111 2113
intro 2114
gen 2115
mp 2097 2103 2116
mp 50 2093 2117
intro 2118
= 100 25
= 99 17
imp 2120 2121
= 115 8
= 114 5
imp 2123 2124
all 2125
spec 40 17 228
spec 2126 5 2127
spec 2122 1 2128
= 133 1
= 1152 1
spec 14 5 798
subst 2131 13 8 2132 228
subst 2130 42 8 2133 1195
mp 36 2129 2134
intro 2135
gen 2136
gen 2137
gen 2138
mp 47 2119 2139
intro 2140
+ 17 160
= 2142 1034
imp 2143 37
imp 38 2144
all 2145
= 805 803
imp 2147 91
ind 38
subst 1775 803 1 809 228
subst 732 805 1 2150 1057
intro 2151
mp 2148 2149 2152
= 1147 9
inj 25 8
law 2155
+ 99 6
= 2157 1
subst 2158 1034 9 1943 228
= 1 2157
addS 17 1
law 2161
refl 2142
law 2163
subst 2160 2142 1147 2162 2164
subst 1150 2142 9 2159 2165
mp 2154 2156 2166
mp 36 228 2167
intro 2168
intro 2169
gen 2170
mp 2146 2153 2171
gen 2172
gen 2173
mp 41 2141 2174
intro 2175
+ 99 18
= 2177 1
+ 277 5
= 2179 1
+ 1727 1
+ 385 1
+ 17 100
= 2182 2183
spec 1283 17 1284
spec 2184 1 2185
= 2179 13
spec 1163 5 1164
refl 19
law 2189
subst 2187 18 1727 2188 2190
subst 2180 2181 31 2186 2191
= 1 2179
+ 277 1
+ 99 25
= 2194 2195
= 319 1680
all 2197
spec 23 17 228
spec 2198 5 2199
spec 2196 1 2200
subst 2193 19 20 2201 2190
subst 2178 19 31 2192 2202
gen 2203
gen 2204
gen 2205
mp 35 2176 2206
intro 2207
+ 17 13
+ 133 17
= 1 2210
spec 2198 1 2199
spec 1282 5 2212
refl 26
law 2214
subst 2211 26 2209 2213 2215
= 2177 100
refl 20
law 2218
subst 2217 8 13 1068 2219
subst 2178 2209 26 2216 2220
subst 2180 20 26 2221 2201
gen 2222
gen 2223
gen 2224
mp 30 2208 2225
intro 2226
+ 18 160
+ 17 1034
= 2228 2229
imp 21 2230
all 2231
+ 8 0
+ 5 803
= 2233 2234
ind 21
+ 18 0
= 2237 1
= 18 25
= 1 805
refl 803
law 2241
subst 2240 803 1 809 2242
refl 8
law 2244
subst 2239 1 803 2243 2245
add0 8
law 2247
subst 2238 8 2234 2246 2248
mp 2235 2236 2249
+ 277 6
= 2251 1
s 19
s 2179
= 2254 1
s 20
s 2177
= 2257 1
+ 17 9
+ 99 1892
= 2260 100
= 1 1048
subst 2262 1034 9 1943 1116
refl 2259
law 2264
subst 2261 9 1034 2263 2265
= 1 2260
addS 17 8
law 2268
subst 2267 2259 2256 2269 2265
subst 2258 2259 2229 2266 2270
= 2254 160
refl 2253
law 2273
subst 2272 19 20 228 2274
subst 2255 2256 2229 2271 2275
addS 18 1
law 2277
subst 2252 2253 2229 2276 2278
intro 2279
gen 2280
mp 2232 2250 2281
gen 2282
gen 2283
mp 24 2227 2284
intro 2285
+ 160 5
= 1034 2287
imp 14 2288
all 2289
= 803 2
ind 14
= 1 320
refl 2
law 2294
subst 2293 2 1 1785 2295
subst 1773 1 2 2296 809
mp 2291 2292 2297
= 1892 1
s 13
+ 6 17
= 1 2301
spec 11 1 228
spec 10 5 2303
refl 2287
law 2305
subst 2302 2287 2300 2304 2306
= 1892 160
refl 9
law 2309
subst 2308 8 13 228 2310
subst 2299 2300 2287 2307 2311
subst 1049 9 2287 2312 1943
intro 2313
gen 2314
mp 2290 2298 2315
gen 2316
mp 16 2286 2317
intro 2318
+ 6 160
s 1034
= 2320 2321
imp 10 2322
all 2323
+ 160 0
= 2325 804
ind 10
+ 6 0
= 2328 1
subst 998 1 803 2243 1023
add0 160
law 2331
subst 2329 160 804 2330 2332
mp 2326 2327 2333
+ 143 6
= 2335 1
s 7
s 1050
= 2338 1
s 9
s 1892
= 2341 160
refl 2340
law 2343
subst 2342 9 1034 2263 2344
= 2338 160
refl 2337
law 2347
subst 2346 7 9 228 2348
subst 2339 2340 2321 2345 2349
addS 6 1
law 2351
subst 2336 2337 2321 2350 2352
intro 2353
gen 2354
mp 2324 2334 2355
gen 2356
mp 12 2319 2357
intro 2358
+ 0 160
= 2360 160
imp 3 2361
all 2362
+ 0 0
= 2364 0
ind 3
add0 0
law 2367
mp 2365 2366 2368
+ 0 6
= 2370 1
s 2
s 320
= 2373 160
refl 2372
law 2375
subst 2374 2 1 228 2376
addS 0 1
law 2378
subst 2371 2372 160 2377 2379
intro 2380
gen 2381
mp 2363 2369 2382
mp 4 2359 2383"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n2) = n1) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
