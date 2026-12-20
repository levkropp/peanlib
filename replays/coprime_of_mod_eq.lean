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
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
* 2 6
= 17 0
imp 18 10
all 19
imp 20 10
= 17 1
imp 22 10
all 23
imp 24 10
z
s 26
= 6 27
imp 25 28
imp 21 29
all 30
= 17 5
imp 32 10
all 33
imp 34 10
imp 35 29
all 36
imp 31 37
imp 16 38
all 39
all 40
all 41"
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
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
* 120 17
+ 126 1
* 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
= 8 0
imp 194 82
all 195
imp 196 82
imp 197 164
all 198
* 105 1
= 200 17
imp 201 82
all 202
imp 203 82
= 200 18
imp 205 82
all 206
imp 207 82
= 200 5
imp 209 82
all 210
imp 211 82
imp 208 212
imp 204 213
all 214
all 215
all 216
imp 208 204
imp 212 218
all 219
all 220
all 221
+ 17 128
+ 0 200
= 223 224
imp 225 82
all 226
imp 227 82
imp 228 82
all 229
imp 230 82
= 63 5
imp 232 82
all 233
imp 234 82
imp 231 235
all 236
all 237
v n5
* 239 5
+ 120 240
* 239 1
+ 105 242
= 241 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
+ 105 240
+ 17 242
= 251 252
imp 253 82
all 254
imp 255 82
imp 256 82
all 257
imp 258 82
= 241 252
imp 260 82
all 261
imp 262 82
imp 263 82
all 264
imp 265 82
imp 259 266
imp 250 267
all 268
all 269
all 270
all 271
* 120 5
+ 105 273
* 120 1
+ 17 275
= 274 276
imp 277 82
all 278
imp 279 82
imp 280 82
all 281
imp 282 82
+ 17 273
+ 105 275
= 284 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
imp 283 292
all 293
all 294
all 295
= 275 105
imp 297 82
all 298
imp 299 82
imp 283 259
imp 300 301
all 302
all 303
all 304
all 305
imp 235 231
all 307
all 308
= 52 120
imp 310 82
all 311
imp 312 82
= 52 105
imp 314 82
all 315
imp 316 82
= 52 239
imp 318 82
all 319
imp 320 82
s 0
= 1 322
imp 321 323
imp 313 324
hyp
spec 325 1 326
+ 120 62
+ 0 63
= 328 329
imp 330 82
all 331
imp 332 82
imp 333 82
all 334
imp 335 82
spec 237 1 326
spec 236 17 337
+ 105 62
= 339 329
imp 340 82
all 341
imp 342 82
imp 343 82
all 344
imp 345 82
+ 105 63
= 328 347
imp 348 82
all 349
imp 350 82
imp 351 82
all 352
imp 353 82
+ 239 128
+ 120 200
= 355 356
imp 357 82
all 358
imp 359 82
imp 360 82
all 361
imp 362 82
+ 120 128
+ 17 200
= 364 365
imp 366 82
all 367
imp 368 82
imp 369 82
all 370
imp 371 82
= 355 365
imp 373 82
all 374
imp 375 82
imp 376 82
all 377
imp 378 82
imp 372 379
imp 363 380
v n6
+ 382 273
= 383 285
imp 384 82
all 385
imp 386 82
imp 387 82
all 388
imp 389 82
= 383 276
imp 391 82
all 392
imp 393 82
imp 394 82
all 395
imp 396 82
imp 283 397
imp 390 398
all 399
spec 271 1 326
spec 270 17 401
spec 400 5 402
spec 381 0 403
+ 120 63
= 339 405
imp 406 82
all 407
imp 408 82
imp 409 82
all 410
imp 411 82
= 223 356
imp 413 82
all 414
imp 415 82
imp 416 82
all 417
imp 418 82
imp 372 419
spec 295 1 326
spec 294 5 421
spec 420 17 422
+ 120 242
= 251 424
imp 425 82
all 426
imp 427 82
imp 428 82
all 429
imp 430 82
= 63 239
imp 432 82
all 433
imp 434 82
* 382 5
+ 120 436
* 382 1
+ 17 438
= 437 439
imp 440 82
all 441
imp 442 82
imp 443 82
all 444
imp 445 82
imp 446 372
imp 435 447
= 200 382
imp 449 82
all 450
imp 451 82
v n7
* 453 5
+ 105 454
* 453 1
+ 17 456
= 455 457
imp 458 82
all 459
imp 460 82
imp 461 82
all 462
imp 463 82
imp 464 283
imp 452 465
all 466
spec 305 1 326
spec 304 105 468
spec 467 5 469
spec 448 17 470
mp 313 471 326
+ 239 436
= 473 439
imp 474 82
all 475
imp 476 82
imp 477 82
all 478
imp 479 82
+ 17 436
+ 239 438
= 481 482
imp 483 82
all 484
imp 485 82
imp 486 82
all 487
imp 488 82
imp 480 489
+ 17 454
+ 105 456
= 491 492
imp 493 82
all 494
imp 495 82
imp 496 82
all 497
imp 498 82
imp 464 499
all 500
spec 295 105 326
spec 501 17 502
spec 490 5 503
mp 250 504 326
mp 431 472 505
mp 412 423 506
mp 354 404 507
= 52 17
imp 509 82
all 510
imp 511 82
spec 308 1 326
spec 307 5 513
mp 512 514 326
mp 346 508 515
mp 336 338 516
mp 317 327 517
mp 313 518 326
intro 519
intro 520
gen 521
intro 522
intro 523
gen 524
gen 525
gen 526
intro 527
+ 0 275
= 274 529
imp 530 82
all 531
imp 532 82
imp 533 82
all 534
imp 535 82
* 105 0
+ 17 537
= 538 224
imp 539 82
all 540
imp 541 82
spec 534 0 326
* 17 0
+ 5 544
= 545 329
spec 540 1 326
= 538 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 552
= 552 1
+ 0 551
spec 3 551 326
= 552 2
* 1 105
= 200 558
spec 59 17 326
spec 559 1 560
refl 329
law 562
subst 557 63 551 561 563
subst 554 555 551 556 564
subst 553 329 551 565 563
subst 550 551 329 566 561
= 1 128
refl 63
law 569
subst 568 63 5 326 570
subst 549 63 329 567 571
+ 5 0
add0 5
law 574
= 538 25
mul0 17
law 577
refl 545
law 579
subst 576 544 0 578 580
subst 548 573 5 575 581
subst 548 5 329 572 582
mp 546 547 583
intro 584
mp 542 543 585
intro 586
mp 536 326 587
intro 588
gen 589
mp 234 326 590
intro 591
dne 592
intro 593
gen 594
gen 595
mp 309 528 596
intro 597
+ 105 438
= 437 599
imp 600 82
all 601
imp 602 82
imp 603 82
all 604
imp 605 82
+ 239 454
+ 120 456
= 607 608
imp 609 82
all 610
imp 611 82
imp 612 82
all 613
imp 614 82
v n8
* 616 5
+ 382 617
* 616 1
+ 239 619
= 618 620
imp 621 82
all 622
imp 623 82
imp 624 82
all 625
imp 626 82
* 105 17
* 453 628
+ 239 629
= 630 608
imp 631 82
all 632
imp 633 82
spec 625 62 326
* 382 62
+ 120 636
* 382 63
+ 105 638
= 637 639
spec 632 63 326
= 630 1
* 382 17
* 643 5
+ 120 644
* 453 105
* 646 17
+ 239 647
= 648 1
+ 239 643
= 650 1
= 437 1
* 643 1
+ 105 653
* 646 5
+ 120 655
= 656 1
* 17 382
* 1 658
+ 659 105
* 453 128
+ 120 661
= 1 662
= 662 1
+ 105 659
+ 1 120
= 121 666
spec 15 105 326
spec 667 659 668
= 662 121
= 661 1
* 382 551
* 5 105
* 453 673
= 674 1
* 1 643
* 5 646
= 677 52
* 1 453
= 456 679
spec 59 382 326
spec 680 17 681
refl 676
law 683
subst 678 643 658 682 684
* 1 382
* 686 17
* 5 453
* 688 1
* 5 456
= 689 690
spec 79 1 326
spec 78 382 692
spec 691 17 693
* 438 17
* 454 105
= 696 558
spec 680 1 681
refl 695
law 699
subst 697 438 686 698 700
= 1 696
* 454 1
* 453 52
= 703 704
* 617 1
* 616 52
= 706 707
all 708
spec 79 382 326
spec 709 1 710
spec 705 17 711
subst 702 695 672 712 700
subst 675 695 687 701 713
subst 675 687 676 694 714
subst 675 676 659 685 715
= 661 456
refl 638
law 718
subst 717 63 551 561 719
subst 671 672 659 716 720
refl 639
law 722
subst 670 638 659 721 723
subst 664 665 660 669 724
subst 663 639 660 725 723
= 656 121
= 655 1
* 658 1
* 105 453
* 730 5
= 731 1
* 17 686
* 105 688
= 734 1
* 551 382
* 673 1
* 5 200
= 737 738
spec 78 17 692
spec 739 382 740
* 63 382
* 128 453
= 743 679
refl 742
law 745
subst 744 63 551 561 746
= 1 743
* 128 1
* 105 52
= 749 750
* 273 1
* 120 52
= 752 753
all 754
spec 79 17 326
spec 755 1 756
spec 751 382 757
subst 748 742 733 758 746
subst 735 742 736 747 759
subst 735 736 659 741 760
* 17 438
* 105 454
= 763 200
refl 762
law 765
subst 764 438 686 698 766
* 730 1
* 105 456
= 768 769
spec 755 382 756
spec 770 1 771
subst 732 762 733 767 772
subst 732 733 659 761 773
= 655 57
refl 653
law 776
subst 775 643 658 682 777
subst 728 729 659 774 778
refl 654
law 780
subst 727 653 659 779 781
subst 657 665 660 669 782
subst 657 660 639 726 783
+ 120 57
= 437 785
= 1 646
refl 643
law 788
subst 787 643 239 326 789
refl 243
law 791
subst 786 239 643 790 792
subst 652 654 639 784 793
subst 651 243 639 794 326
+ 239 551
= 648 796
refl 645
law 798
subst 797 643 239 326 799
subst 649 241 639 795 800
* 5 658
+ 802 120
= 1 648
+ 120 802
+ 239 1
+ 1 239
= 806 807
spec 15 120 326
spec 808 802 809
= 648 806
= 647 1
* 658 5
* 730 17
= 814 1
* 5 382
* 17 816
* 17 453
* 105 818
= 819 1
* 5 17
* 821 382
* 17 105
* 823 1
* 17 200
= 824 825
all 751
spec 79 5 326
spec 827 17 828
spec 826 382 829
* 62 382
* 628 453
= 832 679
spec 559 5 560
refl 831
law 835
subst 833 62 821 834 836
= 1 832
* 628 1
* 105 63
= 839 840
spec 755 5 756
spec 841 382 842
subst 838 831 817 843 836
subst 820 831 822 837 844
subst 820 822 802 830 845
* 17 436
* 453 17
* 105 848
= 849 200
spec 680 5 681
refl 847
law 852
subst 850 436 816 851 853
spec 770 5 771
subst 815 847 817 854 855
subst 815 817 802 846 856
= 647 551
refl 644
law 859
subst 858 643 658 682 860
subst 812 813 802 857 861
subst 811 644 802 862 799
subst 649 805 803 810 863
subst 804 645 803 864 799
= 630 806
= 629 1
* 382 821
* 453 823
= 869 1
* 5 643
* 17 646
= 872 63
refl 871
law 874
subst 873 643 658 682 875
* 816 17
* 818 1
* 17 456
= 878 879
spec 827 382 828
spec 880 17 881
* 436 17
* 848 105
= 884 558
refl 883
law 886
subst 885 436 816 851 887
= 1 884
* 848 1
* 453 63
= 890 891
spec 709 5 710
spec 892 17 893
subst 889 883 868 894 887
subst 870 883 877 888 895
subst 870 877 871 882 896
subst 870 871 802 876 897
= 629 456
refl 636
law 900
subst 899 62 821 834 901
subst 867 868 802 898 902
refl 637
law 904
subst 866 636 802 903 905
subst 642 805 803 810 906
subst 642 803 645 865 907
subst 642 645 639 801 908
mp 640 641 909
intro 910
mp 634 635 911
intro 912
mp 627 326 913
intro 914
gen 915
mp 246 326 916
intro 917
dne 918
mp 615 326 919
intro 920
gen 921
mp 249 326 922
intro 923
dne 924
mp 606 326 925
intro 926
gen 927
mp 299 326 928
intro 929
dne 930
intro 931
intro 932
gen 933
gen 934
gen 935
gen 936
mp 306 598 937
intro 938
= 437 482
imp 940 82
all 941
imp 942 82
imp 943 82
all 944
imp 945 82
spec 944 1 326
= 276 274
spec 426 5 326
* 239 17
+ 120 950
= 1 951
refl 274
law 953
subst 952 274 276 326 954
mp 948 949 955
intro 956
mp 428 947 957
intro 958
mp 946 326 959
intro 960
gen 961
mp 279 326 962
intro 963
dne 964
mp 431 326 965
intro 966
gen 967
mp 282 326 968
intro 969
dne 970
intro 971
gen 972
gen 973
gen 974
mp 296 939 975
intro 976
= 473 599
imp 978 82
all 979
imp 980 82
imp 981 82
all 982
imp 983 82
+ 382 454
= 985 608
imp 986 82
all 987
imp 988 82
imp 989 82
all 990
imp 991 82
+ 453 617
= 993 620
imp 994 82
all 995
imp 996 82
imp 997 82
all 998
imp 999 82
v n9
* 1001 5
+ 616 1002
* 1001 1
+ 382 1004
= 1003 1005
imp 1006 82
all 1007
imp 1008 82
imp 1009 82
all 1010
imp 1011 82
+ 120 17
* 616 1013
+ 453 1014
= 1015 620
imp 1016 82
all 1017
imp 1018 82
spec 1010 139 326
* 453 139
+ 382 1021
* 453 25
+ 120 1023
= 1022 1024
spec 1017 25 326
= 1015 1
+ 382 646
+ 1028 454
* 616 120
+ 453 1030
* 616 17
+ 1031 1032
= 1033 1
+ 239 848
+ 1035 454
* 616 105
+ 382 1037
+ 1038 1032
= 1039 1
+ 607 848
+ 382 1032
+ 1042 1037
= 1043 1
+ 608 848
+ 239 617
+ 1046 1037
= 1047 1
+ 818 120
+ 679 1049
* 616 139
+ 239 1051
= 1 1052
= 1052 1
+ 679 818
+ 120 1055
* 5 616
* 105 616
+ 1057 1058
+ 239 1059
= 1060 1
+ 120 818
+ 679 1062
+ 239 1058
+ 1057 1064
+ 1057 1
= 1065 1066
spec 808 818 809
refl 1063
law 1069
subst 1067 1062 1049 1068 1070
+ 239 1066
+ 1057 806
= 1072 1073
+ 382 8
+ 382 1
+ 5 1076
= 1075 1077
all 1078
spec 34 120 326
spec 1079 679 1080
spec 1074 818 1081
subst 1061 1063 1050 1071 1082
= 1052 806
= 1051 1
* 453 42
+ 5 105
* 616 1087
= 1088 1
+ 456 848
+ 617 1037
= 1091 1
+ 679 848
+ 1057 1037
= 1094 1066
* 1 616
= 619 1096
spec 59 453 326
spec 1097 17 1098
refl 1093
law 1100
subst 1095 848 818 1099 1101
+ 1 1037
= 1091 1103
spec 1097 1 1098
refl 1090
law 1106
subst 1104 456 679 1105 1107
subst 1092 1093 1055 1102 1108
* 616 8
+ 617 619
= 1110 1111
* 1001 8
+ 1002 1004
= 1113 1114
all 1115
spec 67 453 326
spec 1116 1 1117
spec 1112 17 1118
subst 1089 1090 1055 1109 1119
= 1051 619
+ 1 105
= 106 1122
spec 15 17 326
spec 1123 1 1124
refl 1023
law 1126
subst 1121 25 42 1125 1127
subst 1085 1086 1055 1120 1128
refl 1024
law 1130
subst 1084 1023 1055 1129 1131
subst 1054 1056 1050 1083 1132
subst 1053 1024 1050 1133 1131
+ 679 120
+ 1135 818
+ 1057 239
+ 1137 1058
= 1138 1
+ 1137 1
= 1140 1073
* 17 1001
+ 1142 5
+ 1143 1
+ 1142 8
= 1144 1145
all 1146
spec 23 679 326
spec 1147 120 1148
spec 1141 818 1149
subst 1139 1063 1050 1071 1150
+ 1135 848
+ 1137 1037
= 1153 1140
refl 1152
law 1155
subst 1154 848 818 1099 1156
= 1047 1103
= 1046 1
+ 120 679
spec 808 679 809
= 1046 806
refl 608
law 1163
subst 1162 456 679 1105 1164
subst 1159 1160 1135 1161 1165
refl 1045
law 1167
subst 1158 608 1135 1166 1168
subst 1048 1152 1136 1157 1169
subst 1048 1136 1050 1151 1170
subst 1048 1050 1024 1134 1171
= 1043 1103
refl 1041
law 1174
subst 1173 607 608 326 1175
subst 1044 1045 1024 1172 1176
+ 818 239
+ 688 1178
= 1 1043
+ 688 239
+ 1181 818
* 17 616
+ 1183 382
+ 1184 1058
= 1185 1
+ 239 818
+ 688 1187
+ 382 1058
+ 1183 1189
+ 1183 1
= 1190 1191
+ 1 382
= 1076 1193
spec 15 239 326
spec 1194 818 1195
refl 1188
law 1197
subst 1192 1187 1178 1196 1198
+ 1184 1
+ 1183 1076
= 1200 1201
* 105 1001
+ 1203 5
+ 1204 1
+ 1203 8
= 1205 1206
all 1207
spec 23 688 326
spec 1208 239 1209
spec 1202 818 1210
subst 1186 1188 1179 1199 1211
+ 1181 848
+ 1184 1037
= 1214 1200
refl 1213
law 1216
subst 1215 848 818 1099 1217
= 1042 1
+ 239 688
spec 1194 688 1195
= 1042 1076
spec 1097 5 1098
refl 607
law 1224
subst 1222 454 688 1223 1225
subst 1219 1220 1181 1221 1226
subst 1173 607 1181 1227 1175
subst 1044 1213 1182 1218 1228
subst 1044 1182 1179 1212 1229
subst 1180 1041 1179 1230 1175
+ 1178 688
+ 1058 382
+ 1233 1183
= 1234 1
+ 818 1181
+ 1058 1191
+ 1058 1
+ 1183 1238
= 1237 1239
* 120 1001
+ 1241 8
+ 1241 1
+ 5 1243
= 1242 1244
all 1245
spec 34 818 326
spec 1246 688 1247
spec 1240 239 1248
+ 818 1220
+ 382 1183
+ 1058 1251
= 1252 1238
refl 1250
law 1254
subst 1253 1220 1181 1221 1255
+ 1233 1
+ 1058 1076
= 1257 1258
+ 1241 5
+ 1260 1
= 1261 1242
all 1262
spec 23 818 326
spec 1263 239 1264
spec 1259 688 1265
subst 1235 1250 1236 1256 1266
subst 1235 1236 1179 1249 1267
+ 1178 454
+ 1233 1032
= 1270 1257
refl 1269
law 1272
subst 1271 454 688 1223 1273
+ 1 1032
= 1039 1275
= 1038 1
= 1038 1076
refl 1035
law 1279
subst 1278 848 818 1099 1280
subst 1277 1187 1178 1196 1281
refl 1036
law 1283
subst 1276 1035 1178 1282 1284
subst 1040 1269 1232 1274 1285
subst 1040 1232 1179 1268 1286
subst 1040 1179 1041 1231 1287
subst 1040 1041 1024 1177 1288
= 1033 1275
refl 1029
law 1291
subst 1290 1028 1035 326 1292
subst 1034 1036 1024 1289 1293
+ 730 382
+ 688 1295
= 1 1033
+ 1295 688
* 120 616
+ 1299 453
+ 1300 1183
= 1301 1
+ 688 382
+ 730 1303
+ 1299 1191
+ 1299 1
+ 1183 1306
= 1305 1307
* 239 1001
+ 1309 8
+ 1309 1
+ 5 1311
= 1310 1312
all 1313
spec 34 730 326
spec 1314 688 1315
spec 1308 382 1316
+ 382 688
+ 730 1318
+ 453 1183
+ 1299 1320
= 1321 1306
+ 453 1
+ 1 453
= 1323 1324
spec 15 382 326
spec 1325 688 1326
refl 1319
law 1328
subst 1322 1318 1303 1327 1329
+ 1300 1
+ 1299 1323
= 1331 1332
+ 1309 5
+ 1334 1
= 1335 1310
all 1336
spec 23 730 326
spec 1337 382 1338
spec 1333 688 1339
subst 1302 1319 1304 1330 1340
subst 1302 1304 1296 1317 1341
+ 1295 454
+ 1300 1032
= 1344 1331
refl 1343
law 1346
subst 1345 454 688 1223 1347
= 1031 1
+ 382 730
spec 1325 730 1326
= 1031 1323
spec 1097 105 1098
refl 1028
law 1354
subst 1352 646 730 1353 1355
subst 1349 1350 1295 1351 1356
subst 1290 1028 1295 1357 1292
subst 1034 1343 1298 1348 1358
subst 1034 1298 1296 1342 1359
subst 1297 1029 1296 1360 1292
+ 688 730
+ 382 1362
+ 1183 1299
+ 453 1364
= 1365 1
+ 688 1350
+ 453 1299
+ 1183 1368
= 1369 1191
refl 1367
law 1371
subst 1370 1350 1295 1351 1372
+ 453 1191
+ 1183 1323
= 1374 1375
+ 616 8
+ 616 1
+ 5 1378
= 1377 1379
all 1380
spec 34 382 326
spec 1381 688 1382
spec 1376 730 1383
subst 1366 1367 1296 1373 1384
= 1015 1323
= 1014 1
* 453 1087
+ 17 120
* 616 1389
= 1390 1
+ 454 646
+ 1032 1030
= 1393 1
+ 688 646
+ 1183 1030
= 1396 1191
refl 1395
law 1398
subst 1397 646 730 1353 1399
+ 1 1030
= 1393 1401
refl 1392
law 1403
subst 1402 454 688 1223 1404
subst 1394 1395 1362 1400 1405
* 616 25
+ 1032 619
= 1407 1408
spec 1116 5 1117
spec 1409 105 1410
subst 1391 1392 1362 1406 1411
= 1014 619
spec 667 5 668
refl 1021
law 1415
subst 1413 139 1087 1414 1416
subst 1387 1388 1362 1412 1417
refl 1022
law 1419
subst 1386 1021 1362 1418 1420
subst 1027 1363 1296 1385 1421
subst 1027 1296 1029 1361 1422
subst 1027 1029 1024 1294 1423
mp 1025 1026 1424
intro 1425
mp 1019 1020 1426
intro 1427
mp 1012 326 1428
intro 1429
gen 1430
mp 611 326 1431
intro 1432
dne 1433
mp 1000 326 1434
intro 1435
gen 1436
mp 614 326 1437
intro 1438
dne 1439
mp 992 326 1440
intro 1441
gen 1442
mp 246 326 1443
intro 1444
dne 1445
mp 984 326 1446
intro 1447
gen 1448
mp 249 326 1449
intro 1450
dne 1451
intro 1452
intro 1453
gen 1454
gen 1455
gen 1456
gen 1457
mp 272 977 1458
intro 1459
+ 105 126
= 275 1461
imp 1462 82
all 1463
imp 1464 82
= 275 126
imp 1466 82
all 1467
imp 1468 82
= 242 5
imp 1470 82
all 1471
imp 1472 82
+ 120 5
= 242 1474
imp 1475 82
all 1476
imp 1477 82
= 242 120
imp 1479 82
all 1480
imp 1481 82
imp 1478 1482
imp 1473 1483
= 438 5
imp 1485 82
all 1486
imp 1487 82
= 438 18
imp 1489 82
all 1490
imp 1491 82
= 438 17
imp 1493 82
all 1494
imp 1495 82
imp 1492 1496
imp 1488 1497
all 1498
spec 221 105 326
spec 1499 17 1500
spec 1484 128 1501
= 128 128
spec 1467 5 326
refl 128
law 1505
mp 1503 1504 1506
intro 1507
mp 1469 1502 1508
= 200 223
spec 1463 1 326
= 273 1
= 1 1461
refl 223
law 1514
subst 1513 223 224 326 1515
+ 0 273
= 1 1517
= 1517 1
+ 0 558
spec 3 558 326
= 1517 2
* 1 120
= 275 1523
spec 59 105 326
spec 1524 1 1525
refl 224
law 1527
subst 1522 200 558 1526 1528
subst 1519 1520 558 1521 1529
subst 1518 224 558 1530 1528
subst 1512 558 224 1531 1526
subst 1512 224 223 1516 1532
mp 1510 1511 1533
intro 1534
mp 1465 1509 1535
mp 300 326 1536
intro 1537
gen 1538
mp 227 326 1539
intro 1540
dne 1541
mp 204 326 1542
intro 1543
gen 1544
mp 230 326 1545
intro 1546
dne 1547
intro 1548
gen 1549
gen 1550
mp 238 1460 1551
intro 1552
+ 5 17
= 200 1554
imp 1555 82
all 1556
imp 1557 82
= 275 17
imp 1559 82
all 1560
imp 1561 82
= 275 18
imp 1563 82
all 1564
imp 1565 82
= 275 5
imp 1567 82
all 1568
imp 1569 82
imp 1566 1570
imp 1562 1571
= 242 17
imp 1573 82
all 1574
imp 1575 82
= 242 18
imp 1577 82
all 1578
imp 1579 82
imp 1580 1473
imp 1576 1581
all 1582
spec 216 17 326
spec 1583 1 1584
spec 1572 5 1585
mp 212 1586 326
= 25 42
spec 15 5 326
spec 1588 1 1589
subst 1570 8 13 1590 326
mp 1558 1587 1591
intro 1592
intro 1593
gen 1594
gen 1595
gen 1596
mp 222 1553 1597
intro 1598
+ 105 17
= 275 1600
imp 1601 82
all 1602
= 242 105
imp 1604 82
all 1605
imp 1606 82
+ 120 105
+ 1608 1
= 1609 120
imp 1610 82
all 1611
imp 1612 82
= 17 0
= 1 105
refl 17
law 1616
subst 1615 17 0 326 1617
spec 85 120 326
subst 1488 0 17 1618 1619
intro 1620
= 106 0
imp 1622 82
all 1623
imp 1624 82
spec 198 17 326
+ 105 120
+ 1627 1
+ 0 120
= 1628 1629
imp 1630 82
all 1631
imp 1632 82
+ 1474 1
+ 0 5
= 1634 1635
imp 1636 82
all 1637
imp 1638 82
= 121 0
imp 1640 82
all 1641
imp 1642 82
imp 1639 1643
+ 239 5
+ 1645 1
= 1646 18
imp 1647 82
all 1648
imp 1649 82
= 806 17
imp 1651 82
all 1652
imp 1653 82
imp 1650 1654
all 1655
spec 147 17 326
spec 1656 0 1657
spec 1644 105 1658
= 1609 1629
imp 1660 82
all 1661
imp 1662 82
= 1628 1608
imp 1664 82
all 1665
imp 1666 82
+ 120 239
+ 1668 1
+ 239 120
= 1669 1670
imp 1671 82
all 1672
imp 1673 82
+ 1670 1
= 1675 5
imp 1676 82
all 1677
imp 1678 82
= 1669 5
imp 1680 82
all 1681
imp 1682 82
imp 1679 1683
imp 1674 1684
+ 0 105
+ 239 382
+ 1687 1
= 1688 17
imp 1689 82
all 1690
imp 1691 82
= 1688 5
imp 1693 82
all 1694
imp 1695 82
imp 101 1696
imp 1692 1697
all 1698
+ 17 105
spec 118 1700 326
spec 1699 1600 1701
spec 1685 1686 1702
= 1700 1600
= 1627 1
imp 1705 1683
spec 103 1700 326
spec 1706 1600 1707
= 1 1608
spec 667 17 668
refl 1600
law 1711
subst 1709 1600 1700 1710 1712
mp 1704 1708 1713
mp 1667 1703 1714
= 121 1629
imp 1716 82
all 1717
imp 1718 82
= 1675 239
imp 1720 82
all 1721
imp 1722 82
= 806 5
imp 1724 82
all 1725
imp 1726 82
imp 1727 1679
imp 1723 1728
+ 382 239
+ 1730 1
= 1731 17
imp 1732 82
all 1733
imp 1734 82
= 1731 5
imp 1736 82
all 1737
imp 1738 82
imp 101 1739
imp 1735 1740
all 1741
spec 118 1600 326
spec 1742 105 1743
spec 1729 1686 1744
mp 1613 1745 326
= 105 1686
= 120 1
imp 1748 1727
spec 103 105 326
spec 1749 1686 1750
= 1 1629
spec 3 105 326
refl 1686
law 1754
subst 1752 1686 105 1753 1755
mp 1747 1751 1756
mp 1719 1746 1757
mp 1663 1715 1758
mp 1633 1659 1759
mp 1625 1626 1760
mp 1614 1621 1761
intro 1762
+ 240 1
= 1764 120
imp 1765 82
all 1766
imp 1767 82
= 1609 240
imp 1769 82
all 1770
imp 1771 82
= 1675 643
imp 1773 82
all 1774
imp 1775 82
+ 643 1
= 1777 5
imp 1778 82
all 1779
imp 1780 82
imp 1781 1679
imp 1776 1782
spec 1742 275 1743
spec 1783 105 1784
= 1600 275
= 1608 1
imp 1787 1679
spec 103 1600 326
spec 1788 275 1789
= 1 240
refl 275
law 1792
subst 1791 275 1600 326 1793
mp 1786 1790 1794
mp 1772 1785 1795
+ 950 1
= 1797 120
imp 1798 82
all 1799
imp 1800 82
= 1764 950
imp 1802 82
all 1803
imp 1804 82
* 382 105
= 1777 1806
imp 1807 82
all 1808
imp 1809 82
+ 1806 1
= 1811 5
imp 1812 82
all 1813
imp 1814 82
imp 1815 1781
imp 1810 1816
+ 646 1
= 1818 17
imp 1819 82
all 1820
imp 1821 82
= 1818 5
imp 1823 82
all 1824
imp 1825 82
imp 101 1826
imp 1822 1827
all 1828
spec 118 275 326
spec 1829 273 1830
spec 1817 105 1831
= 806 239
imp 1833 82
all 1834
imp 1835 82
= 1076 382
imp 1837 82
all 1838
imp 1839 82
= 1777 436
imp 1841 82
all 1842
imp 1843 82
imp 101 1844
imp 1840 1845
= 1323 453
imp 1847 82
all 1848
imp 1849 82
+ 848 1
= 1851 454
imp 1852 82
all 1853
imp 1854 82
imp 101 1855
imp 1850 1856
all 1857
= 1378 105
imp 1859 82
all 1860
imp 1861 82
+ 1032 1
= 1863 128
imp 1864 82
all 1865
imp 1866 82
imp 101 1867
imp 1862 1868
all 1869
all 1870
spec 137 120 326
spec 1871 120 1872
spec 1858 1 1873
spec 1846 5 1874
spec 90 120 326
mp 1836 1875 1876
imp 114 82
= 8 105
imp 1879 82
all 1880
imp 1881 82
imp 1878 1882
spec 179 5 326
spec 1883 1 1884
mp 173 1885 326
mp 177 1877 1886
mp 1805 1832 1887
= 273 105
= 950 1
imp 1890 1815
spec 103 273 326
spec 1891 105 1892
mp 1889 1893 326
mp 1801 1888 1894
mp 1768 1796 1895
mp 1613 1763 1896
mp 1607 326 1897
intro 1898
= 438 120
imp 1900 82
all 1901
imp 1902 82
spec 1901 1 326
= 424 1608
+ 1 436
= 1906 666
= 436 120
imp 1907 1908
+ 1 848
= 1910 13
= 848 5
imp 1911 1912
all 1913
spec 46 242 326
spec 1914 105 1915
spec 1909 120 1916
= 473 1
+ 950 242
+ 1806 436
= 1920 1
* 239 25
* 382 139
= 1923 1
= 1923 438
refl 1922
law 1926
subst 1925 25 5 326 1927
subst 1924 240 1608 326 1928
= 1 1923
* 382 106
+ 1806 438
= 1931 1932
* 453 8
+ 454 456
= 1934 1935
all 1936
spec 67 239 326
spec 1937 17 1938
spec 1933 1 1939
subst 1930 1922 1919 1940 1927
subst 1921 1922 1608 1929 1941
= 473 1906
= 1 1806
refl 950
law 1945
subst 1944 950 120 326 1946
refl 424
law 1948
subst 1943 120 950 1947 1949
subst 1918 1919 1608 1942 1950
mp 1905 1917 1951
mp 1604 1904 1952
intro 1953
mp 1903 326 1954
intro 1955
gen 1956
mp 100 326 1957
intro 1958
dne 1959
mp 1607 326 1960
intro 1961
mp 173 1899 1962
intro 1963
dne 1964
mp 1607 326 1965
intro 1966
gen 1967
mp 1603 326 1968
intro 1969
dne 1970
mp 1562 326 1971
intro 1972
gen 1973
mp 203 326 1974
intro 1975
dne 1976
intro 1977
intro 1978
gen 1979
gen 1980
gen 1981
mp 217 1599 1982
intro 1983
spec 192 1 326
spec 191 0 1985
mp 197 1986 326
spec 95 1 326
mp 95 1987 1988
intro 1989
gen 1990
mp 199 1984 1991
intro 1992
= 150 17
imp 1994 82
all 1995
imp 1996 82
spec 162 5 326
s 105
+ 1999 1
= 2000 17
imp 2001 82
all 2002
imp 2003 82
= 2000 5
imp 2005 82
all 2006
imp 2007 82
imp 101 2008
imp 2004 2009
s 120
+ 2011 1
= 2012 17
imp 2013 82
all 2014
imp 2015 82
= 2012 5
imp 2017 82
all 2018
imp 2019 82
imp 101 2020
imp 2016 2021
all 2022
spec 118 6 326
spec 2023 1 2024
spec 2010 5 2025
imp 549 82
imp 2027 2008
imp 114 2028
spec 188 5 326
spec 2029 1 2030
mp 101 2031 326
mp 181 2032 326
mp 185 2026 2033
mp 177 2034 326
mp 1997 1998 2035
intro 2036
dne 2037
intro 2038
intro 2039
gen 2040
gen 2041
mp 193 1993 2042
intro 2043
spec 171 1 326
mp 165 2045 326
= 2012 105
imp 2047 82
all 2048
imp 2049 82
spec 2048 1 326
+ 2011 5
= 2052 1
= 1 1013
refl 139
law 2055
subst 2054 139 17 326 2056
subst 1615 17 139 2057 1617
= 2052 121
= 1 17
refl 5
law 2061
subst 2060 5 166 326 2062
+ 322 1122
+ 105 166
+ 120 6
= 1 2066
= 2066 1
+ 322 1
+ 105 2069
+ 322 5
+ 120 2071
= 2072 1
+ 322 106
+ 322 1474
= 2075 2069
spec 667 1 668
refl 2074
law 2078
subst 2076 106 1122 2077 2079
+ 120 2069
+ 322 121
= 2081 2082
+ 239 8
+ 5 806
= 2084 2085
all 2086
spec 34 105 326
spec 2087 322 2088
spec 2083 1 2089
subst 2073 2074 2064 2080 2090
= 2066 121
= 6 1
+ 1 322
spec 15 1 326
spec 14 322 2095
+ 5 322
= 1 2097
= 2097 1
+ 1 0
s 2100
s 573
= 2102 166
add0 1
law 2104
refl 2101
law 2106
subst 2103 2100 1 2105 2107
addS 1 0
law 2109
subst 2099 2101 166 2108 2110
refl 2094
law 2112
subst 2098 2094 166 2111 2113
subst 2093 2094 2069 2096 2114
refl 2065
law 2116
subst 2092 166 2069 2115 2117
subst 2068 2070 2064 2091 2118
subst 2067 2065 2064 2119 2117
+ 322 105
+ 2121 1
+ 322 120
+ 2123 5
= 2124 1
+ 2123 1
= 2126 2082
+ 2071 1
+ 322 8
= 2128 2129
all 2130
spec 23 322 326
spec 2131 105 2132
spec 2127 1 2133
subst 2125 2074 2064 2080 2134
= 2052 13
= 2011 1
+ 105 322
spec 667 322 668
+ 120 322
= 1 2140
= 2140 1
+ 105 0
s 2143
+ 120 0
s 2145
= 2146 166
add0 105
law 2148
refl 2144
law 2150
subst 2147 2143 105 2149 2151
addS 105 0
law 2153
subst 2142 2144 1999 2152 2154
refl 2138
law 2156
subst 2141 2138 1999 2155 2157
subst 2137 2138 2121 2139 2158
refl 2000
law 2160
subst 2136 1999 2121 2159 2161
subst 2053 2122 2064 2135 2162
subst 2053 2064 2065 2120 2163
subst 2059 166 5 2063 2164
subst 2053 139 17 2058 2165
mp 2001 2051 2166
intro 2167
mp 2050 326 2168
intro 2169
gen 2170
mp 169 2046 2171
intro 2172
dne 2173
mp 2004 326 2174
intro 2175
= 105 1
= 105 106
= 1 5
refl 1
law 2180
subst 2179 1 0 326 2181
= 1 2143
+ 17 0
add0 17
law 2185
refl 2184
law 2187
subst 2183 2184 17 2186 2188
subst 2178 0 1 2182 2189
subst 2177 25 5 326 2190
mp 37 326 2191
intro 2192
dne 2193
mp 2004 326 2194
intro 2195
mp 165 2176 2196
intro 2197
dne 2198
mp 2004 326 2199
intro 2200
gen 2201
mp 100 326 2202
intro 2203
dne 2204
intro 2205
intro 2206
gen 2207
gen 2208
mp 189 2044 2209
intro 2210
imp 185 82
= 8 149
imp 2213 82
all 2214
imp 2215 82
imp 2212 2216
all 2217
imp 179 2218
all 2219
imp 95 82
imp 2221 197
all 2222
ind 179
mp 95 326 1988
intro 2225
dne 2226
intro 2227
gen 2228
mp 2223 2224 2229
= 25 1999
imp 2231 82
all 2232
imp 2233 82
= 8 2011
imp 2235 82
all 2236
imp 2237 82
spec 156 1 326
spec 155 17 2239
= 121 5
imp 2241 82
all 2242
imp 2243 82
imp 2244 82
= 8 120
imp 2246 82
all 2247
imp 2248 82
imp 2245 2249
spec 2250 1 326
= 2012 6
imp 2252 82
all 2253
imp 2254 82
imp 2244 2255
spec 156 17 326
spec 2256 1 2257
mp 114 2258 326
subst 2020 166 5 2063 2259
mp 2004 326 2260
intro 2261
mp 1878 2251 2262
mp 1882 2240 2263
subst 2238 166 5 2063 2264
mp 2234 326 2265
intro 2266
gen 2267
mp 169 2046 2268
intro 2269
dne 2270
mp 2216 326 2271
intro 2272
= 8 1999
imp 2274 82
all 2275
imp 2276 82
spec 95 6 326
subst 2277 0 1 2182 2278
mp 2216 326 2279
intro 2280
mp 165 2273 2281
intro 2282
dne 2283
intro 2284
gen 2285
intro 2286
gen 2287
mp 2220 2230 2288
mp 180 2211 2289
intro 2290
= 166 0
imp 2292 82
= 6 166
imp 2294 82
all 2295
imp 2296 82
imp 2293 2297
imp 171 2298
all 2299
= 0 0
imp 2301 82
= 0 166
imp 2303 82
all 2304
imp 2305 82
imp 2302 2306
ind 171
refl 0
law 2309
mp 2301 326 2310
intro 2311
dne 2312
intro 2313
mp 2307 2308 2314
= 166 166
spec 2295 1 326
refl 166
law 2318
mp 2316 2317 2319
intro 2320
intro 2321
intro 2322
gen 2323
mp 2300 2315 2324
mp 172 2291 2325
intro 2326
nz 1
law 2328
+ 5 166
= 2330 573
+ 1 6
= 2332 2100
= 6 0
imp 2333 2334
+ 1 149
= 2336 13
= 149 5
imp 2337 2338
all 2339
spec 46 166 326
spec 2340 0 2341
spec 2335 5 2342
+ 17 6
= 2344 1
+ 149 5
= 2346 1
= 1 2184
refl 573
law 2349
subst 2348 573 5 575 2350
subst 2347 5 573 2351 326
+ 322 13
= 1 2346
+ 322 17
+ 2355 5
= 2356 1
+ 322 18
= 2358 2069
refl 2129
law 2360
subst 2359 8 13 1590 2361
+ 2355 1
+ 322 25
= 2363 2364
spec 2131 5 2132
spec 2365 1 2366
subst 2357 2129 2353 2362 2367
= 2346 13
= 149 1
spec 1588 322 1589
+ 17 322
= 1 2372
= 2372 1
s 2184
= 2375 166
refl 2102
law 2377
subst 2376 573 5 575 2378
addS 5 0
law 2380
subst 2374 2102 6 2379 2381
refl 2097
law 2383
subst 2373 2097 6 2382 2384
subst 2370 2097 2071 2371 2385
refl 7
law 2387
subst 2369 6 2071 2386 2388
subst 2347 2128 2353 2368 2389
subst 2354 7 2353 2390 2388
+ 5 2069
+ 17 2071
= 2393 1
+ 17 2069
= 2395 2364
+ 105 8
+ 5 106
= 2397 2398
all 2399
spec 34 5 326
spec 2400 322 2401
spec 2396 1 2402
subst 2394 2129 2353 2362 2403
= 2344 25
refl 2330
law 2406
subst 2405 166 2069 2115 2407
subst 2345 2392 2353 2404 2408
subst 2345 2353 7 2391 2409
subst 2345 7 573 2352 2410
mp 2331 2343 2411
mp 2292 2329 2412
mp 82 326 2413
intro 2414
gen 2415
mp 160 326 2416
intro 2417
dne 2418
intro 2419
gen 2420
mp 163 2327 2421
intro 2422
= 2000 149
imp 2424 82
all 2425
imp 2426 82
spec 2425 1 326
+ 1999 5
= 2429 166
= 1 139
refl 25
law 2432
subst 2431 25 5 326 2433
subst 2060 5 25 2434 2062
= 2429 1
+ 322 42
s 25
s 139
= 1 2439
= 2439 1
+ 42 322
+ 1087 322
= 2443 1
+ 1 2355
= 2392 2129
spec 34 1 326
spec 33 322 2447
spec 2446 17 2448
+ 1 2372
+ 5 2138
= 2451 8
spec 1123 322 1124
refl 2450
law 2454
subst 2452 2372 2355 2453 2455
+ 1087 1
= 2457 2398
spec 23 1 326
spec 22 17 2459
spec 2458 322 2460
subst 2444 2450 2445 2456 2461
subst 2444 2445 2437 2449 2462
s 42
= 1 2443
+ 42 0
s 2466
+ 1087 0
s 2468
= 2469 166
add0 42
law 2471
refl 2467
law 2473
subst 2470 2466 42 2472 2474
addS 42 0
law 2476
subst 2444 2467 2464 2475 2477
refl 2442
law 2479
subst 2465 2442 2464 2478 2480
= 2439 166
refl 2438
law 2483
subst 2482 25 42 1125 2484
subst 2441 2464 2442 2481 2485
subst 2441 2442 2437 2463 2486
subst 2440 2438 2437 2487 2484
+ 2121 5
= 2489 1
+ 322 139
= 2491 2069
refl 2364
law 2493
subst 2492 25 42 1125 2494
= 2122 2074
spec 2131 17 2132
spec 2496 1 2497
subst 2490 2364 2437 2495 2498
= 2429 13
= 1999 1
= 1 2138
= 2138 1
= 2144 166
refl 2375
law 2505
subst 2504 2184 17 2186 2506
addS 17 0
law 2508
subst 2503 2375 149 2507 2509
refl 2372
law 2511
subst 2502 2372 149 2510 2512
subst 2501 2372 2355 2453 2513
refl 150
law 2515
subst 2500 149 2355 2514 2516
subst 2436 2363 2437 2499 2517
subst 2436 2437 2438 2488 2518
subst 2430 25 5 2435 2519
mp 151 2428 2520
intro 2521
mp 2427 326 2522
intro 2523
gen 2524
mp 100 326 2525
intro 2526
dne 2527
intro 2528
gen 2529
gen 2530
mp 157 2423 2531
intro 2532
spec 123 1 326
+ 106 5
= 2535 18
= 1634 106
= 1474 105
imp 2537 2538
+ 239 17
+ 2540 1
= 2541 8
= 2540 5
imp 2542 2543
all 2544
spec 40 106 326
spec 2545 17 2546
spec 2539 5 2547
+ 1474 17
= 2549 1
+ 1 1087
+ 1013 5
= 1 2552
= 2552 1
+ 1389 5
= 2555 1
+ 5 1122
spec 2400 1 2401
spec 32 105 2558
+ 17 1474
= 2560 25
refl 2398
law 2562
subst 2561 106 1122 2077 2563
+ 1389 1
+ 17 121
= 2565 2566
= 140 2397
all 2568
spec 23 5 326
spec 2569 105 2570
spec 2567 1 2571
subst 2556 2398 2557 2564 2572
subst 2556 2557 2551 2559 2573
= 2552 13
refl 140
law 2576
subst 2575 139 1087 1414 2577
subst 2554 2457 2551 2574 2578
subst 2553 140 2551 2579 2577
+ 1122 5
+ 5 120
+ 2582 17
= 2583 1
+ 1 139
+ 5 1013
= 2586 8
refl 2585
law 2588
subst 2587 139 1087 1414 2589
+ 2582 1
+ 5 121
= 2591 2592
spec 22 105 2459
spec 2593 5 2594
subst 2584 2585 2551 2590 2595
= 2549 42
refl 2535
law 2598
subst 2597 106 1122 2077 2599
subst 2550 2581 2551 2596 2600
subst 2550 2551 140 2580 2601
subst 2550 140 18 326 2602
mp 2536 2548 2603
mp 107 2534 2604
intro 2605
mp 125 326 2606
intro 2607
gen 2608
mp 143 326 2609
intro 2610
dne 2611
intro 2612
gen 2613
gen 2614
gen 2615
mp 148 2533 2616
intro 2617
* 239 105
+ 2619 1
= 2620 126
imp 2621 82
all 2622
imp 2623 82
* 382 120
+ 2625 1
= 2626 2619
imp 2627 82
all 2628
imp 2629 82
+ 673 275
+ 2619 2631
= 2632 126
spec 2628 2631 326
* 17 120
+ 2635 57
+ 2625 2636
= 2637 558
= 1 239
+ 382 17
= 1 2640
refl 1645
law 2642
subst 2641 1645 120 326 2643
refl 120
law 2645
subst 2639 120 1645 2644 2646
* 2640 5
+ 2635 2648
+ 2625 2649
* 2640 1
= 2650 2651
= 1 1474
refl 106
law 2654
subst 2653 106 17 326 2655
subst 1615 17 106 2656 1617
= 2650 1
* 1 239
* 105 239
+ 673 2660
+ 2659 2661
+ 57 2662
* 1645 106
* 2640 1474
= 1 2665
= 2665 1
+ 5 239
* 2668 1122
+ 17 382
* 2670 2582
= 2671 1
+ 57 673
+ 2659 2660
+ 2673 2674
+ 821 2635
* 120 382
+ 816 2677
+ 2676 2678
= 2679 1
+ 673 2674
+ 57 2681
+ 2635 2678
+ 821 2683
+ 821 1
= 2684 2685
+ 816 1
+ 2635 2687
+ 2635 1
+ 816 2689
= 2688 2690
+ 2660 8
+ 2660 1
+ 5 2693
= 2692 2694
all 2695
spec 34 673 326
spec 2696 2659 2697
spec 2691 2660 2698
refl 2682
law 2700
subst 2686 2681 2662 2699 2701
+ 2676 1
+ 821 2689
= 2703 2704
+ 823 5
+ 2706 1
+ 823 8
= 2707 2708
all 2709
spec 23 57 326
spec 2710 673 2711
spec 2705 2674 2712
subst 2680 2682 2663 2702 2713
* 5 1122
* 239 1122
+ 2715 2716
* 17 2582
* 382 2582
+ 2718 2719
= 2720 1
+ 2673 2716
+ 2676 2719
= 2723 2703
= 2719 1
+ 242 2619
+ 436 2625
= 2727 1
+ 2659 2619
+ 816 2625
= 2730 2687
= 438 686
spec 59 239 326
spec 2732 105 2733
refl 2729
law 2735
subst 2731 2619 2660 2734 2736
+ 1 2625
= 2727 2738
spec 2732 1 2733
refl 2726
law 2741
subst 2739 242 2659 2740 2742
subst 2728 2729 2674 2737 2743
* 382 8
+ 436 438
= 2745 2746
spec 1937 1 1938
spec 2747 105 2748
subst 2725 2726 2674 2744 2749
refl 2722
law 2751
subst 2724 2716 2674 2750 2752
+ 1 2719
= 2720 2754
= 2718 1
+ 52 673
+ 62 2635
+ 1 2635
= 2758 2759
= 63 551
spec 59 5 326
spec 2761 1 2762
refl 2757
law 2764
subst 2760 52 57 2763 2765
* 105 8
+ 128 200
= 2767 2768
all 2769
spec 67 5 326
spec 2770 1 2771
spec 65 105 2772
subst 2756 2757 2673 2766 2773
refl 2717
law 2775
subst 2755 2715 2673 2774 2776
subst 2721 2722 2675 2753 2777
* 2670 1
+ 63 438
= 2779 2780
* 139 1
+ 200 52
= 2782 2783
all 2784
spec 73 5 326
spec 2785 239 2786
spec 2781 1122 2787
subst 2672 2717 2675 2778 2788
subst 2672 2675 2663 2714 2789
* 2668 106
* 2670 1474
= 2792 2779
refl 2791
law 2794
subst 2793 106 1122 2077 2795
* 1 1474
= 2665 2797
spec 1194 5 1195
refl 2664
law 2800
subst 2798 1645 2668 2799 2801
subst 2667 2791 2669 2796 2802
subst 2667 2669 2663 2790 2803
subst 2666 2664 2663 2804 2801
+ 2659 673
+ 57 2806
+ 2660 2807
+ 816 2635
+ 821 2809
+ 2677 2810
= 2811 1
+ 2660 2806
+ 57 2813
+ 2677 2809
+ 821 2815
= 2816 2685
= 2815 1
+ 2660 673
+ 2659 2819
+ 2677 2635
+ 816 2821
= 2822 2687
+ 2677 1
+ 1 2677
= 2824 2825
spec 15 2660 326
spec 2826 673 2827
refl 2820
law 2829
subst 2823 2819 2661 2828 2830
+ 2677 2687
+ 816 2824
= 2832 2833
* 239 453
+ 2835 8
+ 2835 1
+ 5 2837
= 2836 2838
all 2839
spec 34 2660 326
spec 2840 2659 2841
spec 2834 673 2842
subst 2818 2820 2662 2831 2843
refl 2814
law 2845
subst 2817 2813 2662 2844 2846
+ 2677 2685
+ 821 2824
= 2848 2849
spec 2840 57 2841
spec 2850 2806 2851
subst 2812 2814 2663 2847 2852
* 1645 1
+ 673 2854
+ 2660 2855
+ 2677 2649
= 2857 2824
= 2649 1
+ 57 2659
+ 673 2860
+ 821 816
+ 2635 2862
= 2863 1
+ 673 2659
+ 57 2865
+ 2635 816
+ 821 2867
= 2868 2685
= 2689 2759
spec 15 673 326
spec 2870 2659 2871
refl 2866
law 2873
subst 2869 2865 2806 2872 2874
+ 2635 2685
= 2876 2704
spec 2696 57 2697
spec 2877 2659 2878
subst 2864 2866 2807 2875 2879
= 2649 2689
= 2648 1
* 2668 1
* 2670 5
= 2884 1
+ 52 242
+ 62 436
= 2887 1
+ 57 242
+ 821 436
= 2890 2685
refl 2889
law 2892
subst 2891 242 2659 2740 2893
= 2887 1906
refl 2886
law 2896
subst 2895 52 57 2763 2897
subst 2888 2889 2860 2894 2898
spec 2781 1 2787
subst 2885 2886 2860 2899 2900
= 2648 57
refl 2854
law 2903
subst 2902 1645 2668 2799 2904
subst 2882 2883 2860 2901 2905
refl 2855
law 2907
subst 2881 2854 2860 2906 2908
subst 2859 2861 2807 2880 2909
refl 2856
law 2911
subst 2858 2855 2807 2910 2912
+ 1 2649
= 2650 2914
+ 2619 2855
refl 2916
law 2917
subst 2915 2619 2660 2734 2918
subst 2658 2856 2808 2913 2919
subst 2658 2808 2663 2853 2920
subst 2658 2663 2664 2805 2921
subst 2652 106 17 2657 2922
subst 2638 1645 120 2647 2923
mp 2633 2634 2924
intro 2925
mp 2630 326 2926
intro 2927
gen 2928
mp 109 326 2929
intro 2930
dne 2931
mp 2624 326 2932
intro 2933
gen 2934
mp 124 326 2935
intro 2936
dne 2937
intro 2938
intro 2939
gen 2940
gen 2941
gen 2942
gen 2943
mp 138 2618 2944
intro 2945
= 121 17
imp 2947 82
all 2948
imp 2949 82
= 806 105
imp 2951 82
all 2952
imp 2953 82
+ 120 8
= 2955 17
spec 2952 8 326
+ 239 18
= 2958 1
= 2958 13
= 1 120
= 1 2540
refl 1474
law 2963
subst 2962 1474 105 326 2964
refl 105
law 2966
subst 2961 105 1474 2965 2967
+ 1 2582
+ 2540 5
= 1 2970
= 2970 1
+ 17 239
+ 2973 5
= 2974 1
+ 5 666
spec 32 120 2558
+ 17 1645
= 2978 25
spec 808 1 809
refl 2592
law 2981
subst 2979 121 666 2980 2982
+ 2973 1
+ 17 806
= 2984 2985
spec 2569 120 2570
spec 2986 1 2987
subst 2975 2592 2976 2983 2988
subst 2975 2976 2969 2977 2989
= 2970 13
spec 808 5 809
refl 1634
law 2993
subst 2991 1474 2582 2992 2994
subst 2972 2591 2969 2990 2995
subst 2971 1634 2969 2996 2994
+ 120 13
+ 239 1554
= 2999 1
+ 1 1474
+ 5 2540
= 3002 8
refl 3001
law 3004
subst 3003 1474 2582 2992 3005
spec 1079 1 1080
spec 2086 5 3007
subst 3000 3001 2969 3006 3008
= 2958 806
refl 2955
law 3011
subst 3010 8 13 1590 3012
subst 2959 2998 2969 3009 3013
subst 2959 2969 1634 2997 3014
subst 2960 1474 105 2968 3015
subst 2959 106 17 2657 3016
mp 2956 2957 3017
intro 3018
mp 2954 326 3019
intro 3020
gen 3021
mp 109 326 3022
intro 3023
dne 3024
mp 2950 326 3025
intro 3026
gen 3027
mp 109 326 3028
intro 3029
dne 3030
intro 3031
intro 3032
gen 3033
gen 3034
gen 3035
mp 119 2946 3036
intro 3037
= 573 1
spec 99 0 326
= 2184 1
subst 3041 5 1 326 575
mp 3039 3040 3042
intro 3043
intro 3044
gen 3045
gen 3046
mp 104 3038 3047
intro 3048
spec 93 1 326
spec 3 1 326
mp 3 3050 3051
intro 3052
gen 3053
mp 96 3049 3054
intro 3055
= 2100 1
spec 88 0 326
mp 3057 3058 2105
intro 3059
gen 3060
mp 91 3056 3061
intro 3062
* 1 0
= 3064 0
spec 83 0 326
mul0 1
law 3067
mp 3065 3066 3068
intro 3069
gen 3070
mp 86 3063 3071
intro 3072
* 62 166
* 5 166
* 17 3075
= 3074 3076
imp 77 3077
all 3078
* 52 0
* 5 3064
= 3080 3081
ind 77
* 62 0
= 3084 1
= 0 1
* 5 0
= 544 63
= 1 3087
refl 3064
law 3090
subst 3089 3064 0 3068 3091
refl 3087
law 3093
subst 3088 0 3064 3092 3094
= 1 544
mul0 5
law 3097
subst 3096 3087 0 3098 3094
subst 3086 3087 3081 3095 3099
mul0 52
law 3101
subst 3085 0 3081 3100 3102
mp 3082 3083 3103
* 628 6
= 3105 1
+ 75 62
* 628 5
+ 3108 628
= 3109 1
+ 76 62
* 105 62
+ 3112 628
= 3113 1
+ 52 5
* 17 3115
+ 62 17
* 105 3117
= 3118 200
* 17 6
= 1 3120
mulS 5 1
law 3122
refl 3075
law 3124
subst 3121 3075 3115 3123 3125
refl 3116
law 3127
subst 3119 3115 3075 3126 3128
= 1 3118
+ 62 1
* 105 3131
+ 3112 200
= 3132 3133
* 120 8
+ 273 275
= 3135 3136
all 3137
spec 67 17 326
spec 3138 52 3139
spec 3134 5 3140
subst 3130 3116 3111 3141 3128
subst 3114 3116 3076 3129 3142
+ 1 628
= 3109 3144
refl 3107
law 3146
subst 3145 75 76 326 3147
subst 3110 3111 3076 3143 3148
mulS 62 1
law 3150
subst 3106 3107 3076 3149 3151
intro 3152
gen 3153
mp 3079 3104 3154
gen 3155
gen 3156
mp 80 3073 3157
intro 3158
* 1600 5
= 3160 1
* 1 18
* 5 1600
= 3163 1
+ 551 57
+ 673 821
= 3166 1
+ 63 57
+ 128 821
+ 128 1
= 3169 3170
spec 59 1 326
spec 58 5 3172
refl 3168
law 3174
subst 3171 57 52 3173 3175
+ 1 821
= 3166 3177
spec 58 17 3172
refl 3165
law 3180
subst 3178 551 63 3179 3181
subst 3167 3168 70 3176 3182
* 5 106
+ 673 52
= 3184 3185
spec 67 1 326
spec 66 17 3187
spec 3186 5 3188
subst 3164 3165 70 3183 3189
* 1600 1
* 1 1600
= 3191 3192
spec 59 18 326
spec 3193 1 3194
subst 3161 3162 70 3190 3195
gen 3196
gen 3197
gen 3198
mp 74 3159 3199
intro 3200
* 17 2330
* 17 166
+ 62 3203
= 3202 3204
imp 65 3205
all 3206
* 5 2100
+ 52 3087
= 3208 3209
ind 65
* 17 573
= 3212 1
= 62 1
+ 52 0
+ 62 0
= 3216 3131
refl 3215
law 3218
subst 3217 0 3087 3099 3219
= 1 3216
add0 52
law 3222
subst 3221 3215 52 3223 3219
subst 3214 3215 3209 3220 3224
= 3212 63
refl 3208
law 3227
subst 3226 2100 1 2105 3228
subst 3213 52 3209 3225 3229
mp 3210 3211 3230
* 105 2344
= 3232 1
* 17 9
s 18
* 105 3235
= 3236 1
+ 61 17
* 105 18
+ 3239 105
= 3240 1
+ 64 17
+ 628 128
+ 3243 105
= 3244 1
+ 63 17
+ 62 3246
+ 128 105
+ 628 3248
+ 628 1
= 3249 3250
* 105 6
= 1 3252
mulS 17 1
law 3254
refl 3203
law 3256
subst 3253 3203 3246 3255 3257
refl 3247
law 3259
subst 3251 3246 3203 3258 3260
+ 3243 1
+ 628 3170
= 3262 3263
* 120 105
+ 3265 5
+ 3266 1
+ 3265 8
= 3267 3268
all 3269
spec 23 62 326
spec 3270 63 3271
spec 3264 17 3272
subst 3245 3247 3204 3261 3273
= 3240 1122
refl 3238
law 3276
subst 3275 61 64 326 3277
subst 3241 3242 3204 3274 3278
mulS 17 8
law 3280
subst 3237 3238 3204 3279 3281
= 3232 200
addS 5 1
law 3284
refl 3202
law 3286
subst 3283 2330 9 3285 3287
subst 3233 3234 3204 3282 3288
intro 3289
gen 3290
mp 3207 3231 3291
gen 3292
gen 3293
mp 68 3201 3294
intro 3295
* 166 5
= 3075 3297
imp 58 3298
all 3299
= 3064 48
ind 58
= 3087 1
* 0 5
= 1 3304
spec 49 1 326
refl 48
law 3307
subst 3305 48 0 3306 3308
subst 3303 0 48 3309 3068
mp 3301 3302 3310
= 3120 1
= 3117 1
+ 57 5
* 6 17
= 1 3315
spec 55 1 326
spec 54 5 3317
refl 3297
law 3319
subst 3316 3297 3314 3318 3320
= 3117 42
refl 3115
law 3323
subst 3322 52 57 326 3324
subst 3313 3314 3297 3321 3325
subst 3312 3115 3297 3326 3123
intro 3327
gen 3328
mp 3300 3311 3329
gen 3330
mp 60 3296 3331
intro 3332
* 6 166
+ 3075 166
= 3334 3335
imp 54 3336
all 3337
* 166 0
+ 3064 0
= 3339 3340
ind 54
* 6 0
= 3343 1
+ 3087 0
= 1 3345
add0 3064
law 3347
refl 3340
law 3349
subst 3346 3340 3064 3348 3350
subst 3086 3064 3340 3351 3092
mul0 166
law 3353
subst 3344 0 3340 3352 3354
mp 3341 3342 3355
* 149 6
= 3357 1
+ 51 6
* 149 5
+ 3360 149
= 3361 1
+ 53 6
+ 62 5
+ 3364 149
= 3365 1
+ 53 5
s 3367
+ 3364 17
s 3369
= 3370 1
+ 3115 1
s 3372
+ 3117 5
s 3374
= 3375 1
+ 3115 166
+ 3117 6
= 3378 2332
refl 3377
law 3380
subst 3379 3115 3075 3126 3381
= 1 3378
addS 3115 1
law 3384
subst 3383 3377 3373 3385 3381
subst 3376 3377 3335 3382 3386
= 3370 166
+ 3364 1
+ 3131 5
= 3389 3390
+ 628 5
+ 3392 1
+ 3250 5
= 3393 3394
all 3395
spec 29 52 326
spec 3396 1 3397
spec 3391 5 3398
refl 3368
law 3400
subst 3388 3367 3372 3399 3401
subst 3371 3373 3335 3387 3402
addS 53 5
law 3404
subst 3366 3368 3335 3403 3405
= 3361 2336
refl 3359
law 3408
subst 3407 51 53 326 3409
subst 3362 3363 3335 3406 3410
mulS 6 1
law 3412
subst 3358 3359 3335 3411 3413
intro 3414
gen 3415
mp 3338 3356 3416
gen 3417
mp 56 3333 3418
intro 3419
* 0 166
= 3421 0
imp 49 3422
all 3423
* 0 0
= 3425 0
ind 49
mul0 0
law 3428
mp 3426 3427 3429
* 0 6
= 3431 1
+ 48 0
+ 3304 0
= 3434 1
add0 48
law 3436
subst 3435 48 0 326 3437
mulS 0 1
law 3439
subst 3432 3433 0 3438 3440
intro 3441
gen 3442
mp 3424 3430 3443
mp 50 3420 3444
intro 3445
= 106 25
= 105 17
imp 3447 3448
= 121 8
= 120 5
imp 3450 3451
all 3452
spec 40 17 326
spec 3453 5 3454
spec 3449 1 3455
= 139 1
= 1087 1
spec 14 5 2095
subst 3458 13 8 3459 326
subst 3457 42 8 3460 1125
mp 36 3456 3461
intro 3462
gen 3463
gen 3464
gen 3465
mp 47 3446 3466
intro 3467
+ 17 166
= 3469 2330
imp 3470 37
imp 38 3471
all 3472
= 573 2100
imp 3474 97
ind 38
subst 3041 2100 1 2105 326
subst 549 573 1 3477 2351
intro 3478
mp 3475 3476 3479
= 2438 9
inj 25 8
law 3482
+ 105 6
= 3484 1
subst 3485 2330 9 3285 326
= 1 3484
addS 17 1
law 3488
refl 3469
law 3490
subst 3487 3469 2438 3489 3491
subst 2441 3469 9 3486 3492
mp 3481 3483 3493
mp 36 326 3494
intro 3495
intro 3496
gen 3497
mp 3473 3480 3498
gen 3499
gen 3500
mp 41 3468 3501
intro 3502
+ 105 18
= 3504 1
+ 1600 5
= 3506 1
+ 1554 1
+ 1700 1
+ 17 106
= 3509 3510
spec 2569 17 2570
spec 3511 1 3512
= 3506 13
spec 1123 5 1124
refl 19
law 3516
subst 3514 18 1554 3515 3517
subst 3507 3508 31 3513 3518
= 1 3506
+ 1600 1
+ 105 25
= 3521 3522
= 1634 2955
all 3524
spec 23 17 326
spec 3525 5 3526
spec 3523 1 3527
subst 3520 19 20 3528 3517
subst 3505 19 31 3519 3529
gen 3530
gen 3531
gen 3532
mp 35 3503 3533
intro 3534
+ 17 13
+ 139 17
= 1 3537
spec 3525 1 3526
spec 2568 5 3539
refl 26
law 3541
subst 3538 26 3536 3540 3542
= 3504 106
refl 20
law 3545
subst 3544 8 13 1590 3546
subst 3505 3536 26 3543 3547
subst 3507 20 26 3548 3528
gen 3549
gen 3550
gen 3551
mp 30 3535 3552
intro 3553
+ 18 166
+ 17 2330
= 3555 3556
imp 21 3557
all 3558
+ 8 0
+ 5 2100
= 3560 3561
ind 21
+ 18 0
= 3564 1
= 18 25
= 1 573
refl 2100
law 3568
subst 3567 2100 1 2105 3569
refl 8
law 3571
subst 3566 1 2100 3570 3572
add0 8
law 3574
subst 3565 8 3561 3573 3575
mp 3562 3563 3576
+ 1600 6
= 3578 1
s 19
s 3506
= 3581 1
s 20
s 3504
= 3584 1
+ 17 9
+ 105 3235
= 3587 106
= 1 2344
subst 3589 2330 9 3285 2407
refl 3586
law 3591
subst 3588 9 2330 3590 3592
= 1 3587
addS 17 8
law 3595
subst 3594 3586 3583 3596 3592
subst 3585 3586 3556 3593 3597
= 3581 166
refl 3580
law 3600
subst 3599 19 20 326 3601
subst 3582 3583 3556 3598 3602
addS 18 1
law 3604
subst 3579 3580 3556 3603 3605
intro 3606
gen 3607
mp 3559 3577 3608
gen 3609
gen 3610
mp 24 3554 3611
intro 3612
+ 166 5
= 2330 3614
imp 14 3615
all 3616
= 2100 2
ind 14
= 1 1635
refl 2
law 3621
subst 3620 2 1 3051 3622
subst 3039 1 2 3623 2105
mp 3618 3619 3624
= 3235 1
s 13
+ 6 17
= 1 3628
spec 11 1 326
spec 10 5 3630
refl 3614
law 3632
subst 3629 3614 3627 3631 3633
= 3235 166
refl 9
law 3636
subst 3635 8 13 326 3637
subst 3626 3627 3614 3634 3638
subst 2345 9 3614 3639 3285
intro 3640
gen 3641
mp 3617 3625 3642
gen 3643
mp 16 3613 3644
intro 3645
+ 6 166
s 2330
= 3647 3648
imp 10 3649
all 3650
+ 166 0
= 3652 2101
ind 10
+ 6 0
= 3655 1
subst 2294 1 2100 3570 2319
add0 166
law 3658
subst 3656 166 2101 3657 3659
mp 3653 3654 3660
+ 149 6
= 3662 1
s 7
s 2346
= 3665 1
s 9
s 3235
= 3668 166
refl 3667
law 3670
subst 3669 9 2330 3590 3671
= 3665 166
refl 3664
law 3674
subst 3673 7 9 326 3675
subst 3666 3667 3648 3672 3676
addS 6 1
law 3678
subst 3663 3664 3648 3677 3679
intro 3680
gen 3681
mp 3651 3661 3682
gen 3683
mp 12 3646 3684
intro 3685
+ 0 166
= 3687 166
imp 3 3688
all 3689
+ 0 0
= 3691 0
ind 3
add0 0
law 3694
mp 3692 3693 3695
+ 0 6
= 3697 1
s 2
s 1635
= 3700 166
refl 3699
law 3702
subst 3701 2 1 326 3703
addS 0 1
law 3705
subst 3698 3699 166 3704 3706
intro 3707
gen 3708
mp 3690 3696 3709
mp 4 3686 3710"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0)))))))))) :=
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
