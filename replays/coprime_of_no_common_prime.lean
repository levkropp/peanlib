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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
v n3
= 11 26
imp 27 7
all 28
imp 29 7
imp 16 7
imp 30 31
imp 25 32
all 33
imp 16 17
imp 30 35
all 36
imp 34 37
all 38
all 39"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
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
imp 183 118
all 226
all 227
s 51
+ 229 1
= 230 5
imp 231 89
all 232
imp 233 89
= 59 17
imp 235 89
all 236
imp 237 89
= 1 51
imp 239 89
= 1 5
imp 240 241
imp 238 242
all 243
imp 244 89
imp 234 245
imp 246 89
imp 247 89
imp 241 89
imp 249 89
imp 240 250
imp 251 89
imp 252 89
imp 238 253
imp 254 89
imp 255 89
all 256
imp 257 89
imp 248 258
imp 234 259
all 260
= 48 5
imp 262 89
all 263
imp 264 89
imp 265 201
all 266
= 70 5
imp 268 89
all 269
imp 270 89
= 5 0
imp 272 89
imp 202 273
imp 271 274
all 275
all 276
+ 51 1
= 278 5
imp 279 89
all 280
imp 281 89
= 25 69
imp 283 89
all 284
imp 285 89
imp 282 286
all 287
all 288
imp 202 118
imp 271 290
all 291
all 292
= 7 17
imp 294 89
all 295
imp 296 89
imp 297 89
imp 234 298
imp 299 89
imp 300 89
imp 238 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 248 306
imp 234 307
all 308
* 122 1
= 310 17
imp 311 89
all 312
imp 313 89
= 310 5
imp 315 89
all 316
imp 317 89
imp 271 318
imp 314 319
all 320
all 321
all 322
* 0 0
+ 324 1
= 325 0
imp 326 89
all 327
imp 328 89
* 51 51
= 278 330
imp 331 89
all 332
imp 333 89
imp 334 89
imp 329 335
imp 336 89
imp 210 297
all 338
all 339
imp 196 89
imp 341 214
all 342
all 343
* 5 5
s 345
+ 346 1
* 6 6
= 347 348
imp 349 89
all 350
imp 351 89
all 352
+ 345 1
= 354 345
imp 355 89
all 356
imp 357 89
imp 352 89
imp 358 359
imp 360 89
all 361
= 354 17
imp 363 89
all 364
imp 365 89
= 179 348
imp 367 89
all 368
imp 369 89
imp 370 89
imp 366 371
imp 372 89
s 122
= 354 374
imp 375 89
all 376
imp 377 89
s 374
+ 379 1
= 380 348
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 373 390
all 391
all 392
imp 373 89
all 394
imp 395 89
all 396
= 5 51
imp 398 89
imp 197 248
imp 399 400
imp 271 401
all 402
all 403
= 230 17
imp 405 89
all 406
imp 407 89
imp 196 248
imp 408 409
imp 271 410
all 411
all 412
s 137
+ 414 1
= 415 122
imp 416 89
all 417
imp 418 89
= 278 17
imp 420 89
all 421
imp 422 89
s 156
+ 424 1
= 425 158
imp 426 89
all 427
imp 428 89
imp 118 429
imp 423 430
imp 419 431
all 432
all 433
all 434
all 435
= 7 345
imp 437 89
all 438
imp 439 89
imp 234 440
all 441
imp 373 297
imp 408 443
all 444
all 445
all 443
imp 234 447
all 448
* 17 17
+ 450 1
= 451 122
imp 452 89
all 453
imp 454 89
= 354 122
imp 456 89
all 457
imp 458 89
+ 374 1
= 460 348
imp 461 89
all 462
imp 463 89
imp 464 89
imp 459 465
imp 466 89
imp 467 118
imp 455 468
all 469
all 470
all 471
all 468
imp 238 89
imp 473 474
imp 234 475
all 476
imp 477 89
imp 234 478
imp 479 89
imp 247 480
imp 480 247
imp 482 89
imp 481 483
imp 484 89
all 485
= 59 122
imp 487 89
all 488
imp 489 89
imp 490 89
imp 214 491
imp 234 492
all 493
= 1 17
imp 240 495
imp 490 496
all 497
imp 498 89
imp 408 499
imp 500 89
imp 494 501
imp 370 502
imp 408 503
all 504
all 505
= 230 229
imp 507 89
all 508
imp 509 89
= 59 229
imp 511 89
all 512
imp 513 89
= 1 229
imp 240 515
imp 514 516
all 517
imp 518 89
imp 510 519
imp 520 89
imp 247 474
imp 522 89
imp 523 89
all 524
imp 525 89
imp 240 526
all 527
hyp
spec 527 1 529
mp 240 530 529
= 59 137
imp 532 89
all 533
imp 534 89
v n5
= 59 536
imp 537 89
all 538
imp 539 89
imp 535 89
imp 540 541
imp 247 542
spec 543 1 529
mp 247 544 529
= 70 137
imp 546 89
all 547
imp 548 89
= 70 122
imp 550 89
all 551
imp 552 89
imp 318 271
imp 553 554
spec 322 1 529
spec 321 5 556
spec 555 122 557
mp 238 558 529
mp 549 559 529
mp 535 545 560
spec 555 17 557
mp 238 562 529
mp 553 563 529
mp 490 561 564
intro 565
mp 238 529 529
intro 567
intro 568
mp 522 529 569
intro 570
dne 571
mp 238 566 572
intro 573
mp 247 529 529
intro 575
intro 576
mp 522 529 577
intro 578
dne 579
mp 247 574 580
intro 581
mp 523 582 529
mp 89 529 583
intro 584
gen 585
mp 525 531 586
intro 587
dne 588
intro 589
dne 590
intro 591
intro 592
gen 593
intro 594
gen 595
gen 596
intro 597
imp 297 527
all 599
all 600
= 7 6
imp 602 89
all 603
imp 604 89
= 7 178
imp 606 89
all 607
imp 608 89
imp 609 527
spec 600 203 529
spec 610 1 611
spec 102 203 529
mp 605 612 613
gen 614
intro 615
all 610
imp 600 617
all 618
= 7 0
imp 620 89
all 621
imp 622 89
imp 623 527
all 624
ind 600
spec 191 1 529
= 179 0
imp 628 89
all 629
imp 630 89
imp 107 196
imp 631 632
= 460 17
imp 634 89
all 635
imp 636 89
= 460 5
imp 638 89
all 639
imp 640 89
imp 118 641
imp 637 642
all 643
spec 135 203 529
spec 644 0 645
spec 633 1 646
mp 623 647 529
spec 107 1 529
mp 107 648 649
mp 190 627 650
intro 651
dne 652
intro 653
gen 654
mp 625 626 655
spec 308 1 529
= 51 1
imp 658 89
imp 659 234
imp 282 660
spec 220 51 529
spec 661 1 662
= 0 1
imp 664 89
imp 665 282
imp 107 666
spec 220 0 529
spec 667 1 668
mp 107 669 649
refl 0
law 671
subst 201 0 1 529 672
mp 201 529 673
intro 674
mp 665 670 675
mp 282 663 676
refl 51
law 678
subst 239 51 1 529 679
mp 239 529 680
intro 681
mp 659 677 682
mp 234 657 683
mp 248 684 529
imp 247 491
imp 686 89
imp 687 89
all 688
imp 689 89
= 7 122
imp 691 89
all 692
imp 693 89
imp 694 527
spec 695 1 529
mp 297 696 529
imp 234 659
spec 199 51 529
spec 698 1 699
mp 234 700 529
refl 1
law 702
subst 241 1 51 529 703
mp 658 701 704
intro 705
mp 240 697 706
imp 247 541
imp 708 89
imp 709 89
all 710
imp 711 89
spec 710 1 529
mp 490 575 564
intro 714
mp 687 713 715
intro 716
intro 717
mp 238 718 572
intro 719
mp 247 720 580
intro 721
mp 523 722 529
mp 712 529 723
intro 724
gen 725
mp 525 707 726
intro 727
dne 728
intro 729
mp 297 529 529
intro 731
intro 732
mp 299 529 733
intro 734
dne 735
mp 297 730 736
intro 737
mp 234 529 529
intro 739
intro 740
mp 299 529 741
intro 742
dne 743
mp 234 738 744
intro 745
mp 300 529 529
intro 747
intro 748
mp 302 529 749
intro 750
dne 751
mp 300 746 752
intro 753
mp 302 529 569
intro 755
dne 756
mp 238 754 757
intro 758
mp 303 759 529
mp 690 529 760
intro 761
gen 762
mp 305 685 763
intro 764
dne 765
mp 526 529 766
intro 767
imp 92 89
imp 247 769
imp 770 89
spec 524 1 529
spec 92 1 529
mp 92 575 773
intro 774
mp 771 772 775
intro 776
mp 526 529 777
intro 778
mp 248 768 779
intro 780
dne 781
mp 526 529 782
intro 783
* 229 1
= 785 5
imp 786 89
all 787
imp 788 89
imp 789 89
imp 521 790
imp 791 89
spec 524 229 529
mp 521 529 529
subst 241 1 0 529 703
spec 97 229 529
subst 789 0 1 795 796
mp 789 794 797
intro 798
mp 792 793 799
intro 800
mp 526 529 801
intro 802
mp 202 784 803
intro 804
dne 805
intro 806
intro 807
= 7 137
imp 809 89
all 810
imp 811 89
imp 812 527
spec 813 1 529
= 25 122
imp 815 89
all 816
imp 817 89
= 179 122
imp 819 89
all 820
imp 821 89
imp 131 196
imp 822 823
spec 644 5 645
spec 824 17 825
mp 297 826 529
= 179 374
imp 828 89
all 829
imp 830 89
= 460 6
imp 832 89
all 833
imp 834 89
imp 835 131
spec 227 5 529
spec 836 17 837
mp 831 838 529
mp 818 827 839
mp 694 814 840
intro 841
gen 842
mp 600 808 843
intro 844
gen 845
intro 846
gen 847
mp 619 656 848
mp 601 616 849
mp 528 598 850
intro 851
= 8 51
imp 853 89
all 854
imp 855 89
imp 514 89
imp 856 857
imp 234 858
all 859
s 229
+ 861 1
* 229 229
= 862 863
imp 864 89
all 865
imp 866 89
= 862 348
imp 868 89
all 869
imp 870 89
imp 214 857
imp 234 872
all 873
imp 874 521
imp 871 875
imp 510 876
spec 505 229 529
spec 877 51 878
+ 229 0
= 880 229
spec 508 0 529
= 880 1
+ 51 51
= 1 884
= 884 1
+ 51 0
s 887
= 888 203
add0 51
law 890
refl 888
law 892
subst 889 887 51 891 893
addS 51 0
law 895
subst 886 888 229 894 896
refl 884
law 898
subst 885 884 229 897 899
refl 229
law 901
subst 515 229 884 900 902
+ 884 0
add0 884
law 905
+ 1 0
= 880 907
refl 880
law 909
subst 908 229 884 900 910
subst 883 904 884 906 911
subst 883 884 229 903 912
mp 881 882 913
intro 914
mp 510 879 915
+ 861 51
= 917 863
spec 865 51 529
= 917 1
+ 51 884
+ 51 921
= 1 863
= 863 1
* 884 884
= 925 1
+ 884 884
+ 884 1
+ 51 278
= 928 929
+ 51 5
+ 931 1
+ 51 8
= 932 933
all 934
spec 23 51 529
spec 935 51 936
spec 930 884 937
* 51 884
+ 939 939
= 940 1
+ 884 939
= 942 928
= 939 1
+ 330 330
= 945 1
+ 51 330
= 947 278
spec 56 51 529
refl 947
law 950
subst 948 330 51 949 951
+ 1 330
= 945 953
refl 945
law 955
subst 954 330 51 949 956
subst 946 947 884 952 957
* 51 278
+ 330 55
= 959 960
* 51 8
* 51 5
+ 963 55
= 962 964
all 965
spec 74 51 529
spec 966 51 967
spec 961 51 968
subst 944 945 884 958 969
refl 942
law 971
subst 943 939 884 970 972
+ 1 939
= 940 974
refl 940
law 976
subst 975 939 884 970 977
subst 941 942 927 973 978
* 884 1
+ 55 55
= 980 981
* 931 1
+ 55 59
= 983 984
all 985
spec 80 51 529
spec 986 51 987
spec 982 884 988
subst 926 940 927 979 989
subst 926 927 922 938 990
* 884 229
= 992 980
refl 992
law 994
subst 993 229 884 900 995
* 1 229
= 863 997
refl 863
law 999
subst 998 229 884 900 1000
subst 924 992 925 996 1001
subst 924 925 922 991 1002
subst 923 863 922 1003 1000
+ 921 51
= 1005 1
+ 884 51
+ 51 1007
= 1008 278
spec 930 51 937
refl 1008
law 1011
subst 1009 1007 921 1010 1012
+ 921 1
+ 51 928
= 1014 1015
spec 935 884 936
spec 1016 51 1017
subst 1006 1008 922 1013 1018
+ 1 51
= 917 1020
= 861 1
s 884
= 1 1007
= 1007 1
s 904
= 1026 203
refl 1026
law 1028
subst 1027 904 884 906 1029
addS 884 0
law 1031
subst 1025 1026 1023 1030 1032
refl 1007
law 1034
subst 1024 1007 1023 1033 1035
= 861 203
refl 861
law 1038
subst 1037 229 884 900 1039
subst 1022 1023 1007 1036 1040
subst 1022 1007 921 1010 1041
refl 917
law 1043
subst 1021 861 921 1042 1044
subst 920 1005 922 1019 1045
subst 920 922 863 1004 1046
mp 918 919 1047
intro 1048
mp 867 916 1049
= 230 51
imp 1051 89
all 1052
imp 1053 89
spec 191 51 529
imp 118 234
imp 408 1056
all 1057
spec 135 229 529
spec 1058 1 1059
spec 1057 51 1060
mp 234 1061 529
mp 856 1062 529
mp 1054 1055 1063
intro 1064
intro 1065
intro 1066
gen 1067
mp 860 1050 1068
mp 521 852 1069
intro 1070
= 354 137
imp 1072 89
all 1073
imp 1074 89
= 415 348
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1075 1080
imp 1081 89
imp 1082 118
all 1083
imp 1084 491
imp 234 1085
all 1086
imp 1087 89
imp 408 1088
imp 1089 89
imp 501 1090
imp 1090 501
imp 1092 89
imp 1091 1093
spec 485 5 529
mp 1092 529 529
intro 1096
intro 1097
mp 1094 1095 1098
intro 1099
dne 1100
mp 408 529 529
= 8 122
imp 1103 89
all 1104
imp 1105 89
imp 1106 541
imp 234 1107
spec 1108 1 529
mp 234 1109 529
imp 641 89
imp 1111 1106
spec 343 5 529
spec 1112 1 1113
imp 1082 89
all 1115
spec 396 17 529
= 415 137
imp 1118 89
all 1119
imp 1120 89
spec 191 122 529
* 374 374
+ 1123 1
= 1124 137
imp 1125 89
all 1126
imp 1127 89
= 415 1123
imp 1129 89
all 1130
imp 1131 89
s 536
+ 1133 1
* 414 414
= 1134 1135
imp 1136 89
all 1137
imp 1138 89
+ 1135 1
= 1140 5
imp 1141 89
all 1142
imp 1143 89
= 1134 5
imp 1145 89
all 1146
imp 1147 89
imp 1144 1148
imp 1139 1149
v n6
s 1151
+ 1152 1
= 1153 17
imp 1154 89
all 1155
imp 1156 89
= 1153 5
imp 1158 89
all 1159
imp 1160 89
imp 118 1161
imp 1157 1162
all 1163
* 178 178
spec 135 374 529
spec 1164 1165 1166
spec 1150 122 1167
mp 1132 1168 529
= 1124 345
imp 1170 89
all 1171
imp 1172 89
= 1140 450
imp 1174 89
all 1175
imp 1176 89
= 451 5
imp 1178 89
all 1179
imp 1180 89
imp 1181 1144
imp 1177 1182
* 1133 1133
+ 1184 1
= 1185 17
imp 1186 89
all 1187
imp 1188 89
= 1185 5
imp 1190 89
all 1191
imp 1192 89
imp 118 1193
imp 1189 1194
all 1195
* 1 1
spec 135 1165 529
spec 1196 1197 1198
spec 1183 122 1199
= 415 17
imp 1201 89
all 1202
imp 1203 89
= 415 5
imp 1205 89
all 1206
imp 1207 89
= 1140 69
imp 1209 89
all 1210
imp 1211 89
imp 1208 1212
imp 1204 1213
= 1134 122
imp 1215 89
all 1216
imp 1217 89
* 1133 17
+ 1219 1
= 1220 158
imp 1221 89
all 1222
imp 1223 89
imp 118 1224
imp 1218 1225
all 1226
= 1153 122
imp 1228 89
all 1229
imp 1230 89
* 1152 17
+ 1232 1
= 1233 158
imp 1234 89
all 1235
imp 1236 89
imp 118 1237
imp 1231 1238
all 1239
all 1240
spec 167 178 529
spec 1241 1 1242
spec 1227 178 1243
spec 1214 1 1244
imp 131 1208
imp 419 1246
= 1134 17
imp 1248 89
all 1249
imp 1250 89
imp 118 1148
imp 1251 1252
all 1253
spec 135 178 529
spec 1254 5 1255
spec 1247 1 1256
mp 637 1257 529
= 354 536
imp 1259 89
all 1260
imp 1261 89
= 1134 348
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1262 1267
imp 1268 89
imp 1269 131
spec 1270 1 529
mp 1082 1271 529
mp 118 1258 1272
mp 641 1245 1273
mp 641 1274 1273
mp 1173 1200 1275
mp 1075 529 529
intro 1277
intro 1278
mp 1081 529 1279
intro 1280
dne 1281
mp 1075 1276 1282
mp 1128 1169 1283
mp 1121 1122 1284
mp 89 529 1285
intro 1286
gen 1287
mp 1116 1117 1288
intro 1289
dne 1290
intro 1291
mp 341 1114 1292
mp 214 1110 1293
mp 490 1294 529
intro 1295
intro 1296
intro 1297
gen 1298
mp 1087 1102 1299
intro 1300
mp 1090 1101 1301
intro 1302
intro 1303
intro 1304
gen 1305
gen 1306
mp 506 1071 1307
intro 1308
mp 246 529 741
intro 1310
dne 1311
mp 234 529 1312
imp 467 89
all 1314
spec 396 5 529
= 230 122
imp 1317 89
all 1318
imp 1319 89
= 1 122
imp 240 1321
imp 535 1322
all 1323
imp 1324 89
imp 1320 1325
imp 1326 89
imp 641 248
imp 1320 1328
imp 318 1329
spec 412 5 529
spec 1330 17 1331
mp 553 1332 529
mp 408 1333 529
= 460 178
imp 1335 89
all 1336
imp 1337 89
imp 196 641
imp 1338 1339
imp 118 1208
imp 1204 1341
all 1342
spec 135 6 529
spec 1343 203 1344
spec 1340 17 1345
imp 131 835
spec 185 5 529
spec 1347 1 1348
imp 1082 131
spec 1350 1 529
mp 467 1351 529
mp 118 1349 1352
mp 183 1346 1353
imp 1082 812
spec 448 17 529
mp 1320 529 529
intro 1357
intro 1358
mp 1326 529 1359
intro 1360
dne 1361
mp 1320 1356 1362
spec 1355 1 1363
mp 467 1364 529
mp 694 1354 1365
mp 822 1334 1366
mp 1327 1367 529
mp 89 529 1368
intro 1369
gen 1370
mp 1315 1316 1371
intro 1372
dne 1373
intro 1374
intro 1375
intro 1376
gen 1377
mp 477 1313 1378
intro 1379
intro 1380
mp 481 529 1381
mp 234 657 529
mp 248 1383 529
imp 1269 118
all 1385
imp 1386 541
imp 234 1387
spec 1388 1 529
= 17 0
imp 1390 89
spec 276 1 529
spec 275 17 1392
= 64 17
spec 488 5 529
* 5 17
= 1396 1
= 1 69
* 1 17
= 70 1399
spec 66 5 529
spec 1400 1 1401
refl 59
law 1403
subst 1398 59 64 1402 1404
subst 1397 59 17 529 1405
mp 1394 1395 1406
intro 1407
mp 490 1393 1408
= 0 17
= 278 122
imp 1411 89
all 1412
imp 1413 89
imp 282 665
spec 199 0 529
spec 1415 17 1416
= 278 229
imp 1418 89
all 1419
imp 1420 89
imp 234 282
imp 1421 1422
imp 118 282
imp 423 1424
all 1425
spec 135 51 529
spec 1426 229 1427
spec 1423 17 1428
spec 112 51 529
mp 1421 1429 1430
mp 1320 1431 529
mp 1414 1417 1432
refl 17
law 1434
subst 1321 17 0 529 1435
mp 1410 1433 1436
intro 1437
mp 1391 1409 1438
mp 201 1439 673
intro 1440
mp 665 670 1441
mp 282 663 1442
= 5 17
= 17 1
imp 1445 89
imp 641 1446
spec 199 5 529
spec 1447 17 1448
mp 822 1449 529
= 70 17
spec 53 5 529
subst 1451 51 1 704 1452
subst 1398 59 5 1453 1404
subst 1445 59 17 529 1454
mp 1444 1450 1455
intro 1456
mp 239 1457 680
intro 1458
mp 659 1443 1459
mp 234 1389 1460
= 451 137
imp 1462 89
all 1463
imp 1464 89
* 122 122
+ 1466 1
= 1467 536
imp 1468 89
all 1469
imp 1470 89
imp 1471 1270
= 451 1151
imp 1473 89
all 1474
imp 1475 89
= 354 1151
imp 1477 89
all 1478
imp 1479 89
= 1153 348
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1480 1485
imp 1486 89
imp 1487 118
imp 1476 1488
all 1489
spec 471 122 529
spec 1490 5 1491
spec 1472 1 1492
* 122 17
+ 1494 1
= 1495 137
imp 1496 89
all 1497
imp 1498 89
= 451 1494
imp 1500 89
all 1501
imp 1502 89
* 137 122
= 1467 1504
imp 1505 89
all 1506
imp 1507 89
+ 1504 1
= 1509 5
imp 1510 89
all 1511
imp 1512 89
= 1467 5
imp 1514 89
all 1515
imp 1516 89
imp 1513 1517
imp 1508 1518
* 137 137
+ 1520 1
= 1521 17
imp 1522 89
all 1523
imp 1524 89
= 1521 5
imp 1526 89
all 1527
imp 1528 89
imp 118 1529
imp 1525 1530
all 1531
spec 135 345 529
spec 1532 69 1533
spec 1519 122 1534
= 25 17
imp 1536 89
all 1537
imp 1538 89
= 123 137
imp 1540 89
all 1541
imp 1542 89
* 137 5
= 1467 1544
imp 1545 89
all 1546
imp 1547 89
imp 131 1548
imp 1543 1549
= 138 536
imp 1551 89
all 1552
imp 1553 89
* 536 5
= 157 1555
imp 1556 89
all 1557
imp 1558 89
imp 118 1559
imp 1554 1560
all 1561
+ 536 1
= 1563 122
imp 1564 89
all 1565
imp 1566 89
* 536 17
+ 1568 1
= 1569 158
imp 1570 89
all 1571
imp 1572 89
imp 118 1573
imp 1567 1574
all 1575
all 1576
spec 167 5 529
spec 1577 17 1578
spec 1562 5 1579
spec 1550 5 1580
imp 127 89
= 138 5
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
= 8 137
imp 1588 89
all 1589
imp 1590 89
imp 1587 1591
spec 216 17 529
spec 1592 5 1593
mp 1582 1594 529
mp 818 1581 1595
spec 102 5 529
mp 1539 1596 1597
mp 1503 1535 1598
= 69 122
= 1494 1
imp 1601 1513
spec 120 69 529
spec 1602 122 1603
mp 1600 1604 529
mp 1499 1599 1605
mp 1465 1493 1606
mp 1082 1607 529
intro 1608
gen 1609
mp 1084 1461 1610
mp 490 1611 1408
mp 89 529 1612
intro 1613
all 1350
spec 1388 5 529
mp 408 1616 529
= 1467 137
imp 1618 89
all 1619
imp 1620 89
= 1521 536
imp 1622 89
all 1623
imp 1624 89
imp 1269 1586
imp 1625 1626
spec 1490 17 1491
spec 1627 1 1628
= 1467 1494
imp 1630 89
all 1631
imp 1632 89
= 1521 1504
imp 1634 89
all 1635
imp 1636 89
imp 1513 1529
imp 1637 1638
* 536 536
+ 1640 1
= 1641 17
imp 1642 89
all 1643
imp 1644 89
= 1641 5
imp 1646 89
all 1647
imp 1648 89
imp 118 1649
imp 1645 1650
all 1651
spec 135 450 529
spec 1652 69 1653
spec 1639 122 1654
= 123 122
imp 1656 89
all 1657
imp 1658 89
= 138 137
imp 1660 89
all 1661
imp 1662 89
= 1521 1544
imp 1664 89
all 1665
imp 1666 89
imp 1586 1667
imp 1663 1668
= 1563 536
imp 1670 89
all 1671
imp 1672 89
= 1569 1555
imp 1674 89
all 1675
imp 1676 89
imp 118 1677
imp 1673 1678
all 1679
+ 1151 1
= 1681 122
imp 1682 89
all 1683
imp 1684 89
* 1151 17
+ 1686 1
= 1687 158
imp 1688 89
all 1689
imp 1690 89
imp 118 1691
imp 1685 1692
all 1693
all 1694
spec 167 17 529
spec 1695 17 1696
spec 1680 17 1697
spec 1669 5 1698
spec 102 17 529
mp 1659 1699 1700
mp 127 1701 529
mp 1633 1655 1702
mp 1499 1703 1605
mp 1621 1629 1704
mp 1082 1705 529
intro 1706
gen 1707
mp 1615 1617 1708
mp 553 1709 529
mp 89 529 1710
intro 1711
mp 210 1614 1712
intro 1713
dne 1714
mp 89 529 1715
intro 1716
gen 1717
mp 237 529 1718
intro 1719
dne 1720
intro 1721
mp 297 1722 736
intro 1723
mp 234 1724 744
intro 1725
mp 300 1726 752
intro 1727
mp 238 1728 757
intro 1729
mp 303 1730 529
mp 89 529 1731
intro 1732
gen 1733
mp 305 1384 1734
intro 1735
dne 1736
intro 1737
dne 1738
intro 1739
mp 477 529 529
intro 1741
intro 1742
mp 479 529 1743
intro 1744
dne 1745
mp 477 1740 1746
intro 1747
mp 479 529 741
intro 1749
dne 1750
mp 234 1748 1751
intro 1752
mp 480 1753 529
intro 1754
mp 482 1382 1755
intro 1756
gen 1757
mp 486 1309 1758
intro 1759
spec 343 1 529
spec 342 5 1761
= 460 122
imp 1763 89
all 1764
imp 1765 89
spec 191 17 529
+ 348 1
= 1768 122
imp 1769 89
all 1770
imp 1771 89
= 415 1165
imp 1773 89
all 1774
imp 1775 89
+ 1165 1
= 1777 5
imp 1778 89
all 1779
imp 1780 89
imp 1781 1208
imp 1776 1782
* 203 203
spec 1254 1784 1255
spec 1783 17 1785
mp 464 529 529
intro 1787
intro 1788
mp 466 529 1789
intro 1790
dne 1791
mp 464 1786 1792
= 1768 450
imp 1794 89
all 1795
imp 1796 89
= 1777 1466
imp 1798 89
all 1799
imp 1800 89
imp 1517 1781
imp 1801 1802
= 1124 17
imp 1804 89
all 1805
imp 1806 89
= 1124 5
imp 1808 89
all 1809
imp 1810 89
imp 118 1811
imp 1807 1812
all 1813
spec 135 1784 529
spec 1814 345 1815
spec 1803 17 1816
= 1777 158
imp 1818 89
all 1819
imp 1820 89
imp 196 1821
imp 822 1822
= 460 137
imp 1824 89
all 1825
imp 1826 89
* 374 17
+ 1828 1
= 1829 1544
imp 1830 89
all 1831
imp 1832 89
imp 118 1833
imp 1827 1834
all 1835
* 414 17
+ 1837 1
= 1838 158
imp 1839 89
all 1840
imp 1841 89
imp 118 1842
imp 419 1843
all 1844
all 1845
spec 167 203 529
spec 1846 5 1847
spec 1836 203 1848
spec 1823 5 1849
mp 297 1850 529
mp 297 1851 529
mp 1797 1817 1852
mp 455 1853 529
mp 1772 1793 1854
mp 1766 1767 1855
intro 1856
mp 298 1762 1857
intro 1858
intro 1859
gen 1860
gen 1861
gen 1862
mp 472 1760 1863
intro 1864
imp 467 694
imp 1320 1866
spec 445 5 529
spec 1867 1 1868
mp 408 1869 529
mp 373 1870 529
intro 1871
gen 1872
intro 1873
gen 1874
mp 449 1865 1875
intro 1876
imp 131 89
imp 1878 694
spec 339 5 529
spec 1879 1 1880
= 179 17
imp 1882 89
all 1883
imp 1884 89
spec 191 5 529
= 451 17
imp 1887 89
all 1888
imp 1889 89
= 179 450
imp 1891 89
all 1892
imp 1893 89
= 460 1466
imp 1895 89
all 1896
imp 1897 89
imp 1517 641
imp 1898 1899
spec 1343 345 1344
spec 1900 5 1901
spec 441 5 529
mp 408 1903 529
mp 1894 1902 1904
= 451 345
imp 1906 89
all 1907
imp 1908 89
= 1467 450
imp 1910 89
all 1911
imp 1912 89
imp 1181 1517
imp 1913 1914
spec 1532 1197 1533
spec 1915 5 1916
= 1467 69
imp 1918 89
all 1919
imp 1920 89
imp 131 1921
imp 127 1922
spec 1577 1 1578
spec 165 5 1924
spec 1923 1 1925
mp 118 1926 529
mp 118 1927 529
mp 1909 1917 1928
mp 366 529 529
intro 1930
intro 1931
mp 372 529 1932
intro 1933
dne 1934
mp 366 1929 1935
mp 1890 1905 1936
mp 1885 1886 1937
intro 1938
mp 210 1881 1939
intro 1940
intro 1941
gen 1942
gen 1943
mp 446 1877 1944
intro 1945
s 963
+ 1947 1
= 1948 345
imp 1949 89
all 1950
imp 1951 89
= 7 1947
imp 1953 89
all 1954
imp 1955 89
* 51 17
s 1957
= 179 1958
imp 1959 89
all 1960
imp 1961 89
+ 1958 1
= 1963 5
imp 1964 89
all 1965
imp 1966 89
imp 1967 196
imp 1962 1968
s 55
spec 644 1970 645
spec 1969 1197 1971
= 203 1970
= 6 1
imp 1974 196
spec 120 203 529
spec 1975 1970 1976
= 1 1947
= 1947 1
spec 15 1 529
spec 14 51 1980
+ 5 51
= 1 1982
= 1982 1
s 907
+ 5 0
s 1986
= 1987 203
add0 1
law 1989
refl 1985
law 1991
subst 1988 907 1 1990 1992
addS 1 0
law 1994
subst 1984 1985 203 1993 1995
refl 1020
law 1997
subst 1983 1020 203 1996 1998
= 1947 203
spec 56 1 529
refl 1970
law 2002
subst 2000 55 1 2001 2003
subst 1979 203 1020 1999 2004
subst 1979 1020 278 1981 2005
subst 1978 1970 278 2006 2003
subst 1974 1020 278 1981 1999
subst 1974 278 1970 2007 2008
mp 1973 1977 2009
mp 1956 1972 2010
= 1963 450
imp 2012 89
all 2013
imp 2014 89
imp 1181 1967
imp 2015 2016
* 51 122
s 2018
+ 2019 1
= 2020 17
imp 2021 89
all 2022
imp 2023 89
= 2020 5
imp 2025 89
all 2026
imp 2027 89
imp 118 2028
imp 2024 2029
all 2030
spec 135 1970 529
spec 2031 1197 2032
spec 2017 1197 2033
= 1963 69
imp 2035 89
all 2036
imp 2037 89
imp 118 2038
imp 423 2039
imp 408 2040
= 1963 158
imp 2042 89
all 2043
imp 2044 89
imp 118 2045
imp 423 2046
imp 1320 2047
all 2048
all 2049
spec 435 51 529
spec 2050 1 2051
spec 2049 1 2052
spec 2041 1 2053
mp 234 2054 529
spec 1423 1 1428
mp 1421 2056 1430
mp 234 2057 529
mp 282 2055 2058
spec 102 1 529
mp 102 2059 2060
mp 1952 2034 2061
= 1197 1197
= 345 1
imp 2064 1181
spec 120 1197 529
spec 2065 1197 2066
refl 1197
law 2068
mp 2063 2067 2069
mp 358 2062 2070
mp 1952 2011 2071
intro 2072
gen 2073
mp 442 1946 2074
intro 2075
= 425 1837
imp 2077 89
all 2078
imp 2079 89
* 536 122
s 2081
+ 2082 1
* 1133 122
= 2083 2084
imp 2085 89
all 2086
imp 2087 89
+ 2084 1
= 2089 5
imp 2090 89
all 2091
imp 2092 89
= 2083 5
imp 2094 89
all 2095
imp 2096 89
imp 2093 2097
imp 2088 2098
* 1151 137
s 2100
+ 2101 1
= 2102 17
imp 2103 89
all 2104
imp 2105 89
= 2102 5
imp 2107 89
all 2108
imp 2109 89
imp 118 2110
imp 2106 2111
all 2112
* 374 5
s 158
spec 135 2115 529
spec 2113 2114 2116
spec 2099 70 2117
+ 156 51
+ 2119 1
= 2120 1837
imp 2121 89
all 2122
imp 2123 89
= 425 2119
imp 2125 89
all 2126
imp 2127 89
+ 2081 51
= 2083 2129
imp 2130 89
all 2131
imp 2132 89
+ 2129 1
= 2134 5
imp 2135 89
all 2136
imp 2137 89
imp 2138 2097
imp 2133 2139
+ 158 51
spec 2113 2141 2116
spec 2140 2114 2142
= 2115 2141
= 424 1
imp 2145 2097
spec 120 2115 529
spec 2146 2141 2147
* 5 122
+ 51 2149
= 1 2119
= 2119 1
+ 2149 51
* 17 137
+ 2154 1
+ 1 2154
= 2155 2156
spec 15 2149 529
spec 2157 51 2158
= 2119 1020
* 137 1
* 1 137
= 2161 2162
spec 66 122 529
spec 2163 5 2164
refl 2141
law 2166
subst 2160 158 2149 2165 2167
subst 2152 2153 2150 2159 2168
subst 2151 2141 2150 2169 2167
s 2149
+ 2154 51
= 1 2172
= 2172 1
+ 2149 0
s 2175
+ 2154 0
s 2177
= 2178 203
add0 2149
law 2180
refl 2176
law 2182
subst 2179 2175 2149 2181 2183
addS 2149 0
law 2185
subst 2174 2176 2171 2184 2186
refl 2153
law 2188
subst 2173 2153 2171 2187 2189
= 424 203
refl 2115
law 2192
subst 2191 158 2149 2165 2193
subst 2145 2171 2153 2190 2194
subst 2145 2153 2150 2159 2195
subst 2145 2150 2141 2170 2196
mp 2144 2148 2197
mp 2128 2143 2198
+ 156 17
+ 2200 1
= 2201 1837
imp 2202 89
all 2203
imp 2204 89
= 2120 2200
imp 2206 89
all 2207
imp 2208 89
+ 2081 122
= 2134 2210
imp 2211 89
all 2212
imp 2213 89
+ 2210 1
= 2215 5
imp 2216 89
all 2217
imp 2218 89
imp 2219 2138
imp 2214 2220
+ 2100 51
+ 2222 1
= 2223 17
imp 2224 89
all 2225
imp 2226 89
= 2223 5
imp 2228 89
all 2229
imp 2230 89
imp 118 2231
imp 2227 2232
all 2233
+ 158 5
spec 135 2141 529
spec 2234 2235 2236
spec 2221 2114 2237
= 157 156
imp 2239 89
all 2240
imp 2241 89
+ 2081 1
= 2243 2081
imp 2244 89
all 2245
imp 2246 89
+ 2081 5
= 2134 2248
imp 2249 89
all 2250
imp 2251 89
imp 282 2252
imp 2247 2253
+ 2100 1
= 2255 2100
imp 2256 89
all 2257
imp 2258 89
+ 2100 17
+ 2260 1
+ 2100 5
= 2261 2262
imp 2263 89
all 2264
imp 2265 89
imp 118 2266
imp 2259 2267
all 2268
v n7
* 2270 536
+ 2271 1
= 2272 122
imp 2273 89
all 2274
imp 2275 89
+ 2271 17
+ 2277 1
= 2278 145
imp 2279 89
all 2280
imp 2281 89
imp 118 2282
imp 2276 2283
all 2284
all 2285
spec 154 158 529
spec 2286 158 2287
spec 2269 51 2288
spec 2254 5 2289
spec 102 158 529
mp 2242 2290 2291
mp 423 2292 529
mp 2209 2238 2293
= 2235 2114
= 2200 1
imp 2296 2219
spec 120 2235 529
spec 2297 2114 2298
+ 5 2149
= 1 1837
= 1837 1
+ 51 122
* 2303 5
+ 51 137
* 2305 17
= 2306 1
+ 963 158
+ 1957 156
= 2309 1
+ 5 158
+ 17 156
= 2312 25
refl 2311
law 2314
subst 2313 158 2149 2165 2315
+ 1 156
= 2309 2317
spec 56 5 529
refl 2308
law 2320
subst 2318 963 5 2319 2321
subst 2310 2311 2300 2316 2322
* 2305 1
+ 55 2161
= 2324 2325
spec 986 122 987
spec 2326 5 2327
subst 2307 2308 2300 2323 2328
= 1837 1399
= 414 1
+ 122 51
+ 1 137
= 138 2333
spec 15 122 529
spec 2334 51 2335
+ 137 51
= 1 2337
= 2337 1
+ 122 0
s 2340
+ 137 0
s 2342
= 2343 203
add0 122
law 2345
refl 2341
law 2347
subst 2344 2340 122 2346 2348
addS 122 0
law 2350
subst 2339 2341 374 2349 2351
refl 2332
law 2353
subst 2338 2332 374 2352 2354
subst 2331 2332 2303 2336 2355
refl 2114
law 2357
subst 2330 374 2303 2356 2358
subst 2302 2304 2300 2329 2359
subst 2301 2114 2300 2360 2358
+ 2149 5
spec 2157 5 2158
= 2200 42
refl 2235
law 2365
subst 2364 158 2149 2165 2366
subst 2296 2362 2300 2363 2367
subst 2296 2300 2114 2361 2368
mp 2295 2299 2369
mp 2205 2294 2370
mp 2124 2199 2371
mp 2080 2118 2372
= 1134 137
imp 2374 89
all 2375
imp 2376 89
= 2089 1544
imp 2378 89
all 2379
imp 2380 89
imp 131 2381
imp 2377 2382
= 1153 536
imp 2384 89
all 2385
imp 2386 89
= 1233 1555
imp 2388 89
all 2389
imp 2390 89
imp 118 2391
imp 2387 2392
all 2393
s 2270
+ 2395 1
= 2396 122
imp 2397 89
all 2398
imp 2399 89
* 2395 17
+ 2401 1
= 2402 158
imp 2403 89
all 2404
imp 2405 89
imp 118 2406
imp 2400 2407
all 2408
all 2409
spec 167 374 529
spec 2410 17 2411
spec 2394 5 2412
spec 2383 1 2413
mp 419 2414 529
mp 118 2415 529
mp 1842 2373 2416
intro 2417
intro 2418
intro 2419
gen 2420
gen 2421
gen 2422
gen 2423
mp 436 2076 2424
intro 2425
= 17 51
imp 2427 89
imp 1446 248
imp 2428 2429
imp 318 2430
spec 403 5 529
spec 2431 1 2432
mp 271 2433 529
= 51 5
spec 698 5 699
mp 408 2436 529
refl 5
law 2438
subst 495 5 51 529 2439
mp 2435 2437 2440
intro 2441
mp 399 2434 2442
spec 1447 1 1448
mp 196 2444 529
mp 197 2443 2445
intro 2446
intro 2447
intro 2448
gen 2449
gen 2450
mp 413 2426 2451
intro 2452
mp 244 529 529
intro 2454
intro 2455
mp 246 529 2456
intro 2457
dne 2458
spec 243 5 2459
mp 271 2460 529
mp 399 2461 529
mp 114 529 2462
intro 2463
intro 2464
intro 2465
intro 2466
gen 2467
gen 2468
mp 404 2453 2469
intro 2470
= 354 178
imp 2472 89
all 2473
imp 2474 89
s 178
+ 2476 1
= 2477 348
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 396 2487
all 2488
= 354 0
imp 2490 89
all 2491
imp 2492 89
= 278 348
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2493 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
ind 396
spec 2501 0 529
mp 337 2505 529
intro 2506
mp 2503 2504 2507
= 354 414
imp 2509 89
all 2510
imp 2511 89
s 414
+ 2513 1
= 2514 348
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 467 2524
spec 392 5 529
spec 2525 1 2526
mp 373 2527 529
mp 390 529 2528
intro 2529
gen 2530
mp 395 529 2531
intro 2532
dne 2533
intro 2534
gen 2535
mp 2489 2508 2536
mp 397 2471 2537
intro 2538
= 1768 178
imp 2540 89
all 2541
imp 2542 89
s 6
* 2544 2544
= 2477 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
spec 388 203 529
* 2476 2476
= 7 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 1781 2559
imp 2560 89
= 8 1165
imp 2562 89
all 2563
imp 2564 89
= 348 1
imp 2565 2566
imp 1781 2567
spec 224 1784 529
spec 2568 6 2569
= 380 5
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
= 8 374
imp 2576 89
all 2577
imp 2578 89
imp 2575 2579
spec 343 6 529
spec 2580 1784 2581
mp 2482 2582 529
mp 2543 2570 2583
mp 370 529 529
intro 2585
intro 2586
mp 372 529 2587
intro 2588
dne 2589
mp 370 2584 2590
spec 361 203 529
subst 2561 1784 6 2591 2592
mp 2552 2553 2593
intro 2594
mp 390 529 2595
intro 2596
spec 388 1 529
= 25 178
imp 2599 89
all 2600
imp 2601 89
imp 131 1181
imp 455 2603
= 1467 17
imp 2605 89
all 2606
imp 2607 89
imp 118 1517
imp 2608 2609
all 2610
spec 135 1197 529
spec 2611 5 2612
spec 2604 6 2613
mp 366 2614 1935
spec 112 5 529
mp 2602 2615 2616
mp 2475 529 2617
mp 2481 2618 529
intro 2619
mp 2484 2598 2620
intro 2621
mp 390 529 2622
intro 2623
mp 2482 2597 2624
intro 2625
dne 2626
intro 2627
gen 2628
gen 2629
mp 393 2539 2630
intro 2631
spec 102 1197 529
mp 358 529 2633
spec 352 1 529
mp 352 2634 2635
intro 2636
gen 2637
mp 362 2632 2638
intro 2639
s 1197
+ 1 1
+ 2641 2642
= 2643 1784
spec 350 2642 529
+ 5 5
+ 346 2646
= 2647 1
+ 1 1197
+ 1 2649
+ 51 2650
= 1 348
* 278 278
* 931 931
= 2654 1
+ 278 2649
spec 935 1 936
spec 934 2649 2657
* 1 278
+ 959 2659
* 51 931
* 5 931
+ 2661 2662
= 2663 1
+ 278 2659
+ 931 2662
= 2666 932
= 2662 1
+ 52 1197
* 5 51
+ 2670 345
+ 1 345
= 2671 2672
spec 53 1 529
refl 2669
law 2675
subst 2673 52 1 2674 2676
* 5 278
+ 2670 59
= 2678 2679
spec 74 1 529
spec 73 51 2681
spec 2680 1 2682
subst 2668 2669 2649 2677 2683
refl 2665
law 2685
subst 2667 2659 2649 2684 2686
+ 1 2662
= 2663 2688
= 2661 1
+ 330 963
= 2691 1
+ 51 55
+ 51 963
= 2694 278
refl 2693
law 2696
subst 2695 55 1 2001 2697
+ 1 963
= 2691 2699
refl 960
law 2701
subst 2700 330 51 949 2702
subst 2692 2693 278 2698 2703
spec 961 1 968
subst 2690 960 278 2704 2705
refl 2660
law 2707
subst 2689 959 278 2706 2708
subst 2664 2665 2656 2687 2709
spec 986 1 987
spec 985 278 2711
subst 2655 2660 2656 2710 2712
subst 2655 2656 2651 2658 2713
* 278 203
* 931 6
= 2716 983
refl 2715
law 2718
subst 2717 203 278 2008 2719
* 1 6
= 348 2721
refl 1784
law 2723
subst 2722 203 278 2008 2724
subst 2566 2715 2653 2720 2725
subst 2566 2653 2651 2714 2726
subst 2652 1784 2651 2727 2724
+ 51 1197
+ 2729 2642
+ 51 345
+ 2731 2646
= 2732 1
+ 1197 2642
+ 51 2734
+ 345 2646
+ 51 2736
= 2737 278
= 2736 1
+ 1197 1
+ 1 2740
+ 345 5
+ 5 2742
= 2743 8
= 354 2672
spec 15 1197 529
spec 2745 1 2746
refl 2741
law 2748
subst 2744 2740 2649 2747 2749
+ 345 8
+ 5 354
= 2751 2752
+ 450 8
+ 5 451
= 2754 2755
all 2756
spec 34 1197 529
spec 2757 1 2758
spec 2753 1 2759
subst 2739 2741 2650 2750 2760
refl 2735
law 2762
subst 2738 2734 2650 2761 2763
+ 2731 1
+ 51 354
= 2765 2766
spec 935 1197 936
spec 2767 2642 2768
subst 2733 2735 2651 2764 2769
+ 1 2646
= 2647 2771
= 346 1
+ 1197 51
spec 2745 51 2746
+ 345 51
= 1 2776
= 2776 1
+ 1197 0
s 2779
+ 345 0
s 2781
= 2782 203
add0 1197
law 2784
refl 2780
law 2786
subst 2783 2779 1197 2785 2787
addS 1197 0
law 2789
subst 2778 2780 2641 2788 2790
refl 2774
law 2792
subst 2777 2774 2641 2791 2793
subst 2773 2774 2729 2775 2794
refl 2643
law 2796
subst 2772 2641 2729 2795 2797
subst 2648 2730 2651 2770 2798
subst 2648 2651 1784 2728 2799
mp 2644 2645 2800
intro 2801
gen 2802
mp 353 2640 2803
intro 2804
imp 214 89
spec 339 1 529
spec 338 5 2807
mp 2806 2808 529
mp 196 529 2809
intro 2810
dne 2811
intro 2812
gen 2813
gen 2814
mp 344 2805 2815
intro 2816
spec 220 1 529
spec 219 5 2818
imp 1878 1106
spec 216 5 529
spec 2820 1 2821
mp 210 2822 529
mp 214 2819 2823
imp 1445 131
spec 120 5 529
spec 2825 1 2826
subst 241 1 5 529 703
mp 114 2827 2828
mp 118 529 2829
intro 2830
mp 249 2824 2831
intro 2832
gen 2833
gen 2834
mp 340 2817 2835
intro 2836
+ 324 0
= 2838 0
spec 327 0 529
= 2838 1
+ 0 0
add0 0
law 2843
= 2838 907
mul0 0
law 2846
refl 2838
law 2848
subst 2845 324 0 2847 2849
subst 2841 2842 0 2844 2850
mp 2839 2840 2851
intro 2852
mp 329 529 2853
= 887 330
spec 332 0 529
= 887 1
= 1 330
refl 330
law 2859
subst 2858 330 51 949 2860
subst 2857 51 330 2861 891
mp 2855 2856 2862
intro 2863
mp 334 2854 2864
intro 2865
mp 337 2837 2866
intro 2867
= 2161 17
imp 2869 89
all 2870
imp 2871 89
* 536 1
= 2873 122
imp 2874 89
all 2875
imp 2876 89
* 137 59
= 2878 17
spec 2875 59 529
* 536 69
= 2881 1
* 1544 1
* 1568 5
= 2884 1
= 2884 64
refl 2883
law 2887
subst 2886 1544 122 529 2888
subst 2885 310 17 529 2889
= 1 2884
* 1568 1
* 536 70
= 2892 2893
* 1151 5
* 2895 1
* 1151 59
= 2896 2897
all 2898
spec 86 137 529
spec 2899 5 2900
spec 2894 1 2901
subst 2891 2883 2878 2902 2888
subst 2882 2883 17 2890 2903
mp 2879 2880 2904
intro 2905
mp 2877 529 2906
intro 2907
gen 2908
mp 313 529 2909
intro 2910
dne 2911
mp 2872 529 2912
intro 2913
gen 2914
mp 313 529 2915
intro 2916
dne 2917
intro 2918
intro 2919
gen 2920
gen 2921
gen 2922
mp 323 2868 2923
intro 2924
spec 260 1 529
mp 234 2926 529
mp 248 2927 529
imp 694 89
imp 234 2929
imp 2930 89
imp 2931 89
imp 490 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
spec 2935 1 529
spec 275 5 1392
mp 238 2939 529
= 0 5
spec 1415 5 1416
spec 1423 5 1428
mp 1421 2943 1430
mp 408 2944 529
mp 423 2942 2945
subst 495 5 0 529 2439
mp 2941 2946 2947
intro 2948
mp 273 2940 2949
mp 201 2950 673
intro 2951
mp 665 670 2952
mp 282 663 2953
mp 659 2954 682
mp 234 529 2955
spec 292 1 529
spec 291 5 2957
mp 238 2958 529
mp 273 2959 2949
mp 214 2819 2960
mp 249 2961 529
mp 297 2956 2962
intro 2963
mp 300 567 2964
intro 2965
mp 303 2938 2966
intro 2967
intro 2968
mp 249 529 529
intro 2970
intro 2971
mp 251 529 2972
intro 2973
dne 2974
mp 249 2969 2975
intro 2976
mp 240 529 529
intro 2978
intro 2979
mp 251 529 2980
intro 2981
dne 2982
mp 240 2977 2983
intro 2984
mp 252 529 529
intro 2986
intro 2987
mp 254 529 2988
intro 2989
dne 2990
mp 252 2985 2991
intro 2992
mp 254 529 569
intro 2994
dne 2995
mp 238 2993 2996
intro 2997
mp 255 2998 529
mp 2937 529 2999
intro 3000
gen 3001
mp 257 2928 3002
intro 3003
dne 3004
intro 3005
intro 3006
gen 3007
mp 309 2925 3008
intro 3009
+ 158 1
= 3011 17
imp 3012 89
all 3013
imp 3014 89
= 123 158
imp 3016 89
all 3017
imp 3018 89
= 138 156
imp 3020 89
all 3021
imp 3022 89
= 157 5
imp 3024 89
all 3025
imp 3026 89
imp 3027 1586
imp 3023 3028
= 1563 17
imp 3030 89
all 3031
imp 3032 89
= 1563 5
imp 3034 89
all 3035
imp 3036 89
imp 118 3037
imp 3033 3038
all 3039
spec 135 17 529
spec 3040 70 3041
spec 3029 5 3042
= 138 1544
imp 3044 89
all 3045
imp 3046 89
imp 282 3047
spec 288 17 529
spec 3048 1 3049
mp 282 3050 676
mp 3019 3043 3051
= 158 1
imp 3053 3027
spec 120 70 529
spec 3054 5 3055
mp 268 3056 529
mp 3015 3052 3057
intro 3058
* 17 0
mul0 17
law 3061
= 158 310
refl 70
law 3064
subst 3063 1 0 529 3065
subst 3053 3060 0 3062 3066
= 1 158
subst 3068 70 5 529 3065
subst 1445 70 0 3067 3069
mp 272 529 3070
intro 3071
mp 202 3059 3072
mp 127 529 3073
intro 3074
gen 3075
mp 270 529 3076
intro 3077
dne 3078
intro 3079
intro 3080
gen 3081
gen 3082
mp 293 3010 3083
intro 3084
* 17 51
+ 3086 1
= 3087 69
imp 3088 89
all 3089
imp 3090 89
= 25 3086
imp 3092 89
all 3093
imp 3094 89
* 122 51
= 123 3096
imp 3097 89
all 3098
imp 3099 89
+ 3096 1
= 3101 5
imp 3102 89
all 3103
imp 3104 89
imp 3105 131
imp 3100 3106
= 138 17
imp 3108 89
all 3109
imp 3110 89
imp 118 1586
imp 3111 3112
all 3113
spec 135 5 529
spec 3114 2670 3115
spec 3107 59 3116
= 5 2670
spec 2825 2670 2826
= 1 3086
refl 2670
law 3121
subst 3120 2670 5 1452 3122
mp 3118 3119 3123
mp 3095 3117 3124
= 3101 158
imp 3126 89
all 3127
imp 3128 89
imp 282 3129
imp 1659 3130
= 157 1544
imp 3132 89
all 3133
imp 3134 89
imp 118 3135
imp 1663 3136
all 3137
spec 1577 5 1578
spec 3138 51 3139
spec 3131 1 3140
mp 1539 3141 1597
mp 282 3142 529
mp 3091 3125 3143
intro 3144
gen 3145
gen 3146
mp 289 3085 3147
intro 3148
spec 266 1 529
subst 238 5 0 529 529
mp 265 3150 3151
mp 201 529 3152
intro 3153
intro 3154
intro 3155
gen 3156
gen 3157
mp 277 3149 3158
intro 3159
spec 49 1 529
* 0 5
= 1 3162
refl 48
law 3164
subst 3163 48 5 529 3165
subst 1445 48 0 3161 3166
mp 272 529 3167
intro 3168
gen 3169
mp 264 529 3170
intro 3171
dne 3172
intro 3173
gen 3174
mp 267 3160 3175
intro 3176
imp 495 89
imp 3178 89
imp 240 3179
imp 3180 89
imp 3181 89
imp 490 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
spec 3185 1 529
mp 249 2978 529
intro 3189
mp 252 567 3190
intro 3191
mp 255 3188 3192
intro 3193
mp 3187 529 3194
intro 3195
dne 3196
intro 3197
intro 3198
gen 3199
mp 244 739 3200
intro 3201
mp 247 529 3202
intro 3203
dne 3204
intro 3205
intro 3206
gen 3207
mp 261 3177 3208
intro 3209
+ 17 51
+ 3211 1
= 3212 1982
imp 3213 89
all 3214
imp 3215 89
+ 137 5
+ 3217 1
= 3218 18
imp 3219 89
all 3220
imp 3221 89
imp 3222 3111
all 3223
spec 176 5 529
spec 3224 1 3225
spec 174 51 3226
= 179 1982
imp 3228 89
all 3229
imp 3230 89
= 3212 178
imp 3232 89
all 3233
imp 3234 89
+ 2332 1
= 3236 374
imp 3237 89
all 3238
imp 3239 89
= 3236 5
imp 3241 89
all 3242
imp 3243 89
imp 641 3244
imp 3240 3245
+ 2337 1
= 3247 17
imp 3248 89
all 3249
imp 3250 89
= 3247 5
imp 3252 89
all 3253
imp 3254 89
imp 118 3255
imp 3251 3256
all 3257
spec 135 1982 529
spec 3258 6 3259
spec 3246 1020 3260
= 1982 6
= 3211 1
imp 3263 3244
spec 120 1982 529
spec 3264 6 3265
= 1 178
= 178 1
= 25 42
spec 15 5 529
spec 3269 51 3270
= 1 3211
+ 17 0
s 3273
= 3274 203
add0 5
law 3276
refl 1987
law 3278
subst 3275 1986 5 3277 3279
addS 5 0
law 3281
subst 3263 1987 6 3280 3282
refl 1982
law 3284
subst 3272 1982 6 3283 3285
subst 3268 1982 931 3271 3286
refl 6
law 3288
subst 3267 6 931 3287 3289
subst 3263 931 6 3290 3271
mp 3262 3266 3291
mp 3235 3261 3292
= 7 1982
imp 3294 89
all 3295
imp 3296 89
spec 1340 1020 1345
mp 183 3298 529
= 203 1020
spec 1975 1020 1976
subst 1983 1020 278 1981 1998
subst 1974 278 1020 3302 2008
mp 3300 3301 3303
mp 3297 3299 3304
mp 3231 3293 3305
mp 3216 3227 3306
intro 3307
gen 3308
gen 3309
mp 228 3210 3310
intro 3311
spec 1343 1 1344
spec 643 5 3313
imp 1446 641
imp 131 3315
spec 220 5 529
spec 3316 1 3317
mp 118 3318 529
mp 197 3319 529
mp 196 3314 3320
mp 214 3321 529
mp 1885 1886 3322
intro 3323
dne 3324
intro 3325
intro 3326
gen 3327
gen 3328
mp 225 3312 3329
intro 3330
spec 208 1 529
mp 202 3332 529
spec 417 1 529
+ 414 5
= 3335 1
= 1 143
refl 145
law 3338
subst 3337 145 17 529 3339
subst 1321 17 145 3340 1435
= 3335 138
subst 495 5 203 529 2439
+ 1 122
+ 51 3344
+ 122 203
+ 137 6
= 1 3347
= 3347 1
+ 122 278
+ 137 931
= 3351 1
+ 51 123
+ 51 3217
= 3354 278
spec 2334 1 2335
refl 3353
law 3357
subst 3355 123 3344 3356 3358
+ 137 278
+ 51 138
= 3360 3361
+ 536 8
+ 5 1563
= 3363 3364
all 3365
spec 34 122 529
spec 3366 51 3367
spec 3362 1 3368
subst 3352 3353 3345 3359 3369
= 3347 138
refl 3346
law 3372
subst 3371 203 278 2008 3373
subst 3349 3350 3345 3370 3374
subst 3348 3346 3345 3375 3373
+ 2303 1
+ 2305 5
= 3378 1
+ 2305 1
= 3380 3361
spec 935 122 936
spec 3381 1 3382
subst 3379 3353 3345 3359 3383
= 3335 13
refl 460
law 3386
subst 3385 374 2303 2356 3387
subst 3336 3377 3345 3384 3388
subst 3336 3345 3346 3376 3389
subst 3342 203 5 3343 3390
subst 3336 145 17 3341 3391
mp 634 3334 3392
intro 3393
mp 419 529 3394
intro 3395
gen 3396
mp 206 3333 3397
intro 3398
dne 3399
mp 637 529 3400
intro 3401
= 122 1
= 122 123
= 1 2340
add0 17
law 3406
refl 3273
law 3408
subst 3405 3273 17 3407 3409
subst 3404 0 1 795 3410
subst 3403 25 5 529 3411
mp 37 529 3412
intro 3413
dne 3414
mp 637 529 3415
intro 3416
mp 202 3402 3417
intro 3418
dne 3419
mp 637 529 3420
intro 3421
gen 3422
mp 117 529 3423
intro 3424
dne 3425
intro 3426
intro 3427
gen 3428
gen 3429
mp 221 3331 3430
intro 3431
= 8 178
imp 3433 89
all 3434
imp 3435 89
imp 341 3436
all 3437
imp 216 3438
all 3439
imp 107 89
= 8 0
imp 3442 89
all 3443
imp 3444 89
imp 3441 3445
all 3446
ind 216
mp 107 529 649
intro 3449
dne 3450
intro 3451
gen 3452
mp 3447 3448 3453
= 25 374
imp 3455 89
all 3456
imp 3457 89
= 8 414
imp 3459 89
all 3460
imp 3461 89
spec 185 1 529
spec 184 17 3463
spec 1592 1 529
= 415 6
imp 3466 89
all 3467
imp 3468 89
imp 1586 3469
spec 185 17 529
spec 3470 1 3471
mp 131 3472 529
subst 1208 203 5 3343 3473
mp 637 529 3474
intro 3475
mp 1878 3465 3476
mp 1106 3464 3477
subst 3462 203 5 3343 3478
mp 3458 529 3479
intro 3480
gen 3481
mp 206 3333 3482
intro 3483
dne 3484
mp 3436 529 3485
intro 3486
spec 107 6 529
subst 2579 0 1 795 3488
mp 3436 529 3489
intro 3490
mp 202 3487 3491
intro 3492
dne 3493
intro 3494
gen 3495
intro 3496
gen 3497
mp 3440 3454 3498
mp 217 3432 3499
intro 3500
= 203 0
imp 3502 89
= 6 203
imp 3504 89
all 3505
imp 3506 89
imp 3503 3507
imp 208 3508
all 3509
= 0 0
imp 3511 89
= 0 203
imp 3513 89
all 3514
imp 3515 89
imp 3512 3516
ind 208
mp 3511 529 672
intro 3519
dne 3520
intro 3521
mp 3517 3518 3522
= 203 203
spec 3505 1 529
refl 203
law 3526
mp 3524 3525 3527
intro 3528
intro 3529
intro 3530
gen 3531
mp 3510 3523 3532
mp 209 3501 3533
intro 3534
mp 196 3314 529
spec 120 1 529
spec 119 5 3537
subst 495 5 1 529 2439
mp 241 3538 3539
mp 214 3536 3540
mp 1885 1886 3541
intro 3542
intro 3543
gen 3544
gen 3545
mp 200 3535 3546
intro 3547
nz 1
law 3549
+ 5 203
= 3551 1986
+ 1 6
= 3553 907
= 6 0
imp 3554 3555
+ 1 178
= 3557 13
= 178 5
imp 3558 3559
all 3560
spec 46 203 529
spec 3561 0 3562
spec 3556 5 3563
+ 17 6
= 3565 1
+ 178 5
= 3567 1
= 1 3273
refl 1986
law 3570
subst 3569 1986 5 3277 3571
subst 3568 5 1986 3572 529
+ 51 13
= 1 3567
+ 51 17
+ 3576 5
= 3577 1
+ 51 18
= 3579 278
spec 3269 1 3270
refl 933
law 3582
subst 3580 8 13 3581 3583
+ 3576 1
+ 51 25
= 3585 3586
spec 935 5 936
spec 3587 1 3588
subst 3578 933 3574 3584 3589
= 3567 13
refl 7
law 3592
subst 3591 6 931 3287 3593
subst 3568 932 3574 3590 3594
subst 3575 7 3574 3595 3593
+ 5 278
+ 17 931
= 3598 1
+ 17 278
= 3600 3586
+ 122 8
+ 5 123
= 3602 3603
all 3604
spec 34 5 529
spec 3605 51 3606
spec 3601 1 3607
subst 3599 933 3574 3584 3608
= 3565 25
refl 3551
law 3611
subst 3610 203 278 2008 3612
subst 3566 3597 3574 3609 3613
subst 3566 3574 7 3596 3614
subst 3566 7 1986 3573 3615
mp 3552 3564 3616
mp 3502 3550 3617
mp 89 529 3618
intro 3619
gen 3620
mp 189 529 3621
intro 3622
dne 3623
intro 3624
gen 3625
mp 192 3548 3626
intro 3627
spec 1336 1 529
+ 374 5
= 3630 203
= 1 145
refl 25
law 3633
subst 3632 25 5 529 3634
subst 495 5 25 3635 2439
= 3630 1
+ 51 42
s 25
s 145
= 1 3640
= 3640 1
+ 42 51
+ 5 122
+ 3644 51
= 3645 1
+ 1 3576
= 3597 933
spec 34 1 529
spec 33 51 3649
spec 3648 17 3650
+ 1 3211
+ 5 2332
= 3653 8
= 123 3344
spec 15 17 529
spec 3655 51 3656
refl 3652
law 3658
subst 3654 3211 3576 3657 3659
+ 3644 1
= 3661 3603
spec 23 1 529
spec 22 17 3663
spec 3662 51 3664
subst 3646 3652 3647 3660 3665
subst 3646 3647 3638 3651 3666
s 42
= 1 3645
+ 42 0
s 3670
+ 3644 0
s 3672
= 3673 203
add0 42
law 3675
refl 3671
law 3677
subst 3674 3670 42 3676 3678
addS 42 0
law 3680
subst 3646 3671 3668 3679 3681
refl 3643
law 3683
subst 3669 3643 3668 3682 3684
= 3640 203
spec 3655 1 3656
refl 3639
law 3688
subst 3686 25 42 3687 3689
subst 3642 3668 3643 3685 3690
subst 3642 3643 3638 3667 3691
subst 3641 3639 3638 3692 3689
+ 2303 5
= 3694 1
+ 51 145
= 3696 278
refl 3586
law 3698
subst 3697 25 42 3687 3699
= 3377 3353
spec 935 17 936
spec 3701 1 3702
subst 3695 3586 3638 3700 3703
= 3630 13
= 374 1
= 1 2332
= 2332 1
= 2341 203
refl 3274
law 3710
subst 3709 3273 17 3407 3711
addS 17 0
law 3713
subst 3708 3274 178 3712 3714
refl 3211
law 3716
subst 3707 3211 178 3715 3717
subst 3706 3211 3576 3657 3718
refl 179
law 3720
subst 3705 178 3576 3719 3721
subst 3637 3585 3638 3704 3722
subst 3637 3638 3639 3693 3723
subst 3631 25 5 3636 3724
mp 180 3629 3725
intro 3726
mp 1338 529 3727
intro 3728
gen 3729
mp 117 529 3730
intro 3731
dne 3732
intro 3733
gen 3734
gen 3735
mp 186 3628 3736
intro 3737
spec 140 1 529
+ 123 5
= 3740 18
= 3218 123
= 3217 122
imp 3742 3743
+ 536 17
+ 3745 1
= 3746 8
= 3745 5
imp 3747 3748
all 3749
spec 40 123 529
spec 3750 17 3751
spec 3744 5 3752
+ 3217 17
= 3754 1
+ 1 3644
+ 143 5
= 1 3757
= 3757 1
+ 17 137
+ 3760 5
= 3761 1
+ 5 3344
spec 3605 1 3606
spec 32 122 3764
+ 17 3217
= 3766 25
refl 3603
law 3768
subst 3767 123 3344 3356 3769
+ 3760 1
+ 17 138
= 3771 3772
= 169 3602
all 3774
spec 23 5 529
spec 3775 122 3776
spec 3773 1 3777
subst 3762 3603 3763 3770 3778
subst 3762 3763 3756 3765 3779
= 3757 13
spec 2334 5 2335
refl 169
law 3783
subst 3781 145 3644 3782 3784
subst 3759 3661 3756 3780 3785
subst 3758 169 3756 3786 3784
+ 3344 5
+ 5 137
+ 3789 17
= 3790 1
+ 1 145
+ 5 143
= 3793 8
refl 3792
law 3795
subst 3794 145 3644 3782 3796
+ 3789 1
+ 5 138
= 3798 3799
spec 22 122 3663
spec 3800 5 3801
subst 3791 3792 3756 3797 3802
= 3754 42
refl 3740
law 3805
subst 3804 123 3344 3356 3806
subst 3755 3788 3756 3803 3807
subst 3755 3756 169 3787 3808
subst 3755 169 18 529 3809
mp 3741 3753 3810
mp 124 3739 3811
intro 3812
mp 142 529 3813
intro 3814
gen 3815
mp 172 529 3816
intro 3817
dne 3818
intro 3819
gen 3820
gen 3821
gen 3822
mp 177 3738 3823
intro 3824
= 2243 156
imp 3826 89
all 3827
imp 3828 89
= 2255 2081
imp 3830 89
all 3831
imp 3832 89
+ 2149 2161
+ 2081 3834
= 3835 156
spec 3831 3834 529
+ 2154 64
+ 2100 3838
* 1 122
= 3839 3840
+ 536 5
= 1 536
+ 1151 17
= 1 3844
refl 3842
law 3846
subst 3845 3842 137 529 3847
refl 137
law 3849
subst 3843 137 3842 3848 3850
* 3844 5
+ 2154 3852
+ 2100 3853
* 3844 1
= 3854 3855
= 1 3217
refl 123
law 3858
subst 3857 123 17 529 3859
subst 1321 17 123 3860 1435
= 3854 1
* 1 536
* 122 536
+ 2149 3864
+ 3863 3865
+ 64 3866
* 3842 123
* 3844 3217
= 1 3869
= 3869 1
+ 5 536
* 3872 3344
+ 17 1151
* 3874 3789
= 3875 1
+ 64 2149
+ 3863 3864
+ 3877 3878
+ 1396 2154
* 5 1151
* 137 1151
+ 3881 3882
+ 3880 3883
= 3884 1
+ 2149 3878
+ 64 3886
+ 2154 3883
+ 1396 3888
+ 1396 1
= 3889 3890
+ 3881 1
+ 2154 3892
+ 3881 2155
= 3893 3894
+ 3864 8
+ 3864 1
+ 5 3897
= 3896 3898
all 3899
spec 34 2149 529
spec 3900 3863 3901
spec 3895 3864 3902
refl 3887
law 3904
subst 3891 3886 3866 3903 3905
+ 3880 1
+ 1396 2155
= 3907 3908
* 17 122
+ 3910 5
+ 3911 1
+ 3910 8
= 3912 3913
all 3914
spec 23 64 529
spec 3915 2149 3916
spec 3909 3878 3917
subst 3885 3887 3867 3906 3918
* 5 3344
* 536 3344
+ 3920 3921
* 17 3789
* 1151 3789
+ 3923 3924
= 3925 1
+ 3877 3921
+ 3880 3924
= 3928 3907
= 3924 1
+ 2873 2081
+ 2895 2100
= 3932 1
+ 3863 2081
+ 3881 2100
= 3935 3892
* 1151 1
* 1 1151
= 3937 3938
spec 66 536 529
spec 3939 122 3940
refl 3934
law 3942
subst 3936 2081 3864 3941 3943
+ 1 2100
= 3932 3945
spec 3939 1 3940
refl 3931
law 3948
subst 3946 2873 3863 3947 3949
subst 3933 3934 3878 3944 3950
* 1151 8
+ 2895 3937
= 3952 3953
* 2270 8
* 2270 5
* 2270 1
+ 3956 3957
= 3955 3958
all 3959
spec 74 536 529
spec 3960 1 3961
spec 3954 122 3962
subst 3930 3931 3878 3951 3963
refl 3927
law 3965
subst 3929 3921 3878 3964 3966
+ 1 3924
= 3925 3968
= 3923 1
+ 59 2149
+ 69 2154
= 3972 2156
refl 3971
law 3974
subst 3973 59 64 1402 3975
* 122 8
+ 158 310
= 3977 3978
all 3979
spec 74 5 529
spec 3980 1 3981
spec 72 122 3982
subst 3970 3971 3877 3976 3983
refl 3922
law 3985
subst 3969 3920 3877 3984 3986
subst 3926 3927 3879 3967 3987
* 3874 1
+ 70 3937
= 3989 3990
* 145 1
+ 310 59
= 3992 3993
all 3994
spec 80 5 529
spec 3995 536 3996
spec 3991 3344 3997
subst 3876 3922 3879 3988 3998
subst 3876 3879 3867 3919 3999
* 3872 123
* 3874 3217
= 4002 3989
refl 4001
law 4004
subst 4003 123 3344 3356 4005
* 1 3217
= 3869 4007
+ 1 1151
= 1681 4009
spec 15 536 529
spec 4010 5 4011
refl 3868
law 4013
subst 4008 3842 3872 4012 4014
subst 3871 4001 3873 4006 4015
subst 3871 3873 3867 4000 4016
subst 3870 3868 3867 4017 4014
+ 3863 2149
+ 64 4019
+ 3864 4020
+ 3881 2154
+ 1396 4022
+ 3882 4023
= 4024 1
+ 3864 4019
+ 64 4026
+ 3882 4022
+ 1396 4028
= 4029 3890
= 4028 1
+ 3864 2149
+ 3863 4032
+ 3882 2154
+ 3881 4034
= 4035 3892
+ 3882 1
+ 1 3882
= 4037 4038
spec 15 3864 529
spec 4039 2149 4040
refl 4033
law 4042
subst 4036 4032 3865 4041 4043
+ 3882 3892
+ 3881 4037
= 4045 4046
* 536 2270
+ 4048 8
+ 4048 1
+ 5 4050
= 4049 4051
all 4052
spec 34 3864 529
spec 4053 3863 4054
spec 4047 2149 4055
subst 4031 4033 3866 4044 4056
refl 4027
law 4058
subst 4030 4026 3866 4057 4059
+ 3882 3890
+ 1396 4037
= 4061 4062
spec 4053 64 4054
spec 4063 4019 4064
subst 4025 4027 3867 4060 4065
* 3842 1
+ 2149 4067
+ 3864 4068
+ 3882 3853
= 4070 4037
= 3853 1
+ 64 3863
+ 2149 4073
+ 1396 3881
+ 2154 4075
= 4076 1
+ 2149 3863
+ 64 4078
+ 2154 3881
+ 1396 4080
= 4081 3890
spec 2157 3863 2158
refl 4079
law 4084
subst 4082 4078 4019 4083 4085
+ 2154 3890
= 4087 3908
spec 3900 64 3901
spec 4088 3863 4089
subst 4077 4079 4020 4086 4090
= 3853 2155
= 3852 1
* 3872 1
* 3874 5
= 4095 1
+ 59 2873
+ 69 2895
= 4098 1
+ 64 2873
+ 1396 2895
= 4101 3890
refl 4100
law 4103
subst 4102 2873 3863 3947 4104
+ 1 2895
= 4098 4106
refl 4097
law 4108
subst 4107 59 64 1402 4109
subst 4099 4100 4073 4105 4110
spec 3991 1 3997
subst 4096 4097 4073 4111 4112
= 3852 64
refl 4067
law 4115
subst 4114 3842 3872 4012 4116
subst 4093 4094 4073 4113 4117
refl 4068
law 4119
subst 4092 4067 4073 4118 4120
subst 4072 4074 4020 4091 4121
refl 4069
law 4123
subst 4071 4068 4020 4122 4124
+ 1 3853
= 3854 4126
+ 2081 4068
refl 4128
law 4129
subst 4127 2081 3864 3941 4130
subst 3862 4069 4021 4125 4131
subst 3862 4021 3867 4066 4132
subst 3862 3867 3868 4018 4133
subst 3856 123 17 3861 4134
subst 3841 3842 137 3851 4135
mp 3836 3837 4136
intro 4137
mp 3833 529 4138
intro 4139
gen 4140
mp 126 529 4141
intro 4142
dne 4143
mp 3829 529 4144
intro 4145
gen 4146
mp 141 529 4147
intro 4148
dne 4149
intro 4150
intro 4151
gen 4152
gen 4153
gen 4154
gen 4155
mp 168 3825 4156
intro 4157
+ 536 122
+ 4159 1
= 4160 143
imp 4161 89
all 4162
imp 4163 89
+ 1151 137
+ 4165 1
= 4166 4159
imp 4167 89
all 4168
imp 4169 89
+ 4159 8
= 4171 143
spec 4168 8 529
+ 4165 18
= 4174 3344
+ 3844 1
= 4174 4176
= 4174 1
+ 122 536
+ 5 4179
+ 1 4180
+ 3842 123
+ 3844 3217
= 1 4183
= 4183 1
+ 3872 3344
+ 3874 3789
= 4187 1
+ 1 4179
+ 5 4189
spec 32 4179 3764
+ 536 3344
+ 5 4192
+ 1151 3789
+ 17 4194
= 4195 25
= 4194 1
+ 1 4159
+ 5 4165
= 4199 8
spec 4010 122 4011
refl 4198
law 4202
subst 4200 4159 4179 4201 4203
+ 1151 8
+ 5 1681
= 4205 4206
+ 2270 8
+ 2270 1
+ 5 4209
= 4208 4210
all 4211
spec 34 536 529
spec 4212 1 4213
spec 4207 122 4214
subst 4197 4198 4189 4204 4215
refl 4193
law 4217
subst 4196 4192 4189 4216 4218
+ 3874 1
+ 17 1681
= 4220 4221
spec 3775 536 3776
spec 4222 3344 4223
subst 4188 4193 4190 4219 4224
subst 4188 4190 4181 4191 4225
+ 3872 123
+ 3874 3217
= 4228 4220
refl 4227
law 4230
subst 4229 123 3344 3356 4231
+ 1 3217
= 4183 4233
refl 4182
law 4235
subst 4234 3842 3872 4012 4236
subst 4185 4227 4186 4232 4237
subst 4185 4186 4181 4226 4238
subst 4184 4182 4181 4239 4236
+ 4179 13
+ 137 1151
+ 5 17
+ 4242 4243
= 4244 1
+ 1 3872
+ 122 4246
+ 5 3874
+ 137 4248
= 4249 1
+ 122 3872
+ 1 4251
+ 137 3874
+ 5 4253
= 4254 8
+ 137 25
= 4256 3772
spec 3366 5 3367
spec 4257 536 4258
refl 4252
law 4260
subst 4255 4251 4180 4259 4261
+ 137 8
= 4263 3799
spec 3366 1 3367
spec 4264 3872 4265
subst 4250 4252 4181 4262 4266
+ 536 13
+ 122 4268
+ 1151 4243
+ 137 4270
= 4271 138
= 4270 1
+ 1 3842
+ 5 3844
= 4275 8
refl 4274
law 4277
subst 4276 3842 3872 4012 4278
spec 4207 5 4214
subst 4273 4274 4246 4279 4280
refl 4269
law 4282
subst 4272 4268 4246 4281 4283
+ 4242 1
+ 137 1681
= 4285 4286
+ 3842 1
= 4288 3363
all 4289
spec 23 122 529
spec 4290 536 4291
spec 4287 13 4292
subst 4245 4269 4247 4284 4293
subst 4245 4247 4181 4267 4294
+ 4179 8
+ 4242 18
= 4297 4285
refl 4296
law 4299
subst 4298 8 13 3581 4300
+ 1 18
= 4174 4302
refl 4171
law 4304
subst 4303 4159 4179 4201 4305
subst 4178 4296 4241 4301 4306
subst 4178 4241 4181 4295 4307
subst 4178 4181 4182 4240 4308
subst 4177 123 17 3861 4309
subst 4175 3842 137 3851 4310
mp 4172 4173 4311
intro 4312
mp 4170 529 4313
intro 4314
gen 4315
mp 126 529 4316
intro 4317
dne 4318
mp 4164 529 4319
intro 4320
gen 4321
mp 141 529 4322
intro 4323
dne 4324
intro 4325
intro 4326
gen 4327
gen 4328
gen 4329
gen 4330
mp 155 4158 4331
intro 4332
= 4263 17
spec 1565 8 529
+ 536 18
= 4336 1
= 4336 13
= 1 137
= 1 3745
refl 3217
law 4341
subst 4340 3217 122 529 4342
refl 122
law 4344
subst 4339 122 3217 4343 4345
+ 1 3789
+ 3745 5
= 1 4348
= 4348 1
+ 17 536
+ 4351 5
= 4352 1
+ 5 2333
spec 32 137 3764
+ 17 3842
= 4356 25
+ 1 536
= 1563 4358
spec 15 137 529
spec 4359 1 4360
refl 3799
law 4362
subst 4357 138 2333 4361 4363
+ 4351 1
+ 17 1563
= 4365 4366
spec 3775 137 3776
spec 4367 1 4368
subst 4353 3799 4354 4364 4369
subst 4353 4354 4347 4355 4370
= 4348 13
spec 4359 5 4360
refl 3218
law 4374
subst 4372 3217 3789 4373 4375
subst 4350 3798 4347 4371 4376
subst 4349 3218 4347 4377 4375
+ 137 13
+ 536 4243
= 4380 1
+ 5 3745
= 4382 8
refl 4233
law 4384
subst 4383 3217 3789 4373 4385
all 4207
spec 34 137 529
spec 4387 1 4388
spec 3365 5 4389
subst 4381 4233 4347 4386 4390
= 4336 1563
refl 4263
law 4393
subst 4392 8 13 3581 4394
subst 4337 4379 4347 4391 4395
subst 4337 4347 3218 4378 4396
subst 4338 3217 122 4346 4397
subst 4337 123 17 3861 4398
mp 4334 4335 4399
intro 4400
mp 1567 529 4401
intro 4402
gen 4403
mp 126 529 4404
intro 4405
dne 4406
mp 3111 529 4407
intro 4408
gen 4409
mp 126 529 4410
intro 4411
dne 4412
intro 4413
intro 4414
gen 4415
gen 4416
gen 4417
mp 136 4333 4418
intro 4419
= 1986 1
spec 116 0 529
= 3273 1
subst 4423 5 1 529 3277
mp 4421 4422 4424
intro 4425
intro 4426
gen 4427
gen 4428
mp 121 4420 4429
intro 4430
= 1020 203
spec 110 51 529
= 1 6
subst 4434 203 278 2008 3527
subst 1984 278 203 4435 1981
mp 4432 4433 4436
intro 4437
gen 4438
mp 113 4431 4439
intro 4440
spec 105 1 529
spec 3 1 529
mp 3 4442 4443
intro 4444
gen 4445
mp 108 4441 4446
intro 4447
= 907 1
spec 100 0 529
mp 4449 4450 1990
intro 4451
gen 4452
mp 103 4448 4453
intro 4454
* 1 0
= 4456 0
spec 95 0 529
mul0 1
law 4459
mp 4457 4458 4460
intro 4461
gen 4462
mp 98 4455 4463
intro 4464
spec 90 51 529
mp 53 4466 2674
intro 4467
gen 4468
mp 93 4465 4469
intro 4470
* 69 203
* 5 203
* 17 4473
= 4472 4474
imp 84 4475
all 4476
* 59 0
* 5 4456
= 4478 4479
ind 84
* 69 0
= 4482 1
* 5 0
= 3060 70
= 1 4484
refl 4456
law 4487
subst 4486 4456 0 4460 4488
refl 4484
law 4490
subst 4485 0 4456 4489 4491
= 1 3060
mul0 5
law 4494
subst 4493 4484 0 4495 4491
subst 664 4484 4479 4492 4496
mul0 59
law 4498
subst 4483 0 4479 4497 4499
mp 4480 4481 4500
* 1494 6
= 4502 1
+ 82 69
* 1494 5
+ 4505 1494
= 4506 1
+ 83 69
* 122 69
+ 4509 1494
= 4510 1
+ 59 5
* 17 4512
+ 69 17
* 122 4514
= 4515 310
* 17 6
= 1 4517
mulS 5 1
law 4519
refl 4473
law 4521
subst 4518 4473 4512 4520 4522
refl 4513
law 4524
subst 4516 4512 4473 4523 4525
= 1 4515
+ 69 1
* 122 4528
+ 4509 310
= 4529 4530
* 137 8
+ 1544 2161
= 4532 4533
all 4534
spec 74 17 529
spec 4535 59 4536
spec 4531 5 4537
subst 4527 4513 4508 4538 4525
subst 4511 4513 4474 4526 4539
+ 1 1494
= 4506 4541
refl 4504
law 4543
subst 4542 82 83 529 4544
subst 4507 4508 4474 4540 4545
mulS 69 1
law 4547
subst 4503 4504 4474 4546 4548
intro 4549
gen 4550
mp 4477 4501 4551
gen 4552
gen 4553
mp 87 4471 4554
intro 4555
+ 122 17
* 4557 5
= 4558 1
* 1 18
* 5 4557
= 4561 1
+ 1399 64
+ 2149 1396
= 4564 1
+ 70 64
+ 158 1396
= 4567 3011
spec 66 1 529
spec 65 5 4569
refl 4566
law 4571
subst 4568 64 59 4570 4572
+ 1 1396
= 4564 4574
spec 65 17 4569
refl 4563
law 4577
subst 4575 1399 70 4576 4578
subst 4565 4566 77 4573 4579
* 5 123
+ 2149 59
= 4581 4582
spec 73 17 2681
spec 4583 5 4584
subst 4562 4563 77 4580 4585
* 4557 1
* 1 4557
= 4587 4588
spec 66 18 529
spec 4589 1 4590
subst 4559 4560 77 4586 4591
gen 4592
gen 4593
gen 4594
mp 81 4556 4595
intro 4596
* 17 3551
* 17 203
+ 69 4599
= 4598 4600
imp 72 4601
all 4602
* 5 907
+ 59 4484
= 4604 4605
ind 72
* 17 1986
= 4608 1
= 69 1
+ 59 0
+ 69 0
= 4612 4528
refl 4611
law 4614
subst 4613 0 4484 4496 4615
= 1 4612
add0 59
law 4618
subst 4617 4611 59 4619 4615
subst 4610 4611 4605 4616 4620
= 4608 70
refl 4604
law 4623
subst 4622 907 1 1990 4624
subst 4609 59 4605 4621 4625
mp 4606 4607 4626
* 122 3565
= 4628 1
* 17 9
s 18
* 122 4631
= 4632 1
+ 68 17
* 122 18
+ 4635 122
= 4636 1
+ 71 17
+ 1494 158
+ 4639 122
= 4640 1
+ 70 17
+ 69 4642
+ 158 122
+ 1494 4644
= 4645 1495
* 122 6
= 1 4647
mulS 17 1
law 4649
refl 4599
law 4651
subst 4648 4599 4642 4650 4652
refl 4643
law 4654
subst 4646 4642 4599 4653 4655
+ 4639 1
+ 1494 3011
= 4657 4658
+ 1504 5
+ 4660 1
+ 1504 8
= 4661 4662
all 4663
spec 23 69 529
spec 4664 70 4665
spec 4659 17 4666
subst 4641 4643 4600 4656 4667
= 4636 3344
refl 4634
law 4670
subst 4669 68 71 529 4671
subst 4637 4638 4600 4668 4672
mulS 17 8
law 4674
subst 4633 4634 4600 4673 4675
= 4628 310
addS 5 1
law 4678
refl 4598
law 4680
subst 4677 3551 9 4679 4681
subst 4629 4630 4600 4676 4682
intro 4683
gen 4684
mp 4603 4627 4685
gen 4686
gen 4687
mp 75 4597 4688
intro 4689
* 203 5
= 4473 4691
imp 65 4692
all 4693
= 4456 48
ind 65
= 4484 1
subst 3163 48 0 3161 3165
subst 4697 0 48 4698 4460
mp 4695 4696 4699
= 4517 1
= 4514 1
+ 64 5
* 6 17
= 1 4704
spec 62 1 529
spec 61 5 4706
refl 4691
law 4708
subst 4705 4691 4703 4707 4709
= 4514 42
refl 4512
law 4712
subst 4711 59 64 529 4713
subst 4702 4703 4691 4710 4714
subst 4701 4512 4691 4715 4520
intro 4716
gen 4717
mp 4694 4700 4718
gen 4719
mp 67 4690 4720
intro 4721
* 6 203
+ 4473 203
= 4723 4724
imp 61 4725
all 4726
* 203 0
+ 4456 0
= 4728 4729
ind 61
* 6 0
= 4732 1
+ 4484 0
= 1 4734
add0 4456
law 4736
refl 4729
law 4738
subst 4735 4729 4456 4737 4739
subst 664 4456 4729 4740 4489
mul0 203
law 4742
subst 4733 0 4729 4741 4743
mp 4730 4731 4744
* 178 6
= 4746 1
+ 58 6
* 178 5
+ 4749 178
= 4750 1
+ 60 6
+ 69 5
+ 4753 178
= 4754 1
+ 60 5
s 4756
+ 4753 17
s 4758
= 4759 1
+ 4512 1
s 4761
+ 4514 5
s 4763
= 4764 1
+ 4512 203
+ 4514 6
= 4767 3553
refl 4766
law 4769
subst 4768 4512 4473 4523 4770
= 1 4767
addS 4512 1
law 4773
subst 4772 4766 4762 4774 4770
subst 4765 4766 4724 4771 4775
= 4759 203
+ 4753 1
+ 4528 5
= 4778 4779
+ 1494 5
+ 4781 1
+ 1495 5
= 4782 4783
all 4784
spec 29 59 529
spec 4785 1 4786
spec 4780 5 4787
refl 4757
law 4789
subst 4777 4756 4761 4788 4790
subst 4760 4762 4724 4776 4791
addS 60 5
law 4793
subst 4755 4757 4724 4792 4794
= 4750 3557
refl 4748
law 4797
subst 4796 58 60 529 4798
subst 4751 4752 4724 4795 4799
mulS 6 1
law 4801
subst 4747 4748 4724 4800 4802
intro 4803
gen 4804
mp 4727 4745 4805
gen 4806
mp 63 4722 4807
intro 4808
* 51 203
= 4810 203
imp 56 4811
all 4812
* 51 0
= 4814 0
ind 56
mul0 51
law 4817
mp 4815 4816 4818
* 51 6
= 4820 1
+ 55 51
+ 963 51
= 4823 1
+ 55 0
s 4825
+ 963 0
s 4827
= 4828 1
subst 2000 55 1 529 2003
= 4828 203
add0 55
law 4832
refl 4826
law 4834
subst 4831 4825 55 4833 4835
subst 4829 1970 203 4830 4836
addS 55 0
law 4838
subst 4824 4826 203 4837 4839
mulS 51 1
law 4841
subst 4821 4822 203 4840 4842
intro 4843
gen 4844
mp 4813 4819 4845
mp 57 4809 4846
intro 4847
= 2670 1
+ 4456 1
+ 4484 5
= 4851 1
= 4851 13
refl 4850
law 4854
subst 4853 4456 0 4460 4855
subst 4852 2 1 4443 4856
mulS 1 0
law 4858
subst 4849 4850 1 4857 4859
gen 4860
mp 54 4848 4861
intro 4862
* 0 203
= 4864 0
imp 49 4865
all 4866
= 324 0
ind 49
mp 4868 4869 2847
* 0 6
= 4871 1
+ 48 0
+ 3162 0
= 4874 1
add0 48
law 4876
subst 4875 48 0 529 4877
mulS 0 1
law 4879
subst 4872 4873 0 4878 4880
intro 4881
gen 4882
mp 4867 4870 4883
mp 50 4863 4884
intro 4885
= 123 25
= 122 17
imp 4887 4888
= 138 8
= 137 5
imp 4890 4891
all 4892
spec 40 17 529
spec 4893 5 4894
spec 4889 1 4895
= 145 1
= 3644 1
spec 14 5 1980
subst 4898 13 8 4899 529
subst 4897 42 8 4900 3687
mp 36 4896 4901
intro 4902
gen 4903
gen 4904
gen 4905
mp 47 4886 4906
intro 4907
+ 17 203
= 4909 3551
imp 4910 37
imp 38 4911
all 4912
= 1986 907
imp 4914 114
ind 38
subst 4423 907 1 1990 529
subst 1445 1986 1 4917 3572
intro 4918
mp 4915 4916 4919
= 3639 9
inj 25 8
law 4922
+ 122 6
= 4924 1
subst 4925 3551 9 4679 529
= 1 4924
addS 17 1
law 4928
refl 4909
law 4930
subst 4927 4909 3639 4929 4931
subst 3642 4909 9 4926 4932
mp 4921 4923 4933
mp 36 529 4934
intro 4935
intro 4936
gen 4937
mp 4913 4920 4938
gen 4939
gen 4940
mp 41 4908 4941
intro 4942
+ 122 18
= 4944 1
+ 4557 5
= 4946 1
+ 4243 1
+ 17 122
+ 4949 1
+ 17 123
= 4950 4951
spec 3775 17 3776
spec 4952 1 4953
= 4946 13
spec 3655 5 3656
refl 19
law 4957
subst 4955 18 4243 4956 4958
subst 4947 4948 31 4954 4959
= 1 4946
+ 4557 1
+ 122 25
= 4962 4963
= 3218 4263
all 4965
spec 23 17 529
spec 4966 5 4967
spec 4964 1 4968
subst 4961 19 20 4969 4958
subst 4945 19 31 4960 4970
gen 4971
gen 4972
gen 4973
mp 35 4943 4974
intro 4975
+ 17 13
+ 145 17
= 1 4978
spec 4966 1 4967
spec 3774 5 4980
refl 26
law 4982
subst 4979 26 4977 4981 4983
= 4944 123
refl 20
law 4986
subst 4985 8 13 3581 4987
subst 4945 4977 26 4984 4988
subst 4947 20 26 4989 4969
gen 4990
gen 4991
gen 4992
mp 30 4976 4993
intro 4994
+ 18 203
+ 17 3551
= 4996 4997
imp 21 4998
all 4999
+ 8 0
+ 5 907
= 5001 5002
ind 21
+ 18 0
= 5005 1
= 18 25
= 1 1986
refl 907
law 5009
subst 5008 907 1 1990 5010
refl 8
law 5012
subst 5007 1 907 5011 5013
add0 8
law 5015
subst 5006 8 5002 5014 5016
mp 5003 5004 5017
+ 4557 6
= 5019 1
s 19
s 4946
= 5022 1
s 20
s 4944
= 5025 1
+ 17 9
+ 122 4631
= 5028 123
= 1 3565
subst 5030 3551 9 4679 3612
refl 5027
law 5032
subst 5029 9 3551 5031 5033
= 1 5028
addS 17 8
law 5036
subst 5035 5027 5024 5037 5033
subst 5026 5027 4997 5034 5038
= 5022 203
refl 5021
law 5041
subst 5040 19 20 529 5042
subst 5023 5024 4997 5039 5043
addS 18 1
law 5045
subst 5020 5021 4997 5044 5046
intro 5047
gen 5048
mp 5000 5018 5049
gen 5050
gen 5051
mp 24 4995 5052
intro 5053
+ 203 5
= 3551 5055
imp 14 5056
all 5057
= 907 2
ind 14
+ 0 5
= 1 5061
refl 2
law 5063
subst 5062 2 1 4443 5064
subst 4421 1 2 5065 1990
mp 5059 5060 5066
= 4631 1
s 13
+ 6 17
= 1 5070
spec 11 1 529
spec 10 5 5072
refl 5055
law 5074
subst 5071 5055 5069 5073 5075
= 4631 203
refl 9
law 5078
subst 5077 8 13 529 5079
subst 5068 5069 5055 5076 5080
subst 3566 9 5055 5081 4679
intro 5082
gen 5083
mp 5058 5067 5084
gen 5085
mp 16 5054 5086
intro 5087
+ 6 203
s 3551
= 5089 5090
imp 10 5091
all 5092
+ 203 0
= 5094 1985
ind 10
+ 6 0
= 5097 1
subst 3504 1 907 5011 3527
add0 203
law 5100
subst 5098 203 1985 5099 5101
mp 5095 5096 5102
+ 178 6
= 5104 1
s 7
s 3567
= 5107 1
s 9
s 4631
= 5110 203
refl 5109
law 5112
subst 5111 9 3551 5031 5113
= 5107 203
refl 5106
law 5116
subst 5115 7 9 529 5117
subst 5108 5109 5090 5114 5118
addS 6 1
law 5120
subst 5105 5106 5090 5119 5121
intro 5122
gen 5123
mp 5093 5103 5124
gen 5125
mp 12 5088 5126
intro 5127
+ 0 203
= 5129 203
imp 3 5130
all 5131
= 2842 0
ind 3
mp 5133 5134 2844
+ 0 6
= 5136 1
s 2
s 5061
= 5139 203
refl 5138
law 5141
subst 5140 2 1 529 5142
addS 0 1
law 5144
subst 5137 5138 203 5143 5145
intro 5146
gen 5147
mp 5132 5135 5148
mp 4 5128 5149"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False)))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → False)))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))) :=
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
