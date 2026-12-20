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
v n3
v n2
* 3 4
z
s 6
+ 5 7
= 2 8
bot
imp 9 10
all 11
imp 12 10
= 2 4
imp 14 10
all 15
imp 16 10
= 1 7
imp 17 18
imp 13 19
all 20
all 21
all 22"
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
= 55 5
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
* 132 17
+ 138 1
* 117 5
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
+ 117 5
+ 151 1
= 152 18
imp 153 89
all 154
imp 155 89
imp 156 122
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 89
all 164
imp 165 89
imp 113 166
all 167
all 168
= 7 5
imp 170 89
all 171
imp 172 89
imp 173 89
all 174
= 1 0
imp 176 89
s 1
= 5 178
imp 179 89
all 180
imp 181 89
imp 177 182
all 183
imp 113 89
= 8 17
imp 186 89
all 187
imp 188 89
imp 185 189
all 190
all 191
imp 109 89
= 162 5
imp 194 89
all 195
imp 196 89
imp 193 197
imp 113 198
all 199
all 200
imp 189 109
imp 113 202
all 203
all 204
+ 51 1
= 206 5
imp 207 89
all 208
imp 209 89
= 25 69
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
= 70 5
imp 218 89
all 219
imp 220 89
imp 177 113
imp 221 222
all 223
all 224
= 48 5
imp 226 89
all 227
imp 228 89
imp 229 176
all 230
= 59 17
imp 232 89
all 233
imp 234 89
imp 235 109
imp 221 236
all 237
all 238
= 59 51
imp 240 89
all 241
imp 242 89
= 1 51
imp 243 244
all 245
= 8 0
imp 247 89
all 248
imp 249 89
imp 250 176
all 251
* 117 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 18
imp 258 89
all 259
imp 260 89
= 253 5
imp 262 89
all 263
imp 264 89
imp 261 265
imp 257 266
all 267
all 268
all 269
= 253 69
imp 271 89
all 272
imp 273 89
imp 257 274
all 275
all 276
all 277
hyp
spec 245 1 279
* 117 17
+ 281 51
= 59 282
imp 283 89
all 284
imp 285 89
= 59 281
imp 287 89
all 288
imp 289 89
* 132 117
= 70 291
imp 292 89
all 293
imp 294 89
+ 291 5
= 70 296
imp 297 89
all 298
imp 299 89
imp 300 221
imp 295 301
spec 269 1 279
spec 268 69 303
spec 302 51 304
* 5 17
= 1 281
* 1 117
= 253 308
spec 66 17 279
spec 309 5 310
refl 69
law 312
subst 307 69 306 311 313
= 70 117
imp 315 89
all 316
imp 317 89
= 70 140
imp 319 89
all 320
imp 321 89
imp 318 322
spec 277 1 279
spec 276 5 324
spec 323 17 325
mp 235 326 279
subst 221 306 69 314 327
mp 290 305 328
mp 286 329 279
mp 243 280 330
intro 331
intro 332
gen 333
gen 334
gen 335
intro 336
* 132 1
= 338 281
imp 339 89
all 340
imp 341 89
* 117 64
= 343 69
spec 340 64 279
* 132 306
= 346 1
* 253 5
* 132 5
* 349 17
* 1 17
= 350 351
refl 348
law 353
subst 352 253 17 279 354
= 1 350
* 349 1
* 132 59
= 357 358
v n5
* 360 5
* 361 1
* 360 59
= 362 363
all 364
spec 86 117 279
spec 365 1 366
spec 359 5 367
subst 356 348 343 368 354
subst 347 348 69 355 369
mp 344 345 370
intro 371
mp 342 279 372
intro 373
gen 374
mp 256 279 375
intro 376
dne 377
intro 378
gen 379
gen 380
gen 381
mp 278 337 382
intro 383
= 338 17
imp 385 89
all 386
imp 387 89
+ 117 17
= 338 389
imp 390 89
all 391
* 360 1
= 393 117
imp 394 89
all 395
imp 396 89
+ 132 117
+ 398 1
= 399 132
imp 400 89
all 401
imp 402 89
= 17 0
v n6
* 405 1
= 406 5
imp 407 89
all 408
imp 409 89
= 1 117
refl 17
law 412
subst 411 17 0 279 413
spec 97 132 279
subst 410 0 17 414 415
intro 416
= 118 0
imp 418 89
all 419
imp 420 89
spec 251 17 279
+ 117 132
+ 423 1
+ 0 132
= 424 425
imp 426 89
all 427
imp 428 89
+ 132 5
+ 430 1
+ 0 5
= 431 432
imp 433 89
all 434
imp 435 89
= 133 0
imp 437 89
all 438
imp 439 89
imp 436 440
+ 360 5
+ 442 1
= 443 18
imp 444 89
all 445
imp 446 89
+ 360 1
= 448 17
imp 449 89
all 450
imp 451 89
imp 447 452
all 453
spec 159 17 279
spec 454 0 455
spec 441 117 456
= 399 425
imp 458 89
all 459
imp 460 89
= 424 398
imp 462 89
all 463
imp 464 89
+ 132 360
+ 466 1
+ 360 132
= 467 468
imp 469 89
all 470
imp 471 89
+ 468 1
= 473 5
imp 474 89
all 475
imp 476 89
= 467 5
imp 478 89
all 479
imp 480 89
imp 477 481
imp 472 482
+ 0 117
+ 360 405
+ 485 1
= 486 17
imp 487 89
all 488
imp 489 89
= 486 5
imp 491 89
all 492
imp 493 89
imp 113 494
imp 490 495
all 496
+ 17 117
spec 130 498 279
spec 497 389 499
spec 483 484 500
= 498 389
= 423 1
imp 503 481
spec 115 498 279
spec 504 389 505
= 1 398
+ 1 132
= 133 508
spec 15 117 279
spec 509 17 510
refl 389
law 512
subst 507 389 498 511 513
mp 502 506 514
mp 465 501 515
= 133 425
imp 517 89
all 518
imp 519 89
= 473 360
imp 521 89
all 522
imp 523 89
= 448 5
imp 525 89
all 526
imp 527 89
imp 528 477
imp 524 529
+ 405 360
+ 531 1
= 532 17
imp 533 89
all 534
imp 535 89
= 532 5
imp 537 89
all 538
imp 539 89
imp 113 540
imp 536 541
all 542
spec 130 389 279
spec 543 117 544
spec 530 484 545
mp 403 546 279
= 117 484
= 132 1
imp 549 528
spec 115 117 279
spec 550 484 551
= 1 425
spec 3 117 279
refl 484
law 555
subst 553 484 117 554 556
mp 548 552 557
mp 520 547 558
mp 461 516 559
mp 429 457 560
mp 421 422 561
mp 404 417 562
intro 563
+ 361 1
= 565 132
imp 566 89
all 567
imp 568 89
= 399 361
imp 570 89
all 571
imp 572 89
* 405 17
= 473 574
imp 575 89
all 576
imp 577 89
+ 574 1
= 579 5
imp 580 89
all 581
imp 582 89
imp 583 477
imp 578 584
spec 543 338 544
spec 585 117 586
= 389 338
= 398 1
imp 589 477
spec 115 389 279
spec 590 338 591
= 1 361
refl 338
law 594
subst 593 338 389 279 595
mp 588 592 596
mp 573 587 597
* 360 17
+ 599 1
= 600 132
imp 601 89
all 602
imp 603 89
= 565 599
imp 605 89
all 606
imp 607 89
* 405 117
= 579 609
imp 610 89
all 611
imp 612 89
+ 609 1
= 614 5
imp 615 89
all 616
imp 617 89
imp 618 583
imp 613 619
v n7
* 621 117
+ 622 1
= 623 17
imp 624 89
all 625
imp 626 89
= 623 5
imp 628 89
all 629
imp 630 89
imp 113 631
imp 627 632
all 633
spec 130 338 279
spec 634 349 635
spec 620 117 636
= 448 360
imp 638 89
all 639
imp 640 89
+ 405 1
= 642 405
imp 643 89
all 644
imp 645 89
* 405 5
= 579 647
imp 648 89
all 649
imp 650 89
imp 113 651
imp 646 652
+ 621 1
= 654 621
imp 655 89
all 656
imp 657 89
* 621 17
+ 659 1
* 621 5
= 660 661
imp 662 89
all 663
imp 664 89
imp 113 665
imp 658 666
all 667
v n8
+ 669 1
= 670 117
imp 671 89
all 672
imp 673 89
* 669 17
+ 675 1
= 676 140
imp 677 89
all 678
imp 679 89
imp 113 680
imp 674 681
all 682
all 683
spec 149 132 279
spec 684 132 685
spec 668 1 686
spec 653 5 687
spec 102 132 279
mp 641 688 689
imp 126 89
= 8 117
imp 692 89
all 693
imp 694 89
imp 691 695
spec 191 5 279
spec 696 1 697
mp 185 698 279
mp 189 690 699
mp 608 637 700
= 349 117
= 599 1
imp 703 618
spec 115 349 279
spec 704 117 705
mp 702 706 279
mp 604 701 707
mp 569 598 708
mp 403 564 709
mp 397 279 710
intro 711
= 406 132
imp 713 89
all 714
imp 715 89
spec 714 1 279
+ 132 393
= 718 398
+ 1 647
= 720 508
= 647 132
imp 721 722
+ 1 659
= 724 13
= 659 5
imp 725 726
all 727
spec 46 393 279
spec 728 117 729
spec 723 132 730
+ 360 647
= 732 1
+ 599 393
+ 609 647
= 735 1
* 360 25
* 405 151
= 738 1
= 738 406
refl 737
law 741
subst 740 25 5 279 742
subst 739 361 398 279 743
= 1 738
* 405 118
+ 609 406
= 746 747
* 621 8
* 621 1
+ 661 750
= 749 751
all 752
spec 74 360 279
spec 753 17 754
spec 748 1 755
subst 745 737 734 756 742
subst 736 737 398 744 757
= 732 720
= 1 609
refl 599
law 761
subst 760 599 132 279 762
refl 718
law 764
subst 759 132 599 763 765
subst 733 734 398 758 766
mp 719 731 767
mp 394 717 768
intro 769
mp 716 279 770
intro 771
gen 772
mp 112 279 773
intro 774
dne 775
mp 397 279 776
intro 777
mp 185 712 778
intro 779
dne 780
mp 397 279 781
intro 782
gen 783
mp 392 279 784
intro 785
dne 786
mp 388 279 787
intro 788
gen 789
mp 256 279 790
intro 791
dne 792
intro 793
intro 794
gen 795
gen 796
gen 797
mp 270 384 798
intro 799
spec 204 1 279
spec 203 0 801
mp 250 802 279
spec 107 1 279
mp 107 803 804
intro 805
gen 806
mp 252 800 807
intro 808
spec 238 1 279
spec 237 51 810
mp 243 811 279
spec 92 1 279
mp 92 812 813
intro 814
gen 815
mp 246 809 816
intro 817
= 5 0
imp 819 89
= 17 1
imp 695 821
imp 126 822
spec 204 5 279
spec 823 1 824
imp 177 126
imp 265 826
spec 224 5 279
spec 827 1 828
mp 221 829 279
mp 177 830 279
mp 113 825 831
spec 224 1 279
spec 223 5 833
mp 235 834 279
mp 820 835 279
mp 189 832 836
mp 109 279 837
intro 838
= 1 5
= 1 17
refl 5
law 842
subst 841 5 0 279 843
subst 109 0 5 844 279
intro 845
= 48 17
imp 847 89
all 848
imp 849 89
spec 230 5 279
= 59 117
imp 852 89
all 853
imp 854 89
subst 855 1 0 279 279
mp 850 851 856
mp 819 846 857
refl 1
law 859
subst 840 1 5 858 860
mp 109 279 861
intro 862
mp 177 839 863
intro 864
dne 865
mp 109 279 866
intro 867
subst 840 1 0 279 860
subst 821 0 1 869 279
intro 870
spec 230 1 279
subst 235 5 0 279 279
mp 229 872 873
mp 176 871 874
mp 109 279 875
intro 876
mp 820 868 877
intro 878
dne 879
intro 880
intro 881
gen 882
gen 883
mp 239 818 884
intro 885
spec 49 1 279
* 0 5
= 1 888
refl 48
law 890
subst 889 48 5 279 891
subst 821 48 0 887 892
mp 819 279 893
intro 894
gen 895
mp 228 279 896
intro 897
dne 898
intro 899
gen 900
mp 231 886 901
intro 902
+ 140 1
= 904 17
imp 905 89
all 906
imp 907 89
= 118 140
imp 909 89
all 910
imp 911 89
= 133 138
imp 913 89
all 914
imp 915 89
= 139 5
imp 917 89
all 918
imp 919 89
= 133 5
imp 921 89
all 922
imp 923 89
imp 920 924
imp 916 925
imp 113 528
imp 452 927
all 928
spec 130 17 279
spec 929 70 930
spec 926 5 931
= 133 349
imp 933 89
all 934
imp 935 89
imp 210 936
spec 216 17 279
spec 937 1 938
= 0 1
imp 940 89
imp 941 210
imp 107 942
spec 200 0 279
spec 943 1 944
mp 107 945 804
refl 0
law 947
subst 176 0 1 279 948
mp 176 279 949
intro 950
mp 941 946 951
mp 210 939 952
mp 912 932 953
= 140 1
imp 955 920
spec 115 70 279
spec 956 5 957
mp 218 958 279
mp 908 954 959
intro 960
* 17 0
mul0 17
law 963
= 140 253
refl 70
law 966
subst 965 1 0 279 967
subst 955 962 0 964 968
= 1 140
subst 970 70 5 279 967
subst 821 70 0 969 971
mp 819 279 972
intro 973
mp 177 961 974
mp 122 279 975
intro 976
gen 977
mp 220 279 978
intro 979
dne 980
intro 981
intro 982
gen 983
gen 984
mp 225 903 985
intro 986
* 17 51
+ 988 1
= 989 69
imp 990 89
all 991
imp 992 89
= 25 988
imp 994 89
all 995
imp 996 89
* 117 51
= 118 998
imp 999 89
all 1000
imp 1001 89
+ 998 1
= 1003 5
imp 1004 89
all 1005
imp 1006 89
imp 1007 126
imp 1002 1008
= 133 17
imp 1010 89
all 1011
imp 1012 89
imp 113 924
imp 1013 1014
all 1015
* 5 51
spec 130 5 279
spec 1016 1017 1018
spec 1009 59 1019
= 5 1017
imp 821 126
spec 115 5 279
spec 1022 1017 1023
= 1 988
spec 53 5 279
refl 1017
law 1027
subst 1025 1017 5 1026 1028
mp 1021 1024 1029
mp 997 1020 1030
= 25 17
imp 1032 89
all 1033
imp 1034 89
= 118 117
imp 1036 89
all 1037
imp 1038 89
= 1003 140
imp 1040 89
all 1041
imp 1042 89
imp 210 1043
imp 1039 1044
= 133 132
imp 1046 89
all 1047
imp 1048 89
= 139 349
imp 1050 89
all 1051
imp 1052 89
imp 113 1053
imp 1049 1054
all 1055
= 448 117
imp 1057 89
all 1058
imp 1059 89
= 600 140
imp 1061 89
all 1062
imp 1063 89
imp 113 1064
imp 1060 1065
all 1066
all 1067
spec 149 5 279
spec 1068 5 1069
spec 1056 51 1070
spec 1045 1 1071
spec 102 5 279
mp 1035 1072 1073
mp 210 1074 279
mp 993 1031 1075
intro 1076
gen 1077
gen 1078
mp 217 987 1079
intro 1080
= 162 17
imp 1082 89
all 1083
imp 1084 89
spec 174 5 279
s 117
+ 1087 1
= 1088 17
imp 1089 89
all 1090
imp 1091 89
= 1088 5
imp 1093 89
all 1094
imp 1095 89
imp 113 1096
imp 1092 1097
s 132
+ 1099 1
= 1100 17
imp 1101 89
all 1102
imp 1103 89
= 1100 5
imp 1105 89
all 1106
imp 1107 89
imp 113 1108
imp 1104 1109
all 1110
spec 130 6 279
spec 1111 1 1112
spec 1098 5 1113
imp 821 89
imp 1115 1096
imp 126 1116
spec 200 5 279
spec 1117 1 1118
mp 113 1119 279
mp 193 1120 279
mp 197 1114 1121
mp 189 1122 279
mp 1085 1086 1123
intro 1124
dne 1125
intro 1126
intro 1127
gen 1128
gen 1129
mp 205 1081 1130
intro 1131
spec 183 1 279
mp 177 1133 279
= 1100 117
imp 1135 89
all 1136
imp 1137 89
spec 1136 1 279
+ 1099 5
= 1140 1
+ 132 17
= 1 1142
refl 151
law 1144
subst 1143 151 17 279 1145
subst 411 17 151 1146 413
= 1140 133
subst 841 5 178 279 843
+ 1 117
+ 51 1150
+ 117 178
+ 132 6
= 1 1153
= 1153 1
+ 117 206
+ 51 5
+ 132 1157
= 1158 1
+ 51 118
+ 51 430
= 1161 206
spec 509 1 510
refl 1160
law 1164
subst 1162 118 1150 1163 1165
+ 132 206
+ 51 133
= 1167 1168
+ 360 8
+ 5 448
= 1170 1171
all 1172
spec 34 117 279
spec 1173 51 1174
spec 1169 1 1175
subst 1159 1160 1151 1166 1176
= 1153 133
= 6 1
+ 1 51
spec 15 1 279
spec 14 51 1181
+ 5 51
= 1 1183
= 1183 1
+ 1 0
s 1186
+ 5 0
s 1188
= 1189 178
add0 1
law 1191
refl 1187
law 1193
subst 1190 1186 1 1192 1194
addS 1 0
law 1196
subst 1185 1187 178 1195 1197
refl 1180
law 1199
subst 1184 1180 178 1198 1200
subst 1179 1180 206 1182 1201
refl 1152
law 1203
subst 1178 178 206 1202 1204
subst 1155 1156 1151 1177 1205
subst 1154 1152 1151 1206 1204
+ 51 117
+ 1208 1
+ 51 132
+ 1210 5
= 1211 1
+ 1210 1
= 1213 1168
+ 1157 1
+ 51 8
= 1215 1216
all 1217
spec 23 51 279
spec 1218 117 1219
spec 1214 1 1220
subst 1212 1160 1151 1166 1221
= 1140 13
= 1099 1
+ 117 51
spec 509 51 510
+ 132 51
= 1 1227
= 1227 1
+ 117 0
s 1230
+ 132 0
s 1232
= 1233 178
add0 117
law 1235
refl 1231
law 1237
subst 1234 1230 117 1236 1238
addS 117 0
law 1240
subst 1229 1231 1087 1239 1241
refl 1225
law 1243
subst 1228 1225 1087 1242 1244
subst 1224 1225 1208 1226 1245
refl 1088
law 1247
subst 1223 1087 1208 1246 1248
subst 1141 1209 1151 1222 1249
subst 1141 1151 1152 1207 1250
subst 1148 178 5 1149 1251
subst 1141 151 17 1147 1252
mp 1089 1139 1253
intro 1254
mp 1138 279 1255
intro 1256
gen 1257
mp 181 1134 1258
intro 1259
dne 1260
mp 1092 279 1261
intro 1262
= 117 1
= 117 118
= 1 1230
+ 17 0
add0 17
law 1268
refl 1267
law 1270
subst 1266 1267 17 1269 1271
subst 1265 0 1 869 1272
subst 1264 25 5 279 1273
mp 37 279 1274
intro 1275
dne 1276
mp 1092 279 1277
intro 1278
mp 177 1263 1279
intro 1280
dne 1281
mp 1092 279 1282
intro 1283
gen 1284
mp 112 279 1285
intro 1286
dne 1287
intro 1288
intro 1289
gen 1290
gen 1291
mp 201 1132 1292
intro 1293
imp 197 89
= 8 161
imp 1296 89
all 1297
imp 1298 89
imp 1295 1299
all 1300
imp 191 1301
all 1302
imp 107 89
imp 1304 250
all 1305
ind 191
mp 107 279 804
intro 1308
dne 1309
intro 1310
gen 1311
mp 1306 1307 1312
= 25 1087
imp 1314 89
all 1315
imp 1316 89
= 8 1099
imp 1318 89
all 1319
imp 1320 89
spec 168 1 279
spec 167 17 1322
imp 924 89
= 8 132
imp 1325 89
all 1326
imp 1327 89
imp 1324 1328
spec 1329 1 279
= 1100 6
imp 1331 89
all 1332
imp 1333 89
imp 924 1334
spec 168 17 279
spec 1335 1 1336
mp 126 1337 279
subst 1108 178 5 1149 1338
mp 1092 279 1339
intro 1340
mp 691 1330 1341
mp 695 1323 1342
subst 1321 178 5 1149 1343
mp 1317 279 1344
intro 1345
gen 1346
mp 181 1134 1347
intro 1348
dne 1349
mp 1299 279 1350
intro 1351
= 8 1087
imp 1353 89
all 1354
imp 1355 89
spec 107 6 279
subst 1356 0 1 869 1357
mp 1299 279 1358
intro 1359
mp 177 1352 1360
intro 1361
dne 1362
intro 1363
gen 1364
intro 1365
gen 1366
mp 1303 1313 1367
mp 192 1294 1368
intro 1369
= 178 0
imp 1371 89
= 6 178
imp 1373 89
all 1374
imp 1375 89
imp 1372 1376
imp 183 1377
all 1378
= 0 0
imp 1380 89
= 0 178
imp 1382 89
all 1383
imp 1384 89
imp 1381 1385
ind 183
mp 1380 279 948
intro 1388
dne 1389
intro 1390
mp 1386 1387 1391
= 178 178
spec 1374 1 279
refl 178
law 1395
mp 1393 1394 1396
intro 1397
intro 1398
intro 1399
gen 1400
mp 1379 1392 1401
mp 184 1370 1402
intro 1403
nz 1
law 1405
+ 5 178
= 1407 1188
+ 1 6
= 1409 1186
= 6 0
imp 1410 1411
+ 1 161
= 1413 13
= 161 5
imp 1414 1415
all 1416
spec 46 178 279
spec 1417 0 1418
spec 1412 5 1419
+ 17 6
= 1421 1
+ 161 5
= 1423 1
= 1 1267
add0 5
law 1426
refl 1188
law 1428
subst 1425 1188 5 1427 1429
subst 1424 5 1188 1430 279
+ 51 13
= 1 1423
+ 51 17
+ 1434 5
= 1435 1
+ 51 18
= 1437 206
= 25 42
spec 15 5 279
spec 1439 1 1440
refl 1216
law 1442
subst 1438 8 13 1441 1443
+ 1434 1
+ 51 25
= 1445 1446
spec 1218 5 1219
spec 1447 1 1448
subst 1436 1216 1432 1444 1449
= 1423 13
= 161 1
spec 1439 51 1440
+ 17 51
= 1 1454
= 1454 1
s 1267
= 1457 178
refl 1189
law 1459
subst 1458 1188 5 1427 1460
addS 5 0
law 1462
subst 1456 1189 6 1461 1463
refl 1183
law 1465
subst 1455 1183 6 1464 1466
subst 1452 1183 1157 1453 1467
refl 7
law 1469
subst 1451 6 1157 1468 1470
subst 1424 1215 1432 1450 1471
subst 1433 7 1432 1472 1470
+ 5 206
+ 17 1157
= 1475 1
+ 17 206
= 1477 1446
+ 117 8
+ 5 118
= 1479 1480
all 1481
spec 34 5 279
spec 1482 51 1483
spec 1478 1 1484
subst 1476 1216 1432 1444 1485
= 1421 25
refl 1407
law 1488
subst 1487 178 206 1202 1489
subst 1422 1474 1432 1486 1490
subst 1422 1432 7 1473 1491
subst 1422 7 1188 1431 1492
mp 1408 1420 1493
mp 1371 1406 1494
mp 89 279 1495
intro 1496
gen 1497
mp 172 279 1498
intro 1499
dne 1500
intro 1501
gen 1502
mp 175 1404 1503
intro 1504
= 1088 161
imp 1506 89
all 1507
imp 1508 89
spec 1507 1 279
+ 1087 5
= 1511 178
= 1 151
refl 25
law 1514
subst 1513 25 5 279 1515
subst 841 5 25 1516 843
= 1511 1
+ 51 42
s 25
s 151
= 1 1521
= 1521 1
+ 42 51
+ 5 117
+ 1525 51
= 1526 1
+ 1 1434
= 1474 1216
spec 34 1 279
spec 33 51 1530
spec 1529 17 1531
+ 1 1454
+ 5 1225
= 1534 8
= 118 1150
spec 15 17 279
spec 1536 51 1537
refl 1533
law 1539
subst 1535 1454 1434 1538 1540
+ 1525 1
= 1542 1480
spec 23 1 279
spec 22 17 1544
spec 1543 51 1545
subst 1527 1533 1528 1541 1546
subst 1527 1528 1519 1532 1547
s 42
= 1 1526
+ 42 0
s 1551
+ 1525 0
s 1553
= 1554 178
add0 42
law 1556
refl 1552
law 1558
subst 1555 1551 42 1557 1559
addS 42 0
law 1561
subst 1527 1552 1549 1560 1562
refl 1524
law 1564
subst 1550 1524 1549 1563 1565
= 1521 178
spec 1536 1 1537
refl 1520
law 1569
subst 1567 25 42 1568 1570
subst 1523 1549 1524 1566 1571
subst 1523 1524 1519 1548 1572
subst 1522 1520 1519 1573 1570
+ 1208 5
= 1575 1
+ 51 151
= 1577 206
refl 1446
law 1579
subst 1578 25 42 1568 1580
= 1209 1160
spec 1218 17 1219
spec 1582 1 1583
subst 1576 1446 1519 1581 1584
= 1511 13
= 1087 1
= 1 1225
= 1225 1
= 1231 178
refl 1457
law 1591
subst 1590 1267 17 1269 1592
addS 17 0
law 1594
subst 1589 1457 161 1593 1595
refl 1454
law 1597
subst 1588 1454 161 1596 1598
subst 1587 1454 1434 1538 1599
refl 162
law 1601
subst 1586 161 1434 1600 1602
subst 1518 1445 1519 1585 1603
subst 1518 1519 1520 1574 1604
subst 1512 25 5 1517 1605
mp 163 1510 1606
intro 1607
mp 1509 279 1608
intro 1609
gen 1610
mp 112 279 1611
intro 1612
dne 1613
intro 1614
gen 1615
gen 1616
mp 169 1505 1617
intro 1618
spec 135 1 279
+ 118 5
= 1621 18
= 431 118
= 430 117
imp 1623 1624
+ 360 17
+ 1626 1
= 1627 8
= 1626 5
imp 1628 1629
all 1630
spec 40 118 279
spec 1631 17 1632
spec 1625 5 1633
+ 430 17
= 1635 1
+ 1 1525
+ 1142 5
= 1 1638
= 1638 1
+ 17 132
+ 1641 5
= 1642 1
+ 5 1150
spec 1482 1 1483
spec 32 117 1645
+ 17 430
= 1647 25
refl 1480
law 1649
subst 1648 118 1150 1163 1650
+ 1641 1
+ 17 133
= 1652 1653
= 152 1479
all 1655
spec 23 5 279
spec 1656 117 1657
spec 1654 1 1658
subst 1643 1480 1644 1651 1659
subst 1643 1644 1637 1646 1660
= 1638 13
spec 509 5 510
refl 152
law 1664
subst 1662 151 1525 1663 1665
subst 1640 1542 1637 1661 1666
subst 1639 152 1637 1667 1665
+ 1150 5
+ 5 132
+ 1670 17
= 1671 1
+ 1 151
+ 5 1142
= 1674 8
refl 1673
law 1676
subst 1675 151 1525 1663 1677
+ 1670 1
+ 5 133
= 1679 1680
spec 22 117 1544
spec 1681 5 1682
subst 1672 1673 1637 1678 1683
= 1635 42
refl 1621
law 1686
subst 1685 118 1150 1163 1687
subst 1636 1669 1637 1684 1688
subst 1636 1637 152 1668 1689
subst 1636 152 18 279 1690
mp 1622 1634 1691
mp 119 1620 1692
intro 1693
mp 137 279 1694
intro 1695
gen 1696
mp 155 279 1697
intro 1698
dne 1699
intro 1700
gen 1701
gen 1702
gen 1703
mp 160 1619 1704
intro 1705
* 360 117
+ 1707 1
= 1708 138
imp 1709 89
all 1710
imp 1711 89
* 405 132
+ 1713 1
= 1714 1707
imp 1715 89
all 1716
imp 1717 89
* 5 117
+ 1719 338
+ 1707 1720
= 1721 138
spec 1716 1720 279
* 17 132
+ 1724 64
+ 1713 1725
= 1726 308
= 1 360
+ 405 17
= 1 1729
refl 442
law 1731
subst 1730 442 132 279 1732
refl 132
law 1734
subst 1728 132 442 1733 1735
* 1729 5
+ 1724 1737
+ 1713 1738
* 1729 1
= 1739 1740
= 1 430
refl 118
law 1743
subst 1742 118 17 279 1744
subst 411 17 118 1745 413
= 1739 1
* 1 360
* 117 360
+ 1719 1749
+ 1748 1750
+ 64 1751
* 442 118
* 1729 430
= 1 1754
= 1754 1
+ 5 360
* 1757 1150
+ 17 405
* 1759 1670
= 1760 1
+ 64 1719
+ 1748 1749
+ 1762 1763
+ 306 1724
* 5 405
* 132 405
+ 1766 1767
+ 1765 1768
= 1769 1
+ 1719 1763
+ 64 1771
+ 1724 1768
+ 306 1773
+ 306 1
= 1774 1775
+ 1766 1
+ 1724 1777
+ 1724 1
+ 1766 1779
= 1778 1780
+ 1749 8
+ 1749 1
+ 5 1783
= 1782 1784
all 1785
spec 34 1719 279
spec 1786 1748 1787
spec 1781 1749 1788
refl 1772
law 1790
subst 1776 1771 1751 1789 1791
+ 1765 1
+ 306 1779
= 1793 1794
* 17 117
+ 1796 5
+ 1797 1
+ 1796 8
= 1798 1799
all 1800
spec 23 64 279
spec 1801 1719 1802
spec 1795 1763 1803
subst 1770 1772 1752 1792 1804
* 5 1150
* 360 1150
+ 1806 1807
* 17 1670
* 405 1670
+ 1809 1810
= 1811 1
+ 1762 1807
+ 1765 1810
= 1814 1793
= 1810 1
+ 393 1707
+ 647 1713
= 1818 1
+ 1748 1707
+ 1766 1713
= 1821 1777
* 1 405
= 406 1823
spec 66 360 279
spec 1824 117 1825
refl 1820
law 1827
subst 1822 1707 1749 1826 1828
+ 1 1713
= 1818 1830
spec 1824 1 1825
refl 1817
law 1833
subst 1831 393 1748 1832 1834
subst 1819 1820 1763 1829 1835
* 405 8
+ 647 406
= 1837 1838
spec 753 1 754
spec 1839 117 1840
subst 1816 1817 1763 1836 1841
refl 1813
law 1843
subst 1815 1807 1763 1842 1844
+ 1 1810
= 1811 1846
= 1809 1
+ 59 1719
+ 69 1724
+ 1 1724
= 1850 1851
= 70 351
spec 66 5 279
spec 1853 1 1854
refl 1849
law 1856
subst 1852 59 64 1855 1857
* 117 8
+ 140 253
= 1859 1860
all 1861
spec 74 5 279
spec 1862 1 1863
spec 72 117 1864
subst 1848 1849 1762 1858 1865
refl 1808
law 1867
subst 1847 1806 1762 1866 1868
subst 1812 1813 1764 1845 1869
* 1759 1
+ 70 406
= 1871 1872
* 151 1
+ 253 59
= 1874 1875
all 1876
spec 80 5 279
spec 1877 360 1878
spec 1873 1150 1879
subst 1761 1808 1764 1870 1880
subst 1761 1764 1752 1805 1881
* 1757 118
* 1759 430
= 1884 1871
refl 1883
law 1886
subst 1885 118 1150 1163 1887
* 1 430
= 1754 1889
+ 1 405
= 642 1891
spec 15 360 279
spec 1892 5 1893
refl 1753
law 1895
subst 1890 442 1757 1894 1896
subst 1756 1883 1758 1888 1897
subst 1756 1758 1752 1882 1898
subst 1755 1753 1752 1899 1896
+ 1748 1719
+ 64 1901
+ 1749 1902
+ 1766 1724
+ 306 1904
+ 1767 1905
= 1906 1
+ 1749 1901
+ 64 1908
+ 1767 1904
+ 306 1910
= 1911 1775
= 1910 1
+ 1749 1719
+ 1748 1914
+ 1767 1724
+ 1766 1916
= 1917 1777
+ 1767 1
+ 1 1767
= 1919 1920
spec 15 1749 279
spec 1921 1719 1922
refl 1915
law 1924
subst 1918 1914 1750 1923 1925
+ 1767 1777
+ 1766 1919
= 1927 1928
* 360 621
+ 1930 8
+ 1930 1
+ 5 1932
= 1931 1933
all 1934
spec 34 1749 279
spec 1935 1748 1936
spec 1929 1719 1937
subst 1913 1915 1751 1926 1938
refl 1909
law 1940
subst 1912 1908 1751 1939 1941
+ 1767 1775
+ 306 1919
= 1943 1944
spec 1935 64 1936
spec 1945 1901 1946
subst 1907 1909 1752 1942 1947
* 442 1
+ 1719 1949
+ 1749 1950
+ 1767 1738
= 1952 1919
= 1738 1
+ 64 1748
+ 1719 1955
+ 306 1766
+ 1724 1957
= 1958 1
+ 1719 1748
+ 64 1960
+ 1724 1766
+ 306 1962
= 1963 1775
= 1779 1851
spec 15 1719 279
spec 1965 1748 1966
refl 1961
law 1968
subst 1964 1960 1901 1967 1969
+ 1724 1775
= 1971 1794
spec 1786 64 1787
spec 1972 1748 1973
subst 1959 1961 1902 1970 1974
= 1738 1779
= 1737 1
* 1757 1
* 1759 5
= 1979 1
+ 59 393
+ 69 647
= 1982 1
+ 64 393
+ 306 647
= 1985 1775
refl 1984
law 1987
subst 1986 393 1748 1832 1988
= 1982 720
refl 1981
law 1991
subst 1990 59 64 1855 1992
subst 1983 1984 1955 1989 1993
spec 1873 1 1879
subst 1980 1981 1955 1994 1995
= 1737 64
refl 1949
law 1998
subst 1997 442 1757 1894 1999
subst 1977 1978 1955 1996 2000
refl 1950
law 2002
subst 1976 1949 1955 2001 2003
subst 1954 1956 1902 1975 2004
refl 1951
law 2006
subst 1953 1950 1902 2005 2007
+ 1 1738
= 1739 2009
+ 1707 1950
refl 2011
law 2012
subst 2010 1707 1749 1826 2013
subst 1747 1951 1903 2008 2014
subst 1747 1903 1752 1948 2015
subst 1747 1752 1753 1900 2016
subst 1741 118 17 1746 2017
subst 1727 442 132 1736 2018
mp 1722 1723 2019
intro 2020
mp 1718 279 2021
intro 2022
gen 2023
mp 121 279 2024
intro 2025
dne 2026
mp 1712 279 2027
intro 2028
gen 2029
mp 136 279 2030
intro 2031
dne 2032
intro 2033
intro 2034
gen 2035
gen 2036
gen 2037
gen 2038
mp 150 1706 2039
intro 2040
+ 132 8
= 2042 17
spec 1058 8 279
+ 360 18
= 2045 1
= 2045 13
= 1 132
= 1 1626
refl 430
law 2050
subst 2049 430 117 279 2051
refl 117
law 2053
subst 2048 117 430 2052 2054
+ 1 1670
+ 1626 5
= 1 2057
= 2057 1
+ 17 360
+ 2060 5
= 2061 1
+ 5 508
spec 32 132 1645
+ 17 442
= 2065 25
+ 1 360
= 448 2067
spec 15 132 279
spec 2068 1 2069
refl 1680
law 2071
subst 2066 133 508 2070 2072
+ 2060 1
+ 17 448
= 2074 2075
spec 1656 132 1657
spec 2076 1 2077
subst 2062 1680 2063 2073 2078
subst 2062 2063 2056 2064 2079
= 2057 13
spec 2068 5 2069
refl 431
law 2083
subst 2081 430 1670 2082 2084
subst 2059 1679 2056 2080 2085
subst 2058 431 2056 2086 2084
+ 132 13
+ 5 17
+ 360 2089
= 2090 1
+ 1 430
+ 5 1626
= 2093 8
refl 2092
law 2095
subst 2094 430 1670 2082 2096
+ 405 8
+ 5 642
= 2098 2099
all 2100
spec 34 132 279
spec 2101 1 2102
spec 1172 5 2103
subst 2091 2092 2056 2097 2104
= 2045 448
refl 2042
law 2107
subst 2106 8 13 1441 2108
subst 2046 2088 2056 2105 2109
subst 2046 2056 431 2087 2110
subst 2047 430 117 2055 2111
subst 2046 118 17 1746 2112
mp 2043 2044 2113
intro 2114
mp 1060 279 2115
intro 2116
gen 2117
mp 121 279 2118
intro 2119
dne 2120
mp 1013 279 2121
intro 2122
gen 2123
mp 121 279 2124
intro 2125
dne 2126
intro 2127
intro 2128
gen 2129
gen 2130
gen 2131
mp 131 2041 2132
intro 2133
= 1188 1
spec 111 0 279
= 1267 1
subst 2137 5 1 279 1427
mp 2135 2136 2138
intro 2139
intro 2140
gen 2141
gen 2142
mp 116 2134 2143
intro 2144
spec 105 1 279
spec 3 1 279
mp 3 2146 2147
intro 2148
gen 2149
mp 108 2145 2150
intro 2151
= 1186 1
spec 100 0 279
mp 2153 2154 1192
intro 2155
gen 2156
mp 103 2152 2157
intro 2158
* 1 0
= 2160 0
spec 95 0 279
mul0 1
law 2163
mp 2161 2162 2164
intro 2165
gen 2166
mp 98 2159 2167
intro 2168
spec 90 1 279
spec 56 1 279
mp 56 2170 2171
intro 2172
gen 2173
mp 93 2169 2174
intro 2175
* 69 178
* 5 178
* 17 2178
= 2177 2179
imp 84 2180
all 2181
* 59 0
* 5 2160
= 2183 2184
ind 84
* 69 0
= 2187 1
* 5 0
= 962 70
= 1 2189
refl 2160
law 2192
subst 2191 2160 0 2164 2193
refl 2189
law 2195
subst 2190 0 2160 2194 2196
= 1 962
mul0 5
law 2199
subst 2198 2189 0 2200 2196
subst 940 2189 2184 2197 2201
mul0 59
law 2203
subst 2188 0 2184 2202 2204
mp 2185 2186 2205
* 281 6
= 2207 1
+ 82 69
* 281 5
+ 2210 281
= 2211 1
+ 83 69
* 117 69
+ 2214 281
= 2215 1
+ 59 5
* 17 2217
+ 69 17
* 117 2219
= 2220 253
* 17 6
= 1 2222
mulS 5 1
law 2224
refl 2178
law 2226
subst 2223 2178 2217 2225 2227
refl 2218
law 2229
subst 2221 2217 2178 2228 2230
= 1 2220
+ 69 1
* 117 2233
+ 2214 253
= 2234 2235
* 132 8
+ 349 338
= 2237 2238
all 2239
spec 74 17 279
spec 2240 59 2241
spec 2236 5 2242
subst 2232 2218 2213 2243 2230
subst 2216 2218 2179 2231 2244
+ 1 281
= 2211 2246
refl 2209
law 2248
subst 2247 82 83 279 2249
subst 2212 2213 2179 2245 2250
mulS 69 1
law 2252
subst 2208 2209 2179 2251 2253
intro 2254
gen 2255
mp 2182 2206 2256
gen 2257
gen 2258
mp 87 2176 2259
intro 2260
* 389 5
= 2262 1
* 1 18
* 5 389
= 2265 1
+ 351 64
+ 1719 306
= 2268 1
+ 70 64
+ 140 306
= 2271 904
spec 66 1 279
spec 65 5 2273
refl 2270
law 2275
subst 2272 64 59 2274 2276
+ 1 306
= 2268 2278
spec 65 17 2273
refl 2267
law 2281
subst 2279 351 70 2280 2282
subst 2269 2270 77 2277 2283
* 5 118
+ 1719 59
= 2285 2286
spec 74 1 279
spec 73 17 2288
spec 2287 5 2289
subst 2266 2267 77 2284 2290
* 389 1
* 1 389
= 2292 2293
spec 66 18 279
spec 2294 1 2295
subst 2263 2264 77 2291 2296
gen 2297
gen 2298
gen 2299
mp 81 2261 2300
intro 2301
* 17 1407
* 17 178
+ 69 2304
= 2303 2305
imp 72 2306
all 2307
* 5 1186
+ 59 2189
= 2309 2310
ind 72
* 17 1188
= 2313 1
= 69 1
+ 59 0
+ 69 0
= 2317 2233
refl 2316
law 2319
subst 2318 0 2189 2201 2320
= 1 2317
add0 59
law 2323
subst 2322 2316 59 2324 2320
subst 2315 2316 2310 2321 2325
= 2313 70
refl 2309
law 2328
subst 2327 1186 1 1192 2329
subst 2314 59 2310 2326 2330
mp 2311 2312 2331
* 117 1421
= 2333 1
* 17 9
s 18
* 117 2336
= 2337 1
+ 68 17
* 117 18
+ 2340 117
= 2341 1
+ 71 17
+ 281 140
+ 2344 117
= 2345 1
+ 70 17
+ 69 2347
+ 140 117
+ 281 2349
+ 281 1
= 2350 2351
* 117 6
= 1 2353
mulS 17 1
law 2355
refl 2304
law 2357
subst 2354 2304 2347 2356 2358
refl 2348
law 2360
subst 2352 2347 2304 2359 2361
+ 2344 1
+ 281 904
= 2363 2364
+ 296 1
+ 291 8
= 2366 2367
all 2368
spec 23 69 279
spec 2369 70 2370
spec 2365 17 2371
subst 2346 2348 2305 2362 2372
= 2341 1150
refl 2339
law 2375
subst 2374 68 71 279 2376
subst 2342 2343 2305 2373 2377
mulS 17 8
law 2379
subst 2338 2339 2305 2378 2380
= 2333 253
addS 5 1
law 2383
refl 2303
law 2385
subst 2382 1407 9 2384 2386
subst 2334 2335 2305 2381 2387
intro 2388
gen 2389
mp 2308 2332 2390
gen 2391
gen 2392
mp 75 2302 2393
intro 2394
* 178 5
= 2178 2396
imp 65 2397
all 2398
= 2160 48
ind 65
= 2189 1
subst 889 48 0 887 891
subst 2402 0 48 2403 2164
mp 2400 2401 2404
= 2222 1
= 2219 1
+ 64 5
* 6 17
= 1 2409
spec 62 1 279
spec 61 5 2411
refl 2396
law 2413
subst 2410 2396 2408 2412 2414
= 2219 42
refl 2217
law 2417
subst 2416 59 64 279 2418
subst 2407 2408 2396 2415 2419
subst 2406 2217 2396 2420 2225
intro 2421
gen 2422
mp 2399 2405 2423
gen 2424
mp 67 2395 2425
intro 2426
* 6 178
+ 2178 178
= 2428 2429
imp 61 2430
all 2431
* 178 0
+ 2160 0
= 2433 2434
ind 61
* 6 0
= 2437 1
+ 2189 0
= 1 2439
add0 2160
law 2441
refl 2434
law 2443
subst 2440 2434 2160 2442 2444
subst 940 2160 2434 2445 2194
mul0 178
law 2447
subst 2438 0 2434 2446 2448
mp 2435 2436 2449
* 161 6
= 2451 1
+ 58 6
* 161 5
+ 2454 161
= 2455 1
+ 60 6
+ 69 5
+ 2458 161
= 2459 1
+ 60 5
s 2461
+ 2458 17
s 2463
= 2464 1
+ 2217 1
s 2466
+ 2219 5
s 2468
= 2469 1
+ 2217 178
+ 2219 6
= 2472 1409
refl 2471
law 2474
subst 2473 2217 2178 2228 2475
= 1 2472
addS 2217 1
law 2478
subst 2477 2471 2467 2479 2475
subst 2470 2471 2429 2476 2480
= 2464 178
+ 2458 1
+ 2233 5
= 2483 2484
+ 281 5
+ 2486 1
+ 2351 5
= 2487 2488
all 2489
spec 29 59 279
spec 2490 1 2491
spec 2485 5 2492
refl 2462
law 2494
subst 2482 2461 2466 2493 2495
subst 2465 2467 2429 2481 2496
addS 60 5
law 2498
subst 2460 2462 2429 2497 2499
= 2455 1413
refl 2453
law 2502
subst 2501 58 60 279 2503
subst 2456 2457 2429 2500 2504
mulS 6 1
law 2506
subst 2452 2453 2429 2505 2507
intro 2508
gen 2509
mp 2432 2450 2510
gen 2511
mp 63 2427 2512
intro 2513
* 51 178
= 2515 178
imp 56 2516
all 2517
* 51 0
= 2519 0
ind 56
mul0 51
law 2522
mp 2520 2521 2523
* 51 6
= 2525 1
+ 55 51
* 51 5
+ 2528 51
= 2529 1
+ 55 0
s 2531
+ 2528 0
s 2533
= 2534 1
s 55
s 2528
= 2537 178
refl 2536
law 2539
subst 2538 55 1 279 2540
= 2534 178
add0 55
law 2543
refl 2532
law 2545
subst 2542 2531 55 2544 2546
subst 2535 2536 178 2541 2547
addS 55 0
law 2549
subst 2530 2532 178 2548 2550
mulS 51 1
law 2552
subst 2526 2527 178 2551 2553
intro 2554
gen 2555
mp 2518 2524 2556
mp 57 2514 2557
intro 2558
= 1017 1
+ 2160 1
+ 2189 5
= 2562 1
= 2562 13
refl 2561
law 2565
subst 2564 2160 0 2164 2566
subst 2563 2 1 2147 2567
mulS 1 0
law 2569
subst 2560 2561 1 2568 2570
gen 2571
mp 54 2559 2572
intro 2573
* 0 178
= 2575 0
imp 49 2576
all 2577
* 0 0
= 2579 0
ind 49
mul0 0
law 2582
mp 2580 2581 2583
* 0 6
= 2585 1
+ 48 0
+ 888 0
= 2588 1
add0 48
law 2590
subst 2589 48 0 279 2591
mulS 0 1
law 2593
subst 2586 2587 0 2592 2594
intro 2595
gen 2596
mp 2578 2584 2597
mp 50 2574 2598
intro 2599
= 118 25
= 117 17
imp 2601 2602
= 133 8
= 132 5
imp 2604 2605
all 2606
spec 40 17 279
spec 2607 5 2608
spec 2603 1 2609
= 151 1
= 1525 1
spec 14 5 1181
subst 2612 13 8 2613 279
subst 2611 42 8 2614 1568
mp 36 2610 2615
intro 2616
gen 2617
gen 2618
gen 2619
mp 47 2600 2620
intro 2621
+ 17 178
= 2623 1407
imp 2624 37
imp 38 2625
all 2626
= 1188 1186
imp 2628 109
ind 38
subst 2137 1186 1 1192 279
subst 821 1188 1 2631 1430
intro 2632
mp 2629 2630 2633
= 1520 9
inj 25 8
law 2636
+ 117 6
= 2638 1
subst 2639 1407 9 2384 279
= 1 2638
addS 17 1
law 2642
refl 2623
law 2644
subst 2641 2623 1520 2643 2645
subst 1523 2623 9 2640 2646
mp 2635 2637 2647
mp 36 279 2648
intro 2649
intro 2650
gen 2651
mp 2627 2634 2652
gen 2653
gen 2654
mp 41 2622 2655
intro 2656
+ 117 18
= 2658 1
+ 389 5
= 2660 1
+ 2089 1
+ 498 1
+ 17 118
= 2663 2664
spec 1656 17 1657
spec 2665 1 2666
= 2660 13
spec 1536 5 1537
refl 19
law 2670
subst 2668 18 2089 2669 2671
subst 2661 2662 31 2667 2672
= 1 2660
+ 389 1
+ 117 25
= 2675 2676
= 431 2042
all 2678
spec 23 17 279
spec 2679 5 2680
spec 2677 1 2681
subst 2674 19 20 2682 2671
subst 2659 19 31 2673 2683
gen 2684
gen 2685
gen 2686
mp 35 2657 2687
intro 2688
+ 17 13
+ 151 17
= 1 2691
spec 2679 1 2680
spec 1655 5 2693
refl 26
law 2695
subst 2692 26 2690 2694 2696
= 2658 118
refl 20
law 2699
subst 2698 8 13 1441 2700
subst 2659 2690 26 2697 2701
subst 2661 20 26 2702 2682
gen 2703
gen 2704
gen 2705
mp 30 2689 2706
intro 2707
+ 18 178
+ 17 1407
= 2709 2710
imp 21 2711
all 2712
+ 8 0
+ 5 1186
= 2714 2715
ind 21
+ 18 0
= 2718 1
= 18 25
= 1 1188
refl 1186
law 2722
subst 2721 1186 1 1192 2723
refl 8
law 2725
subst 2720 1 1186 2724 2726
add0 8
law 2728
subst 2719 8 2715 2727 2729
mp 2716 2717 2730
+ 389 6
= 2732 1
s 19
s 2660
= 2735 1
s 20
s 2658
= 2738 1
+ 17 9
+ 117 2336
= 2741 118
= 1 1421
subst 2743 1407 9 2384 1489
refl 2740
law 2745
subst 2742 9 1407 2744 2746
= 1 2741
addS 17 8
law 2749
subst 2748 2740 2737 2750 2746
subst 2739 2740 2710 2747 2751
= 2735 178
refl 2734
law 2754
subst 2753 19 20 279 2755
subst 2736 2737 2710 2752 2756
addS 18 1
law 2758
subst 2733 2734 2710 2757 2759
intro 2760
gen 2761
mp 2713 2731 2762
gen 2763
gen 2764
mp 24 2708 2765
intro 2766
+ 178 5
= 1407 2768
imp 14 2769
all 2770
= 1186 2
ind 14
= 1 432
refl 2
law 2775
subst 2774 2 1 2147 2776
subst 2135 1 2 2777 1192
mp 2772 2773 2778
= 2336 1
s 13
+ 6 17
= 1 2782
spec 11 1 279
spec 10 5 2784
refl 2768
law 2786
subst 2783 2768 2781 2785 2787
= 2336 178
refl 9
law 2790
subst 2789 8 13 279 2791
subst 2780 2781 2768 2788 2792
subst 1422 9 2768 2793 2384
intro 2794
gen 2795
mp 2771 2779 2796
gen 2797
mp 16 2767 2798
intro 2799
+ 6 178
s 1407
= 2801 2802
imp 10 2803
all 2804
+ 178 0
= 2806 1187
ind 10
+ 6 0
= 2809 1
subst 1373 1 1186 2724 1396
add0 178
law 2812
subst 2810 178 1187 2811 2813
mp 2807 2808 2814
+ 161 6
= 2816 1
s 7
s 1423
= 2819 1
s 9
s 2336
= 2822 178
refl 2821
law 2824
subst 2823 9 1407 2744 2825
= 2819 178
refl 2818
law 2828
subst 2827 7 9 279 2829
subst 2820 2821 2802 2826 2830
addS 6 1
law 2832
subst 2817 2818 2802 2831 2833
intro 2834
gen 2835
mp 2805 2815 2836
gen 2837
mp 12 2800 2838
intro 2839
+ 0 178
= 2841 178
imp 3 2842
all 2843
+ 0 0
= 2845 0
ind 3
add0 0
law 2848
mp 2846 2847 2849
+ 0 6
= 2851 1
s 2
s 432
= 2854 178
refl 2853
law 2856
subst 2855 2 1 279 2857
addS 0 1
law 2859
subst 2852 2853 178 2858 2860
intro 2861
gen 2862
mp 2844 2850 2863
mp 4 2840 2864"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = ((n0 * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = ((n0 * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))) :=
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
