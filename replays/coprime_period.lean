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
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
= 2 10
imp 11 5
all 12
imp 13 5
z
s 15
= 1 16
imp 14 17
imp 8 18
all 19
= 2 9
imp 21 5
all 22
imp 23 5
imp 24 17
imp 8 25
all 26
imp 20 27
imp 27 20
imp 29 5
imp 28 30
imp 31 5
all 32
all 33"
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
* 99 1
= 188 17
imp 189 76
all 190
imp 191 76
= 188 5
imp 193 76
all 194
imp 195 76
= 188 18
imp 197 76
all 198
imp 199 76
imp 196 200
imp 192 201
all 202
all 203
all 204
= 8 0
imp 206 76
all 207
imp 208 76
imp 209 158
all 210
imp 200 196
imp 192 212
all 213
all 214
all 215
= 52 99
imp 217 76
all 218
imp 219 76
= 52 17
imp 221 76
all 222
imp 223 76
s 0
= 1 225
imp 224 226
imp 220 227
all 228
+ 99 17
= 52 230
imp 231 76
all 232
imp 233 76
imp 234 226
imp 220 235
all 236
imp 229 237
imp 237 229
hyp
= 52 114
imp 241 76
all 242
imp 243 76
+ 114 99
= 52 245
imp 246 76
all 247
imp 248 76
imp 249 226
imp 244 250
spec 251 1 240
mp 220 252 240
= 63 114
imp 254 76
all 255
imp 256 76
= 63 5
imp 258 76
all 259
imp 260 76
+ 114 5
= 63 262
imp 263 76
all 264
imp 265 76
imp 261 266
imp 257 267
spec 204 1 240
spec 203 17 269
spec 268 5 270
mp 220 271 240
mp 224 272 240
mp 234 253 273
intro 274
intro 275
gen 276
intro 277
mp 239 240 278
imp 220 226
imp 244 280
spec 281 1 240
mp 220 282 240
imp 266 261
imp 257 284
spec 215 1 240
spec 214 17 286
spec 285 5 287
mp 220 288 240
mp 234 289 240
mp 224 283 290
intro 291
intro 292
gen 293
intro 294
mp 238 279 295
intro 296
gen 297
gen 298
intro 299
* 114 1
= 301 17
imp 302 76
all 303
imp 304 76
= 301 230
imp 306 76
all 307
v n5
* 309 1
= 310 99
imp 311 76
all 312
imp 313 76
+ 245 1
= 315 114
imp 316 76
all 317
imp 318 76
= 17 0
v n6
* 321 1
= 322 5
imp 323 76
all 324
imp 325 76
= 1 99
refl 17
law 328
subst 327 17 0 240 329
spec 79 114 240
subst 326 0 17 330 331
intro 332
= 100 0
imp 334 76
all 335
imp 336 76
spec 210 17 240
+ 99 114
+ 339 1
+ 0 114
= 340 341
imp 342 76
all 343
imp 344 76
+ 262 1
+ 0 5
= 346 347
imp 348 76
all 349
imp 350 76
= 115 0
imp 352 76
all 353
imp 354 76
imp 351 355
+ 309 5
+ 357 1
= 358 18
imp 359 76
all 360
imp 361 76
+ 309 1
= 363 17
imp 364 76
all 365
imp 366 76
imp 362 367
all 368
spec 141 17 240
spec 369 0 370
spec 356 99 371
= 315 341
imp 373 76
all 374
imp 375 76
= 340 245
imp 377 76
all 378
imp 379 76
+ 114 309
+ 381 1
+ 309 114
= 382 383
imp 384 76
all 385
imp 386 76
+ 383 1
= 388 5
imp 389 76
all 390
imp 391 76
= 382 5
imp 393 76
all 394
imp 395 76
imp 392 396
imp 387 397
+ 0 99
+ 309 321
+ 400 1
= 401 17
imp 402 76
all 403
imp 404 76
= 401 5
imp 406 76
all 407
imp 408 76
imp 95 409
imp 405 410
all 411
+ 17 99
spec 112 413 240
spec 412 230 414
spec 398 399 415
= 413 230
= 339 1
imp 418 396
spec 97 413 240
spec 419 230 420
= 1 245
+ 1 114
= 115 423
spec 15 99 240
spec 424 17 425
refl 230
law 427
subst 422 230 413 426 428
mp 417 421 429
mp 380 416 430
= 115 341
imp 432 76
all 433
imp 434 76
= 388 309
imp 436 76
all 437
imp 438 76
= 363 5
imp 440 76
all 441
imp 442 76
imp 443 392
imp 439 444
+ 321 309
+ 446 1
= 447 17
imp 448 76
all 449
imp 450 76
= 447 5
imp 452 76
all 453
imp 454 76
imp 95 455
imp 451 456
all 457
spec 112 230 240
spec 458 99 459
spec 445 399 460
mp 319 461 240
= 99 399
= 114 1
imp 464 443
spec 97 99 240
spec 465 399 466
= 1 341
spec 3 99 240
refl 399
law 470
subst 468 399 99 469 471
mp 463 467 472
mp 435 462 473
mp 376 431 474
mp 345 372 475
mp 337 338 476
mp 320 333 477
intro 478
* 309 5
+ 480 1
= 481 114
imp 482 76
all 483
imp 484 76
= 315 480
imp 486 76
all 487
imp 488 76
* 321 17
= 388 490
imp 491 76
all 492
imp 493 76
+ 490 1
= 495 5
imp 496 76
all 497
imp 498 76
imp 499 392
imp 494 500
spec 458 301 459
spec 501 99 502
= 230 301
= 245 1
imp 505 392
spec 97 230 240
spec 506 301 507
= 1 480
refl 301
law 510
subst 509 301 230 240 511
mp 504 508 512
mp 489 503 513
* 309 17
+ 515 1
= 516 114
imp 517 76
all 518
imp 519 76
= 481 515
imp 521 76
all 522
imp 523 76
* 321 99
= 495 525
imp 526 76
all 527
imp 528 76
+ 525 1
= 530 5
imp 531 76
all 532
imp 533 76
imp 534 499
imp 529 535
v n7
* 537 99
+ 538 1
= 539 17
imp 540 76
all 541
imp 542 76
= 539 5
imp 544 76
all 545
imp 546 76
imp 95 547
imp 543 548
all 549
* 114 5
spec 112 301 240
spec 550 551 552
spec 536 99 553
= 363 309
imp 555 76
all 556
imp 557 76
+ 321 1
= 559 321
imp 560 76
all 561
imp 562 76
* 321 5
= 495 564
imp 565 76
all 566
imp 567 76
imp 95 568
imp 563 569
+ 537 1
= 571 537
imp 572 76
all 573
imp 574 76
* 537 17
+ 576 1
* 537 5
= 577 578
imp 579 76
all 580
imp 581 76
imp 95 582
imp 575 583
all 584
v n8
+ 586 1
= 587 99
imp 588 76
all 589
imp 590 76
* 586 17
+ 592 1
= 593 122
imp 594 76
all 595
imp 596 76
imp 95 597
imp 591 598
all 599
all 600
spec 131 114 240
spec 601 114 602
spec 585 1 603
spec 570 5 604
spec 84 114 240
mp 558 605 606
imp 108 76
= 8 99
imp 609 76
all 610
imp 611 76
imp 608 612
spec 173 5 240
spec 613 1 614
mp 167 615 240
mp 171 607 616
mp 524 554 617
= 551 99
= 515 1
imp 620 534
spec 97 551 240
spec 621 99 622
mp 619 623 240
mp 520 618 624
mp 485 514 625
mp 319 479 626
mp 314 240 627
intro 628
= 322 114
imp 630 76
all 631
imp 632 76
spec 631 1 240
+ 114 310
= 635 245
+ 1 564
= 637 423
= 564 114
imp 638 639
+ 1 576
= 641 13
= 576 5
imp 642 643
all 644
spec 46 310 240
spec 645 99 646
spec 640 114 647
+ 309 564
= 649 1
+ 515 310
+ 525 564
= 652 1
* 309 25
* 321 133
= 655 1
= 655 322
refl 654
law 658
subst 657 25 5 240 659
subst 656 480 245 240 660
= 1 655
* 321 100
+ 525 322
= 663 664
* 537 8
* 537 1
+ 578 667
= 666 668
all 669
spec 67 309 240
spec 670 17 671
spec 665 1 672
subst 662 654 651 673 659
subst 653 654 245 661 674
= 649 637
= 1 525
refl 515
law 678
subst 677 515 114 240 679
refl 635
law 681
subst 676 114 515 680 682
subst 650 651 245 675 683
mp 636 648 684
mp 311 634 685
intro 686
mp 633 240 687
intro 688
gen 689
mp 94 240 690
intro 691
dne 692
mp 314 240 693
intro 694
mp 167 629 695
intro 696
dne 697
mp 314 240 698
intro 699
gen 700
mp 308 240 701
intro 702
dne 703
mp 305 240 704
intro 705
gen 706
mp 191 240 707
intro 708
dne 709
intro 710
intro 711
gen 712
gen 713
gen 714
mp 216 300 715
intro 716
spec 186 1 240
spec 185 0 718
mp 209 719 240
spec 89 1 240
mp 89 720 721
intro 722
gen 723
mp 211 717 724
intro 725
imp 308 76
= 310 245
imp 728 76
all 729
imp 730 76
* 114 8
= 732 230
spec 729 8 240
* 309 18
= 735 1
+ 551 301
+ 515 480
= 738 1
+ 99 301
+ 114 480
= 741 115
refl 740
law 743
subst 742 301 17 240 744
+ 1 480
= 738 746
refl 737
law 748
subst 747 551 99 240 749
subst 739 740 230 745 750
= 654 651
* 321 8
+ 564 322
= 753 754
all 755
spec 67 114 240
spec 756 5 757
spec 752 1 758
subst 736 737 230 751 759
mp 733 734 760
intro 761
mp 731 240 762
intro 763
gen 764
mp 304 240 765
intro 766
dne 767
mp 727 240 768
intro 769
gen 770
mp 191 240 771
intro 772
dne 773
intro 774
intro 775
gen 776
gen 777
gen 778
mp 205 726 779
intro 780
= 144 17
imp 782 76
all 783
imp 784 76
spec 156 5 240
s 99
+ 787 1
= 788 17
imp 789 76
all 790
imp 791 76
= 788 5
imp 793 76
all 794
imp 795 76
imp 95 796
imp 792 797
s 114
+ 799 1
= 800 17
imp 801 76
all 802
imp 803 76
= 800 5
imp 805 76
all 806
imp 807 76
imp 95 808
imp 804 809
all 810
spec 112 6 240
spec 811 1 812
spec 798 5 813
= 17 1
imp 815 76
imp 816 796
imp 108 817
spec 182 5 240
spec 818 1 819
mp 95 820 240
mp 175 821 240
mp 179 814 822
mp 171 823 240
mp 785 786 824
intro 825
dne 826
intro 827
intro 828
gen 829
gen 830
mp 187 781 831
intro 832
spec 165 1 240
mp 159 834 240
= 800 99
imp 836 76
all 837
imp 838 76
spec 837 1 240
+ 799 5
= 841 1
+ 114 17
= 1 843
refl 133
law 845
subst 844 133 17 240 846
subst 327 17 133 847 329
= 841 115
= 1 17
refl 5
law 851
subst 850 5 160 240 852
+ 1 99
+ 225 854
+ 99 160
+ 114 6
= 1 857
= 857 1
+ 225 1
+ 99 860
+ 225 5
+ 114 862
= 863 1
+ 225 100
+ 225 262
= 866 860
spec 424 1 425
refl 865
law 869
subst 867 100 854 868 870
+ 114 860
+ 225 115
= 872 873
+ 309 8
+ 5 363
= 875 876
all 877
spec 34 99 240
spec 878 225 879
spec 874 1 880
subst 864 865 855 871 881
= 857 115
= 6 1
+ 1 225
spec 15 1 240
spec 14 225 886
+ 5 225
= 1 888
= 888 1
+ 1 0
s 891
+ 5 0
s 893
= 894 160
add0 1
law 896
refl 892
law 898
subst 895 891 1 897 899
addS 1 0
law 901
subst 890 892 160 900 902
refl 885
law 904
subst 889 885 160 903 905
subst 884 885 860 887 906
refl 856
law 908
subst 883 160 860 907 909
subst 859 861 855 882 910
subst 858 856 855 911 909
+ 225 99
+ 913 1
+ 225 114
+ 915 5
= 916 1
+ 915 1
= 918 873
+ 862 1
+ 225 8
= 920 921
all 922
spec 23 225 240
spec 923 99 924
spec 919 1 925
subst 917 865 855 871 926
= 841 13
= 799 1
+ 99 225
spec 424 225 425
+ 114 225
= 1 932
= 932 1
+ 99 0
s 935
+ 114 0
s 937
= 938 160
add0 99
law 940
refl 936
law 942
subst 939 935 99 941 943
addS 99 0
law 945
subst 934 936 787 944 946
refl 930
law 948
subst 933 930 787 947 949
subst 929 930 913 931 950
refl 788
law 952
subst 928 787 913 951 953
subst 842 914 855 927 954
subst 842 855 856 912 955
subst 849 160 5 853 956
subst 842 133 17 848 957
mp 789 840 958
intro 959
mp 839 240 960
intro 961
gen 962
mp 163 835 963
intro 964
dne 965
mp 792 240 966
intro 967
= 99 1
= 99 100
= 1 5
refl 1
law 972
subst 971 1 0 240 973
= 1 935
+ 17 0
add0 17
law 977
refl 976
law 979
subst 975 976 17 978 980
subst 970 0 1 974 981
subst 969 25 5 240 982
mp 37 240 983
intro 984
dne 985
mp 792 240 986
intro 987
mp 159 968 988
intro 989
dne 990
mp 792 240 991
intro 992
gen 993
mp 94 240 994
intro 995
dne 996
intro 997
intro 998
gen 999
gen 1000
mp 183 833 1001
intro 1002
imp 179 76
= 8 143
imp 1005 76
all 1006
imp 1007 76
imp 1004 1008
all 1009
imp 173 1010
all 1011
imp 89 76
imp 1013 209
all 1014
ind 173
mp 89 240 721
intro 1017
dne 1018
intro 1019
gen 1020
mp 1015 1016 1021
= 25 787
imp 1023 76
all 1024
imp 1025 76
= 8 799
imp 1027 76
all 1028
imp 1029 76
spec 150 1 240
spec 149 17 1031
= 115 5
imp 1033 76
all 1034
imp 1035 76
imp 1036 76
= 8 114
imp 1038 76
all 1039
imp 1040 76
imp 1037 1041
spec 1042 1 240
= 800 6
imp 1044 76
all 1045
imp 1046 76
imp 1036 1047
spec 150 17 240
spec 1048 1 1049
mp 108 1050 240
subst 808 160 5 853 1051
mp 792 240 1052
intro 1053
mp 608 1043 1054
mp 612 1032 1055
subst 1030 160 5 853 1056
mp 1026 240 1057
intro 1058
gen 1059
mp 163 835 1060
intro 1061
dne 1062
mp 1008 240 1063
intro 1064
= 8 787
imp 1066 76
all 1067
imp 1068 76
spec 89 6 240
subst 1069 0 1 974 1070
mp 1008 240 1071
intro 1072
mp 159 1065 1073
intro 1074
dne 1075
intro 1076
gen 1077
intro 1078
gen 1079
mp 1012 1022 1080
mp 174 1003 1081
intro 1082
= 160 0
imp 1084 76
= 6 160
imp 1086 76
all 1087
imp 1088 76
imp 1085 1089
imp 165 1090
all 1091
= 0 0
imp 1093 76
= 0 160
imp 1095 76
all 1096
imp 1097 76
imp 1094 1098
ind 165
refl 0
law 1101
mp 1093 240 1102
intro 1103
dne 1104
intro 1105
mp 1099 1100 1106
= 160 160
spec 1087 1 240
refl 160
law 1110
mp 1108 1109 1111
intro 1112
intro 1113
intro 1114
gen 1115
mp 1092 1107 1116
mp 166 1083 1117
intro 1118
nz 1
law 1120
+ 5 160
= 1122 893
+ 1 6
= 1124 891
= 6 0
imp 1125 1126
+ 1 143
= 1128 13
= 143 5
imp 1129 1130
all 1131
spec 46 160 240
spec 1132 0 1133
spec 1127 5 1134
+ 17 6
= 1136 1
+ 143 5
= 1138 1
= 1 976
add0 5
law 1141
refl 893
law 1143
subst 1140 893 5 1142 1144
subst 1139 5 893 1145 240
+ 225 13
= 1 1138
+ 225 17
+ 1149 5
= 1150 1
+ 225 18
= 1152 860
= 25 42
spec 15 5 240
spec 1154 1 1155
refl 921
law 1157
subst 1153 8 13 1156 1158
+ 1149 1
+ 225 25
= 1160 1161
spec 923 5 924
spec 1162 1 1163
subst 1151 921 1147 1159 1164
= 1138 13
= 143 1
spec 1154 225 1155
+ 17 225
= 1 1169
= 1169 1
s 976
= 1172 160
refl 894
law 1174
subst 1173 893 5 1142 1175
addS 5 0
law 1177
subst 1171 894 6 1176 1178
refl 888
law 1180
subst 1170 888 6 1179 1181
subst 1167 888 862 1168 1182
refl 7
law 1184
subst 1166 6 862 1183 1185
subst 1139 920 1147 1165 1186
subst 1148 7 1147 1187 1185
+ 5 860
+ 17 862
= 1190 1
+ 17 860
= 1192 1161
+ 99 8
+ 5 100
= 1194 1195
all 1196
spec 34 5 240
spec 1197 225 1198
spec 1193 1 1199
subst 1191 921 1147 1159 1200
= 1136 25
refl 1122
law 1203
subst 1202 160 860 907 1204
subst 1137 1189 1147 1201 1205
subst 1137 1147 7 1188 1206
subst 1137 7 893 1146 1207
mp 1123 1135 1208
mp 1084 1121 1209
mp 76 240 1210
intro 1211
gen 1212
mp 154 240 1213
intro 1214
dne 1215
intro 1216
gen 1217
mp 157 1119 1218
intro 1219
= 788 143
imp 1221 76
all 1222
imp 1223 76
spec 1222 1 240
+ 787 5
= 1226 160
= 1 133
refl 25
law 1229
subst 1228 25 5 240 1230
subst 850 5 25 1231 852
= 1226 1
+ 225 42
s 25
s 133
= 1 1236
= 1236 1
+ 42 225
+ 5 99
+ 1240 225
= 1241 1
+ 1 1149
= 1189 921
spec 34 1 240
spec 33 225 1245
spec 1244 17 1246
+ 1 1169
+ 5 930
= 1249 8
= 100 854
spec 15 17 240
spec 1251 225 1252
refl 1248
law 1254
subst 1250 1169 1149 1253 1255
+ 1240 1
= 1257 1195
spec 23 1 240
spec 22 17 1259
spec 1258 225 1260
subst 1242 1248 1243 1256 1261
subst 1242 1243 1234 1247 1262
s 42
= 1 1241
+ 42 0
s 1266
+ 1240 0
s 1268
= 1269 160
add0 42
law 1271
refl 1267
law 1273
subst 1270 1266 42 1272 1274
addS 42 0
law 1276
subst 1242 1267 1264 1275 1277
refl 1239
law 1279
subst 1265 1239 1264 1278 1280
= 1236 160
spec 1251 1 1252
refl 1235
law 1284
subst 1282 25 42 1283 1285
subst 1238 1264 1239 1281 1286
subst 1238 1239 1234 1263 1287
subst 1237 1235 1234 1288 1285
+ 913 5
= 1290 1
+ 225 133
= 1292 860
refl 1161
law 1294
subst 1293 25 42 1283 1295
= 914 865
spec 923 17 924
spec 1297 1 1298
subst 1291 1161 1234 1296 1299
= 1226 13
= 787 1
= 1 930
= 930 1
= 936 160
refl 1172
law 1306
subst 1305 976 17 978 1307
addS 17 0
law 1309
subst 1304 1172 143 1308 1310
refl 1169
law 1312
subst 1303 1169 143 1311 1313
subst 1302 1169 1149 1253 1314
refl 144
law 1316
subst 1301 143 1149 1315 1317
subst 1233 1160 1234 1300 1318
subst 1233 1234 1235 1289 1319
subst 1227 25 5 1232 1320
mp 145 1225 1321
intro 1322
mp 1224 240 1323
intro 1324
gen 1325
mp 94 240 1326
intro 1327
dne 1328
intro 1329
gen 1330
gen 1331
mp 151 1220 1332
intro 1333
spec 117 1 240
+ 100 5
= 1336 18
= 346 100
= 262 99
imp 1338 1339
+ 309 17
+ 1341 1
= 1342 8
= 1341 5
imp 1343 1344
all 1345
spec 40 100 240
spec 1346 17 1347
spec 1340 5 1348
+ 262 17
= 1350 1
+ 1 1240
+ 843 5
= 1 1353
= 1353 1
+ 17 114
+ 1356 5
= 1357 1
+ 5 854
spec 1197 1 1198
spec 32 99 1360
+ 17 262
= 1362 25
refl 1195
law 1364
subst 1363 100 854 868 1365
+ 1356 1
+ 17 115
= 1367 1368
= 134 1194
all 1370
spec 23 5 240
spec 1371 99 1372
spec 1369 1 1373
subst 1358 1195 1359 1366 1374
subst 1358 1359 1352 1361 1375
= 1353 13
spec 424 5 425
refl 134
law 1379
subst 1377 133 1240 1378 1380
subst 1355 1257 1352 1376 1381
subst 1354 134 1352 1382 1380
+ 854 5
+ 5 114
+ 1385 17
= 1386 1
+ 1 133
+ 5 843
= 1389 8
refl 1388
law 1391
subst 1390 133 1240 1378 1392
+ 1385 1
+ 5 115
= 1394 1395
spec 22 99 1259
spec 1396 5 1397
subst 1387 1388 1352 1393 1398
= 1350 42
refl 1336
law 1401
subst 1400 100 854 868 1402
subst 1351 1384 1352 1399 1403
subst 1351 1352 134 1383 1404
subst 1351 134 18 240 1405
mp 1337 1349 1406
mp 101 1335 1407
intro 1408
mp 119 240 1409
intro 1410
gen 1411
mp 137 240 1412
intro 1413
dne 1414
intro 1415
gen 1416
gen 1417
gen 1418
mp 142 1334 1419
intro 1420
* 309 99
+ 1422 1
= 1423 120
imp 1424 76
all 1425
imp 1426 76
* 321 114
+ 1428 1
= 1429 1422
imp 1430 76
all 1431
imp 1432 76
* 5 99
+ 1434 301
+ 1422 1435
= 1436 120
spec 1431 1435 240
* 17 114
+ 1439 57
+ 1428 1440
* 1 99
= 1441 1442
= 1 309
+ 321 17
= 1 1445
refl 357
law 1447
subst 1446 357 114 240 1448
refl 114
law 1450
subst 1444 114 357 1449 1451
* 1445 5
+ 1439 1453
+ 1428 1454
* 1445 1
= 1455 1456
= 1 262
refl 100
law 1459
subst 1458 100 17 240 1460
subst 327 17 100 1461 329
= 1455 1
* 1 309
* 99 309
+ 1434 1465
+ 1464 1466
+ 57 1467
* 357 100
* 1445 262
= 1 1470
= 1470 1
+ 5 309
* 1473 854
+ 17 321
* 1475 1385
= 1476 1
+ 57 1434
+ 1464 1465
+ 1478 1479
* 5 17
+ 1481 1439
* 5 321
* 114 321
+ 1483 1484
+ 1482 1485
= 1486 1
+ 1434 1479
+ 57 1488
+ 1439 1485
+ 1481 1490
+ 1481 1
= 1491 1492
+ 1483 1
+ 1439 1494
+ 1439 1
+ 1483 1496
= 1495 1497
+ 1465 8
+ 1465 1
+ 5 1500
= 1499 1501
all 1502
spec 34 1434 240
spec 1503 1464 1504
spec 1498 1465 1505
refl 1489
law 1507
subst 1493 1488 1467 1506 1508
+ 1482 1
+ 1481 1496
= 1510 1511
* 17 99
+ 1513 5
+ 1514 1
+ 1513 8
= 1515 1516
all 1517
spec 23 57 240
spec 1518 1434 1519
spec 1512 1479 1520
subst 1487 1489 1468 1509 1521
* 5 854
* 309 854
+ 1523 1524
* 17 1385
* 321 1385
+ 1526 1527
= 1528 1
+ 1478 1524
+ 1482 1527
= 1531 1510
= 1527 1
+ 310 1422
+ 564 1428
= 1535 1
+ 1464 1422
+ 1483 1428
= 1538 1494
* 1 321
= 322 1540
spec 59 309 240
spec 1541 99 1542
refl 1537
law 1544
subst 1539 1422 1465 1543 1545
+ 1 1428
= 1535 1547
spec 1541 1 1542
refl 1534
law 1550
subst 1548 310 1464 1549 1551
subst 1536 1537 1479 1546 1552
spec 670 1 671
spec 755 99 1554
subst 1533 1534 1479 1553 1555
refl 1530
law 1557
subst 1532 1524 1479 1556 1558
+ 1 1527
= 1528 1560
= 1526 1
+ 52 1434
+ 62 1439
+ 1 1439
= 1564 1565
* 1 17
= 63 1567
spec 59 5 240
spec 1568 1 1569
refl 1563
law 1571
subst 1566 52 57 1570 1572
* 99 8
+ 122 188
= 1574 1575
all 1576
spec 67 5 240
spec 1577 1 1578
spec 65 99 1579
subst 1562 1563 1478 1573 1580
refl 1525
law 1582
subst 1561 1523 1478 1581 1583
subst 1529 1530 1480 1559 1584
* 1475 1
+ 63 322
= 1586 1587
* 133 1
+ 188 52
= 1589 1590
all 1591
spec 73 5 240
spec 1592 309 1593
spec 1588 854 1594
subst 1477 1525 1480 1585 1595
subst 1477 1480 1468 1522 1596
* 1473 100
* 1475 262
= 1599 1586
refl 1598
law 1601
subst 1600 100 854 868 1602
* 1 262
= 1470 1604
+ 1 321
= 559 1606
spec 15 309 240
spec 1607 5 1608
refl 1469
law 1610
subst 1605 357 1473 1609 1611
subst 1472 1598 1474 1603 1612
subst 1472 1474 1468 1597 1613
subst 1471 1469 1468 1614 1611
+ 1464 1434
+ 57 1616
+ 1465 1617
+ 1483 1439
+ 1481 1619
+ 1484 1620
= 1621 1
+ 1465 1616
+ 57 1623
+ 1484 1619
+ 1481 1625
= 1626 1492
= 1625 1
+ 1465 1434
+ 1464 1629
+ 1484 1439
+ 1483 1631
= 1632 1494
+ 1484 1
+ 1 1484
= 1634 1635
spec 15 1465 240
spec 1636 1434 1637
refl 1630
law 1639
subst 1633 1629 1466 1638 1640
+ 1484 1494
+ 1483 1634
= 1642 1643
* 309 537
+ 1645 8
+ 1645 1
+ 5 1647
= 1646 1648
all 1649
spec 34 1465 240
spec 1650 1464 1651
spec 1644 1434 1652
subst 1628 1630 1467 1641 1653
refl 1624
law 1655
subst 1627 1623 1467 1654 1656
+ 1484 1492
+ 1481 1634
= 1658 1659
spec 1650 57 1651
spec 1660 1616 1661
subst 1622 1624 1468 1657 1662
* 357 1
+ 1434 1664
+ 1465 1665
+ 1484 1454
= 1667 1634
= 1454 1
+ 57 1464
+ 1434 1670
+ 1481 1483
+ 1439 1672
= 1673 1
+ 1434 1464
+ 57 1675
+ 1439 1483
+ 1481 1677
= 1678 1492
= 1496 1565
spec 15 1434 240
spec 1680 1464 1681
refl 1676
law 1683
subst 1679 1675 1616 1682 1684
+ 1439 1492
= 1686 1511
spec 1503 57 1504
spec 1687 1464 1688
subst 1674 1676 1617 1685 1689
= 1454 1496
= 1453 1
* 1473 1
* 1475 5
= 1694 1
+ 52 310
+ 62 564
= 1697 1
+ 57 310
+ 1481 564
= 1700 1492
refl 1699
law 1702
subst 1701 310 1464 1549 1703
= 1697 637
refl 1696
law 1706
subst 1705 52 57 1570 1707
subst 1698 1699 1670 1704 1708
spec 1588 1 1594
subst 1695 1696 1670 1709 1710
= 1453 57
refl 1664
law 1713
subst 1712 357 1473 1609 1714
subst 1692 1693 1670 1711 1715
refl 1665
law 1717
subst 1691 1664 1670 1716 1718
subst 1669 1671 1617 1690 1719
refl 1666
law 1721
subst 1668 1665 1617 1720 1722
+ 1 1454
= 1455 1724
+ 1422 1665
refl 1726
law 1727
subst 1725 1422 1465 1543 1728
subst 1463 1666 1618 1723 1729
subst 1463 1618 1468 1663 1730
subst 1463 1468 1469 1615 1731
subst 1457 100 17 1462 1732
subst 1443 357 114 1452 1733
mp 1437 1438 1734
intro 1735
mp 1433 240 1736
intro 1737
gen 1738
mp 103 240 1739
intro 1740
dne 1741
mp 1427 240 1742
intro 1743
gen 1744
mp 118 240 1745
intro 1746
dne 1747
intro 1748
intro 1749
gen 1750
gen 1751
gen 1752
gen 1753
mp 132 1421 1754
intro 1755
= 115 17
imp 1757 76
all 1758
imp 1759 76
= 363 99
imp 1761 76
all 1762
imp 1763 76
+ 114 8
= 1765 17
spec 1762 8 240
+ 309 18
= 1768 1
= 1768 13
= 1 114
= 1 1341
refl 262
law 1773
subst 1772 262 99 240 1774
refl 99
law 1776
subst 1771 99 262 1775 1777
+ 1 1385
+ 1341 5
= 1 1780
= 1780 1
+ 17 309
+ 1783 5
= 1784 1
+ 5 423
spec 32 114 1360
+ 17 357
= 1788 25
+ 1 309
= 363 1790
spec 15 114 240
spec 1791 1 1792
refl 1395
law 1794
subst 1789 115 423 1793 1795
+ 1783 1
+ 17 363
= 1797 1798
spec 1371 114 1372
spec 1799 1 1800
subst 1785 1395 1786 1796 1801
subst 1785 1786 1779 1787 1802
= 1780 13
spec 1791 5 1792
refl 346
law 1806
subst 1804 262 1385 1805 1807
subst 1782 1394 1779 1803 1808
subst 1781 346 1779 1809 1807
+ 114 13
+ 5 17
+ 309 1812
= 1813 1
+ 1 262
+ 5 1341
= 1816 8
refl 1815
law 1818
subst 1817 262 1385 1805 1819
+ 321 8
+ 5 559
= 1821 1822
all 1823
spec 34 114 240
spec 1824 1 1825
spec 877 5 1826
subst 1814 1815 1779 1820 1827
= 1768 363
refl 1765
law 1830
subst 1829 8 13 1156 1831
subst 1769 1811 1779 1828 1832
subst 1769 1779 346 1810 1833
subst 1770 262 99 1778 1834
subst 1769 100 17 1462 1835
mp 1766 1767 1836
intro 1837
mp 1764 240 1838
intro 1839
gen 1840
mp 103 240 1841
intro 1842
dne 1843
mp 1760 240 1844
intro 1845
gen 1846
mp 103 240 1847
intro 1848
dne 1849
intro 1850
intro 1851
gen 1852
gen 1853
gen 1854
mp 113 1756 1855
intro 1856
= 893 1
spec 93 0 240
= 976 1
subst 1860 5 1 240 1142
mp 1858 1859 1861
intro 1862
intro 1863
gen 1864
gen 1865
mp 98 1857 1866
intro 1867
spec 87 1 240
spec 3 1 240
mp 3 1869 1870
intro 1871
gen 1872
mp 90 1868 1873
intro 1874
= 891 1
spec 82 0 240
mp 1876 1877 897
intro 1878
gen 1879
mp 85 1875 1880
intro 1881
* 1 0
= 1883 0
spec 77 0 240
mul0 1
law 1886
mp 1884 1885 1887
intro 1888
gen 1889
mp 80 1882 1890
intro 1891
* 230 5
= 1893 1
* 1 18
* 5 230
= 1896 1
+ 1567 57
+ 1434 1481
= 1899 1
+ 63 57
+ 122 1481
+ 122 1
= 1902 1903
spec 59 1 240
spec 58 5 1905
refl 1901
law 1907
subst 1904 57 52 1906 1908
+ 1 1481
= 1899 1910
spec 58 17 1905
refl 1898
law 1913
subst 1911 1567 63 1912 1914
subst 1900 1901 70 1909 1915
* 5 100
+ 1434 52
= 1917 1918
spec 67 1 240
spec 66 17 1920
spec 1919 5 1921
subst 1897 1898 70 1916 1922
* 230 1
* 1 230
= 1924 1925
spec 59 18 240
spec 1926 1 1927
subst 1894 1895 70 1923 1928
gen 1929
gen 1930
gen 1931
mp 74 1892 1932
intro 1933
* 17 1122
* 17 160
+ 62 1936
= 1935 1937
imp 65 1938
all 1939
* 5 891
* 5 0
+ 52 1942
= 1941 1943
ind 65
* 17 893
= 1946 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1950 1951
* 17 0
= 1 1953
mul0 5
law 1955
refl 1942
law 1957
subst 1954 1942 0 1956 1958
refl 1949
law 1960
subst 1952 0 1942 1959 1961
= 1 1950
add0 52
law 1964
subst 1963 1949 52 1965 1961
subst 1948 1949 1943 1962 1966
= 1946 63
refl 1941
law 1969
subst 1968 891 1 897 1970
subst 1947 52 1943 1967 1971
mp 1944 1945 1972
* 99 1136
= 1974 1
* 17 9
s 18
* 99 1977
= 1978 1
+ 61 17
* 99 18
+ 1981 99
= 1982 1
+ 64 17
* 99 17
+ 1985 122
+ 1986 99
= 1987 1
+ 63 17
+ 62 1989
+ 122 99
+ 1985 1991
+ 1985 1
= 1992 1993
* 99 6
= 1 1995
mulS 17 1
law 1997
refl 1936
law 1999
subst 1996 1936 1989 1998 2000
refl 1990
law 2002
subst 1994 1989 1936 2001 2003
+ 1986 1
+ 1985 1903
= 2005 2006
* 114 99
+ 2008 5
+ 2009 1
+ 2008 8
= 2010 2011
all 2012
spec 23 62 240
spec 2013 63 2014
spec 2007 17 2015
subst 1988 1990 1937 2004 2016
= 1982 854
refl 1980
law 2019
subst 2018 61 64 240 2020
subst 1983 1984 1937 2017 2021
mulS 17 8
law 2023
subst 1979 1980 1937 2022 2024
= 1974 188
addS 5 1
law 2027
refl 1935
law 2029
subst 2026 1122 9 2028 2030
subst 1975 1976 1937 2025 2031
intro 2032
gen 2033
mp 1940 1973 2034
gen 2035
gen 2036
mp 68 1934 2037
intro 2038
* 5 160
* 160 5
= 2040 2041
imp 58 2042
all 2043
= 1883 48
ind 58
= 1942 1
* 0 5
= 1 2048
spec 49 1 240
refl 48
law 2051
subst 2049 48 0 2050 2052
subst 2047 0 48 2053 1887
mp 2045 2046 2054
* 17 6
= 2056 1
+ 52 5
+ 62 17
= 2059 1
+ 57 5
* 6 17
= 1 2062
spec 55 1 240
spec 54 5 2064
refl 2041
law 2066
subst 2063 2041 2061 2065 2067
= 2059 42
refl 2058
law 2070
subst 2069 52 57 240 2071
subst 2060 2061 2041 2068 2072
mulS 5 1
law 2074
subst 2057 2058 2041 2073 2075
intro 2076
gen 2077
mp 2044 2055 2078
gen 2079
mp 60 2039 2080
intro 2081
* 6 160
+ 2040 160
= 2083 2084
imp 54 2085
all 2086
* 160 0
+ 1883 0
= 2088 2089
ind 54
* 6 0
= 2092 1
= 0 1
+ 1942 0
= 1 2095
add0 1883
law 2097
refl 2089
law 2099
subst 2096 2089 1883 2098 2100
= 1 1942
refl 1883
law 2103
subst 2102 1883 0 1887 2104
subst 2094 1883 2089 2101 2105
mul0 160
law 2107
subst 2093 0 2089 2106 2108
mp 2090 2091 2109
* 143 6
= 2111 1
+ 51 6
* 143 5
+ 2114 143
= 2115 1
+ 53 6
+ 62 5
+ 2118 143
= 2119 1
+ 53 5
s 2121
+ 2118 17
s 2123
= 2124 1
+ 2058 1
s 2126
+ 2059 5
s 2128
= 2129 1
+ 2058 160
+ 2059 6
= 2132 1124
= 1 2056
refl 2040
law 2135
subst 2134 2040 2058 2075 2136
refl 2131
law 2138
subst 2133 2058 2040 2137 2139
= 1 2132
addS 2058 1
law 2142
subst 2141 2131 2127 2143 2139
subst 2130 2131 2084 2140 2144
= 2124 160
+ 2118 1
+ 1951 5
= 2147 2148
+ 1985 5
+ 2150 1
+ 1993 5
= 2151 2152
all 2153
spec 29 52 240
spec 2154 1 2155
spec 2149 5 2156
refl 2122
law 2158
subst 2146 2121 2126 2157 2159
subst 2125 2127 2084 2145 2160
addS 53 5
law 2162
subst 2120 2122 2084 2161 2163
= 2115 1128
refl 2113
law 2166
subst 2165 51 53 240 2167
subst 2116 2117 2084 2164 2168
mulS 6 1
law 2170
subst 2112 2113 2084 2169 2171
intro 2172
gen 2173
mp 2087 2110 2174
gen 2175
mp 56 2082 2176
intro 2177
* 0 160
= 2179 0
imp 49 2180
all 2181
* 0 0
= 2183 0
ind 49
mul0 0
law 2186
mp 2184 2185 2187
* 0 6
= 2189 1
+ 48 0
+ 2048 0
= 2192 1
add0 48
law 2194
subst 2193 48 0 240 2195
mulS 0 1
law 2197
subst 2190 2191 0 2196 2198
intro 2199
gen 2200
mp 2182 2188 2201
mp 50 2178 2202
intro 2203
= 100 25
= 99 17
imp 2205 2206
= 115 8
= 114 5
imp 2208 2209
all 2210
spec 40 17 240
spec 2211 5 2212
spec 2207 1 2213
= 133 1
= 1240 1
spec 14 5 886
subst 2216 13 8 2217 240
subst 2215 42 8 2218 1283
mp 36 2214 2219
intro 2220
gen 2221
gen 2222
gen 2223
mp 47 2204 2224
intro 2225
+ 17 160
= 2227 1122
imp 2228 37
imp 38 2229
all 2230
= 893 891
imp 2232 91
ind 38
subst 1860 891 1 897 240
subst 815 893 1 2235 1145
intro 2236
mp 2233 2234 2237
= 1235 9
inj 25 8
law 2240
+ 99 6
= 2242 1
subst 2243 1122 9 2028 240
= 1 2242
addS 17 1
law 2246
refl 2227
law 2248
subst 2245 2227 1235 2247 2249
subst 1238 2227 9 2244 2250
mp 2239 2241 2251
mp 36 240 2252
intro 2253
intro 2254
gen 2255
mp 2231 2238 2256
gen 2257
gen 2258
mp 41 2226 2259
intro 2260
+ 99 18
= 2262 1
+ 230 5
= 2264 1
+ 1812 1
+ 413 1
+ 17 100
= 2267 2268
spec 1371 17 1372
spec 2269 1 2270
= 2264 13
spec 1251 5 1252
refl 19
law 2274
subst 2272 18 1812 2273 2275
subst 2265 2266 31 2271 2276
= 1 2264
+ 230 1
+ 99 25
= 2279 2280
= 346 1765
all 2282
spec 23 17 240
spec 2283 5 2284
spec 2281 1 2285
subst 2278 19 20 2286 2275
subst 2263 19 31 2277 2287
gen 2288
gen 2289
gen 2290
mp 35 2261 2291
intro 2292
+ 17 13
+ 133 17
= 1 2295
spec 2283 1 2284
spec 1370 5 2297
refl 26
law 2299
subst 2296 26 2294 2298 2300
= 2262 100
refl 20
law 2303
subst 2302 8 13 1156 2304
subst 2263 2294 26 2301 2305
subst 2265 20 26 2306 2286
gen 2307
gen 2308
gen 2309
mp 30 2293 2310
intro 2311
+ 18 160
+ 17 1122
= 2313 2314
imp 21 2315
all 2316
+ 8 0
+ 5 891
= 2318 2319
ind 21
+ 18 0
= 2322 1
= 18 25
= 1 893
refl 891
law 2326
subst 2325 891 1 897 2327
refl 8
law 2329
subst 2324 1 891 2328 2330
add0 8
law 2332
subst 2323 8 2319 2331 2333
mp 2320 2321 2334
+ 230 6
= 2336 1
s 19
s 2264
= 2339 1
s 20
s 2262
= 2342 1
+ 17 9
+ 99 1977
= 2345 100
= 1 1136
subst 2347 1122 9 2028 1204
refl 2344
law 2349
subst 2346 9 1122 2348 2350
= 1 2345
addS 17 8
law 2353
subst 2352 2344 2341 2354 2350
subst 2343 2344 2314 2351 2355
= 2339 160
refl 2338
law 2358
subst 2357 19 20 240 2359
subst 2340 2341 2314 2356 2360
addS 18 1
law 2362
subst 2337 2338 2314 2361 2363
intro 2364
gen 2365
mp 2317 2335 2366
gen 2367
gen 2368
mp 24 2312 2369
intro 2370
+ 160 5
= 1122 2372
imp 14 2373
all 2374
= 891 2
ind 14
= 1 347
refl 2
law 2379
subst 2378 2 1 1870 2380
subst 1858 1 2 2381 897
mp 2376 2377 2382
= 1977 1
s 13
+ 6 17
= 1 2386
spec 11 1 240
spec 10 5 2388
refl 2372
law 2390
subst 2387 2372 2385 2389 2391
= 1977 160
refl 9
law 2394
subst 2393 8 13 240 2395
subst 2384 2385 2372 2392 2396
subst 1137 9 2372 2397 2028
intro 2398
gen 2399
mp 2375 2383 2400
gen 2401
mp 16 2371 2402
intro 2403
+ 6 160
s 1122
= 2405 2406
imp 10 2407
all 2408
+ 160 0
= 2410 892
ind 10
+ 6 0
= 2413 1
subst 1086 1 891 2328 1111
add0 160
law 2416
subst 2414 160 892 2415 2417
mp 2411 2412 2418
+ 143 6
= 2420 1
s 7
s 1138
= 2423 1
s 9
s 1977
= 2426 160
refl 2425
law 2428
subst 2427 9 1122 2348 2429
= 2423 160
refl 2422
law 2432
subst 2431 7 9 240 2433
subst 2424 2425 2406 2430 2434
addS 6 1
law 2436
subst 2421 2422 2406 2435 2437
intro 2438
gen 2439
mp 2409 2419 2440
gen 2441
mp 12 2404 2442
intro 2443
+ 0 160
= 2445 160
imp 3 2446
all 2447
+ 0 0
= 2449 0
ind 3
add0 0
law 2452
mp 2450 2451 2453
+ 0 6
= 2455 1
s 2
s 347
= 2458 160
refl 2457
law 2460
subst 2459 2 1 240 2461
addS 0 1
law 2463
subst 2456 2457 160 2462 2464
intro 2465
gen 2466
mp 2448 2454 2467
mp 4 2444 2468"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → (n2 = (Nat.succ 0))))))))) :=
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
