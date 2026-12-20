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
v n4
v n3
* 3 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 2 11
imp 12 7
all 13
imp 14 7
z
s 16
= 1 17
imp 15 18
imp 10 19
all 20
= 2 3
imp 22 7
all 23
imp 24 7
imp 25 19
all 26
= 2 4
imp 28 7
all 29
imp 30 7
imp 31 19
all 32
imp 33 7
imp 27 34
imp 35 7
imp 21 36
imp 36 21
imp 38 7
imp 37 39
imp 40 7
all 41
all 42
all 43"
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
* 122 1
= 241 17
imp 242 89
all 243
imp 244 89
= 70 5
imp 246 89
all 247
imp 248 89
= 241 5
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
all 257
= 59 122
imp 259 89
all 260
imp 261 89
= 59 17
imp 263 89
all 264
imp 265 89
= 1 51
imp 266 267
imp 262 268
all 269
= 59 137
imp 271 89
all 272
imp 273 89
imp 274 268
all 275
imp 270 276
imp 245 277
all 278
all 279
all 280
imp 226 89
all 282
imp 283 89
imp 284 201
all 285
imp 266 266
imp 102 287
all 288
imp 289 89
imp 92 290
imp 291 89
imp 292 89
imp 102 293
imp 294 89
all 295
+ 51 1
= 297 5
imp 298 89
all 299
imp 300 89
imp 301 207
all 302
= 297 6
imp 304 89
all 305
imp 306 89
all 307
s 122
= 7 309
imp 310 89
all 311
imp 312 89
* 309 1
+ 314 5
= 315 17
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
imp 322 89
all 323
imp 324 89
all 325
all 326
= 7 122
imp 328 89
all 329
imp 330 89
+ 69 1
= 332 122
imp 333 89
imp 331 334
imp 335 89
imp 336 89
all 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 301 342
all 343
all 344
= 17 0
= 1 122
imp 346 347
= 297 122
imp 349 89
all 350
imp 351 89
+ 241 5
= 353 137
imp 354 89
all 355
imp 356 89
imp 357 89
imp 331 358
imp 359 89
imp 352 360
imp 361 89
imp 348 362
imp 363 89
imp 336 364
all 365
all 366
all 367
all 368
= 5 0
= 1 17
imp 370 371
= 297 17
imp 373 89
all 374
imp 375 89
= 7 17
imp 377 89
all 378
imp 379 89
+ 70 5
= 381 122
imp 382 89
all 383
imp 384 89
imp 385 89
imp 380 386
imp 387 89
imp 376 388
imp 389 89
imp 372 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
imp 183 118
all 398
all 399
imp 262 266
imp 274 401
all 402
imp 403 89
imp 266 404
imp 405 89
imp 406 89
imp 262 407
imp 408 89
imp 274 266
imp 262 410
all 411
imp 412 89
imp 262 413
imp 414 89
imp 415 89
imp 266 416
imp 417 89
imp 409 418
all 419
all 420
all 421
= 241 18
imp 423 89
all 424
imp 425 89
imp 426 253
imp 245 427
all 428
all 429
all 430
imp 426 245
imp 253 432
all 433
all 434
all 435
+ 17 158
+ 0 241
= 437 438
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
imp 445 249
all 446
all 447
v n5
* 449 5
+ 137 450
* 449 1
+ 122 452
= 451 453
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
+ 122 450
+ 17 452
= 461 462
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
= 451 462
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
imp 469 476
imp 460 477
all 478
all 479
all 480
all 481
* 137 5
+ 122 483
* 137 1
+ 17 485
= 484 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
+ 17 483
+ 122 485
= 494 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 493 502
all 503
all 504
all 505
= 485 122
imp 507 89
all 508
imp 509 89
imp 493 469
imp 510 511
all 512
all 513
all 514
all 515
imp 249 445
all 517
all 518
= 59 449
imp 520 89
all 521
imp 522 89
imp 523 266
imp 274 524
all 525
imp 526 89
imp 274 527
imp 528 89
imp 529 89
imp 262 530
imp 531 89
imp 262 524
all 533
imp 534 89
imp 274 535
imp 536 89
imp 537 89
imp 266 538
imp 539 89
imp 532 540
imp 460 541
all 542
all 543
all 544
all 545
imp 346 370
= 7 137
imp 548 89
all 549
imp 550 89
* 122 17
+ 552 1
= 553 137
imp 554 89
imp 551 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 352 560
imp 561 89
imp 547 562
imp 563 89
imp 336 564
all 565
all 566
all 567
all 568
imp 370 201
imp 376 339
imp 571 89
imp 570 572
imp 573 89
imp 574 89
all 575
imp 576 89
all 577
all 578
imp 210 380
all 580
all 581
s 137
+ 583 1
s 449
= 584 585
imp 586 89
all 587
imp 588 89
* 583 5
+ 590 122
= 591 449
* 583 1
+ 593 17
= 594 449
imp 595 214
imp 592 596
imp 589 597
all 598
all 599
all 600
all 601
all 602
all 603
+ 309 1
= 605 449
imp 606 89
all 607
imp 608 89
* 137 122
+ 610 17
= 611 449
imp 612 89
imp 609 613
imp 614 89
= 7 449
imp 616 89
all 617
imp 618 89
+ 483 1
= 620 449
imp 621 89
imp 619 622
imp 623 89
= 122 5
= 17 1
imp 626 89
imp 625 627
imp 628 89
imp 624 629
imp 615 630
all 631
all 632
all 633
all 634
all 635
all 636
imp 364 336
imp 564 638
imp 352 639
all 640
all 641
all 642
all 643
imp 364 333
imp 564 645
all 646
all 647
all 648
all 649
+ 137 241
= 437 651
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 392 658
all 659
all 660
all 661
= 122 0
= 5 17
imp 663 664
= 297 137
imp 666 89
all 667
imp 668 89
= 179 137
imp 670 89
all 671
imp 672 89
+ 485 17
= 674 122
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 669 681
imp 682 89
imp 665 683
imp 684 89
imp 523 410
all 686
imp 687 89
imp 262 688
imp 689 89
imp 690 89
imp 274 691
imp 692 89
imp 540 693
imp 685 694
all 695
all 696
all 697
all 698
= 25 122
imp 700 89
all 701
imp 702 89
imp 409 89
all 704
imp 705 89
imp 703 706
all 707
all 708
all 709
all 706
all 711
* 552 1
= 713 158
imp 714 89
all 715
imp 716 89
imp 249 717
all 718
all 719
all 720
imp 346 89
imp 717 249
imp 722 723
all 724
all 725
all 726
= 241 449
imp 728 89
all 729
imp 730 89
= 241 137
imp 732 89
all 733
imp 734 89
v n6
= 59 736
imp 737 89
all 738
imp 739 89
imp 523 274
imp 740 741
all 742
imp 743 89
imp 735 744
imp 745 89
imp 746 89
imp 731 747
imp 748 89
* 17 449
= 59 750
imp 751 89
all 752
imp 753 89
* 17 137
= 59 755
imp 756 89
all 757
imp 758 89
* 17 122
= 59 760
imp 761 89
all 762
imp 763 89
imp 759 764
imp 754 765
imp 749 766
all 767
all 768
all 769
all 770
all 771
imp 114 249
all 773
all 774
= 55 17
imp 776 89
all 777
imp 778 89
= 59 51
imp 780 89
all 781
imp 782 89
imp 266 783
imp 262 784
all 785
imp 786 89
imp 97 787
imp 788 89
imp 789 89
imp 779 790
imp 791 89
imp 270 792
all 793
all 794
= 241 69
imp 796 89
all 797
imp 798 89
imp 245 799
all 800
all 801
all 802
imp 262 267
imp 266 804
all 805
= 59 552
imp 807 89
all 808
imp 809 89
imp 810 262
imp 262 810
imp 812 89
imp 811 813
imp 814 89
imp 806 815
all 816
all 817
all 818
imp 274 267
imp 266 820
all 821
imp 810 266
imp 266 810
imp 824 89
imp 823 825
imp 826 89
imp 822 827
all 828
all 829
all 830
imp 270 806
all 832
all 833
imp 270 89
imp 276 835
imp 836 89
= 59 610
imp 838 89
all 839
imp 840 89
imp 841 268
all 842
imp 837 843
imp 843 837
hyp
= 241 552
imp 847 89
all 848
imp 849 89
= 485 610
imp 851 89
all 852
imp 853 89
* 449 137
= 59 855
imp 856 89
all 857
imp 858 89
imp 859 268
all 860
imp 523 268
all 862
imp 861 863
imp 854 864
= 452 17
imp 866 89
all 867
imp 868 89
imp 740 268
all 870
imp 270 871
imp 869 872
all 873
spec 280 17 846
spec 874 69 875
spec 865 1 876
= 69 69
spec 848 5 846
refl 69
law 880
mp 878 879 881
intro 882
mp 850 877 883
mp 843 884 846
mp 276 846 885
= 70 552
imp 887 89
all 888
imp 889 89
= 241 610
imp 891 89
all 892
imp 893 89
imp 861 276
imp 894 895
= 485 17
imp 897 89
all 898
imp 899 89
imp 270 863
imp 900 901
all 902
spec 280 5 846
spec 903 69 904
spec 896 1 905
* 5 17
= 907 69
spec 888 17 846
= 1 552
* 1 122
= 241 911
spec 66 17 846
spec 912 5 913
subst 910 69 907 914 881
mp 908 909 915
intro 916
mp 890 906 917
mp 843 918 846
mp 270 886 919
intro 920
intro 921
mp 845 846 922
imp 274 804
spec 924 1 846
imp 841 262
imp 262 841
imp 927 89
imp 926 928
imp 523 267
imp 266 930
all 931
imp 740 267
imp 266 933
all 934
imp 859 274
imp 274 859
imp 937 89
imp 936 938
imp 939 89
imp 935 940
v n7
= 59 942
imp 943 89
all 944
imp 945 89
imp 946 267
imp 266 947
all 948
* 736 17
= 59 950
imp 951 89
all 952
imp 953 89
imp 954 266
imp 266 954
imp 956 89
imp 955 957
imp 958 89
imp 949 959
all 960
spec 830 122 846
spec 961 17 962
spec 941 1 963
imp 262 930
all 965
= 70 122
imp 967 89
all 968
imp 969 89
imp 276 270
imp 970 971
spec 280 1 846
spec 279 5 973
spec 972 122 974
mp 266 975 846
imp 523 804
all 977
imp 871 935
spec 833 122 846
spec 979 5 980
mp 978 981 846
mp 966 976 982
mp 932 964 983
mp 926 846 846
intro 985
intro 986
mp 929 984 987
intro 988
dne 989
mp 841 990 846
mp 262 925 991
mp 266 992 846
intro 993
intro 994
gen 995
intro 996
mp 270 846 846
intro 998
intro 999
mp 836 846 1000
intro 1001
dne 1002
mp 270 997 1003
intro 1004
mp 276 846 846
intro 1006
intro 1007
mp 836 846 1008
intro 1009
dne 1010
mp 276 1005 1011
intro 1012
mp 837 1013 846
intro 1014
mp 844 923 1015
intro 1016
gen 1017
gen 1018
gen 1019
intro 1020
mp 262 925 846
mp 266 1022 846
intro 1023
intro 1024
gen 1025
intro 1026
gen 1027
gen 1028
mp 834 1021 1029
intro 1030
imp 764 266
imp 266 764
imp 1033 89
imp 1032 1034
* 122 137
= 59 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 262
imp 262 1040
imp 1042 89
imp 1041 1043
imp 1044 89
imp 932 1045
= 59 156
imp 1047 89
all 1048
imp 1049 89
imp 1050 274
imp 274 1050
imp 1052 89
imp 1051 1053
imp 1054 89
imp 806 1055
all 1056
spec 818 5 846
spec 1057 17 1058
spec 1046 1 1059
mp 822 1060 846
mp 1032 846 846
intro 1062
intro 1063
mp 1035 1061 1064
intro 1065
dne 1066
subst 249 69 907 914 846
mp 764 1067 1068
intro 1069
mp 823 846 1070
= 70 158
imp 1072 89
all 1073
imp 1074 89
imp 970 1075
spec 802 1 846
spec 801 5 1077
spec 1076 17 1078
mp 266 1079 846
subst 249 907 69 915 1080
intro 1081
mp 824 1071 1082
intro 1083
intro 1084
gen 1085
gen 1086
gen 1087
mp 831 1031 1088
intro 1089
* 17 51
spec 53 17 846
= 59 158
imp 1093 89
all 1094
imp 1095 89
imp 262 783
imp 266 1097
all 1098
imp 1099 89
imp 779 1100
imp 1101 89
imp 1102 89
imp 97 1103
imp 1104 89
= 55 122
imp 1106 89
all 1107
imp 1108 89
imp 274 783
imp 262 1110
all 1111
imp 1112 89
imp 1109 1113
imp 1114 89
imp 1115 89
imp 779 1116
imp 1117 89
* 137 51
= 59 1119
imp 1120 89
all 1121
imp 1122 89
imp 841 1123
imp 1050 1124
imp 1118 1125
= 55 137
imp 1127 89
all 1128
imp 1129 89
imp 523 783
imp 274 1131
all 1132
imp 1133 89
imp 1130 1134
imp 1135 89
imp 1136 89
imp 1109 1137
imp 1138 89
= 59 1091
imp 1140 89
all 1141
imp 1142 89
imp 759 1143
imp 764 1144
imp 1139 1145
all 1146
imp 740 274
imp 523 1148
all 1149
imp 1150 89
imp 731 1151
imp 1152 89
imp 1153 89
imp 735 1154
imp 1155 89
imp 754 764
imp 759 1157
imp 1156 1158
all 1159
all 1160
spec 771 1 846
spec 770 5 1162
spec 1161 51 1163
spec 1147 17 1164
spec 1126 1 1165
spec 794 1 846
spec 793 5 1167
mp 806 1168 846
mp 1105 1166 1169
* 1 17
= 1171 70
spec 1094 17 846
= 1 158
spec 912 1 913
refl 70
law 1176
subst 1174 70 1171 1175 1177
mp 1172 1173 1178
intro 1179
mp 1096 1170 1180
mp 810 1181 846
subst 249 1091 17 1092 1182
intro 1183
mp 811 846 1184
= 70 137
imp 1186 89
all 1187
imp 1188 89
= 70 483
imp 1190 89
all 1191
imp 1192 89
imp 1189 1193
spec 801 17 1077
spec 1194 5 1195
mp 262 1196 846
intro 1197
mp 812 1185 1198
intro 1199
intro 1200
gen 1201
gen 1202
gen 1203
mp 819 1090 1204
intro 1205
= 485 552
imp 1207 89
all 1208
imp 1209 89
* 122 64
= 1211 69
spec 1208 64 846
* 137 907
= 1214 1
* 241 5
* 483 17
= 1217 1171
refl 1216
law 1219
subst 1218 241 17 846 1220
= 1 1217
* 483 1
* 137 59
= 1223 1224
* 450 1
* 449 59
= 1226 1227
all 1228
spec 86 122 846
spec 1229 1 1230
spec 1225 5 1231
subst 1222 1216 1211 1232 1220
subst 1215 1216 69 1221 1233
mp 1212 1213 1234
intro 1235
mp 1210 846 1236
intro 1237
gen 1238
mp 244 846 1239
intro 1240
dne 1241
intro 1242
gen 1243
gen 1244
gen 1245
mp 803 1206 1246
intro 1247
spec 97 5 846
mp 779 846 1249
spec 97 1 846
mp 97 846 1251
spec 774 1 846
spec 773 51 1253
mp 267 1254 1023
intro 1255
intro 1256
gen 1257
mp 786 1252 1258
intro 1259
mp 789 1250 1260
intro 1261
intro 1262
gen 1263
gen 1264
mp 795 1248 1265
intro 1266
spec 92 5 846
subst 253 5 1 846 1268
intro 1269
gen 1270
gen 1271
mp 775 1267 1272
intro 1273
imp 370 89
* 122 736
= 59 1276
imp 1277 89
all 1278
imp 1279 89
* 122 449
= 59 1281
imp 1282 89
all 1283
imp 1284 89
* 137 942
= 59 1286
imp 1287 89
all 1288
imp 1289 89
* 137 736
= 59 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 266
imp 1290 1296
all 1297
imp 1298 89
imp 1285 1299
imp 1300 89
imp 1301 89
imp 1280 1302
imp 1303 89
imp 1304 89
all 1305
v n8
* 449 1307
= 59 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 401
all 1313
imp 1314 89
imp 266 1315
imp 1316 89
imp 1317 89
imp 1290 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
* 5 122
* 5 137
spec 711 1325 846
spec 1323 1324 1326
= 70 1036
imp 1328 89
all 1329
imp 1330 89
= 241 1281
imp 1332 89
all 1333
imp 1334 89
= 241 1276
imp 1336 89
all 1337
imp 1338 89
mp 1301 846 846
intro 1340
intro 1341
mp 1303 846 1342
intro 1343
dne 1344
mp 1298 846 846
intro 1346
intro 1347
mp 1300 1345 1348
intro 1349
dne 1350
spec 1297 17 1351
= 750 750
spec 1337 449 846
refl 750
law 1355
mp 1353 1354 1356
intro 1357
mp 1339 1352 1358
= 755 755
spec 1333 137 846
refl 755
law 1362
mp 1360 1361 1363
intro 1364
mp 1335 1359 1365
* 137 449
= 241 1367
imp 1368 89
all 1369
imp 1370 89
= 70 1367
imp 1372 89
all 1373
imp 1374 89
= 485 5
imp 1376 89
all 1377
imp 1378 89
imp 253 1379
imp 510 1380
= 452 5
imp 1382 89
all 1383
imp 1384 89
imp 249 1385
imp 869 1386
all 1387
spec 257 17 846
spec 1388 5 1389
spec 1381 1036 1390
= 241 1291
imp 1392 89
all 1393
imp 1394 89
= 241 1286
imp 1396 89
all 1397
imp 1398 89
* 449 942
= 59 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 262
imp 1312 1405
= 70 1291
imp 1407 89
all 1408
imp 1409 89
all 1406
imp 1411 89
imp 1410 1412
= 70 1286
imp 1414 89
all 1415
imp 1416 89
imp 1413 89
imp 1418 89
imp 1417 1419
mp 1418 846 846
intro 1421
intro 1422
mp 1420 846 1423
intro 1424
dne 1425
mp 1411 846 846
intro 1427
intro 1428
mp 1413 1426 1429
intro 1430
dne 1431
spec 1406 17 1432
mp 1399 1433 846
mp 1395 1434 846
mp 245 1391 1435
* 449 736
= 59 1437
imp 1438 89
all 1439
imp 1440 89
* 449 17
* 1442 1
= 1443 450
imp 1444 89
all 1445
imp 1446 89
imp 249 1447
* 950 1
* 736 5
= 1449 1450
imp 1451 89
all 1452
imp 1453 89
imp 249 1454
all 1455
spec 720 122 846
spec 1456 1 1457
spec 1448 137 1458
= 59 1307
imp 1460 89
all 1461
imp 1462 89
imp 946 740
imp 1463 1464
= 452 736
imp 1466 89
all 1467
imp 1468 89
all 1465
imp 1470 89
imp 1469 1471
= 452 942
imp 1473 89
all 1474
imp 1475 89
imp 1472 89
imp 1477 89
imp 1476 1478
mp 1477 846 846
intro 1480
intro 1481
mp 1479 846 1482
intro 1483
dne 1484
mp 1470 846 846
intro 1486
intro 1487
mp 1472 1485 1488
intro 1489
dne 1490
spec 1465 1 1491
= 1223 1286
imp 1493 89
all 1494
imp 1495 89
imp 663 89
= 137 0
imp 1498 89
imp 1447 249
imp 1499 1500
= 449 0
imp 1502 89
imp 1454 249
imp 1503 1504
all 1505
spec 726 122 846
spec 1506 1 1507
spec 1501 736 1508
mp 1497 1509 846
= 1 483
refl 241
law 1512
subst 1511 241 5 846 1513
mp 1417 846 846
intro 1515
intro 1516
mp 1420 846 1517
intro 1518
dne 1519
subst 1312 5 241 1514 1520
mp 1496 1510 1521
mp 946 1492 1522
= 1223 1291
imp 1524 89
all 1525
imp 1526 89
spec 1501 449 1508
mp 1497 1528 846
mp 1410 846 846
intro 1530
intro 1531
mp 1413 1426 1532
intro 1533
dne 1534
subst 1404 5 241 1514 1535
mp 1527 1529 1536
mp 740 1523 1537
mp 523 1459 1538
subst 1441 241 5 846 1539
mp 1375 1436 1540
mp 1371 846 1541
intro 1542
gen 1543
mp 252 1366 1544
intro 1545
dne 1546
mp 1331 846 1547
intro 1548
gen 1549
mp 1306 1327 1550
intro 1551
dne 1552
mp 764 846 1553
intro 1554
= 1 760
= 911 0
refl 5
law 1558
subst 371 5 0 846 1559
spec 49 17 846
subst 1557 0 5 1560 1561
refl 907
law 1563
subst 1556 907 0 1562 1564
spec 102 1 846
subst 249 0 907 1565 1566
mp 764 846 1567
intro 1568
mp 1275 1555 1569
intro 1570
dne 1571
intro 1572
intro 1573
intro 1574
gen 1575
gen 1576
gen 1577
gen 1578
gen 1579
mp 772 1274 1580
intro 1581
spec 243 1 846
= 137 203
imp 1584 89
all 1585
spec 208 122 846
mp 1497 1587 846
= 158 17
* 158 203
= 1590 230
* 156 203
* 122 203
= 1592 1593
= 156 122
imp 1594 1595
* 449 122
* 1597 203
= 1598 231
= 1597 5
imp 1599 1600
all 1601
spec 239 158 846
spec 1602 17 1603
spec 1596 1 1604
* 156 1
= 1606 241
* 156 449
= 1608 1
* 610 5
* 855 17
= 1611 1
* 1 449
= 452 1613
spec 66 137 846
spec 1614 17 1615
subst 1612 156 755 1616 846
* 5 1036
= 1 1611
* 1036 5
* 1367 17
= 1621 1
* 122 1325
* 137 750
= 1624 1
* 1324 137
* 755 1
* 17 485
= 1627 1628
* 158 1
* 122 59
= 1630 1631
all 1632
spec 86 5 846
spec 1633 122 1634
spec 1629 137 1635
* 158 137
= 1608 1613
* 1 137
= 485 1639
spec 66 122 846
spec 1640 5 1641
refl 1637
law 1643
subst 1638 158 1324 1642 1644
= 1 1608
* 137 70
= 1606 1647
spec 1229 5 1230
spec 1648 137 1649
subst 1646 1637 1623 1650 1644
subst 1625 1637 1626 1645 1651
subst 1625 1626 1618 1636 1652
* 122 483
* 137 1442
= 1655 485
spec 1614 5 1615
refl 1654
law 1658
subst 1656 483 1325 1657 1659
* 1367 1
* 137 452
= 1661 1662
spec 1229 137 1230
spec 1663 5 1664
subst 1622 1654 1623 1660 1665
subst 1622 1623 1618 1653 1666
= 1611 1171
spec 1614 122 1615
refl 1610
law 1670
subst 1668 610 1036 1669 1671
subst 1612 1620 1618 1667 1672
subst 1619 1610 1618 1673 1671
subst 1609 1626 1618 1636 1645
subst 1609 1618 1610 1674 1675
subst 1609 1610 755 1617 1676
subst 1607 137 203 846 1677
mp 1591 1605 1678
mp 1589 846 1679
intro 1680
gen 1681
mp 1586 1588 1682
intro 1683
dne 1684
mp 246 1583 1685
intro 1686
mp 245 846 1687
intro 1688
gen 1689
mp 716 846 1690
intro 1691
dne 1692
intro 1693
intro 1694
gen 1695
gen 1696
gen 1697
mp 727 1582 1698
intro 1699
* 610 1
= 1701 156
imp 1702 89
all 1703
imp 1704 89
spec 1703 1 846
= 1610 1
* 122 70
* 137 158
= 1709 485
refl 1708
law 1711
subst 1710 70 5 846 1712
* 1 760
= 1 1709
= 1709 1
* 122 1171
* 137 1324
= 1718 1
* 1 552
* 5 610
= 1721 59
spec 1640 17 1641
refl 1720
law 1724
subst 1722 552 760 1723 1725
* 911 17
* 1325 1
* 5 485
= 1728 1729
spec 86 1 846
spec 85 122 1731
spec 1730 17 1732
* 241 17
* 483 122
= 1735 911
spec 1640 1 1641
refl 1734
law 1738
subst 1736 241 911 1737 1739
= 1 1735
spec 1225 17 1231
subst 1741 1734 1717 1742 1739
subst 1719 1734 1727 1740 1743
subst 1719 1727 1720 1733 1744
subst 1719 1720 1714 1726 1745
subst 1710 70 1171 1175 1712
subst 1716 1717 1714 1746 1747
subst 1715 1708 1714 1748 1712
* 760 1
= 1620 1
* 17 911
= 1623 1
* 1171 122
* 1324 1
* 5 241
= 1755 1756
spec 85 17 1731
spec 1757 122 1758
* 70 122
= 1637 1639
refl 1760
law 1762
subst 1761 70 1171 1175 1763
= 1 1637
all 1225
spec 86 17 846
spec 1766 1 1767
spec 1632 122 1768
subst 1765 1760 1752 1769 1763
subst 1753 1760 1754 1764 1770
subst 1753 1754 1714 1759 1771
* 17 241
= 1654 241
refl 1773
law 1775
subst 1774 241 911 1737 1776
* 1036 1
* 122 485
= 1778 1779
spec 1766 122 1767
spec 1780 1 1781
subst 1751 1773 1752 1777 1782
subst 1751 1752 1714 1772 1783
= 1610 64
refl 713
law 1786
subst 1785 552 760 1723 1787
subst 1707 1750 1714 1784 1788
subst 1707 1714 1708 1749 1789
subst 1707 1708 158 1713 1790
mp 714 1706 1791
intro 1792
mp 1705 846 1793
intro 1794
gen 1795
mp 248 846 1796
intro 1797
dne 1798
intro 1799
gen 1800
gen 1801
gen 1802
mp 721 1700 1803
intro 1804
= 25 17
imp 1806 89
all 1807
imp 1808 89
= 123 122
imp 1810 89
all 1811
imp 1812 89
imp 523 401
all 1814
imp 1815 89
imp 266 1816
imp 1817 89
imp 1818 89
imp 274 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1813 1824
= 25 137
imp 1826 89
all 1827
imp 1828 89
imp 1829 706
all 1830
spec 709 5 846
spec 1831 5 1832
spec 1825 1 1833
spec 107 5 846
mp 1809 1834 1835
gen 1836
gen 1837
mp 712 1805 1838
intro 1839
= 25 309
imp 1841 89
all 1842
imp 1843 89
imp 1844 706
all 1845
all 1846
imp 709 1847
all 1848
= 25 0
imp 1850 89
all 1851
imp 1852 89
imp 1853 706
all 1854
all 1855
ind 709
imp 262 287
all 1858
imp 1859 89
imp 92 1860
imp 1861 89
imp 1862 89
imp 266 1863
imp 1864 89
spec 704 1 846
= 70 17
imp 1867 89
all 1868
imp 1869 89
imp 262 262
imp 266 1871
all 1872
imp 1873 89
imp 1870 1874
imp 1875 89
imp 1876 89
imp 249 1877
imp 1878 89
spec 285 5 846
mp 1853 1880 846
subst 371 5 0 1881 1559
spec 295 1 846
subst 1879 0 5 1882 1883
mp 1865 1866 1884
intro 1885
intro 1886
gen 1887
gen 1888
mp 1856 1857 1889
= 1 5
imp 346 1891
= 353 17
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 331 1897
imp 1898 89
imp 352 1899
imp 1900 89
imp 1892 1901
imp 1902 89
imp 1903 89
all 1904
spec 396 1 846
spec 395 5 1906
imp 693 89
all 1908
imp 1909 89
imp 540 89
all 1911
= 8 137
imp 1913 89
all 1914
imp 1915 89
= 25 449
imp 1917 89
all 1918
imp 1919 89
imp 1920 706
= 25 736
imp 1922 89
all 1923
imp 1924 89
imp 1925 706
all 1926
spec 1927 1 846
spec 1921 17 1928
= 7 583
imp 1930 89
all 1931
imp 1932 89
spec 399 1 846
spec 398 122 1934
= 123 583
imp 1936 89
all 1937
imp 1938 89
= 138 5
imp 1940 89
all 1941
imp 1942 89
imp 1943 196
imp 673 1944
= 605 17
imp 1946 89
all 1947
imp 1948 89
= 605 5
imp 1950 89
all 1951
imp 1952 89
imp 118 1953
imp 1949 1954
all 1955
spec 135 203 846
spec 1956 17 1957
spec 1945 309 1958
mp 1900 846 846
intro 1960
intro 1961
mp 1902 846 1962
intro 1963
dne 1964
= 0 17
imp 1966 89
= 2 122
imp 1968 89
all 1969
imp 1970 89
= 0 1
imp 1972 89
imp 1973 301
imp 112 1974
spec 220 0 846
spec 1975 17 1976
spec 112 17 846
mp 1971 1977 1978
refl 0
law 1980
subst 201 0 17 846 1981
mp 346 846 1982
intro 1983
mp 1967 1979 1984
mp 352 1965 1985
mp 331 846 846
intro 1987
intro 1988
mp 1898 1986 1989
intro 1990
dne 1991
mp 331 1959 1992
mp 1939 1993 846
mp 1933 1935 1994
mp 1916 1929 1995
imp 740 524
all 1997
imp 1998 89
imp 274 1999
imp 2000 89
imp 2001 89
imp 523 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
spec 2005 1 846
= 17 122
imp 1498 2009
= 297 449
imp 2011 89
all 2012
imp 2013 89
+ 452 122
= 2015 137
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 609 2020
imp 2021 89
imp 2014 2022
imp 2023 89
imp 2010 2024
imp 2025 89
imp 740 266
imp 274 2027
all 2028
imp 2029 89
imp 523 2030
imp 2031 89
imp 2032 89
imp 262 2033
imp 2034 89
imp 2035 2004
imp 2026 2036
= 5 137
imp 1502 2038
= 297 736
imp 2040 89
all 2041
imp 2042 89
= 179 736
imp 2044 89
all 2045
imp 2046 89
* 736 1
+ 2048 17
= 2049 449
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
imp 2043 2056
imp 2057 89
imp 2039 2058
imp 2059 89
imp 946 266
imp 262 2061
all 2062
imp 2063 89
imp 740 2064
imp 2065 89
imp 2066 89
imp 266 2067
imp 2068 89
imp 946 2027
all 2070
imp 2071 89
imp 523 2072
imp 2073 89
imp 2074 89
imp 740 2075
imp 2076 89
imp 2069 2077
imp 2060 2078
all 2079
= 736 0
imp 2081 664
= 297 942
imp 2083 89
all 2084
imp 2085 89
= 179 942
imp 2087 89
all 2088
imp 2089 89
* 942 1
+ 2091 17
= 2092 122
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
imp 2086 2099
imp 2100 89
imp 2082 2101
imp 2102 89
imp 1463 266
imp 262 2104
all 2105
imp 2106 89
imp 946 2107
imp 2108 89
imp 2109 89
imp 266 2110
imp 2111 89
imp 1463 410
all 2113
imp 2114 89
imp 262 2115
imp 2116 89
imp 2117 89
imp 946 2118
imp 2119 89
imp 2112 2120
imp 2103 2121
all 2122
all 2123
spec 698 122 846
spec 2124 17 2125
spec 2080 5 2126
spec 2037 1 2127
mp 685 2128 846
mp 540 2129 846
mp 693 2008 2130
intro 2131
mp 2007 846 2132
intro 2133
gen 2134
mp 1912 1996 2135
intro 2136
dne 2137
mp 1910 846 2138
intro 2139
gen 2140
mp 1905 1907 2141
intro 2142
dne 2143
mp 706 846 2144
intro 2145
subst 1879 0 5 1560 1883
mp 1865 1866 2147
intro 2148
mp 706 846 2149
intro 2150
mp 1275 2146 2151
intro 2152
dne 2153
intro 2154
gen 2155
gen 2156
intro 2157
gen 2158
mp 1849 1890 2159
mp 710 1840 2160
intro 2161
imp 523 2027
all 2163
imp 2164 89
imp 523 2165
imp 2166 89
imp 2167 89
imp 274 2168
imp 2169 89
imp 2170 2004
imp 740 401
all 2172
imp 2173 89
imp 266 2174
imp 2175 89
imp 2176 89
imp 523 2177
imp 2178 89
imp 262 2027
all 2180
imp 2181 89
imp 523 2182
imp 2183 89
imp 2184 89
imp 266 2185
imp 2186 89
imp 2179 2187
all 2188
spec 421 17 846
spec 2189 122 2190
spec 2171 1 2191
+ 137 452
= 461 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
+ 137 1450
+ 449 2048
= 2201 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2035 2170
imp 2209 2210
* 942 5
+ 449 2212
+ 122 2091
= 2213 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 523 2061
all 2222
imp 2223 89
imp 740 2224
imp 2225 89
imp 2226 89
imp 274 2227
imp 2228 89
imp 2229 2069
imp 2221 2230
all 2231
* 1307 5
+ 137 2233
* 1307 1
+ 122 2235
= 2234 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 274 2104
all 2244
imp 2245 89
imp 946 2246
imp 2247 89
imp 2248 89
imp 262 2249
imp 2250 89
imp 2251 2112
imp 2243 2252
all 2253
all 2254
spec 545 122 846
spec 2255 5 2256
spec 2232 17 2257
spec 2211 1 2258
imp 1498 347
+ 452 5
= 2261 137
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 619 2266
imp 2267 89
imp 2014 2268
imp 2269 89
imp 2260 2270
imp 2271 89
+ 17 1450
= 2273 2202
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2272 2280
= 1 137
imp 370 2282
= 381 449
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 380 2288
imp 2289 89
imp 376 2290
imp 2291 89
imp 2283 2292
imp 2293 89
+ 736 241
= 437 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2294 2302
all 2303
spec 661 17 846
spec 2304 122 2305
spec 2281 5 2306
mp 685 2307 846
mp 2200 2259 2308
mp 540 2309 846
mp 532 2192 2310
intro 2311
intro 2312
gen 2313
gen 2314
gen 2315
gen 2316
mp 699 2162 2317
intro 2318
imp 346 201
+ 158 1
= 2321 137
imp 2322 89
imp 551 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 352 2328
imp 2329 89
imp 2320 2330
imp 2331 89
imp 2332 89
all 2333
= 332 449
imp 2335 89
imp 331 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 376 2341
imp 2342 89
imp 570 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
spec 578 17 846
spec 2348 5 2349
+ 449 485
= 484 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
spec 2356 1 846
+ 5 70
* 17 0
+ 122 2361
= 2360 2362
spec 653 0 846
= 437 1
+ 158 17
= 2366 1
* 122 0
+ 137 2368
= 1 2369
= 2369 1
+ 122 0
add0 122
law 2373
= 2369 138
mul0 17
law 2376
refl 2362
law 2378
subst 2375 2361 0 2377 2379
subst 2371 2372 122 2374 2380
subst 2370 2362 122 2381 2379
= 5 122
imp 346 2383
= 179 122
imp 2385 89
all 2386
imp 2387 89
+ 241 17
= 2389 137
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 352 2396
imp 2397 89
imp 2384 2398
imp 2399 89
imp 663 370
= 157 449
imp 2402 89
imp 619 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 669 2408
imp 2409 89
imp 2401 2410
imp 2411 89
imp 663 2282
+ 485 5
= 2414 449
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 551 2419
imp 2420 89
imp 669 2421
imp 2422 89
imp 2413 2423
imp 2424 89
imp 2425 2322
imp 2412 2426
imp 1498 370
= 7 736
imp 2429 89
all 2430
imp 2431 89
+ 1442 1
= 2433 736
imp 2434 89
imp 2432 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2014 2440
imp 2441 89
imp 2428 2442
imp 2443 89
= 1 449
imp 1498 2445
= 2261 736
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 619 2451
imp 2452 89
imp 2014 2453
imp 2454 89
imp 2446 2455
imp 2456 89
imp 2457 621
imp 2444 2458
all 2459
= 553 942
imp 2461 89
imp 551 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 352 2467
imp 2468 89
imp 547 2469
imp 2470 89
= 1 736
imp 346 2472
= 353 942
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 331 2478
imp 2479 89
imp 352 2480
imp 2481 89
imp 2473 2482
imp 2483 89
= 332 736
imp 2484 2485
imp 2471 2486
all 2487
all 2488
spec 649 122 846
spec 2489 17 2490
spec 2460 1 2491
spec 2427 5 2492
mp 2332 2493 846
mp 2400 2494 846
subst 2367 122 2362 2382 2495
+ 1171 5
= 1 2366
= 2366 42
refl 381
law 2500
subst 2499 70 1171 1175 2501
subst 2498 381 2497 2502 2501
+ 5 1171
= 25 42
spec 15 5 846
spec 2505 1171 2506
= 437 25
refl 2360
law 2509
subst 2508 70 1171 1175 2510
subst 2365 2504 2497 2507 2511
subst 2365 2497 381 2503 2512
subst 2365 381 2362 2496 2513
mp 2363 2364 2514
intro 2515
mp 655 2359 2516
intro 2517
mp 2358 846 2518
intro 2519
gen 2520
mp 2334 2350 2521
intro 2522
dne 2523
intro 2524
gen 2525
gen 2526
gen 2527
mp 662 2319 2528
intro 2529
imp 663 346
+ 610 1
= 2532 449
imp 2533 89
imp 619 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 669 2539
imp 2540 89
imp 2531 2541
imp 2542 89
imp 2425 557
imp 2543 2544
imp 669 2545
imp 2457 624
imp 2444 2547
imp 2014 2548
all 2549
imp 2485 89
imp 331 2551
imp 2552 89
imp 2484 2553
imp 2471 2554
imp 352 2555
all 2556
all 2557
spec 643 122 846
spec 2558 17 2559
spec 2550 5 2560
spec 2546 1 2561
mp 352 2562 1985
mp 564 2563 846
mp 364 2564 846
mp 333 846 846
intro 2566
intro 2567
mp 335 2565 2568
intro 2569
dne 2570
mp 333 846 2571
intro 2572
+ 552 5
= 2574 1
mp 348 846 846
intro 2576
intro 2577
mp 363 846 2578
intro 2579
dne 2580
mp 346 2581 846
spec 3 1 846
= 2574 13
= 552 1
* 0 5
spec 49 5 846
= 552 1171
subst 2588 17 0 846 881
subst 2585 2586 0 2587 2589
refl 332
law 2591
subst 2584 69 0 2590 2592
subst 2575 2 1 2583 2593
subst 2575 1 122 2582 2594
mp 333 846 2595
intro 2596
mp 722 2573 2597
intro 2598
dne 2599
intro 2600
intro 2601
gen 2602
gen 2603
gen 2604
gen 2605
mp 650 2530 2606
intro 2607
mp 561 846 846
intro 2609
intro 2610
mp 563 846 2611
intro 2612
dne 2613
mp 352 2614 846
= 2574 137
imp 2616 89
imp 673 2617
imp 2618 89
= 674 449
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 673 2624
imp 2625 89
imp 609 2621
imp 2627 89
+ 855 1
= 2629 736
imp 2630 89
imp 2432 2631
imp 2632 89
= 122 1
imp 664 89
imp 2634 2635
= 179 449
imp 2637 89
all 2638
imp 2639 89
+ 610 5
= 2641 449
imp 2642 89
imp 2640 2643
imp 2644 89
= 605 736
imp 2646 89
all 2647
imp 2648 89
+ 855 17
= 2650 736
imp 2651 89
imp 2649 2652
imp 2653 89
+ 450 1
= 2655 736
imp 2656 89
imp 2432 2657
imp 2658 89
= 137 5
imp 2660 627
imp 2661 89
imp 2659 2662
imp 2654 2663
= 584 942
imp 2665 89
all 2666
imp 2667 89
* 736 449
+ 2669 122
= 2670 942
imp 2671 89
imp 2668 2672
imp 2673 89
= 7 942
imp 2675 89
all 2676
imp 2677 89
+ 1450 1
= 2679 942
imp 2680 89
imp 2678 2681
imp 2682 89
= 449 5
imp 2634 89
imp 2684 2685
imp 2686 89
imp 2683 2687
imp 2674 2688
all 2689
= 605 1307
imp 2691 89
all 2692
imp 2693 89
* 942 736
+ 2695 17
= 2696 1307
imp 2697 89
imp 2694 2698
imp 2699 89
= 7 1307
imp 2701 89
all 2702
imp 2703 89
+ 2212 1
= 2705 1307
imp 2706 89
imp 2704 2707
imp 2708 89
= 736 5
imp 2710 627
imp 2711 89
imp 2709 2712
imp 2700 2713
all 2714
all 2715
v n9
= 605 2717
imp 2718 89
all 2719
imp 2720 89
* 1307 122
+ 2722 17
= 2723 2717
imp 2724 89
imp 2721 2725
imp 2726 89
= 7 2717
imp 2728 89
all 2729
imp 2730 89
+ 2233 1
= 2732 2717
imp 2733 89
imp 2731 2734
imp 2735 89
imp 2736 629
imp 2727 2737
all 2738
all 2739
all 2740
v n10
= 611 2742
imp 2743 89
imp 609 2744
imp 2745 89
= 620 2742
imp 2747 89
imp 619 2748
imp 2749 89
imp 2750 629
imp 2746 2751
all 2752
all 2753
all 2754
all 2755
spec 636 449 846
spec 2756 137 2757
spec 2741 122 2758
spec 2716 5 2759
spec 2690 1 2760
spec 2664 17 2761
mp 2645 2762 846
mp 2628 2763 846
mp 664 846 846
intro 2765
intro 2766
mp 2636 2764 2767
intro 2768
dne 2769
subst 2633 5 17 2770 846
intro 2771
mp 609 846 846
mp 2620 2773 846
intro 2774
mp 2628 2772 2775
mp 615 846 2776
intro 2777
gen 2778
mp 2622 846 2779
intro 2780
dne 2781
intro 2782
mp 2623 846 846
intro 2784
intro 2785
mp 2625 846 2786
intro 2787
dne 2788
mp 2623 2783 2789
intro 2790
mp 673 846 846
intro 2792
intro 2793
mp 2625 846 2794
intro 2795
dne 2796
mp 673 2791 2797
intro 2798
imp 663 2038
imp 669 2626
imp 2801 89
imp 2800 2802
mp 2801 846 846
intro 2804
intro 2805
mp 2803 846 2806
intro 2807
dne 2808
mp 669 2809 846
mp 2626 2799 2810
intro 2811
mp 554 846 846
intro 2813
intro 2814
mp 556 846 2815
intro 2816
dne 2817
mp 554 2812 2818
intro 2819
mp 551 846 846
intro 2821
intro 2822
mp 556 846 2823
intro 2824
dne 2825
mp 551 2820 2826
intro 2827
mp 557 2828 846
mp 2619 846 2829
intro 2830
gen 2831
mp 559 2615 2832
intro 2833
dne 2834
intro 2835
intro 2836
intro 2837
gen 2838
gen 2839
gen 2840
gen 2841
mp 644 2608 2842
intro 2843
= 449 203
imp 2845 89
all 2846
spec 302 137 846
= 297 309
imp 2849 89
all 2850
imp 2851 89
= 297 583
imp 2853 89
all 2854
imp 2855 89
= 584 5
imp 2857 89
all 2858
imp 2859 89
imp 2860 301
imp 2856 2861
imp 118 301
imp 376 2863
all 2864
spec 135 51 846
spec 2865 178 2866
spec 2862 137 2867
imp 112 307
spec 185 0 846
spec 2869 17 2870
mp 1971 2871 1978
mp 2852 2868 2872
intro 2773
intro 2874
mp 614 846 2875
intro 2876
dne 2877
mp 609 2873 2878
mp 2014 2848 2879
= 137 17
imp 625 89
imp 2881 2882
imp 2883 89
= 584 6
imp 2885 89
all 2886
imp 2887 89
* 203 137
+ 2889 122
= 2890 736
imp 2891 89
imp 2888 2892
imp 2893 89
* 203 17
+ 2895 5
= 2896 736
imp 2897 89
imp 183 2898
imp 2899 89
= 123 449
imp 2901 89
all 2902
imp 2903 89
+ 449 1
= 2905 122
imp 2906 89
all 2907
imp 2908 89
+ 736 1
= 2910 5
imp 2911 89
all 2912
imp 2913 89
= 8 736
imp 2915 89
all 2916
imp 2917 89
= 449 1
imp 2918 2919
imp 2914 2920
spec 224 137 846
spec 2921 17 2922
= 605 178
imp 2924 89
all 2925
imp 2926 89
* 6 122
+ 2928 17
= 2929 942
+ 58 137
= 2931 942
imp 2932 1916
imp 2930 2933
imp 2927 2934
= 584 309
imp 2936 89
all 2937
imp 2938 89
* 178 5
+ 2940 122
= 2941 1307
* 178 1
+ 2943 449
= 2944 1307
imp 2945 214
imp 2942 2946
imp 2939 2947
all 2948
+ 585 1
= 2950 583
imp 2951 89
all 2952
imp 2953 89
* 309 5
+ 2955 137
= 2956 2717
+ 314 17
= 2958 2717
imp 2959 214
imp 2957 2960
imp 2954 2961
all 2962
all 2963
= 591 2742
= 594 2742
imp 2966 214
imp 2965 2967
imp 589 2968
all 2969
all 2970
all 2971
v n11
= 591 2973
= 594 2973
imp 2975 214
imp 2974 2976
imp 589 2977
all 2978
all 2979
all 2980
all 2981
spec 603 736 846
spec 2982 1 2983
spec 2972 5 2984
spec 2964 122 2985
spec 2949 17 2986
spec 2935 137 2987
mp 183 2988 846
mp 2897 2989 846
mp 2891 2990 846
mp 2909 2923 2991
= 2950 178
imp 2993 89
all 2994
imp 2995 89
* 6 449
+ 2997 137
= 2998 942
+ 58 17
= 3000 942
imp 3001 2918
imp 2999 3002
imp 2996 3003
s 736
+ 3005 1
= 3006 309
imp 3007 89
all 3008
imp 3009 89
+ 2940 449
= 3011 1307
+ 2943 122
= 3013 1307
imp 3014 214
imp 3012 3015
imp 3010 3016
all 3017
s 942
+ 3019 1
= 3020 583
imp 3021 89
all 3022
imp 3023 89
+ 2955 736
= 3025 2717
imp 3026 2960
imp 3024 3027
all 3028
all 3029
spec 2972 122 2984
spec 3030 5 3031
spec 3018 137 3032
spec 3004 17 3033
mp 2888 3034 846
mp 2891 3035 846
mp 2897 3036 846
mp 2904 2992 3037
mp 2881 846 3038
+ 2889 5
= 2890 3040
+ 1 137
= 3042 42
imp 3043 2881
+ 1 449
= 3045 13
imp 3046 2684
all 3047
spec 46 122 846
spec 3048 5 3049
spec 3044 2889 3050
= 2998 1
= 942 1
= 2929 3000
refl 137
law 3055
subst 2445 137 17 3038 3056
refl 2896
law 3058
subst 3054 17 137 3057 3059
= 1 2929
subst 3061 2896 736 846 3059
subst 3053 2896 3040 3060 3062
subst 3052 736 3040 3063 846
mp 3041 3051 3064
mp 625 3039 3065
intro 3066
intro 3067
mp 2897 846 846
intro 3069
intro 3070
mp 2899 846 3071
intro 3072
dne 3073
mp 2897 3068 3074
intro 3075
mp 183 846 846
intro 3077
intro 3078
mp 2899 846 3079
intro 3080
dne 3081
mp 183 3076 3082
intro 3083
+ 911 17
= 3085 942
imp 3086 89
imp 1953 3087
imp 3088 89
subst 3089 449 203 846 846
mp 2900 3084 3090
intro 3091
mp 2891 846 846
intro 3093
intro 3094
mp 2893 846 3095
intro 3096
dne 3097
mp 2891 3092 3098
intro 3099
mp 2888 846 846
intro 3101
intro 3102
mp 2893 846 3103
intro 3104
dne 3105
mp 2888 3100 3106
intro 3107
= 2950 5
imp 3109 89
all 3110
imp 3111 89
+ 1613 137
= 3113 942
imp 3114 89
imp 3112 3115
imp 3116 89
subst 3117 449 203 846 846
mp 2894 3108 3118
mp 2884 846 3119
intro 3120
gen 3121
mp 2847 2880 3122
intro 3123
dne 3124
intro 3125
intro 3126
gen 3127
gen 3128
gen 3129
gen 3130
gen 3131
gen 3132
mp 637 2844 3133
intro 3134
* 585 17
+ 3136 137
s 3137
+ 3138 1
= 3139 3137
imp 3140 89
all 3141
imp 3142 89
spec 191 591 846
* 585 5
+ 3145 122
+ 3146 1
= 3147 3137
imp 3148 89
all 3149
imp 3150 89
= 3139 3146
imp 3152 89
all 3153
imp 3154 89
* 3005 122
+ 3156 449
s 3157
+ 3158 1
* 3005 17
+ 3160 137
= 3159 3161
imp 3162 89
all 3163
imp 3164 89
+ 3161 1
= 3166 5
imp 3167 89
all 3168
imp 3169 89
= 3159 5
imp 3171 89
all 3172
imp 3173 89
imp 3170 3174
imp 3165 3175
* 3019 137
+ 3177 736
s 3178
+ 3179 1
= 3180 17
imp 3181 89
all 3182
imp 3183 89
= 3180 5
imp 3185 89
all 3186
imp 3187 89
imp 118 3188
imp 3184 3189
all 3190
s 591
spec 135 3192 846
spec 3191 594 3193
spec 3176 591 3194
+ 3136 585
+ 3196 1
= 3197 3146
imp 3198 89
all 3199
imp 3200 89
= 3139 3196
imp 3202 89
all 3203
imp 3204 89
+ 3156 3005
= 3159 3206
imp 3207 89
all 3208
imp 3209 89
+ 3206 1
= 3211 5
imp 3212 89
all 3213
imp 3214 89
imp 3215 3174
imp 3210 3216
+ 590 583
spec 3191 3218 3193
spec 3217 594 3219
+ 3136 583
+ 3221 1
= 3222 3196
imp 3223 89
all 3224
imp 3225 89
= 3139 3221
imp 3227 89
all 3228
imp 3229 89
+ 3156 585
= 3159 3231
imp 3232 89
all 3233
imp 3234 89
+ 3231 1
= 3236 5
imp 3237 89
all 3238
imp 3239 89
imp 3240 3174
imp 3235 3241
+ 590 309
spec 3191 3243 3193
spec 3242 3218 3244
= 3192 3243
= 3138 1
imp 3247 3174
spec 120 3192 846
spec 3248 3243 3249
= 1 3221
addS 590 122
law 3252
refl 3243
law 3254
subst 3251 3243 3192 3253 3255
mp 3246 3250 3256
mp 3230 3245 3257
+ 3136 1
= 3259 3136
imp 3260 89
all 3261
imp 3262 89
+ 3156 1
= 3264 3156
imp 3265 89
all 3266
imp 3267 89
+ 3156 5
= 3236 3269
imp 3270 89
all 3271
imp 3272 89
imp 3112 3273
imp 3268 3274
+ 3177 1
= 3276 3177
imp 3277 89
all 3278
imp 3279 89
+ 3177 17
+ 3281 1
+ 3177 5
= 3282 3283
imp 3284 89
all 3285
imp 3286 89
imp 118 3287
imp 3280 3288
all 3289
s 1307
* 3291 449
+ 3292 1
= 3293 122
imp 3294 89
all 3295
imp 3296 89
+ 3292 17
+ 3298 1
= 3299 145
imp 3300 89
all 3301
imp 3302 89
imp 118 3303
imp 3297 3304
all 3305
all 3306
spec 154 590 846
spec 3307 590 3308
spec 3290 309 3309
spec 3275 583 3310
spec 107 590 846
mp 3263 3311 3312
mp 589 3313 846
mp 3226 3258 3314
mp 3205 3220 3315
+ 3145 1
= 3317 3146
imp 3318 89
all 3319
imp 3320 89
= 3197 3145
imp 3322 89
all 3323
imp 3324 89
= 3211 3160
imp 3326 89
all 3327
imp 3328 89
+ 3160 1
= 3330 5
imp 3331 89
all 3332
imp 3333 89
imp 3334 3215
imp 3329 3335
+ 3177 3019
+ 3337 1
= 3338 17
imp 3339 89
all 3340
imp 3341 89
= 3338 5
imp 3343 89
all 3344
imp 3345 89
imp 118 3346
imp 3342 3347
all 3348
spec 135 3218 846
spec 3349 593 3350
spec 3336 594 3351
* 585 178
+ 3353 1
= 3354 3145
imp 3355 89
all 3356
imp 3357 89
= 3197 3353
imp 3359 89
all 3360
imp 3361 89
* 3005 309
= 3211 3363
imp 3364 89
all 3365
imp 3366 89
+ 3363 1
= 3368 5
imp 3369 89
all 3370
imp 3371 89
imp 3372 3215
imp 3367 3373
* 583 6
spec 3349 3375 3350
spec 3374 593 3376
= 3218 3375
= 3196 1
imp 3379 3215
spec 120 3218 846
spec 3380 3375 3381
= 1 3353
mulS 583 5
law 3384
refl 3375
law 3386
subst 3383 3375 3218 3385 3387
mp 3378 3382 3388
mp 3362 3377 3389
= 2950 585
imp 3391 89
all 3392
imp 3393 89
= 3006 3005
imp 3395 89
all 3396
imp 3397 89
* 3005 5
= 3368 3399
imp 3400 89
all 3401
imp 3402 89
imp 1953 3403
imp 3398 3404
= 3020 3019
imp 3406 89
all 3407
imp 3408 89
* 3019 17
+ 3410 1
* 3019 5
= 3411 3412
imp 3413 89
all 3414
imp 3415 89
imp 118 3416
imp 3409 3417
all 3418
+ 3291 1
= 3420 122
imp 3421 89
all 3422
imp 3423 89
* 3291 17
+ 3425 1
= 3426 158
imp 3427 89
all 3428
imp 3429 89
imp 118 3430
imp 3424 3431
all 3432
all 3433
spec 167 583 846
spec 3434 583 3435
spec 3419 6 3436
spec 3405 1 3437
spec 107 583 846
mp 3394 3438 3439
mp 196 3440 846
mp 3358 3390 3441
mp 3325 3352 3442
= 594 594
spec 3319 17 846
refl 594
law 3446
mp 3444 3445 3447
intro 3448
mp 3321 3443 3449
mp 3201 3316 3450
mp 3155 3195 3451
= 594 591
= 3146 1
imp 3454 3170
spec 120 594 846
spec 3455 591 3456
= 1 3137
refl 591
law 3459
subst 3458 591 449 846 3460
subst 3454 449 591 3461 846
mp 3453 3457 3462
mp 3151 3452 3463
mp 3143 3144 3464
intro 3465
imp 214 89
spec 581 1 846
spec 580 5 3468
mp 3467 3469 846
mp 196 3466 3470
intro 3471
dne 3472
intro 3473
intro 3474
intro 3475
gen 3476
gen 3477
gen 3478
gen 3479
gen 3480
gen 3481
mp 604 3135 3482
intro 3483
imp 1891 89
spec 220 1 846
spec 219 5 3486
imp 131 89
= 8 122
imp 3489 89
all 3490
imp 3491 89
imp 3488 3492
spec 216 5 846
spec 3493 1 3494
mp 210 3495 846
mp 214 3487 3496
imp 626 131
spec 120 5 846
spec 3498 1 3499
refl 1
law 3501
subst 1891 1 5 846 3502
mp 114 3500 3503
mp 118 846 3504
intro 3505
mp 3485 3497 3506
intro 3507
gen 3508
gen 3509
mp 582 3484 3510
intro 3511
= 332 137
imp 3513 89
imp 331 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 301 3522
spec 344 5 846
spec 3523 1 3524
spec 1975 1 1976
spec 112 1 846
mp 112 3526 3527
subst 201 0 1 846 1981
mp 201 846 3529
intro 3530
mp 1973 3528 3531
mp 301 3525 3532
imp 2334 89
imp 663 201
imp 624 89
all 3536
imp 3537 89
imp 669 3538
imp 3539 89
imp 3535 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
spec 3543 5 846
imp 557 2543
imp 624 2444
all 3548
imp 2553 2471
all 3550
all 3551
spec 568 122 846
spec 3552 17 3553
spec 3549 5 3554
spec 3547 1 3555
mp 336 3556 846
mp 564 3546 3557
intro 3558
mp 3545 846 3559
intro 3560
gen 3561
mp 338 846 3562
intro 3563
dne 3564
mp 3534 846 3565
intro 3566
gen 3567
mp 341 3533 3568
intro 3569
dne 3570
mp 577 846 3571
intro 3572
= 0 0
imp 201 3574
* 5 0
+ 3576 1
= 3577 17
imp 3578 89
imp 380 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 301 3584
imp 3585 89
imp 3575 3586
imp 3587 89
spec 575 0 846
intro 1981
mp 3575 846 3590
imp 301 1973
spec 199 0 846
spec 3592 1 3593
mp 301 3594 846
subst 1891 1 0 846 3502
mp 1972 3595 3596
intro 3597
dne 3598
intro 3599
mp 3585 3591 3600
intro 3601
mp 3588 3589 3602
intro 3603
mp 577 846 3604
intro 3605
mp 202 3573 3606
intro 3607
dne 3608
gen 3609
gen 3610
mp 579 3512 3611
intro 3612
spec 3592 17 3593
= 297 178
imp 3615 89
all 3616
imp 3617 89
imp 196 301
imp 3618 3619
spec 2865 203 2866
spec 3620 17 3621
spec 2869 1 2870
mp 112 3623 3527
mp 307 3622 3624
mp 335 846 1989
intro 3626
dne 3627
mp 331 3625 3628
mp 352 3614 3629
refl 17
law 3631
subst 347 17 0 846 3632
mp 1966 3630 3633
intro 3634
dne 3635
intro 3636
mp 547 846 3637
spec 558 1 846
mp 336 3639 846
intro 3640
intro 3641
mp 561 3638 3642
intro 3643
intro 3644
gen 3645
gen 3646
gen 3647
gen 3648
mp 569 3613 3649
intro 3650
+ 122 69
+ 0 70
= 3652 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
spec 447 1 846
spec 446 5 3661
+ 137 69
= 3663 3653
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
+ 137 70
= 3652 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
+ 137 158
+ 449 241
= 3679 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
+ 449 158
+ 17 241
= 3688 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
= 3679 3689
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3696 3703
imp 3687 3704
+ 449 483
= 3706 495
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
= 3706 486
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 493 3720
imp 3713 3721
all 3722
spec 481 1 846
spec 480 5 3724
spec 3723 17 3725
spec 3705 0 3726
+ 122 70
= 3663 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
= 437 3680
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3696 3742
spec 505 1 846
spec 504 17 3744
spec 3743 5 3745
= 70 449
imp 3747 89
all 3748
imp 3749 89
+ 449 1450
+ 17 2048
= 3751 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 3696
imp 3750 3760
= 241 736
imp 3762 89
all 3763
imp 3764 89
+ 122 2212
+ 17 2091
= 3766 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 493
imp 3765 3775
all 3776
spec 515 1 846
spec 514 122 3778
spec 3777 17 3779
spec 3761 5 3780
mp 529 846 846
intro 3782
intro 3783
mp 531 846 3784
intro 3785
dne 3786
mp 274 846 846
intro 3788
intro 3789
mp 528 3787 3790
intro 3791
dne 3792
mp 274 3781 3793
mp 460 3794 846
mp 3735 3746 3795
mp 3678 3727 3796
spec 518 1 846
spec 517 17 3798
mp 262 846 846
intro 3800
intro 3801
mp 531 846 3802
intro 3803
dne 3804
mp 262 3799 3805
mp 3670 3797 3806
mp 3660 3662 3807
mp 266 846 3808
mp 274 846 3793
imp 740 262
imp 523 3811
all 3812
imp 3813 89
imp 3750 3814
imp 3815 89
imp 3816 89
imp 1189 3817
mp 3816 846 846
intro 3819
intro 3820
mp 3818 846 3821
intro 3822
dne 3823
mp 3813 846 846
intro 3825
intro 3826
mp 3815 3824 3827
intro 3828
dne 3829
spec 3812 1 3830
+ 449 69
= 3832 3653
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
spec 446 122 3661
= 3832 3671
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
+ 736 158
= 3848 3680
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
= 3848 3689
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3696 3862
imp 3855 3863
+ 942 483
= 3865 495
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
= 3865 486
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 493 3879
imp 3872 3880
all 3881
spec 480 122 3724
spec 3882 17 3883
spec 3864 0 3884
+ 449 70
= 3663 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
spec 3743 122 3745
= 70 736
imp 3895 89
all 3896
imp 3897 89
= 2213 3767
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 3696
imp 3898 3906
= 241 942
imp 3908 89
all 3909
imp 3910 89
+ 122 2233
+ 17 2235
= 3912 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 493
imp 3911 3921
all 3922
spec 514 137 3778
spec 3923 17 3924
spec 3907 122 3925
mp 523 3926 846
+ 137 2048
= 3751 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
+ 736 2212
= 3936 3767
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
+ 17 2212
+ 736 2091
= 3944 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3943 3952
+ 17 2233
= 3954 2236
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3920 3961
all 3962
spec 505 137 846
spec 3963 122 3964
spec 3953 17 3965
mp 3935 3966 846
mp 2209 3927 3967
mp 3893 3894 3968
mp 3847 3885 3969
mp 262 3799 846
mp 3670 3970 3971
mp 3839 3840 3972
mp 274 3831 3973
mp 523 3974 846
intro 3975
intro 3976
gen 3977
mp 534 3810 3978
intro 3979
mp 537 3809 3980
intro 3981
intro 3982
intro 3983
gen 3984
gen 3985
gen 3986
gen 3987
mp 546 3651 3988
intro 3989
+ 0 485
= 484 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
+ 17 2368
= 3999 438
imp 4000 89
all 4001
imp 4002 89
spec 3996 0 846
+ 5 2361
= 4005 3653
spec 4001 1 846
= 3999 1
= 158 1
+ 0 158
= 1 4010
= 4010 1
+ 0 1171
spec 3 1171 846
= 4010 2
refl 3653
law 4016
subst 4015 70 1171 1175 4017
subst 4012 4013 1171 4014 4018
subst 4011 3653 1171 4019 4017
subst 4009 1171 3653 4020 1175
subst 1174 70 5 846 1177
subst 626 70 3653 4021 4022
+ 5 0
add0 5
law 4025
= 3999 25
refl 4005
law 4028
subst 4027 2361 0 2377 4029
subst 4008 4024 5 4026 4030
subst 4008 5 3653 4023 4031
mp 4006 4007 4032
intro 4033
mp 4003 4004 4034
intro 4035
mp 3998 846 4036
intro 4037
gen 4038
mp 248 846 4039
intro 4040
dne 4041
intro 4042
gen 4043
gen 4044
mp 519 3990 4045
intro 4046
+ 122 2048
= 2201 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
+ 137 2091
= 2213 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
+ 736 2233
+ 449 2235
= 4064 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
* 942 552
+ 449 4073
= 4074 4056
imp 4075 89
all 4076
imp 4077 89
spec 4070 69 846
* 736 69
+ 137 4080
* 736 70
+ 122 4082
= 4081 4083
spec 4076 70 846
= 4074 1
* 950 5
+ 137 4087
* 942 122
* 4089 17
+ 449 4090
= 4091 1
+ 449 950
= 4093 1
= 2201 1
+ 122 1449
* 4089 5
+ 137 4097
= 4098 1
* 17 736
* 1 4100
+ 4101 122
* 942 158
+ 137 4103
= 1 4104
= 4104 1
+ 122 4101
= 138 3042
spec 15 122 846
spec 4108 4101 4109
= 4104 138
= 4103 1
* 736 1171
* 942 1324
= 4114 1
* 1 950
* 5 4089
= 4117 59
* 1 942
= 2091 4119
spec 66 736 846
spec 4120 17 4121
refl 4116
law 4123
subst 4118 950 4100 4122 4124
* 1 736
* 4126 17
* 5 942
* 4128 1
* 5 2091
= 4129 4130
spec 85 736 1731
spec 4131 17 4132
* 2048 17
* 2212 122
= 4135 911
spec 4120 1 4121
refl 4134
law 4138
subst 4136 2048 4126 4137 4139
= 1 4135
* 2212 1
* 942 59
= 4142 4143
* 2233 1
* 1307 59
= 4145 4146
all 4147
spec 86 736 846
spec 4148 1 4149
spec 4144 17 4150
subst 4141 4134 4113 4151 4139
subst 4115 4134 4127 4140 4152
subst 4115 4127 4116 4133 4153
subst 4115 4116 4101 4125 4154
= 4103 2091
refl 4082
law 4157
subst 4156 70 1171 1175 4158
subst 4112 4113 4101 4155 4159
refl 4083
law 4161
subst 4111 4082 4101 4160 4162
subst 4106 4107 4102 4110 4163
subst 4105 4083 4102 4164 4162
= 4098 138
= 4097 1
* 4100 1
* 122 942
* 4169 5
= 4170 1
* 17 4126
* 122 4128
= 4173 1
* 1171 736
spec 1757 736 1758
* 70 736
* 158 942
= 4178 4119
refl 4177
law 4180
subst 4179 70 1171 1175 4181
= 1 4178
spec 1632 736 1768
subst 4183 4177 4172 4184 4181
subst 4174 4177 4175 4182 4185
subst 4174 4175 4101 4176 4186
* 17 2048
* 122 2212
= 4189 241
refl 4188
law 4191
subst 4190 2048 4126 4137 4192
* 4169 1
* 122 2091
= 4194 4195
spec 1766 736 1767
spec 4196 1 4197
subst 4171 4188 4172 4193 4198
subst 4171 4172 4101 4187 4199
= 4097 64
refl 1449
law 4202
subst 4201 950 4100 4122 4203
subst 4167 4168 4101 4200 4204
refl 4096
law 4206
subst 4166 1449 4101 4205 4207
subst 4099 4107 4102 4110 4208
subst 4099 4102 4083 4165 4209
+ 137 64
= 2201 4211
= 1 4089
refl 950
law 4214
subst 4213 950 449 846 4215
refl 453
law 4217
subst 4212 449 950 4216 4218
subst 4095 4096 4083 4210 4219
subst 4094 453 4083 4220 846
+ 449 1171
= 4091 4222
refl 4088
law 4224
subst 4223 950 449 846 4225
subst 4092 451 4083 4221 4226
* 5 4100
+ 4228 137
= 1 4091
+ 137 4228
= 2905 3045
spec 15 137 846
spec 4232 4228 4233
= 4091 2905
= 4090 1
* 4100 5
* 4169 17
= 4238 1
* 5 736
* 17 4240
* 17 942
* 122 4242
= 4243 1
* 907 736
= 1750 1773
spec 1633 17 1634
spec 4246 736 4247
* 69 736
* 552 942
= 4250 4119
refl 4249
law 4252
subst 4251 69 907 914 4253
= 1 4250
= 713 1708
spec 1766 5 1767
spec 4256 736 4257
subst 4255 4249 4241 4258 4253
subst 4244 4249 4245 4254 4259
subst 4244 4245 4228 4248 4260
* 17 1450
* 942 17
* 122 4263
= 4264 241
spec 4120 5 4121
refl 4262
law 4267
subst 4265 1450 4240 4266 4268
spec 4196 5 4197
subst 4239 4262 4241 4269 4270
subst 4239 4241 4228 4261 4271
= 4090 1171
refl 4087
law 4274
subst 4273 950 4100 4122 4275
subst 4236 4237 4228 4272 4276
subst 4235 4087 4228 4277 4225
subst 4092 4231 4229 4234 4278
subst 4230 4088 4229 4279 4225
= 4074 2905
= 4073 1
* 736 907
* 942 760
= 4284 1
* 5 950
* 17 4089
= 4287 70
refl 4286
law 4289
subst 4288 950 4100 4122 4290
* 4240 17
* 4242 1
* 17 2091
= 4293 4294
spec 1633 736 1634
spec 4295 17 4296
* 1450 17
* 4263 122
= 4299 911
refl 4298
law 4301
subst 4300 1450 4240 4266 4302
= 1 4299
* 4263 1
* 942 70
= 4305 4306
spec 4148 5 4149
spec 4307 17 4308
subst 4304 4298 4283 4309 4302
subst 4285 4298 4292 4303 4310
subst 4285 4292 4286 4297 4311
subst 4285 4286 4228 4291 4312
= 4073 2091
refl 4080
law 4315
subst 4314 69 907 914 4316
subst 4282 4283 4228 4313 4317
refl 4081
law 4319
subst 4281 4080 4228 4318 4320
subst 4086 4231 4229 4234 4321
subst 4086 4229 4088 4280 4322
subst 4086 4088 4083 4227 4323
mp 4084 4085 4324
intro 4325
mp 4078 4079 4326
intro 4327
mp 4072 846 4328
intro 4329
gen 4330
mp 456 846 4331
intro 4332
dne 4333
mp 4063 846 4334
intro 4335
gen 4336
mp 459 846 4337
intro 4338
dne 4339
mp 4055 846 4340
intro 4341
gen 4342
mp 509 846 4343
intro 4344
dne 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
gen 4351
mp 516 4047 4352
intro 4353
spec 2207 1 846
= 486 484
spec 2195 5 846
+ 137 1442
= 1 4358
refl 484
law 4360
subst 4359 484 486 846 4361
mp 4356 4357 4362
intro 4363
mp 2197 4355 4364
intro 4365
mp 2209 846 4366
intro 4367
gen 4368
mp 489 846 4369
intro 4370
dne 4371
mp 2200 846 4372
intro 4373
gen 4374
mp 492 846 4375
intro 4376
dne 4377
intro 4378
gen 4379
gen 4380
gen 4381
mp 506 4354 4382
intro 4383
= 3751 4048
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 3936 4056
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
+ 942 2233
= 4399 4065
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
* 2717 5
+ 1307 4407
* 2717 1
+ 736 4409
= 4408 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
* 1307 143
+ 942 4418
= 4419 4065
imp 4420 89
all 4421
imp 4422 89
spec 4415 145 846
* 942 145
+ 736 4425
* 942 25
+ 137 4427
= 4426 4428
spec 4421 25 846
= 4419 1
+ 736 4089
+ 4432 2212
* 1307 137
+ 942 4434
* 1307 17
+ 4435 4436
= 4437 1
+ 449 4263
+ 4439 2212
+ 736 2722
+ 4441 4436
= 4442 1
+ 2213 4263
+ 736 4436
+ 4445 2722
= 4446 1
+ 4056 4263
+ 449 2233
+ 4449 2722
= 4450 1
+ 4242 137
+ 4119 4452
* 1307 145
+ 449 4454
= 1 4455
= 4455 1
+ 4119 4242
+ 137 4458
* 5 1307
* 122 1307
+ 4460 4461
+ 449 4462
= 4463 1
+ 137 4242
+ 4119 4465
+ 449 4461
+ 4460 4467
+ 4460 1
= 4468 4469
spec 4232 4242 4233
refl 4466
law 4472
subst 4470 4465 4452 4471 4473
+ 449 4469
+ 4460 2905
= 4475 4476
+ 736 8
+ 5 2910
= 4478 4479
all 4480
spec 34 137 846
spec 4481 4119 4482
spec 4477 4242 4483
subst 4464 4466 4453 4474 4484
= 4455 2905
= 4454 1
* 942 42
+ 5 122
* 1307 4489
= 4490 1
+ 2091 4263
+ 2233 2722
= 4493 1
+ 4119 4263
+ 4460 2722
= 4496 4469
* 1 1307
= 2235 4498
spec 66 942 846
spec 4499 17 4500
refl 4495
law 4502
subst 4497 4263 4242 4501 4503
+ 1 2722
= 4493 4505
spec 4499 1 4500
refl 4492
law 4508
subst 4506 2091 4119 4507 4509
subst 4494 4495 4458 4504 4510
* 1307 8
+ 2233 2235
= 4512 4513
* 2717 8
+ 4407 4409
= 4515 4516
all 4517
spec 74 942 846
spec 4518 1 4519
spec 4514 17 4520
subst 4491 4492 4458 4511 4521
= 4454 2235
+ 1 122
= 123 4524
spec 15 17 846
spec 4525 1 4526
refl 4427
law 4528
subst 4523 25 42 4527 4529
subst 4487 4488 4458 4522 4530
refl 4428
law 4532
subst 4486 4427 4458 4531 4533
subst 4457 4459 4453 4485 4534
subst 4456 4428 4453 4535 4533
+ 4119 137
+ 4537 4242
+ 4460 449
+ 4539 4461
= 4540 1
+ 4539 1
= 4542 4476
* 17 2717
+ 4544 5
+ 4545 1
+ 4544 8
= 4546 4547
all 4548
spec 23 4119 846
spec 4549 137 4550
spec 4543 4242 4551
subst 4541 4466 4453 4474 4552
+ 4537 4263
+ 4539 2722
= 4555 4542
refl 4554
law 4557
subst 4556 4263 4242 4501 4558
= 4450 4505
= 4449 1
+ 137 4119
spec 4232 4119 4233
= 4449 2905
refl 4056
law 4565
subst 4564 2091 4119 4507 4566
subst 4561 4562 4537 4563 4567
refl 4448
law 4569
subst 4560 4056 4537 4568 4570
subst 4451 4554 4538 4559 4571
subst 4451 4538 4453 4553 4572
subst 4451 4453 4428 4536 4573
= 4446 4505
refl 4444
law 4576
subst 4575 2213 4056 846 4577
subst 4447 4448 4428 4574 4578
+ 4242 449
+ 4128 4580
= 1 4446
+ 4128 449
+ 4583 4242
* 17 1307
+ 4585 736
+ 4586 4461
= 4587 1
+ 449 4242
+ 4128 4589
+ 736 4461
+ 4585 4591
+ 4585 1
= 4592 4593
+ 1 736
= 2910 4595
spec 15 449 846
spec 4596 4242 4597
refl 4590
law 4599
subst 4594 4589 4580 4598 4600
+ 4586 1
+ 4585 2910
= 4602 4603
* 122 2717
+ 4605 5
+ 4606 1
+ 4605 8
= 4607 4608
all 4609
spec 23 4128 846
spec 4610 449 4611
spec 4604 4242 4612
subst 4588 4590 4581 4601 4613
+ 4583 4263
+ 4586 2722
= 4616 4602
refl 4615
law 4618
subst 4617 4263 4242 4501 4619
= 4445 1
+ 449 4128
spec 4596 4128 4597
= 4445 2910
spec 4499 5 4500
refl 2213
law 4626
subst 4624 2212 4128 4625 4627
subst 4621 4622 4583 4623 4628
subst 4575 2213 4583 4629 4577
subst 4447 4615 4584 4620 4630
subst 4447 4584 4581 4614 4631
subst 4582 4444 4581 4632 4577
+ 4580 4128
+ 4461 736
+ 4635 4585
= 4636 1
+ 4242 4583
+ 4461 4593
+ 4461 1
+ 4585 4640
= 4639 4641
* 137 2717
+ 4643 8
+ 4643 1
+ 5 4645
= 4644 4646
all 4647
spec 34 4242 846
spec 4648 4128 4649
spec 4642 449 4650
+ 4242 4622
+ 736 4585
+ 4461 4653
= 4654 4640
refl 4652
law 4656
subst 4655 4622 4583 4623 4657
+ 4635 1
+ 4461 2910
= 4659 4660
+ 4643 5
+ 4662 1
= 4663 4644
all 4664
spec 23 4242 846
spec 4665 449 4666
spec 4661 4128 4667
subst 4637 4652 4638 4658 4668
subst 4637 4638 4581 4651 4669
+ 4580 2212
+ 4635 4436
= 4672 4659
refl 4671
law 4674
subst 4673 2212 4128 4625 4675
+ 1 4436
= 4442 4677
= 4441 1
= 4441 2910
refl 4439
law 4681
subst 4680 4263 4242 4501 4682
subst 4679 4589 4580 4598 4683
refl 4440
law 4685
subst 4678 4439 4580 4684 4686
subst 4443 4671 4634 4676 4687
subst 4443 4634 4581 4670 4688
subst 4443 4581 4444 4633 4689
subst 4443 4444 4428 4579 4690
= 4437 4677
refl 4433
law 4693
subst 4692 4432 4439 846 4694
subst 4438 4440 4428 4691 4695
+ 4169 736
+ 4128 4697
= 1 4437
+ 4697 4128
* 137 1307
+ 4701 942
+ 4702 4585
= 4703 1
+ 4128 736
+ 4169 4705
+ 4701 4593
+ 4701 1
+ 4585 4708
= 4707 4709
* 449 2717
+ 4711 8
+ 4711 1
+ 5 4713
= 4712 4714
all 4715
spec 34 4169 846
spec 4716 4128 4717
spec 4710 736 4718
+ 736 4128
+ 4169 4720
+ 942 4585
+ 4701 4722
= 4723 4708
+ 942 1
+ 1 942
= 4725 4726
spec 15 736 846
spec 4727 4128 4728
refl 4721
law 4730
subst 4724 4720 4705 4729 4731
+ 4702 1
+ 4701 4725
= 4733 4734
+ 4711 5
+ 4736 1
= 4737 4712
all 4738
spec 23 4169 846
spec 4739 736 4740
spec 4735 4128 4741
subst 4704 4721 4706 4732 4742
subst 4704 4706 4698 4719 4743
+ 4697 2212
+ 4702 4436
= 4746 4733
refl 4745
law 4748
subst 4747 2212 4128 4625 4749
= 4435 1
+ 736 4169
spec 4727 4169 4728
= 4435 4725
spec 4499 122 4500
refl 4432
law 4756
subst 4754 4089 4169 4755 4757
subst 4751 4752 4697 4753 4758
subst 4692 4432 4697 4759 4694
subst 4438 4745 4700 4750 4760
subst 4438 4700 4698 4744 4761
subst 4699 4433 4698 4762 4694
+ 4128 4169
+ 736 4764
+ 4585 4701
+ 942 4766
= 4767 1
+ 4128 4752
+ 942 4701
+ 4585 4770
= 4771 4593
refl 4769
law 4773
subst 4772 4752 4697 4753 4774
+ 942 4593
+ 4585 4725
= 4776 4777
+ 1307 8
+ 1307 1
+ 5 4780
= 4779 4781
all 4782
spec 34 736 846
spec 4783 4128 4784
spec 4778 4169 4785
subst 4768 4769 4698 4775 4786
= 4419 4725
= 4418 1
* 942 4489
+ 17 137
* 1307 4791
= 4792 1
+ 2212 4089
+ 4436 4434
= 4795 1
+ 4128 4089
+ 4585 4434
= 4798 4593
refl 4797
law 4800
subst 4799 4089 4169 4755 4801
+ 1 4434
= 4795 4803
refl 4794
law 4805
subst 4804 2212 4128 4625 4806
subst 4796 4797 4764 4802 4807
* 1307 25
+ 4436 2235
= 4809 4810
spec 4518 5 4519
spec 4811 122 4812
subst 4793 4794 4764 4808 4813
= 4418 2235
spec 4108 5 4109
refl 4425
law 4817
subst 4815 145 4489 4816 4818
subst 4789 4790 4764 4814 4819
refl 4426
law 4821
subst 4788 4425 4764 4820 4822
subst 4431 4765 4698 4787 4823
subst 4431 4698 4433 4763 4824
subst 4431 4433 4428 4696 4825
mp 4429 4430 4826
intro 4827
mp 4423 4424 4828
intro 4829
mp 4417 846 4830
intro 4831
gen 4832
mp 4059 846 4833
intro 4834
dne 4835
mp 4406 846 4836
intro 4837
gen 4838
mp 4062 846 4839
intro 4840
dne 4841
mp 4398 846 4842
intro 4843
gen 4844
mp 456 846 4845
intro 4846
dne 4847
mp 4391 846 4848
intro 4849
gen 4850
mp 459 846 4851
intro 4852
dne 4853
intro 4854
intro 4855
gen 4856
gen 4857
gen 4858
gen 4859
mp 482 4384 4860
intro 4861
+ 122 156
= 485 4863
imp 4864 89
all 4865
imp 4866 89
= 485 156
imp 4868 89
all 4869
imp 4870 89
+ 137 5
= 452 4872
imp 4873 89
all 4874
imp 4875 89
= 452 137
imp 4877 89
all 4878
imp 4879 89
imp 4876 4880
imp 1385 4881
= 2048 5
imp 4883 89
all 4884
imp 4885 89
= 2048 18
imp 4887 89
all 4888
imp 4889 89
= 2048 17
imp 4891 89
all 4892
imp 4893 89
imp 4890 4894
imp 4886 4895
all 4896
spec 435 122 846
spec 4897 17 4898
spec 4882 158 4899
= 158 158
spec 4869 5 846
refl 158
law 4903
mp 4901 4902 4904
intro 4905
mp 4871 4900 4906
= 241 437
spec 4865 1 846
= 483 1
= 1 4863
refl 437
law 4912
subst 4911 437 438 846 4913
+ 0 483
= 1 4915
= 4915 1
+ 0 911
spec 3 911 846
= 4915 2
refl 438
law 4921
subst 4920 241 911 1737 4922
subst 4917 4918 911 4919 4923
subst 4916 438 911 4924 4922
subst 4910 911 438 4925 1737
subst 4910 438 437 4914 4926
mp 4908 4909 4927
intro 4928
mp 4867 4907 4929
mp 510 846 4930
intro 4931
gen 4932
mp 441 846 4933
intro 4934
dne 4935
mp 245 846 4936
intro 4937
gen 4938
mp 444 846 4939
intro 4940
dne 4941
intro 4942
gen 4943
gen 4944
mp 448 4862 4945
intro 4946
+ 5 17
= 241 4948
imp 4949 89
all 4950
imp 4951 89
= 485 18
imp 4953 89
all 4954
imp 4955 89
imp 4956 1379
imp 900 4957
= 452 18
imp 4959 89
all 4960
imp 4961 89
imp 4962 1385
imp 869 4963
all 4964
spec 430 17 846
spec 4965 1 4966
spec 4958 5 4967
mp 253 4968 846
spec 2505 1 2506
subst 1379 8 13 4970 846
mp 4952 4969 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
mp 436 4947 4977
intro 4978
+ 122 17
= 485 4980
imp 4981 89
all 4982
= 452 122
imp 4984 89
all 4985
imp 4986 89
+ 137 122
+ 4988 1
= 4989 137
imp 4990 89
all 4991
imp 4992 89
spec 102 137 846
subst 4886 0 17 3633 4994
intro 4995
= 123 0
imp 4997 89
all 4998
imp 4999 89
spec 285 17 846
+ 122 137
+ 5002 1
+ 0 137
= 5003 5004
imp 5005 89
all 5006
imp 5007 89
+ 4872 1
+ 0 5
= 5009 5010
imp 5011 89
all 5012
imp 5013 89
= 138 0
imp 5015 89
all 5016
imp 5017 89
imp 5014 5018
+ 449 5
+ 5020 1
= 5021 18
imp 5022 89
all 5023
imp 5024 89
= 2905 17
imp 5026 89
all 5027
imp 5028 89
imp 5025 5029
all 5030
spec 176 17 846
spec 5031 0 5032
spec 5019 122 5033
= 4989 5004
imp 5035 89
all 5036
imp 5037 89
= 5003 4988
imp 5039 89
all 5040
imp 5041 89
+ 137 449
+ 5043 1
+ 449 137
= 5044 5045
imp 5046 89
all 5047
imp 5048 89
+ 5045 1
= 5050 5
imp 5051 89
all 5052
imp 5053 89
= 5044 5
imp 5055 89
all 5056
imp 5057 89
imp 5054 5058
imp 5049 5059
+ 0 122
+ 449 736
+ 5062 1
= 5063 17
imp 5064 89
all 5065
imp 5066 89
= 5063 5
imp 5068 89
all 5069
imp 5070 89
imp 118 5071
imp 5067 5072
all 5073
+ 17 122
spec 135 5075 846
spec 5074 4980 5076
spec 5060 5061 5077
= 5075 4980
= 5002 1
imp 5080 5058
spec 120 5075 846
spec 5081 4980 5082
= 1 4988
spec 4108 17 4109
refl 4980
law 5086
subst 5084 4980 5075 5085 5087
mp 5079 5083 5088
mp 5042 5078 5089
= 138 5004
imp 5091 89
all 5092
imp 5093 89
= 5050 449
imp 5095 89
all 5096
imp 5097 89
= 2905 5
imp 5099 89
all 5100
imp 5101 89
imp 5102 5054
imp 5098 5103
+ 736 449
+ 5105 1
= 5106 17
imp 5107 89
all 5108
imp 5109 89
= 5106 5
imp 5111 89
all 5112
imp 5113 89
imp 118 5114
imp 5110 5115
all 5116
spec 135 4980 846
spec 5117 122 5118
spec 5104 5061 5119
mp 4993 5120 846
= 122 5061
= 137 1
imp 5123 5102
spec 120 122 846
spec 5124 5061 5125
= 1 5004
spec 3 122 846
refl 5061
law 5129
subst 5127 5061 122 5128 5130
mp 5122 5126 5131
mp 5094 5121 5132
mp 5038 5090 5133
mp 5008 5034 5134
mp 5000 5001 5135
mp 346 4996 5136
intro 5137
= 2655 137
imp 5139 89
all 5140
imp 5141 89
= 4989 450
imp 5143 89
all 5144
imp 5145 89
= 5050 950
imp 5147 89
all 5148
imp 5149 89
+ 950 1
= 5151 5
imp 5152 89
all 5153
imp 5154 89
imp 5155 5054
imp 5150 5156
spec 5117 485 5118
spec 5157 122 5158
= 4980 485
= 4988 1
imp 5161 5054
spec 120 4980 846
spec 5162 485 5163
= 1 450
refl 485
law 5166
subst 5165 485 4980 846 5167
mp 5160 5164 5168
mp 5146 5159 5169
= 2433 137
imp 5171 89
all 5172
imp 5173 89
= 2655 1442
imp 5175 89
all 5176
imp 5177 89
* 736 122
= 5151 5179
imp 5180 89
all 5181
imp 5182 89
+ 5179 1
= 5184 5
imp 5185 89
all 5186
imp 5187 89
imp 5188 5155
imp 5183 5189
+ 4089 1
= 5191 17
imp 5192 89
all 5193
imp 5194 89
= 5191 5
imp 5196 89
all 5197
imp 5198 89
imp 118 5199
imp 5195 5200
all 5201
spec 135 485 846
spec 5202 483 5203
spec 5190 122 5204
= 2905 449
imp 5206 89
all 5207
imp 5208 89
= 2910 736
imp 5210 89
all 5211
imp 5212 89
= 5151 1450
imp 5214 89
all 5215
imp 5216 89
imp 118 5217
imp 5213 5218
= 4725 942
imp 5220 89
all 5221
imp 5222 89
+ 4263 1
= 5224 2212
imp 5225 89
all 5226
imp 5227 89
imp 118 5228
imp 5223 5229
all 5230
= 4780 122
imp 5232 89
all 5233
imp 5234 89
+ 4436 1
= 5236 158
imp 5237 89
all 5238
imp 5239 89
imp 118 5240
imp 5235 5241
all 5242
all 5243
spec 167 137 846
spec 5244 137 5245
spec 5231 1 5246
spec 5219 5 5247
spec 107 137 846
mp 5209 5248 5249
mp 214 5250 3496
mp 5178 5205 5251
= 483 122
= 1442 1
imp 5254 5188
spec 120 483 846
spec 5255 122 5256
mp 5253 5257 846
mp 5174 5252 5258
mp 5142 5170 5259
mp 4993 5138 5260
mp 4987 846 5261
intro 5262
= 2048 137
imp 5264 89
all 5265
imp 5266 89
spec 5265 1 846
= 2193 4988
+ 1 1450
= 5270 3042
= 1450 137
imp 5271 5272
+ 1 4263
= 5274 13
= 4263 5
imp 5275 5276
all 5277
spec 46 452 846
spec 5278 122 5279
spec 5273 137 5280
= 3751 1
+ 1442 452
+ 5179 1450
= 5284 1
* 449 25
* 736 145
= 5287 1
= 5287 2048
refl 5286
law 5290
subst 5289 25 5 846 5291
subst 5288 450 4988 846 5292
= 1 5287
* 736 123
+ 5179 2048
= 5295 5296
* 942 8
+ 2212 2091
= 5298 5299
all 5300
spec 74 449 846
spec 5301 17 5302
spec 5297 1 5303
subst 5294 5286 5283 5304 5291
subst 5285 5286 4988 5293 5305
= 3751 5270
= 1 5179
refl 1442
law 5309
subst 5308 1442 137 846 5310
refl 2193
law 5312
subst 5307 137 1442 5311 5313
subst 5282 5283 4988 5306 5314
mp 5269 5281 5315
mp 4984 5268 5316
intro 5317
mp 5267 846 5318
intro 5319
gen 5320
mp 117 846 5321
intro 5322
dne 5323
mp 4987 846 5324
intro 5325
mp 210 5263 5326
intro 5327
dne 5328
mp 4987 846 5329
intro 5330
gen 5331
mp 4983 846 5332
intro 5333
dne 5334
mp 900 846 5335
intro 5336
gen 5337
mp 244 846 5338
intro 5339
dne 5340
intro 5341
intro 5342
gen 5343
gen 5344
gen 5345
mp 431 4979 5346
intro 5347
mp 406 846 846
intro 5349
intro 5350
mp 408 846 5351
intro 5352
dne 5353
mp 266 846 846
intro 5355
intro 5356
mp 405 5354 5357
intro 5358
dne 5359
mp 266 846 5360
mp 408 846 3802
intro 5362
dne 5363
mp 262 846 5364
imp 274 262
imp 523 5366
all 5367
imp 5368 89
imp 970 5369
imp 5370 89
imp 5371 89
imp 1189 5372
mp 5371 846 846
intro 5374
intro 5375
mp 5373 846 5376
intro 5377
dne 5378
mp 5368 846 846
intro 5380
intro 5381
mp 5370 5379 5382
intro 5383
dne 5384
spec 5367 1 5385
mp 274 5386 846
mp 262 5387 846
intro 5388
intro 5389
gen 5390
mp 412 5365 5391
intro 5392
mp 415 5361 5393
intro 5394
intro 5395
gen 5396
gen 5397
gen 5398
mp 422 5348 5399
intro 5400
+ 17 51
+ 5402 1
+ 5 51
= 5403 5404
imp 5405 89
all 5406
imp 5407 89
= 5009 18
imp 5409 89
all 5410
imp 5411 89
= 138 17
imp 5413 89
all 5414
imp 5415 89
imp 5412 5416
all 5417
spec 176 5 846
spec 5418 1 5419
spec 174 51 5420
= 179 5404
imp 5422 89
all 5423
imp 5424 89
= 5403 178
imp 5426 89
all 5427
imp 5428 89
+ 122 51
+ 5430 1
= 5431 309
imp 5432 89
all 5433
imp 5434 89
= 5431 5
imp 5436 89
all 5437
imp 5438 89
imp 1953 5439
imp 5435 5440
+ 1 51
+ 137 51
+ 5443 1
= 5444 17
imp 5445 89
all 5446
imp 5447 89
= 5444 5
imp 5449 89
all 5450
imp 5451 89
imp 118 5452
imp 5448 5453
all 5454
spec 135 5404 846
spec 5455 6 5456
spec 5441 5442 5457
= 5404 6
= 5402 1
imp 5460 5439
spec 120 5404 846
spec 5461 6 5462
+ 51 5
= 1 178
= 178 1
spec 2505 51 2506
= 1 5402
s 4024
+ 17 0
s 5470
= 5471 203
refl 5469
law 5473
subst 5472 4024 5 4026 5474
addS 5 0
law 5476
subst 5460 5469 6 5475 5477
refl 5404
law 5479
subst 5468 5404 6 5478 5480
subst 5466 5404 5464 5467 5481
refl 6
law 5483
subst 5465 6 5464 5482 5484
subst 5460 5464 6 5485 5467
mp 5459 5463 5486
mp 5429 5458 5487
= 7 5404
imp 5489 89
all 5490
imp 5491 89
imp 196 1953
imp 2927 5493
= 584 17
imp 5495 89
all 5496
imp 5497 89
imp 118 2860
imp 5498 5499
all 5500
spec 135 6 846
spec 5501 203 5502
spec 5494 5442 5503
mp 183 5504 846
= 203 5442
= 6 1
imp 5507 196
spec 120 203 846
spec 5508 5442 5509
= 1 5404
spec 15 1 846
spec 14 51 5512
refl 5442
law 5514
subst 5511 5442 297 5513 5515
= 5404 1
+ 1 0
s 5518
= 5469 203
add0 1
law 5521
refl 5519
law 5523
subst 5520 5518 1 5522 5524
addS 1 0
law 5526
subst 5517 5519 203 5525 5527
subst 5511 5442 203 5528 5515
subst 5507 5442 297 5513 5529
subst 5507 297 5442 5516 5530
mp 5506 5510 5531
mp 5492 5505 5532
mp 5425 5488 5533
mp 5408 5421 5534
intro 5535
gen 5536
gen 5537
mp 400 5401 5538
intro 5539
imp 364 89
all 5541
imp 5542 89
imp 2425 89
all 5544
imp 5545 89
spec 5544 1 846
imp 557 2425
imp 624 2457
all 5549
imp 2553 2484
all 5551
all 5552
spec 368 122 846
spec 5553 17 5554
spec 5550 5 5555
spec 5548 1 5556
mp 336 5557 846
mp 364 5547 5558
intro 5559
mp 5546 846 5560
intro 5561
gen 5562
mp 338 846 5563
intro 5564
dne 5565
mp 5543 846 5566
intro 5567
gen 5568
mp 341 3533 5569
intro 5570
dne 5571
mp 395 846 5572
intro 5573
= 5 5
imp 201 5575
+ 59 17
= 5577 17
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 196 5582
imp 5583 89
imp 301 5584
imp 5585 89
imp 5576 5586
imp 5587 89
spec 393 5 846
intro 1559
mp 5576 846 5590
mp 5585 5591 3600
intro 5592
mp 5588 5589 5593
intro 5594
mp 395 846 5595
intro 5596
mp 202 5574 5597
intro 5598
dne 5599
gen 5600
gen 5601
mp 397 5540 5602
intro 5603
mp 348 846 3637
mp 331 846 3628
spec 355 5 846
mp 335 846 2568
intro 5608
dne 5609
mp 333 5607 5610
intro 5611
mp 357 5606 5612
intro 5613
intro 5614
mp 361 5605 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
gen 5621
mp 369 5604 5622
intro 5623
spec 302 1 846
mp 301 5625 846
imp 2328 89
all 5627
imp 5628 89
imp 2341 89
all 5630
imp 5631 89
subst 371 5 203 846 1559
= 7 178
imp 5634 89
all 5635
imp 5636 89
+ 2943 5
= 5638 137
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5637 5643
imp 5644 89
imp 5645 89
all 5646
spec 326 1 846
spec 325 17 5648
+ 2955 1
= 5650 449
imp 5651 89
imp 1933 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
= 7 585
imp 5661 89
all 5662
imp 5663 89
+ 590 1
= 5665 736
imp 5666 89
imp 5664 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
spec 5673 1 846
= 179 309
imp 5677 89
all 5678
imp 5679 89
imp 5680 5640
imp 5681 89
spec 5655 5 846
mp 5680 846 846
mp 5639 5684 846
intro 5685
mp 5682 5683 5686
intro 5687
mp 5657 5676 5688
intro 5689
mp 5675 846 5690
intro 5691
gen 5692
mp 5641 846 5693
intro 5694
dne 5695
intro 5696
mp 5642 846 846
intro 5698
intro 5699
mp 5644 846 5700
intro 5701
dne 5702
mp 5642 5697 5703
intro 5704
mp 5637 846 846
intro 5706
intro 5707
mp 5644 846 5708
intro 5709
dne 5710
mp 5637 5705 5711
intro 5712
mp 5645 5713 846
mp 5660 846 5714
intro 5715
gen 5716
mp 5647 5649 5717
intro 5718
dne 5719
subst 5632 203 5 5633 5720
mp 5629 846 5721
intro 5722
gen 5723
mp 206 5626 5724
intro 5725
dne 5726
intro 5727
gen 5728
gen 5729
mp 345 5624 5730
intro 5731
= 315 178
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 313 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 325 5742
all 5743
= 5638 0
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5637 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
ind 325
+ 58 0
= 5756 0
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 307 5761
imp 5762 89
spec 5752 0 846
spec 307 1 846
mp 307 846 5765
* 203 0
+ 5767 0
= 5768 0
spec 5758 0 846
* 6 0
+ 5771 0
= 5772 1
mul0 203
law 5774
add0 5767
law 5776
subst 5773 5767 0 5775 5777
mp 5769 5770 5778
intro 5779
mp 5760 5766 5780
intro 5781
mp 5763 5764 5782
intro 5783
mp 5754 5755 5784
+ 593 5
= 5786 309
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 1933 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
mp 319 846 846
intro 5797
intro 5798
mp 321 846 5799
intro 5800
dne 5801
* 585 1
+ 5803 5
= 5804 583
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5664 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
= 6 309
imp 5815 89
s 178
+ 5817 1
= 5818 583
imp 5819 89
all 5820
imp 5821 89
+ 593 178
= 5823 309
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
spec 5812 6 846
= 179 583
imp 5832 89
all 5833
imp 5834 89
imp 5466 89
s 309
+ 5837 1
= 5838 5
imp 5839 89
all 5840
imp 5841 89
imp 5836 5842
imp 1953 5843
spec 220 6 846
spec 5844 309 5845
mp 5835 5846 846
mp 5816 5847 846
mp 5822 846 5848
+ 314 6
= 5850 178
spec 5825 1 846
+ 590 178
= 5853 1
s 315
+ 590 17
s 5856
= 5857 203
refl 5855
law 5859
subst 5858 315 17 846 5860
addS 314 5
law 5862
subst 5854 5855 178 5861 5863
mp 5851 5852 5864
intro 5865
mp 5827 5849 5866
intro 5867
mp 5830 5831 5868
intro 5869
mp 5814 846 5870
intro 5871
+ 593 0
= 5873 309
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 2856 5878
imp 5879 89
spec 5812 0 846
spec 307 122 846
mp 2856 846 5882
* 309 203
+ 5884 0
= 5885 178
spec 5875 203 846
+ 3375 0
= 5888 1
+ 314 309
= 3218 1
+ 64 1
+ 64 178
= 5892 5893
= 1 583
subst 5465 6 309 846 5484
refl 309
law 5897
subst 5895 309 6 5896 5898
+ 58 6
refl 5900
law 5901
subst 5894 6 309 5899 5902
subst 5891 5850 178 5864 5903
mulS 309 1
law 5905
add0 5884
law 5907
subst 5889 5884 5890 5906 5908
subst 5889 5890 178 5904 5909
mp 5886 5887 5910
intro 5911
mp 5877 5883 5912
intro 5913
mp 5880 5881 5914
intro 5915
mp 5814 846 5916
intro 5917
mp 5816 5872 5918
intro 5919
dne 5920
mp 5814 846 5921
intro 5922
gen 5923
mp 318 5802 5924
intro 5925
dne 5926
intro 5927
mp 313 846 846
intro 5929
intro 5930
mp 321 846 5931
intro 5932
dne 5933
mp 313 5928 5934
mp 5796 846 5935
intro 5936
gen 5937
mp 324 846 5938
intro 5939
dne 5940
intro 5941
gen 5942
mp 5744 5785 5943
gen 5944
mp 327 5732 5945
intro 5946
gen 3624
mp 308 5947 5948
intro 5949
spec 208 1 846
mp 202 5951 3598
intro 5952
gen 5953
mp 303 5950 5954
intro 5955
mp 102 846 1566
spec 92 1 846
mp 92 846 5958
intro 846
intro 5960
gen 5961
mp 289 5959 5962
intro 5963
mp 292 5957 5964
intro 5965
gen 5966
mp 296 5956 5967
intro 5968
spec 224 1 846
spec 223 0 5970
mp 284 5971 846
mp 112 5972 3527
intro 5973
gen 5974
mp 286 5969 5975
intro 5976
imp 1385 249
imp 3750 5978
spec 257 1 846
spec 256 122 5980
spec 5979 17 5981
mp 274 5982 846
mp 510 5983 846
mp 262 925 5984
mp 266 5985 846
intro 5986
intro 5987
gen 5988
intro 5989
intro 5990
gen 5991
gen 5992
gen 5993
mp 281 5977 5994
intro 5995
= 1224 17
spec 4985 59 846
* 449 69
= 5999 1
* 1442 5
= 6001 1
= 6001 64
refl 1223
law 6004
subst 6003 483 122 846 6005
subst 6002 241 17 846 6006
= 1 6001
* 449 70
= 1443 6009
* 1450 1
* 736 59
= 6011 6012
all 6013
spec 86 137 846
spec 6014 5 6015
spec 6010 1 6016
subst 6008 1223 1224 6017 6005
subst 6000 1223 17 6007 6018
mp 5997 5998 6019
intro 6020
mp 4987 846 6021
intro 6022
gen 6023
mp 244 846 6024
intro 6025
dne 6026
mp 900 846 6027
intro 6028
gen 6029
mp 244 846 6030
intro 6031
dne 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
mp 258 5996 6038
intro 6039
imp 127 89
= 231 230
= 123 137
imp 6043 89
all 6044
imp 6045 89
= 230 1593
imp 6047 2009
imp 6046 6048
= 1593 231
imp 6050 625
imp 5416 6051
all 6052
spec 236 5 846
spec 6053 17 6054
spec 6049 1 6055
imp 1943 89
imp 6057 1916
spec 216 17 846
spec 6058 5 6059
mp 6041 6060 846
mp 703 6056 6061
* 122 6
= 1 6063
refl 230
law 6065
subst 6064 230 231 846 6066
mp 6042 6062 6067
subst 371 5 17 6068 1559
mp 37 846 6069
intro 6070
= 1593 230
= 122 17
imp 6072 6073
imp 142 6074
* 137 203
= 6076 231
imp 6077 2660
imp 5029 6078
all 6079
spec 236 17 846
spec 6080 5 6081
spec 6075 1 6082
mp 127 6083 846
mp 232 6084 846
mp 37 846 6085
intro 6086
mp 6041 6071 6087
intro 6088
dne 6089
intro 6090
gen 6091
gen 6092
gen 6093
mp 240 6040 6094
intro 6095
* 1 6
= 6097 0
= 137 138
+ 137 0
= 1 6100
refl 2372
law 6102
subst 6101 2372 122 2374 6103
subst 6099 0 1 3596 6104
subst 5123 123 17 846 6105
intro 6106
= 5892 0
+ 907 1
= 6109 0
imp 6110 201
spec 228 64 846
spec 6111 1 6112
+ 907 5
= 6114 1
* 5 178
= 1 6116
mulS 1 5
law 6118
refl 6097
law 6120
subst 6117 6097 5892 6119 6121
subst 6115 6097 0 846 6122
mp 6108 6113 6123
mp 201 6107 6124
intro 6125
+ 6063 6097
+ 6063 0
= 6127 6128
+ 1 6116
= 6130 5518
= 6116 0
imp 6131 6132
* 17 309
+ 1 6134
= 6135 13
= 6134 5
imp 6136 6137
all 6138
spec 46 6097 846
spec 6139 0 6140
spec 6133 6063 6141
* 137 178
+ 6143 6116
= 6144 1
* 123 6
* 4872 178
= 6147 1
* 17 6
* 122 178
= 6150 1
+ 6143 0
= 1 6152
add0 6063
law 6154
refl 6128
law 6156
subst 6153 6128 6063 6155 6157
= 1 6143
refl 6063
law 6160
subst 6159 6063 6149 846 6161
subst 6151 6063 6128 6158 6162
* 1 178
= 6147 6164
refl 6146
law 6166
subst 6165 123 17 846 6167
subst 6148 6149 6128 6163 6168
+ 1324 122
+ 64 6170
+ 1 6171
= 1 6147
* 4524 5464
+ 5 137
+ 51 17
* 6175 6176
= 6177 1
+ 1 64
+ 6179 6170
+ 5 907
+ 6181 1
+ 5 6109
= 6182 6183
spec 23 1 846
spec 22 64 6185
spec 6184 6170 6186
* 1 5464
* 122 5464
+ 6188 6189
* 5 6176
* 137 6176
+ 6191 6192
= 6193 1
+ 6179 6189
+ 6181 6192
= 6196 6182
= 6192 1
+ 122 1324
spec 4108 1324 4109
* 122 51
+ 6201 158
+ 1119 156
= 6203 1
+ 122 158
+ 137 156
= 6206 138
refl 6205
law 6208
subst 6207 158 1324 1642 6209
+ 1 156
= 6203 6211
spec 53 122 846
refl 6202
law 6214
subst 6212 6201 122 6213 6215
subst 6204 6205 6199 6210 6216
* 137 297
+ 1119 485
= 6218 6219
* 449 8
+ 450 452
= 6221 6222
all 6223
spec 74 122 846
spec 6224 51 6225
spec 6220 5 6226
subst 6198 6202 6199 6217 6227
subst 6198 6199 6170 6200 6228
refl 6195
law 6230
subst 6197 6189 6170 6229 6231
+ 1 6192
= 6193 6233
= 6191 1
+ 52 64
* 5 51
+ 6237 907
+ 1 907
= 6238 6239
spec 53 1 846
refl 6236
law 6242
subst 6240 52 1 6241 6243
* 5 297
+ 6237 59
= 6245 6246
spec 74 1 846
spec 73 51 6248
spec 6247 5 6249
subst 6235 6236 6179 6244 6250
refl 6190
law 6252
subst 6234 6188 6179 6251 6253
subst 6194 6195 6180 6232 6254
* 6175 1
+ 59 485
= 6256 6257
spec 80 1 846
spec 79 122 6259
spec 6258 5464 6260
subst 6178 6190 6180 6255 6261
subst 6178 6180 6172 6187 6262
* 4524 6
* 6175 178
= 6265 6256
refl 6264
law 6267
subst 6266 6 5464 5482 6268
spec 4108 1 4109
subst 6165 123 4524 6270 6167
subst 6148 6264 6174 6269 6271
subst 6148 6174 6172 6263 6272
subst 6173 6146 6172 6273 6167
+ 6170 6179
+ 755 137
+ 6276 6181
= 6277 1
+ 64 122
+ 1 6279
+ 1324 6280
+ 907 137
+ 5 6282
+ 755 6283
= 6284 1
+ 1324 6279
+ 1 6286
+ 755 6282
+ 5 6288
= 6289 8
+ 755 6109
+ 755 1
+ 907 6292
= 6291 6293
+ 1281 8
+ 1281 1
+ 5 6296
= 6295 6297
all 6298
spec 34 1324 846
spec 6299 64 6300
spec 6294 122 6301
refl 6287
law 6303
subst 6290 6286 6171 6302 6304
+ 755 8
+ 5 6292
= 6306 6307
spec 6299 1 6300
spec 6308 6279 6309
subst 6285 6287 6172 6305 6310
+ 122 6179
+ 1324 6312
+ 137 6181
+ 755 6314
= 6315 6292
= 6314 1
+ 122 64
+ 1 6318
+ 137 907
+ 5 6320
= 6321 8
spec 4108 64 4109
refl 6319
law 6324
subst 6322 6318 6279 6323 6325
+ 137 8
+ 5 138
= 6327 6328
+ 449 8
+ 5 2905
= 6330 6331
all 6332
spec 34 122 846
spec 6333 1 6334
spec 6329 64 6335
subst 6317 6319 6280 6326 6336
refl 6313
law 6338
subst 6316 6312 6280 6337 6339
+ 6276 1
+ 755 138
= 6341 6342
+ 1281 5
+ 6344 1
= 6345 6295
all 6346
spec 23 1324 846
spec 6347 122 6348
spec 6343 6179 6349
subst 6278 6313 6281 6340 6350
subst 6278 6281 6172 6311 6351
+ 6170 6097
+ 6276 6116
= 6354 6341
= 6116 1
= 6116 59
subst 6357 6 5464 5482 6121
subst 6356 6188 6179 6251 6358
refl 6353
law 6360
subst 6355 6097 6179 6359 6361
= 6144 6130
= 6143 1
= 6143 485
subst 6365 6 5464 5482 6161
subst 6364 6189 6170 6229 6366
refl 6127
law 6368
subst 6363 6063 6170 6367 6369
subst 6145 6353 6275 6362 6370
subst 6145 6275 6172 6352 6371
subst 6145 6172 6146 6274 6372
subst 6145 6146 6128 6169 6373
mp 6129 6142 6374
mp 6098 6126 6375
mp 6073 846 6376
intro 6377
gen 6378
mp 126 846 6379
intro 6380
dne 6381
intro 6382
intro 6383
gen 6384
gen 6385
gen 6386
mp 237 6096 6387
intro 6388
+ 5 203
= 6390 0
= 203 0
imp 6391 6392
imp 227 6393
all 6394
= 5518 0
imp 6396 3574
ind 227
mp 6397 6398 3590
= 9 0
nz 8
law 6401
s 18
= 6403 1
+ 17 6
= 1 6405
addS 5 1
law 6407
refl 6390
law 6409
subst 6406 6390 9 6408 6410
subst 6404 6390 0 846 6411
mp 6400 6402 6412
intro 6413
dne 6414
intro 6415
intro 6416
gen 6417
mp 6395 6399 6418
gen 6419
mp 229 6389 6420
intro 6421
= 179 17
imp 6423 89
all 6424
imp 6425 89
spec 191 5 846
spec 5501 1 5502
spec 1955 5 6428
imp 627 1953
imp 131 6430
spec 220 5 846
spec 6431 1 6432
mp 118 6433 846
mp 197 6434 846
mp 196 6429 6435
mp 214 6436 846
mp 6426 6427 6437
intro 6438
dne 6439
intro 6440
intro 6441
gen 6442
gen 6443
mp 225 6422 6444
intro 6445
mp 202 5951 846
= 584 122
imp 6448 89
all 6449
imp 6450 89
spec 6449 1 846
+ 583 5
= 6453 1
= 1 143
refl 145
law 6456
subst 6455 145 17 846 6457
subst 347 17 145 6458 3632
= 6453 138
+ 51 4524
+ 122 203
+ 137 6
= 1 6463
= 6463 1
+ 122 297
+ 137 5464
= 6467 1
+ 51 123
+ 51 4872
= 6470 297
refl 6469
law 6472
subst 6471 123 4524 6270 6473
+ 137 297
+ 51 138
= 6475 6476
spec 6333 51 6334
spec 6477 1 6478
subst 6468 6469 6461 6474 6479
= 6463 138
refl 6462
law 6482
subst 6481 203 297 5530 6483
subst 6465 6466 6461 6480 6484
subst 6464 6462 6461 6485 6483
+ 51 122
+ 6487 1
+ 51 137
+ 6489 5
= 6490 1
+ 6489 1
= 6492 6476
+ 5464 1
+ 51 8
= 6494 6495
all 6496
spec 23 51 846
spec 6497 122 6498
spec 6493 1 6499
subst 6491 6469 6461 6474 6500
= 6453 13
= 583 1
spec 4108 51 4109
= 1 5443
= 5443 1
s 2372
s 6100
= 6508 203
refl 6507
law 6510
subst 6509 2372 122 2374 6511
addS 122 0
law 6513
subst 6506 6507 309 6512 6514
refl 5430
law 6516
subst 6505 5430 309 6515 6517
subst 6503 5430 6487 6504 6518
refl 605
law 6520
subst 6502 309 6487 6519 6521
subst 6454 6488 6461 6501 6522
subst 6454 6461 6462 6486 6523
subst 6460 203 5 5633 6524
subst 6454 145 17 6459 6525
mp 1946 6452 6526
intro 6527
mp 6451 846 6528
intro 6529
gen 6530
mp 206 6447 6531
intro 6532
dne 6533
mp 1949 846 6534
intro 6535
= 122 123
= 1 2372
add0 17
law 6539
refl 5470
law 6541
subst 6538 5470 17 6540 6542
subst 6537 0 1 3596 6543
subst 2634 25 5 846 6544
mp 37 846 6545
intro 6546
dne 6547
mp 1949 846 6548
intro 6549
mp 202 6536 6550
intro 6551
dne 6552
mp 1949 846 6553
intro 6554
gen 6555
mp 117 846 6556
intro 6557
dne 6558
intro 6559
intro 6560
gen 6561
gen 6562
mp 221 6446 6563
intro 6564
imp 196 89
= 8 178
imp 6567 89
all 6568
imp 6569 89
imp 6566 6570
all 6571
imp 216 6572
all 6573
imp 112 89
imp 6575 284
all 6576
ind 216
mp 112 846 3527
intro 6579
dne 6580
intro 6581
gen 6582
mp 6577 6578 6583
= 8 583
imp 6585 89
all 6586
imp 6587 89
spec 185 1 846
spec 184 17 6589
spec 6058 1 846
imp 1943 2888
spec 185 17 846
spec 6592 1 6593
mp 131 6594 846
subst 2860 203 5 5633 6595
mp 1949 846 6596
intro 6597
mp 3488 6591 6598
mp 3492 6590 6599
subst 6588 203 5 5633 6600
mp 1844 846 6601
intro 6602
gen 6603
mp 206 6447 6604
intro 6605
dne 6606
mp 6570 846 6607
intro 6608
= 8 309
imp 6610 89
all 6611
imp 6612 89
spec 112 6 846
subst 6613 0 1 3596 6614
mp 6570 846 6615
intro 6616
mp 202 6609 6617
intro 6618
dne 6619
intro 6620
gen 6621
intro 6622
gen 6623
mp 6574 6584 6624
mp 217 6565 6625
intro 6626
imp 6392 89
= 6 203
imp 6629 89
all 6630
imp 6631 89
imp 6628 6632
imp 208 6633
all 6634
imp 3574 89
= 0 203
imp 6637 89
all 6638
imp 6639 89
imp 6636 6640
ind 208
mp 3574 846 1981
intro 6643
dne 6644
intro 6645
mp 6641 6642 6646
= 203 203
spec 6630 1 846
refl 203
law 6650
mp 6648 6649 6651
intro 6652
intro 6653
intro 6654
gen 6655
mp 6635 6647 6656
mp 209 6627 6657
intro 6658
mp 196 6429 846
spec 120 1 846
spec 119 5 6661
subst 371 5 1 846 1559
mp 1891 6662 6663
mp 214 6660 6664
mp 6426 6427 6665
intro 6666
intro 6667
gen 6668
gen 6669
mp 200 6659 6670
intro 6671
nz 1
law 6673
= 6390 4024
+ 1 6
= 6676 5518
= 6 0
imp 6677 6678
+ 1 178
= 6680 13
= 178 5
imp 6681 6682
all 6683
spec 46 203 846
spec 6684 0 6685
spec 6679 5 6686
= 6405 1
+ 178 5
= 6689 1
= 1 5470
refl 4024
law 6692
subst 6691 4024 5 4026 6693
subst 6690 5 4024 6694 846
+ 51 13
= 1 6689
+ 6176 5
= 6698 1
+ 51 18
= 6700 297
refl 6495
law 6702
subst 6701 8 13 4970 6703
+ 6176 1
+ 51 25
= 6705 6706
spec 6497 5 6498
spec 6707 1 6708
subst 6699 6495 6696 6704 6709
= 6689 13
refl 7
law 6712
subst 6711 6 5464 5482 6713
subst 6690 6494 6696 6710 6714
subst 6697 7 6696 6715 6713
+ 5 297
+ 17 5464
= 6718 1
+ 17 297
= 6720 6706
+ 122 8
+ 5 123
= 6722 6723
all 6724
spec 34 5 846
spec 6725 51 6726
spec 6721 1 6727
subst 6719 6495 6696 6704 6728
= 6405 25
subst 6730 203 297 5530 6410
subst 6688 6717 6696 6729 6731
subst 6688 6696 7 6716 6732
subst 6688 7 4024 6695 6733
mp 6675 6687 6734
mp 6392 6674 6735
mp 89 846 6736
intro 6737
gen 6738
mp 189 846 6739
intro 6740
dne 6741
intro 6742
gen 6743
mp 192 6672 6744
intro 6745
spec 2925 1 846
+ 309 5
= 6748 203
= 1 145
refl 25
law 6751
subst 6750 25 5 846 6752
subst 371 5 25 6753 1559
= 6748 1
+ 51 42
s 25
s 145
= 1 6758
= 6758 1
+ 42 51
+ 4489 51
= 6762 1
+ 1 6176
= 6717 6495
spec 34 1 846
spec 33 51 6766
spec 6765 17 6767
+ 1 5402
+ 5 5430
= 6770 8
spec 4525 51 4526
refl 6769
law 6773
subst 6771 5402 6176 6772 6774
+ 4489 1
= 6776 6723
spec 22 17 6185
spec 6777 51 6778
subst 6763 6769 6764 6775 6779
subst 6763 6764 6756 6768 6780
s 42
= 1 6762
+ 42 0
s 6784
+ 4489 0
s 6786
= 6787 203
add0 42
law 6789
refl 6785
law 6791
subst 6788 6784 42 6790 6792
addS 42 0
law 6794
subst 6763 6785 6782 6793 6795
refl 6761
law 6797
subst 6783 6761 6782 6796 6798
= 6758 203
refl 6757
law 6801
subst 6800 25 42 4527 6802
subst 6760 6782 6761 6799 6803
subst 6760 6761 6756 6781 6804
subst 6759 6757 6756 6805 6802
+ 6487 5
= 6807 1
+ 51 145
= 6809 297
refl 6706
law 6811
subst 6810 25 42 4527 6812
= 6488 6469
spec 6497 17 6498
spec 6814 1 6815
subst 6808 6706 6756 6813 6816
= 6748 13
= 309 1
= 1 5430
= 5430 1
= 6507 203
refl 5471
law 6823
subst 6822 5470 17 6540 6824
addS 17 0
law 6826
subst 6821 5471 178 6825 6827
refl 5402
law 6829
subst 6820 5402 178 6828 6830
subst 6819 5402 6176 6772 6831
refl 179
law 6833
subst 6818 178 6176 6832 6834
subst 6755 6705 6756 6817 6835
subst 6755 6756 6757 6806 6836
subst 6749 25 5 6754 6837
mp 180 6747 6838
intro 6839
mp 2927 846 6840
intro 6841
gen 6842
mp 117 846 6843
intro 6844
dne 6845
intro 6846
gen 6847
gen 6848
mp 186 6746 6849
intro 6850
spec 140 1 846
+ 123 5
= 6853 18
= 5009 123
= 4872 122
imp 6855 6856
+ 449 17
+ 6858 1
= 6859 8
= 6858 5
imp 6860 6861
all 6862
spec 40 123 846
spec 6863 17 6864
spec 6857 5 6865
+ 4872 17
= 6867 1
+ 1 4489
+ 143 5
= 1 6870
= 6870 1
+ 4791 5
= 6873 1
+ 5 4524
spec 6725 1 6726
spec 32 122 6876
+ 17 4872
= 6878 25
refl 6723
law 6880
subst 6879 123 4524 6270 6881
+ 4791 1
+ 17 138
= 6883 6884
= 169 6722
all 6886
spec 23 5 846
spec 6887 122 6888
spec 6885 1 6889
subst 6874 6723 6875 6882 6890
subst 6874 6875 6869 6877 6891
= 6870 13
refl 169
law 6894
subst 6893 145 4489 4816 6895
subst 6872 6776 6869 6892 6896
subst 6871 169 6869 6897 6895
+ 4524 5
+ 6175 17
= 6900 1
+ 1 145
+ 5 143
= 6903 8
refl 6902
law 6905
subst 6904 145 4489 4816 6906
+ 6175 1
= 6908 6328
spec 22 122 6185
spec 6909 5 6910
subst 6901 6902 6869 6907 6911
= 6867 42
refl 6853
law 6914
subst 6913 123 4524 6270 6915
subst 6868 6899 6869 6912 6916
subst 6868 6869 169 6898 6917
subst 6868 169 18 846 6918
mp 6854 6866 6919
mp 124 6852 6920
intro 6921
mp 142 846 6922
intro 6923
gen 6924
mp 172 846 6925
intro 6926
dne 6927
intro 6928
gen 6929
gen 6930
gen 6931
mp 177 6851 6932
intro 6933
+ 1597 1
= 6935 156
imp 6936 89
all 6937
imp 6938 89
* 736 137
+ 6940 1
= 6941 1597
imp 6942 89
all 6943
imp 6944 89
+ 1324 485
+ 1597 6946
= 6947 156
spec 6943 6946 846
+ 755 64
+ 6940 6950
= 6951 911
+ 736 17
= 1 6953
refl 5020
law 6955
subst 6954 5020 137 846 6956
subst 2445 137 5020 6957 3056
* 6953 5
+ 755 6959
+ 6940 6960
* 6953 1
= 6961 6962
= 1 4872
refl 123
law 6965
subst 6964 123 17 846 6966
subst 347 17 123 6967 3632
= 6961 1
+ 1324 1281
+ 1613 6970
+ 64 6971
* 5020 123
* 6953 4872
= 1 6974
= 6974 1
+ 5 449
* 6977 4524
+ 17 736
* 6979 6175
= 6980 1
+ 64 1324
+ 1613 1281
+ 6982 6983
+ 907 755
+ 4240 1291
+ 6985 6986
= 6987 1
+ 1324 6983
+ 64 6989
+ 755 6986
+ 907 6991
= 6992 6109
+ 4240 1
+ 755 6994
+ 4240 6292
= 6995 6996
spec 6299 1613 6300
spec 6997 1281 6998
refl 6990
law 7000
subst 6993 6989 6971 6999 7001
+ 6985 1
= 7003 6293
+ 760 5
+ 7005 1
+ 760 8
= 7006 7007
all 7008
spec 23 64 846
spec 7009 1324 7010
spec 7004 6983 7011
subst 6988 6990 6972 7002 7012
* 5 4524
* 449 4524
+ 7014 7015
* 17 6175
* 736 6175
+ 7017 7018
= 7019 1
+ 6982 7015
+ 6985 7018
= 7022 7003
= 7018 1
+ 452 1597
+ 1450 6940
= 7026 1
+ 1613 1597
+ 4240 6940
= 7029 6994
= 2048 4126
spec 66 449 846
spec 7031 122 7032
refl 7028
law 7034
subst 7030 1597 1281 7033 7035
+ 1 6940
= 7026 7037
spec 7031 1 7032
refl 7025
law 7040
subst 7038 452 1613 7039 7041
subst 7027 7028 6983 7036 7042
* 736 8
+ 1450 2048
= 7044 7045
spec 5301 1 5302
spec 7046 122 7047
subst 7024 7025 6983 7043 7048
refl 7021
law 7050
subst 7023 7015 6983 7049 7051
+ 1 7018
= 7019 7053
= 7017 1
+ 59 1324
+ 69 755
+ 1 755
= 7057 7058
= 70 1171
spec 66 5 846
spec 7060 1 7061
refl 7056
law 7063
subst 7059 59 64 7062 7064
* 122 8
+ 158 241
= 7066 7067
all 7068
spec 74 5 846
spec 7069 1 7070
spec 72 122 7071
subst 7055 7056 6982 7065 7072
refl 7016
law 7074
subst 7054 7014 6982 7073 7075
subst 7020 7021 6984 7052 7076
* 6979 1
+ 70 2048
= 7078 7079
* 145 1
+ 241 59
= 7081 7082
all 7083
spec 80 5 846
spec 7084 449 7085
spec 7080 4524 7086
subst 6981 7016 6984 7077 7087
subst 6981 6984 6972 7013 7088
* 6977 123
* 6979 4872
= 7091 7078
refl 7090
law 7093
subst 7092 123 4524 6270 7094
* 1 4872
= 6974 7096
spec 4596 5 4597
refl 6973
law 7099
subst 7097 5020 6977 7098 7100
subst 6976 7090 6978 7095 7101
subst 6976 6978 6972 7089 7102
subst 6975 6973 6972 7103 7100
+ 1613 1324
+ 64 7105
+ 1281 7106
+ 4240 755
+ 907 7108
+ 1291 7109
= 7110 1
+ 1281 7105
+ 64 7112
+ 1291 7108
+ 907 7114
= 7115 6109
= 7114 1
+ 1281 1324
+ 1613 7118
+ 1291 755
+ 4240 7120
= 7121 6994
+ 1291 1
+ 1 1291
= 7123 7124
spec 15 1281 846
spec 7125 1324 7126
refl 7119
law 7128
subst 7122 7118 6970 7127 7129
+ 1291 6994
+ 4240 7123
= 7131 7132
+ 1400 8
+ 1400 1
+ 5 7135
= 7134 7136
all 7137
spec 34 1281 846
spec 7138 1613 7139
spec 7133 1324 7140
subst 7117 7119 6971 7130 7141
refl 7113
law 7143
subst 7116 7112 6971 7142 7144
+ 1291 6109
+ 907 7123
= 7146 7147
spec 7138 64 7139
spec 7148 7105 7149
subst 7111 7113 6972 7145 7150
* 5020 1
+ 1324 7152
+ 1281 7153
+ 1291 6960
= 7155 7123
= 6960 1
+ 64 1613
+ 1324 7158
+ 907 4240
+ 755 7160
= 7161 1
+ 1324 1613
+ 64 7163
+ 755 4240
+ 907 7165
= 7166 6109
= 6292 7058
spec 15 1324 846
spec 7168 1613 7169
refl 7164
law 7171
subst 7167 7163 7105 7170 7172
spec 6294 1613 6301
subst 7162 7164 7106 7173 7174
= 6960 6292
= 6959 1
* 6977 1
* 6979 5
= 7179 1
+ 59 452
+ 69 1450
= 7182 1
+ 64 452
+ 907 1450
= 7185 6109
refl 7184
law 7187
subst 7186 452 1613 7039 7188
= 7182 5270
refl 7181
law 7191
subst 7190 59 64 7062 7192
subst 7183 7184 7158 7189 7193
spec 7080 1 7086
subst 7180 7181 7158 7194 7195
= 6959 64
refl 7152
law 7198
subst 7197 5020 6977 7098 7199
subst 7177 7178 7158 7196 7200
refl 7153
law 7202
subst 7176 7152 7158 7201 7203
subst 7157 7159 7106 7175 7204
refl 7154
law 7206
subst 7156 7153 7106 7205 7207
+ 1 6960
= 6961 7209
+ 1597 7153
refl 7211
law 7212
subst 7210 1597 1281 7033 7213
subst 6969 7154 7107 7208 7214
subst 6969 7107 6972 7151 7215
subst 6969 6972 6973 7104 7216
subst 6963 123 17 6968 7217
subst 6952 5020 137 6958 7218
mp 6948 6949 7219
intro 7220
mp 6945 846 7221
intro 7222
gen 7223
mp 126 846 7224
intro 7225
dne 7226
mp 6939 846 7227
intro 7228
gen 7229
mp 141 846 7230
intro 7231
dne 7232
intro 7233
intro 7234
gen 7235
gen 7236
gen 7237
gen 7238
mp 168 6934 7239
intro 7240
+ 449 122
+ 7242 1
= 7243 143
imp 7244 89
all 7245
imp 7246 89
+ 736 137
+ 7248 1
= 7249 7242
imp 7250 89
all 7251
imp 7252 89
+ 7242 8
= 7254 143
spec 7251 8 846
+ 7248 18
= 7257 4524
+ 6953 1
= 7257 7259
= 7257 1
+ 122 449
+ 5 7262
+ 1 7263
+ 5020 123
+ 6953 4872
= 1 7266
= 7266 1
+ 6977 4524
+ 6979 6175
= 7270 1
+ 1 7262
+ 5 7272
spec 32 7262 6876
+ 449 4524
+ 5 7275
+ 736 6175
+ 17 7277
= 7278 25
= 7277 1
+ 1 7242
+ 5 7248
= 7282 8
spec 4596 122 4597
refl 7281
law 7285
subst 7283 7242 7262 7284 7286
+ 942 8
+ 5 4725
= 7288 7289
all 7290
spec 34 449 846
spec 7291 1 7292
spec 4480 122 7293
subst 7280 7281 7272 7287 7294
refl 7276
law 7296
subst 7279 7275 7272 7295 7297
+ 6979 1
+ 17 2910
= 7299 7300
spec 6887 449 6888
spec 7301 4524 7302
subst 7271 7276 7273 7298 7303
subst 7271 7273 7264 7274 7304
+ 6977 123
+ 6979 4872
= 7307 7299
refl 7306
law 7309
subst 7308 123 4524 6270 7310
+ 1 4872
= 7266 7312
refl 7265
law 7314
subst 7313 5020 6977 7098 7315
subst 7268 7306 7269 7311 7316
subst 7268 7269 7264 7305 7317
subst 7267 7265 7264 7318 7315
+ 7262 13
+ 137 736
+ 7321 4948
= 7322 1
+ 1 6977
+ 122 7324
+ 5 6979
+ 137 7326
= 7327 1
+ 122 6977
+ 1 7329
+ 137 6979
+ 5 7331
= 7332 8
+ 137 25
= 7334 6884
spec 6333 5 6334
spec 7335 449 7336
refl 7330
law 7338
subst 7333 7329 7263 7337 7339
spec 6329 6977 6335
subst 7328 7330 7264 7340 7341
+ 449 13
+ 122 7343
+ 736 4948
+ 137 7345
= 7346 138
= 7345 1
+ 1 5020
+ 5 6953
= 7350 8
refl 7349
law 7352
subst 7351 5020 6977 7098 7353
spec 4480 5 7293
subst 7348 7349 7324 7354 7355
refl 7344
law 7357
subst 7347 7343 7324 7356 7358
+ 7321 1
+ 137 2910
= 7360 7361
= 5021 6330
all 7363
spec 23 122 846
spec 7364 449 7365
spec 7362 13 7366
subst 7323 7344 7325 7359 7367
subst 7323 7325 7264 7342 7368
+ 7262 8
+ 7321 18
= 7371 7360
refl 7370
law 7373
subst 7372 8 13 4970 7374
+ 1 18
= 7257 7376
refl 7254
law 7378
subst 7377 7242 7262 7284 7379
subst 7261 7370 7320 7375 7380
subst 7261 7320 7264 7369 7381
subst 7261 7264 7265 7319 7382
subst 7260 123 17 6968 7383
subst 7258 5020 137 6958 7384
mp 7255 7256 7385
intro 7386
mp 7253 846 7387
intro 7388
gen 7389
mp 126 846 7390
intro 7391
dne 7392
mp 7247 846 7393
intro 7394
gen 7395
mp 141 846 7396
intro 7397
dne 7398
intro 7399
intro 7400
gen 7401
gen 7402
gen 7403
gen 7404
mp 155 7241 7405
intro 7406
= 6327 17
spec 2907 8 846
+ 449 18
= 7410 1
= 7410 13
= 1 6858
refl 4872
law 7414
subst 7413 4872 122 846 7415
refl 122
law 7417
subst 2282 122 4872 7416 7418
+ 1 6175
+ 6858 5
= 1 7421
= 7421 1
+ 17 449
+ 7424 5
= 7425 1
+ 5 3042
spec 32 137 6876
+ 17 5020
= 7429 25
spec 4232 1 4233
refl 6328
law 7432
subst 7430 138 3042 7431 7433
+ 7424 1
+ 17 2905
= 7435 7436
spec 6887 137 6888
spec 7437 1 7438
subst 7426 6328 7427 7434 7439
subst 7426 7427 7420 7428 7440
= 7421 13
spec 4232 5 4233
refl 5009
law 7444
subst 7442 4872 6175 7443 7445
subst 7423 6908 7420 7441 7446
subst 7422 5009 7420 7447 7445
+ 137 13
+ 449 4948
= 7450 1
+ 5 6858
= 7452 8
refl 7312
law 7454
subst 7453 4872 6175 7443 7455
spec 4481 1 4482
spec 6332 5 7457
subst 7451 7312 7420 7456 7458
= 7410 2905
refl 6327
law 7461
subst 7460 8 13 4970 7462
subst 7411 7449 7420 7459 7463
subst 7411 7420 5009 7448 7464
subst 7412 4872 122 7419 7465
subst 7411 123 17 6968 7466
mp 7408 7409 7467
intro 7468
mp 2909 846 7469
intro 7470
gen 7471
mp 126 846 7472
intro 7473
dne 7474
mp 5416 846 7475
intro 7476
gen 7477
mp 126 846 7478
intro 7479
dne 7480
intro 7481
intro 7482
gen 7483
gen 7484
gen 7485
mp 136 7407 7486
intro 7487
= 4024 1
spec 116 0 846
= 5470 1
subst 7491 5 1 846 4026
mp 7489 7490 7492
intro 7493
intro 7494
gen 7495
gen 7496
mp 121 7488 7497
intro 7498
spec 110 1 846
mp 3 7500 2583
intro 7501
gen 7502
mp 113 7499 7503
intro 7504
= 5518 1
spec 105 0 846
mp 7506 7507 5522
intro 7508
gen 7509
mp 108 7505 7510
intro 7511
* 1 0
= 7513 0
spec 100 0 846
mul0 1
law 7516
mp 7514 7515 7517
intro 7518
gen 7519
mp 103 7512 7520
intro 7521
spec 95 1 846
spec 56 1 846
mp 56 7523 7524
intro 7525
gen 7526
mp 98 7522 7527
intro 7528
spec 90 51 846
mp 53 7530 6241
intro 7531
gen 7532
mp 93 7529 7533
intro 7534
* 69 203
* 17 231
= 7536 7537
imp 84 7538
all 7539
* 59 0
* 5 7513
= 7541 7542
ind 84
* 69 0
= 7545 1
= 2361 70
= 1 3576
refl 7513
law 7549
subst 7548 7513 0 7517 7550
refl 3576
law 7552
subst 7547 0 7513 7551 7553
= 1 2361
mul0 5
law 7556
subst 7555 3576 0 7557 7553
subst 1972 3576 7542 7554 7558
mul0 59
law 7560
subst 7546 0 7542 7559 7561
mp 7543 7544 7562
* 552 6
= 7564 1
+ 82 69
* 552 5
+ 7567 552
= 7568 1
+ 83 69
* 122 69
+ 7571 552
= 7572 1
+ 59 5
* 17 7574
+ 69 17
* 122 7576
= 7577 241
= 1 6149
mulS 5 1
law 7580
refl 231
law 7582
subst 7579 231 7574 7581 7583
refl 7575
law 7585
subst 7578 7574 231 7584 7586
= 1 7577
* 122 332
+ 7571 241
= 7589 7590
* 137 8
+ 483 485
= 7592 7593
all 7594
spec 74 17 846
spec 7595 59 7596
spec 7591 5 7597
subst 7588 7575 7570 7598 7586
subst 7573 7575 7537 7587 7599
+ 1 552
= 7568 7601
refl 7566
law 7603
subst 7602 82 83 846 7604
subst 7569 7570 7537 7600 7605
mulS 69 1
law 7607
subst 7565 7566 7537 7606 7608
intro 7609
gen 7610
mp 7540 7563 7611
gen 7612
gen 7613
mp 87 7535 7614
intro 7615
* 4980 5
= 7617 1
* 1 18
* 5 4980
= 7620 1
+ 1171 64
+ 1324 907
= 7623 1
+ 70 64
+ 158 907
= 7626 2321
spec 66 1 846
spec 65 5 7628
refl 7625
law 7630
subst 7627 64 59 7629 7631
= 7623 6239
spec 65 17 7628
refl 7622
law 7635
subst 7633 1171 70 7634 7636
subst 7624 7625 77 7632 7637
* 5 123
+ 1324 59
= 7639 7640
spec 73 17 6248
spec 7641 5 7642
subst 7621 7622 77 7638 7643
* 4980 1
* 1 4980
= 7645 7646
spec 66 18 846
spec 7647 1 7648
subst 7618 7619 77 7644 7649
gen 7650
gen 7651
gen 7652
mp 81 7616 7653
intro 7654
* 17 6390
+ 69 230
= 7656 7657
imp 72 7658
all 7659
* 5 5518
+ 59 3576
= 7661 7662
ind 72
* 17 4024
= 7665 1
= 69 1
+ 59 0
+ 69 0
= 7669 332
refl 7668
law 7671
subst 7670 0 3576 7558 7672
= 1 7669
add0 59
law 7675
subst 7674 7668 59 7676 7672
subst 7667 7668 7662 7673 7677
= 7665 70
refl 7661
law 7680
subst 7679 5518 1 5522 7681
subst 7666 59 7662 7678 7682
mp 7663 7664 7683
* 122 6405
= 7685 1
* 17 9
* 122 6403
= 7688 1
+ 68 17
* 122 18
+ 7691 122
= 7692 1
+ 71 17
+ 552 158
+ 7695 122
= 7696 1
+ 70 17
+ 69 7698
+ 158 122
+ 552 7700
= 7701 553
mulS 17 1
law 7703
subst 6064 230 7698 7704 6066
refl 7699
law 7706
subst 7702 7698 230 7705 7707
+ 7695 1
+ 552 2321
= 7709 7710
+ 2641 1
+ 610 8
= 7712 7713
all 7714
spec 23 69 846
spec 7715 70 7716
spec 7711 17 7717
subst 7697 7699 7657 7708 7718
= 7692 4524
refl 7690
law 7721
subst 7720 68 71 846 7722
subst 7693 7694 7657 7719 7723
mulS 17 8
law 7725
subst 7689 7690 7657 7724 7726
= 7685 241
refl 7656
law 7729
subst 7728 6390 9 6408 7730
subst 7686 7687 7657 7727 7731
intro 7732
gen 7733
mp 7660 7684 7734
gen 7735
gen 7736
mp 75 7655 7737
intro 7738
* 203 5
= 231 7740
imp 65 7741
all 7742
= 7513 48
ind 65
= 3576 1
= 1 2586
spec 49 1 846
refl 48
law 7749
subst 7747 48 0 7748 7750
subst 7746 0 48 7751 7517
mp 7744 7745 7752
= 6149 1
= 7576 1
+ 64 5
* 6 17
= 1 7757
spec 62 1 846
spec 61 5 7759
refl 7740
law 7761
subst 7758 7740 7756 7760 7762
= 7576 42
refl 7574
law 7765
subst 7764 59 64 846 7766
subst 7755 7756 7740 7763 7767
subst 7754 7574 7740 7768 7581
intro 7769
gen 7770
mp 7743 7753 7771
gen 7772
mp 67 7739 7773
intro 7774
* 6 203
+ 231 203
= 7776 7777
imp 61 7778
all 7779
+ 7513 0
= 5767 7781
ind 61
= 5771 1
+ 3576 0
= 1 7785
add0 7513
law 7787
refl 7781
law 7789
subst 7786 7781 7513 7788 7790
subst 1972 7513 7781 7791 7551
subst 7784 0 7781 7792 5775
mp 7782 7783 7793
* 178 6
= 7795 1
+ 2940 178
= 7797 1
+ 60 6
+ 69 5
+ 7800 178
= 7801 1
+ 60 5
s 7803
+ 7800 17
s 7805
= 7806 1
+ 7574 1
s 7808
+ 7576 5
s 7810
= 7811 1
+ 7574 203
+ 7576 6
= 7814 6676
refl 7813
law 7816
subst 7815 7574 231 7584 7817
= 1 7814
addS 7574 1
law 7820
subst 7819 7813 7809 7821 7817
subst 7812 7813 7777 7818 7822
= 7806 203
+ 7800 1
+ 332 5
= 7825 7826
+ 2574 1
+ 553 5
= 7828 7829
all 7830
spec 29 59 846
spec 7831 1 7832
spec 7827 5 7833
refl 7804
law 7835
subst 7824 7803 7808 7834 7836
subst 7807 7809 7777 7823 7837
addS 60 5
law 7839
subst 7802 7804 7777 7838 7840
= 7797 6680
subst 7842 58 60 846 5902
subst 7798 7799 7777 7841 7843
mulS 6 1
law 7845
subst 7796 5900 7777 7844 7846
intro 7847
gen 7848
mp 7780 7794 7849
gen 7850
mp 63 7775 7851
intro 7852
* 51 203
= 7854 203
imp 56 7855
all 7856
* 51 0
= 7858 0
ind 56
mul0 51
law 7861
mp 7859 7860 7862
* 51 6
= 7864 1
+ 55 51
* 51 5
+ 7867 51
= 7868 1
+ 55 0
s 7870
+ 7867 0
s 7872
= 7873 1
s 55
s 7867
= 7876 203
refl 7875
law 7878
subst 7877 55 1 846 7879
= 7873 203
add0 55
law 7882
refl 7871
law 7884
subst 7881 7870 55 7883 7885
subst 7874 7875 203 7880 7886
addS 55 0
law 7888
subst 7869 7871 203 7887 7889
mulS 51 1
law 7891
subst 7865 7866 203 7890 7892
intro 7893
gen 7894
mp 7857 7863 7895
mp 57 7853 7896
intro 7897
= 6237 1
+ 7513 1
+ 3576 5
= 7901 1
= 7901 13
refl 7900
law 7904
subst 7903 7513 0 7517 7905
subst 7902 2 1 2583 7906
mulS 1 0
law 7908
subst 7899 7900 1 7907 7909
gen 7910
mp 54 7898 7911
intro 7912
* 0 203
= 7914 0
imp 49 7915
all 7916
* 0 0
= 7918 0
ind 49
mul0 0
law 7921
mp 7919 7920 7922
* 0 6
= 7924 1
+ 48 0
+ 2586 0
= 7927 1
add0 48
law 7929
subst 7928 48 0 846 7930
mulS 0 1
law 7932
subst 7925 7926 0 7931 7933
intro 7934
gen 7935
mp 7917 7923 7936
mp 50 7913 7937
intro 7938
= 123 25
imp 7940 6073
= 138 8
imp 7942 2660
all 7943
spec 40 17 846
spec 7944 5 7945
spec 7941 1 7946
= 145 1
= 4489 1
spec 14 5 5512
subst 7949 13 8 7950 846
subst 7948 42 8 7951 4527
mp 36 7947 7952
intro 7953
gen 7954
gen 7955
gen 7956
mp 47 7939 7957
intro 7958
+ 17 203
= 7960 6390
imp 7961 37
imp 38 7962
all 7963
= 4024 5518
imp 7965 114
ind 38
subst 7491 5518 1 5522 846
subst 626 4024 1 7968 6694
intro 7969
mp 7966 7967 7970
= 6757 9
inj 25 8
law 7973
+ 122 6
= 7975 1
subst 7976 6390 9 6408 846
= 1 7975
addS 17 1
law 7979
refl 7960
law 7981
subst 7978 7960 6757 7980 7982
subst 6760 7960 9 7977 7983
mp 7972 7974 7984
mp 36 846 7985
intro 7986
intro 7987
gen 7988
mp 7964 7971 7989
gen 7990
gen 7991
mp 41 7959 7992
intro 7993
+ 122 18
= 7995 1
+ 4980 5
= 7997 1
+ 4948 1
+ 5075 1
+ 17 123
= 8000 8001
spec 6887 17 6888
spec 8002 1 8003
= 7997 13
spec 4525 5 4526
refl 19
law 8007
subst 8005 18 4948 8006 8008
subst 7998 7999 31 8004 8009
= 1 7997
+ 4980 1
+ 122 25
= 8012 8013
= 5009 6327
all 8015
spec 23 17 846
spec 8016 5 8017
spec 8014 1 8018
subst 8011 19 20 8019 8008
subst 7996 19 31 8010 8020
gen 8021
gen 8022
gen 8023
mp 35 7994 8024
intro 8025
+ 17 13
+ 145 17
= 1 8028
spec 8016 1 8017
spec 6886 5 8030
refl 26
law 8032
subst 8029 26 8027 8031 8033
= 7995 123
refl 20
law 8036
subst 8035 8 13 4970 8037
subst 7996 8027 26 8034 8038
subst 7998 20 26 8039 8019
gen 8040
gen 8041
gen 8042
mp 30 8026 8043
intro 8044
+ 18 203
+ 17 6390
= 8046 8047
imp 21 8048
all 8049
+ 8 0
+ 5 5518
= 8051 8052
ind 21
+ 18 0
= 8055 1
= 18 25
= 1 4024
refl 5518
law 8059
subst 8058 5518 1 5522 8060
refl 8
law 8062
subst 8057 1 5518 8061 8063
add0 8
law 8065
subst 8056 8 8052 8064 8066
mp 8053 8054 8067
+ 4980 6
= 8069 1
s 19
s 7997
= 8072 1
s 20
s 7995
= 8075 1
+ 17 9
+ 122 6403
= 8078 123
refl 8077
law 8080
subst 8079 9 6390 6411 8081
= 1 8078
addS 17 8
law 8084
subst 8083 8077 8074 8085 8081
subst 8076 8077 8047 8082 8086
= 8072 203
refl 8071
law 8089
subst 8088 19 20 846 8090
subst 8073 8074 8047 8087 8091
addS 18 1
law 8093
subst 8070 8071 8047 8092 8094
intro 8095
gen 8096
mp 8050 8068 8097
gen 8098
gen 8099
mp 24 8045 8100
intro 8101
+ 203 5
= 6390 8103
imp 14 8104
all 8105
= 5518 2
ind 14
= 1 5010
refl 2
law 8110
subst 8109 2 1 2583 8111
subst 7489 1 2 8112 5522
mp 8107 8108 8113
s 13
+ 6 17
= 1 8116
spec 11 1 846
spec 10 5 8118
refl 8103
law 8120
subst 8117 8103 8115 8119 8121
= 6403 203
refl 9
law 8124
subst 8123 8 13 846 8125
subst 6404 8115 8103 8122 8126
subst 6688 9 8103 8127 6408
intro 8128
gen 8129
mp 8106 8114 8130
gen 8131
mp 16 8102 8132
intro 8133
+ 6 203
s 6390
= 8135 8136
imp 10 8137
all 8138
+ 203 0
= 8140 5519
ind 10
+ 6 0
= 8143 1
subst 6629 1 5518 8061 6651
add0 203
law 8146
subst 8144 203 5519 8145 8147
mp 8141 8142 8148
+ 178 6
= 8150 1
s 7
s 6689
= 8153 1
s 9
s 6403
= 8156 203
refl 8155
law 8158
subst 8157 9 6390 6411 8159
= 8153 203
refl 8152
law 8162
subst 8161 7 9 846 8163
subst 8154 8155 8136 8160 8164
addS 6 1
law 8166
subst 8151 8152 8136 8165 8167
intro 8168
gen 8169
mp 8139 8149 8170
gen 8171
mp 12 8134 8172
intro 8173
+ 0 203
= 8175 203
imp 3 8176
all 8177
+ 0 0
= 8179 0
ind 3
add0 0
law 8182
mp 8180 8181 8183
+ 0 6
= 8185 1
s 2
s 5010
= 8188 203
refl 8187
law 8190
subst 8189 2 1 846 8191
addS 0 1
law 8193
subst 8186 8187 203 8192 8194
intro 8195
gen 8196
mp 8178 8184 8197
mp 4 8174 8198"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 13
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 13 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → False)) → False)) → (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))) ∧ (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) :=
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
