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
  peanis_table% "v n5
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
v n3
+ 9 10
= 11 0
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 10 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
s 19
s 25
+ 26 1
v n1
* 25 28
s 29
= 27 30
imp 31 5
all 32
imp 33 5
v n2
* 1 30
+ 36 25
= 35 37
imp 38 5
all 39
imp 40 5
imp 41 5
imp 34 42
imp 43 5
s 35
+ 45 1
v n8
= 46 47
imp 48 5
all 49
imp 50 5
s 28
+ 52 1
* 45 10
s 54
= 53 55
imp 56 5
all 57
imp 58 5
* 1 55
+ 60 28
= 9 61
imp 62 5
all 63
imp 64 5
imp 65 5
imp 59 66
imp 67 5
* 45 28
s 69
+ 70 1
s 45
* 72 10
s 73
= 71 74
imp 75 5
all 76
imp 77 5
* 1 74
+ 79 69
= 9 80
imp 81 5
all 82
imp 83 5
imp 84 5
imp 78 85
imp 86 5
imp 68 87
imp 51 88
all 89
all 90
s 0
+ 92 1
s 3
* 94 28
s 95
= 93 96
imp 97 5
all 98
imp 99 5
* 1 96
+ 101 0
= 35 102
imp 103 5
all 104
imp 105 5
imp 106 5
imp 100 107
imp 108 5
imp 109 5
imp 91 110
imp 111 5
imp 112 5
imp 44 113
imp 114 5
imp 115 5
all 116
imp 117 5
imp 118 5
all 119
imp 120 5
v n11
= 46 122
imp 123 5
all 124
imp 125 5
imp 126 88
all 127
all 128
s 9
+ 130 1
v n9
s 132
* 133 28
s 134
= 131 135
imp 136 5
all 137
imp 138 5
* 1 135
+ 140 9
= 35 141
imp 142 5
all 143
imp 144 5
imp 145 5
imp 139 146
imp 147 5
imp 148 5
imp 129 149
imp 150 5
imp 151 5
imp 44 152
imp 153 5
imp 154 5
all 155
imp 156 5
imp 157 5
all 158
imp 159 5
s 47
+ 161 1
v n7
= 162 163
imp 164 5
all 165
imp 166 5
= 1 19
imp 167 168
+ 163 1
= 170 47
imp 171 5
all 172
imp 173 5
v n10
+ 175 10
= 176 122
v n16
= 46 178
imp 179 5
all 180
imp 181 5
imp 182 88
all 183
all 184
v n14
s 186
* 187 28
s 188
= 93 189
imp 190 5
all 191
imp 192 5
* 1 189
+ 194 0
= 35 195
imp 196 5
all 197
imp 198 5
imp 199 5
imp 193 200
imp 201 5
imp 202 5
imp 185 203
imp 204 5
imp 205 5
imp 44 206
imp 207 5
imp 208 5
all 209
imp 210 5
imp 211 5
all 212
imp 213 5
v n15
= 46 215
imp 216 5
all 217
imp 218 5
imp 219 88
all 220
all 221
v n13
s 223
* 224 28
s 225
= 131 226
imp 227 5
all 228
imp 229 5
* 1 226
+ 231 9
= 35 232
imp 233 5
all 234
imp 235 5
imp 236 5
imp 230 237
imp 238 5
imp 239 5
imp 222 240
imp 241 5
imp 242 5
imp 44 243
imp 244 5
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
s 10
+ 252 1
= 253 96
imp 254 5
all 255
imp 256 5
+ 101 10
= 35 258
imp 259 5
all 260
imp 261 5
imp 262 5
imp 257 263
imp 264 5
imp 265 5
imp 91 266
imp 267 5
imp 268 5
imp 44 269
imp 270 5
imp 271 5
all 272
imp 273 5
imp 274 5
all 275
imp 276 5
* 28 1
* 278 9
= 279 35
imp 280 5
imp 277 281
imp 282 5
imp 283 5
imp 251 284
imp 285 5
imp 286 5
imp 214 287
imp 288 5
imp 289 5
imp 177 290
imp 291 5
imp 292 5
all 293
imp 294 5
imp 295 5
all 296
imp 297 5
imp 298 5
all 299
imp 300 5
imp 301 5
all 302
imp 303 5
imp 174 304
imp 305 5
imp 169 306
imp 307 5
= 10 278
imp 309 5
imp 308 310
imp 311 5
imp 312 5
imp 160 313
imp 314 5
imp 315 5
all 316
imp 317 5
imp 318 5
all 319
imp 320 5
= 46 175
imp 322 5
all 323
imp 324 5
imp 325 88
all 326
all 327
* 161 28
s 329
= 253 330
imp 331 5
all 332
imp 333 5
* 1 330
+ 335 10
= 35 336
imp 337 5
all 338
imp 339 5
imp 340 5
imp 334 341
imp 342 5
imp 343 5
imp 328 344
imp 345 5
imp 346 5
imp 44 347
imp 348 5
imp 349 5
all 350
imp 351 5
imp 352 5
all 353
imp 354 5
* 35 28
= 356 1
imp 355 357
imp 321 358
imp 121 359
imp 24 360
imp 8 361
all 362
all 363
all 364
all 365
all 366
all 367"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
= 736 905
imp 2139 89
all 2140
imp 2141 89
+ 910 112
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 89
imp 901 2151
imp 2152 89
imp 2153 89
imp 247 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
hyp
spec 888 127 2165
= 419 5
+ 903 1
= 2168 590
imp 2169 89
all 2170
imp 2171 89
imp 2172 191
+ 590 1
= 2174 761
imp 2175 89
all 2176
imp 2177 89
+ 894 112
= 2179 1035
v n16
= 169 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 286
all 2186
all 2187
s 1148
* 2189 5
s 2190
= 902 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 435
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
imp 2204 89
imp 2188 2205
imp 2206 89
imp 2207 89
imp 247 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
= 633 1122
imp 2217 89
all 2218
imp 2219 89
+ 1127 127
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 1118 2229
imp 2230 89
imp 2231 89
imp 247 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 1618
imp 2241 89
imp 2242 89
imp 2216 2243
imp 2244 89
imp 2245 89
imp 2180 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2178 2260
imp 2261 89
imp 2173 2262
imp 2263 89
imp 2264 89
all 2265
+ 1043 1
= 2267 17
imp 2268 89
all 2269
imp 2270 89
imp 2271 191
= 25 794
imp 2273 89
all 2274
imp 2275 89
= 1033 1156
v n17
= 169 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 286
all 2283
all 2284
s 1111
* 2286 5
s 2287
= 902 2288
imp 2289 89
all 2290
imp 2291 89
* 1 2288
+ 2293 435
= 17 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2301 89
imp 2285 2302
imp 2303 89
imp 2304 89
imp 247 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 1735
imp 2314 89
imp 2315 89
imp 2277 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2276 2330
imp 2331 89
imp 2272 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
spec 2041 583 2165
spec 2337 435 2338
* 127 112
= 2340 17
* 435 127
= 2342 1
* 5 127
* 2344 1
= 1097 905
imp 2346 89
all 2347
imp 2348 89
+ 910 590
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
imp 2357 89
imp 901 2358
imp 2359 89
imp 2360 89
imp 247 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
+ 583 435
= 2370 590
= 2267 761
imp 2372 89
all 2373
imp 2374 89
imp 2375 1461
+ 761 1
= 2377 794
imp 2378 89
all 2379
imp 2380 89
+ 1035 112
= 2382 1156
= 633 2191
imp 2384 89
all 2385
imp 2386 89
+ 2196 127
= 17 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
imp 2395 89
imp 2188 2396
imp 2397 89
imp 2398 89
imp 247 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 1544
imp 2408 89
imp 2409 89
imp 2313 2410
imp 2411 89
imp 2412 89
imp 2383 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2381 2427
imp 2428 89
imp 2376 2429
imp 2430 89
+ 590 583
= 2432 761
+ 844 1
= 2434 1478
imp 2435 89
all 2436
imp 2437 89
+ 1483 583
= 17 2439
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 1475 2447
imp 2448 89
imp 2449 89
imp 247 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 736 1045
imp 2459 89
all 2460
imp 2461 89
+ 1050 112
= 17 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2462 2468
imp 2469 89
imp 2470 89
imp 1042 2471
imp 2472 89
imp 2473 89
imp 247 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
* 70 5
= 2483 112
imp 2482 2484
imp 1796 2485
imp 2458 2486
imp 2433 2487
imp 2431 2488
+ 1511 1
= 2490 794
imp 2491 89
all 2492
imp 2493 89
= 17 0
imp 2494 2495
+ 794 1
= 2497 894
imp 2498 89
all 2499
imp 2500 89
+ 1156 112
= 2502 1119
v n18
= 169 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 286
all 2509
all 2510
s 2181
* 2512 5
s 2513
= 902 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 435
= 17 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
imp 2511 2528
imp 2529 89
imp 2530 89
imp 247 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
= 633 2288
imp 2540 89
all 2541
imp 2542 89
+ 2293 127
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
imp 2285 2552
imp 2553 89
imp 2554 89
imp 247 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
* 59 583
= 2564 17
imp 2565 89
imp 999 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2571 89
imp 2539 2572
imp 2573 89
imp 2574 89
imp 2503 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2501 2589
imp 2590 89
imp 2496 2591
imp 2592 89
+ 761 590
= 2594 794
= 1097 1159
imp 2596 89
all 2597
imp 2598 89
+ 1164 590
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 1155 2608
imp 2609 89
imp 2610 89
imp 247 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 633 1478
imp 2620 89
all 2621
imp 2622 89
+ 1483 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 1475 2632
imp 2633 89
imp 2634 89
imp 247 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 736 1513
imp 2644 89
all 2645
imp 2646 89
+ 1518 112
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 1510 2656
imp 2657 89
imp 2658 89
imp 247 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
* 59 17
= 2668 127
imp 2667 2669
imp 2643 2670
imp 2619 2671
imp 2595 2672
imp 2593 2673
all 2674
+ 1476 1
= 2676 894
imp 2677 89
all 2678
imp 2679 89
= 112 0
imp 2680 2681
+ 894 1
= 2683 1035
imp 2684 89
all 2685
imp 2686 89
+ 1119 112
= 2688 1148
v n19
= 169 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 286
all 2695
all 2696
s 2278
* 2698 5
s 2699
= 902 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 435
= 17 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
imp 2713 89
imp 2697 2714
imp 2715 89
imp 2716 89
imp 247 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
= 633 2514
imp 2726 89
all 2727
imp 2728 89
+ 2519 127
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2729 2735
imp 2736 89
imp 2737 89
imp 2511 2738
imp 2739 89
imp 2740 89
imp 247 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
* 59 590
= 2750 17
imp 2751 89
imp 999 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 2725 2758
imp 2759 89
imp 2760 89
imp 2689 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2687 2775
imp 2776 89
imp 2682 2777
imp 2778 89
+ 794 761
= 2780 894
= 736 1478
imp 2782 89
all 2783
imp 2784 89
+ 1483 112
= 17 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 89
imp 1475 2794
imp 2795 89
imp 2796 89
imp 247 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
* 59 112
= 2806 17
imp 2805 2807
imp 1184 2808
imp 1147 2809
imp 2781 2810
imp 2779 2811
all 2812
all 2813
+ 1157 1
= 2815 1035
imp 2816 89
all 2817
imp 2818 89
imp 2819 1102
+ 1035 1
= 2821 1156
imp 2822 89
all 2823
imp 2824 89
+ 1148 112
= 2826 1111
v n20
= 169 2828
imp 2829 89
all 2830
imp 2831 89
imp 2832 286
all 2833
all 2834
s 2504
* 2836 5
s 2837
= 902 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 435
= 17 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
imp 2851 89
imp 2835 2852
imp 2853 89
imp 2854 89
imp 247 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
= 633 2700
imp 2864 89
all 2865
imp 2866 89
+ 2705 127
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 89
imp 2697 2876
imp 2877 89
imp 2878 89
imp 247 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 1190
imp 2888 89
imp 2889 89
imp 2863 2890
imp 2891 89
imp 2892 89
imp 2827 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2825 2907
imp 2908 89
imp 2820 2909
imp 2910 89
imp 2240 1443
imp 2216 2912
imp 2180 2913
imp 2911 2914
all 2915
all 2916
all 2917
+ 1120 1
= 2919 1156
imp 2920 89
all 2921
imp 2922 89
imp 2923 1102
+ 1156 1
= 2925 1119
imp 2926 89
all 2927
imp 2928 89
+ 1111 112
= 2930 2181
v n21
= 169 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 286
all 2937
all 2938
s 2690
* 2940 5
s 2941
= 902 2942
imp 2943 89
all 2944
imp 2945 89
* 1 2942
+ 2947 435
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
imp 2955 89
imp 2939 2956
imp 2957 89
imp 2958 89
imp 247 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 633 2838
imp 2968 89
all 2969
imp 2970 89
+ 2843 127
= 17 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2971 2977
imp 2978 89
imp 2979 89
imp 2835 2980
imp 2981 89
imp 2982 89
imp 247 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 1190
imp 2992 89
imp 2993 89
imp 2967 2994
imp 2995 89
imp 2996 89
imp 2931 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2929 3011
imp 3012 89
imp 2924 3013
imp 3014 89
imp 2407 1443
imp 2313 3016
imp 2383 3017
imp 3015 3018
all 3019
all 3020
all 3021
all 3022
+ 2189 1
= 3024 583
imp 3025 89
all 3026
imp 3027 89
imp 3028 1102
= 1104 1148
imp 3030 89
all 3031
imp 3032 89
= 1109 2278
v n22
= 169 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 286
all 3040
all 3041
s 2828
* 3043 5
s 3044
= 902 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 435
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 3058 89
imp 3042 3059
imp 3060 89
imp 3061 89
imp 247 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 1193
imp 3071 89
imp 3072 89
imp 3034 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3033 3087
imp 3088 89
imp 3029 3089
imp 3090 89
= 1033 1119
imp 2539 1444
imp 3092 3093
imp 3091 3094
all 3095
all 3096
all 3097
all 3098
all 3099
spec 1453 590 2165
spec 3100 583 3101
spec 3023 1 3102
spec 2918 435 3103
spec 2814 17 3104
spec 2675 5 3105
spec 2489 127 3106
mp 2264 3107 2165
imp 2178 2371
= 2377 590
imp 3110 89
all 3111
imp 3112 89
= 435 0
imp 3113 3114
imp 3115 89
imp 3109 3116
mp 3109 2165 2165
intro 3118
intro 3119
mp 3117 2165 3120
intro 3121
dne 3122
mp 2178 3123 2165
mp 2371 3108 3124
mp 1796 3125 2165
mp 1820 3126 2165
mp 2369 3127 2165
* 435 1
* 17 435
* 3130 5
= 3129 3131
= 1 127
imp 2494 191
imp 2563 1618
imp 3135 89
imp 3136 89
imp 2539 3137
imp 3138 89
imp 3139 89
imp 2503 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 2501 3154
imp 3155 89
imp 3134 3156
imp 3157 89
= 435 59
imp 3159 89
imp 3158 3160
imp 3161 89
imp 3162 89
imp 2643 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2680 191
imp 2749 1618
imp 3173 89
imp 3174 89
imp 2725 3175
imp 3176 89
imp 3177 89
imp 2689 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2687 3192
imp 3193 89
imp 3172 3194
imp 3195 89
= 583 59
imp 3197 89
imp 3196 3198
imp 3199 89
imp 3200 89
imp 1184 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 2375 191
imp 2407 1618
imp 3211 89
imp 3212 89
imp 2313 3213
imp 3214 89
imp 3215 89
imp 2383 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 2381 3230
imp 3231 89
imp 3210 3232
imp 3233 89
= 127 70
imp 3234 3235
imp 1796 3236
imp 3209 3237
imp 2819 191
imp 2887 1618
imp 3240 89
imp 3241 89
imp 2863 3242
imp 3243 89
imp 3244 89
imp 2827 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 2825 3259
imp 3260 89
imp 3239 3261
imp 3262 89
= 590 59
imp 3264 89
imp 3263 3265
imp 3266 89
imp 3267 89
imp 2240 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3158 3159
imp 2643 3277
imp 3276 3278
all 3279
imp 2923 191
imp 2991 1618
imp 3282 89
imp 3283 89
imp 2967 3284
imp 3285 89
imp 3286 89
imp 2931 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 2929 3301
imp 3302 89
imp 3281 3303
imp 3304 89
imp 3305 2069
imp 3306 89
imp 3307 89
imp 2407 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3196 2130
imp 1184 3317
imp 3316 3318
all 3319
all 3320
imp 3028 191
imp 3070 2046
imp 3323 89
imp 3324 89
imp 3034 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3033 3339
imp 3340 89
imp 3322 3341
imp 3342 89
imp 3343 2069
imp 3344 89
imp 3345 89
imp 1094 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 2815 127
imp 3355 89
all 3356
imp 3357 89
imp 3358 191
= 128 1156
imp 3360 89
all 3361
imp 3362 89
= 1467 1111
imp 2863 2108
imp 3365 89
imp 3366 89
imp 3364 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3363 3381
imp 3382 89
imp 3359 3383
imp 3384 89
imp 3385 2130
imp 2104 3386
imp 3354 3387
all 3388
all 3389
all 3390
spec 2137 590 2165
spec 3391 583 3392
spec 3321 112 3393
spec 3280 5 3394
spec 3238 1 3395
mp 3171 3396 2165
mp 1820 3397 2165
mp 2264 3398 2165
refl 112
law 3400
subst 3133 112 59 3399 3401
* 435 69
= 3403 1
* 1 2344
= 1 3131
= 3131 1
* 1 127
* 5 3408
* 5 435
* 17 3410
= 3411 1
* 64 127
* 5 17
* 3414 1
* 5 70
= 3415 3416
spec 86 1 2165
spec 85 5 3418
spec 3417 127 3419
* 69 435
* 1 435
= 3421 3422
* 1 17
= 70 3424
spec 66 5 2165
spec 3425 1 3426
refl 1095
law 3428
subst 3423 59 64 3427 3429
= 1 3421
* 148 1
* 112 59
= 3432 3433
all 3434
spec 86 5 2165
spec 3435 1 3436
spec 84 127 3437
subst 3431 1095 3409 3438 3429
subst 3412 1095 3413 3430 3439
subst 3412 3413 3405 3420 3440
* 127 1
* 5 3442
* 435 5
* 17 3444
= 3445 70
= 3129 3422
spec 66 127 2165
spec 3447 1 3448
refl 3443
law 3450
subst 3446 3442 3408 3449 3451
* 3130 1
* 17 3129
= 3453 3454
spec 3435 127 3436
spec 3455 1 3456
subst 3407 3443 3409 3452 3457
subst 3407 3409 3405 3441 3458
refl 2345
law 3460
subst 3406 2345 3405 3459 3461
* 127 64
* 435 3414
= 3464 1
* 127 5
* 1 3466
* 435 17
* 5 3468
= 3469 59
spec 3447 5 3448
refl 3467
law 3472
subst 3470 3466 2344 3471 3473
* 3408 5
* 3410 1
* 5 3129
= 3476 3477
spec 85 127 3418
spec 3478 5 3479
* 3442 5
* 3444 17
= 3482 3424
refl 3481
law 3484
subst 3483 3442 3408 3449 3485
= 1 3482
* 3444 1
* 435 59
= 3488 3489
* 583 5
* 3491 1
* 583 59
= 3492 3493
all 3494
spec 86 127 2165
spec 3495 1 3496
spec 3490 5 3497
subst 3487 3481 3463 3498 3485
subst 3465 3481 3475 3486 3499
subst 3465 3475 3467 3480 3500
subst 3465 3467 3405 3474 3501
= 3403 3129
* 127 59
refl 3504
law 3505
subst 3503 59 64 3427 3506
subst 3404 3463 3405 3502 3507
subst 3404 3405 2345 3462 3508
subst 3132 59 112 3402 3509
subst 2343 2345 17 3128 3510
mp 2341 2165 3511
intro 3512
gen 3513
mp 2266 2339 3514
intro 3515
dne 3516
mp 2167 2165 3517
intro 3518
gen 3519
mp 2164 2166 3520
intro 3521
dne 3522
intro 3523
intro 3524
intro 3525
intro 3526
intro 3527
gen 3528
gen 3529
gen 3530
gen 3531
gen 3532
gen 3533
intro 3534
= 112 69
= 127 419
= 435 1
= 64 2340
= 1 17
= 2434 905
imp 3541 89
all 3542
imp 3543 89
+ 910 583
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 901 3553
imp 3554 89
imp 3555 89
imp 247 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
= 17 1
imp 2482 3565
imp 1070 3566
imp 2667 104
imp 1538 3568
all 3569
spec 1441 435 2165
spec 3570 5 3571
spec 3567 112 3572
mp 1094 3573 2165
mp 3564 3574 2165
refl 5
law 3576
subst 3540 5 112 3575 3577
= 3442 2340
= 1 5
imp 1101 2495
imp 1184 2569
imp 3582 89
imp 3583 89
imp 1147 3584
imp 3585 89
imp 3586 89
imp 1110 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 1108 3601
imp 3602 89
imp 3581 3603
imp 3604 89
imp 2172 1461
imp 2240 1544
imp 3607 89
imp 3608 89
imp 2216 3609
imp 3610 89
imp 3611 89
imp 2180 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 2178 3626
imp 3627 89
imp 3606 3628
imp 3629 89
imp 2264 104
imp 3630 3631
imp 3234 104
imp 2431 3633
all 3634
= 2490 112
imp 3636 89
all 3637
imp 3638 89
imp 3639 1461
= 113 894
imp 3641 89
all 3642
imp 3643 89
= 1771 1119
imp 2539 1823
imp 3646 89
imp 3647 89
imp 3645 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3644 3662
imp 3663 89
imp 3640 3664
imp 3665 89
imp 3639 191
imp 2539 1848
imp 3668 89
imp 3669 89
imp 3645 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3644 3684
imp 3685 89
imp 3667 3686
imp 3687 89
imp 3688 104
imp 3666 3689
all 3690
all 3691
spec 1874 583 2165
spec 3692 435 3693
spec 3635 1 3694
spec 3632 17 3695
mp 2067 3696 2165
mp 3605 3697 2165
refl 1
law 3699
subst 3580 1 17 3698 3700
refl 419
law 3702
subst 3579 17 1 3701 3703
subst 3539 112 5 3578 3704
subst 3538 59 419 3705 2165
intro 3706
mp 2068 2165 2165
intro 3708
intro 3709
mp 2070 2165 3710
intro 3711
dne 3712
mp 2068 3707 3713
intro 3714
mp 2067 2165 2165
intro 3716
intro 3717
mp 2070 2165 3718
intro 3719
dne 3720
mp 2067 3715 3721
intro 3722
mp 2071 2165 2165
intro 3724
intro 3725
mp 2073 2165 3726
intro 3727
dne 3728
mp 2071 3723 3729
intro 3730
mp 1094 2165 2165
intro 3732
intro 3733
mp 2073 2165 3734
intro 3735
dne 3736
mp 1094 3731 3737
intro 3738
mp 2074 3739 2165
mp 3537 2165 3740
intro 3741
gen 3742
mp 2076 2165 3743
intro 3744
dne 3745
mp 3536 2165 3746
intro 3747
gen 3748
mp 2079 2165 3749
intro 3750
dne 3751
intro 3752
intro 3753
intro 3754
gen 3755
gen 3756
gen 3757
gen 3758
gen 3759
mp 2138 3535 3760
intro 3761
s 369
+ 3763 1
= 3764 17
imp 3765 89
all 3766
imp 3767 89
imp 3768 191
= 25 369
imp 3770 89
all 3771
imp 3772 89
= 1033 844
= 902 1923
imp 3775 89
all 3776
imp 3777 89
+ 1928 435
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 1920 3787
imp 3788 89
imp 3789 89
imp 247 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 1735
imp 3799 89
imp 3800 89
imp 3774 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3773 3815
imp 3816 89
imp 3769 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
all 3822
imp 2041 3823
all 3824
imp 311 191
= 25 0
imp 3827 89
all 3828
imp 3829 89
= 1033 0
= 902 234
imp 3832 89
all 3833
imp 3834 89
+ 239 435
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 89
imp 289 3844
imp 3845 89
imp 3846 89
imp 247 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 1735
imp 3856 89
imp 3857 89
imp 3831 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3830 3872
imp 3873 89
imp 3826 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
all 3879
ind 2041
imp 315 890
imp 216 89
all 3883
imp 3884 89
= 892 0
imp 3855 1008
imp 3887 89
imp 3888 89
imp 3886 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3885 3903
imp 3904 89
imp 3882 3905
imp 3906 89
spec 3877 0 2165
imp 315 3907
spec 1031 0 2165
spec 3909 1 3910
= 0 1
imp 3912 89
imp 3913 315
imp 97 3914
spec 210 0 2165
spec 3915 1 3916
spec 97 1 2165
mp 97 3917 3918
refl 0
law 3920
subst 191 0 1 2165 3921
mp 191 2165 3922
intro 3923
mp 3913 3919 3924
mp 315 3911 3925
mp 3907 3908 3926
intro 3927
mp 3879 2165 3928
intro 3929
imp 315 1231
imp 3855 1880
imp 3932 89
imp 3933 89
imp 3886 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3885 3948
imp 3949 89
imp 3931 3950
imp 3951 89
spec 3877 51 2165
subst 3580 1 0 2165 3700
spec 1312 0 2165
subst 3952 0 1 3954 3955
mp 3952 3953 3956
intro 3957
mp 3879 2165 3958
intro 3959
mp 192 3930 3960
intro 3961
dne 3962
gen 3963
mp 3880 3881 3964
spec 198 1 2165
mp 192 3966 2165
= 1973 112
imp 3968 89
all 3969
imp 3970 89
imp 3971 191
= 113 632
imp 3973 89
all 3974
imp 3975 89
= 1771 938
imp 2007 1848
imp 3978 89
imp 3979 89
imp 3977 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3976 3994
imp 3995 89
imp 3972 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
= 633 17
imp 4002 89
all 4003
imp 4004 89
imp 4005 191
= 25 127
imp 4007 89
all 4008
imp 4009 89
= 1033 590
imp 1796 1735
imp 4012 89
imp 4013 89
imp 4011 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4010 4028
imp 4029 89
imp 4006 4030
imp 4031 89
imp 4032 89
all 4033
= 902 17
imp 4035 89
all 4036
imp 4037 89
imp 4038 191
= 25 435
imp 4040 89
all 4041
imp 4042 89
= 1033 761
imp 1503 1735
imp 4045 89
imp 4046 89
imp 4044 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4043 4061
imp 4062 89
imp 4039 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
spec 4068 1 2165
= 1644 127
imp 4070 89
all 4071
imp 4072 89
imp 4073 191
= 128 634
imp 4075 89
all 4076
imp 4077 89
= 1467 903
imp 1685 2108
imp 4080 89
imp 4081 89
imp 4079 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4078 4096
imp 4097 89
imp 4074 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
= 902 369
imp 4104 89
all 4105
imp 4106 89
imp 4107 191
= 736 435
imp 4109 89
all 4110
imp 4111 89
= 1912 761
imp 1503 1951
imp 4114 89
imp 4115 89
imp 4113 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4112 4130
imp 4131 89
imp 4108 4132
imp 4133 89
imp 4134 89
all 4135
= 2434 17
imp 4137 89
all 4138
imp 4139 89
imp 4140 191
= 25 583
imp 4142 89
all 4143
imp 4144 89
= 1033 794
= 902 1159
imp 4147 89
all 4148
imp 4149 89
+ 1164 435
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 4158 89
imp 1155 4159
imp 4160 89
imp 4161 89
imp 247 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 1735
imp 4171 89
imp 4172 89
imp 4146 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4145 4187
imp 4188 89
imp 4141 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
spec 4194 6 2165
s 844
+ 4196 1
= 4197 435
imp 4198 89
all 4199
imp 4200 89
imp 4201 191
+ 435 1
= 4203 844
imp 4204 89
all 4205
imp 4206 89
+ 761 112
= 4208 1043
= 169 2189
imp 4210 89
all 4211
imp 4212 89
imp 4213 286
all 4214
all 4215
s 1157
* 4217 5
s 4218
= 902 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 435
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 89
imp 4216 4233
imp 4234 89
imp 4235 89
imp 247 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 2643 1618
imp 4245 89
imp 4246 89
imp 4244 4247
imp 4248 89
imp 4249 89
imp 4209 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4207 4264
imp 4265 89
imp 4202 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4073 216
imp 1538 1692
imp 4273 89
imp 4274 89
imp 1685 4275
imp 4276 89
imp 4277 89
imp 4079 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4078 4292
imp 4293 89
imp 4272 4294
imp 4295 89
spec 4269 8 2165
= 4197 5
imp 4298 89
all 4299
imp 4300 89
= 18 0
imp 4301 4302
= 8 844
imp 4304 89
all 4305
imp 4306 89
= 892 1043
* 59 2370
= 4309 17
imp 4310 89
imp 999 4311
imp 4312 89
imp 4313 89
imp 965 4314
imp 4315 89
imp 4316 89
imp 4244 4317
imp 4318 89
imp 4319 89
imp 4308 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4307 4334
imp 4335 89
imp 4303 4336
imp 4337 89
subst 3133 112 168 2165 3401
= 902 112
imp 4340 89
all 4341
imp 4342 89
imp 4343 1461
= 113 435
imp 4345 89
all 4346
imp 4347 89
= 1771 761
imp 1503 1823
imp 4350 89
imp 4351 89
imp 4349 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4348 4366
imp 4367 89
imp 4344 4368
imp 4369 89
= 2434 127
imp 4371 89
all 4372
imp 4373 89
imp 4374 2495
= 128 583
imp 4376 89
all 4377
imp 4378 89
= 1467 794
imp 1538 2569
imp 4381 89
imp 4382 89
imp 4170 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4379 4400
imp 4401 89
imp 4375 4402
imp 4403 89
= 2434 632
imp 4405 89
all 4406
imp 4407 89
imp 4408 191
= 633 583
imp 4410 89
all 4411
imp 4412 89
= 1578 794
imp 4170 1621
imp 4415 89
imp 4416 89
imp 4414 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4413 4431
imp 4432 89
imp 4409 4433
imp 4434 89
= 4197 632
imp 4436 89
all 4437
imp 4438 89
imp 4439 3827
= 633 844
imp 4441 89
all 4442
imp 4443 89
= 1578 1043
+ 583 127
* 59 4446
= 4447 17
imp 4448 89
imp 999 4449
imp 4450 89
imp 4451 89
imp 1614 4452
imp 4453 89
imp 4454 89
imp 4244 4455
imp 4456 89
imp 4457 89
imp 4445 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4444 4472
imp 4473 89
imp 4440 4474
imp 4475 89
imp 4435 4476
imp 4404 4477
= 1097 435
imp 4479 89
all 4480
imp 4481 89
imp 4482 1461
= 4203 590
imp 4484 89
all 4485
imp 4486 89
= 4208 894
imp 2643 1544
imp 4489 89
imp 4490 89
imp 1147 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4487 4508
imp 4509 89
imp 4483 4510
imp 4511 89
= 1097 634
imp 4513 89
all 4514
imp 4515 89
imp 4516 191
= 902 590
imp 4518 89
all 4519
imp 4520 89
+ 903 112
= 4522 894
= 633 1660
imp 4524 89
all 4525
imp 4526 89
+ 1665 127
= 17 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 89
imp 1657 4536
imp 4537 89
imp 4538 89
imp 247 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 1618
imp 4548 89
imp 4549 89
imp 1147 4550
imp 4551 89
imp 4552 89
imp 4523 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4521 4567
imp 4568 89
imp 4517 4569
imp 4570 89
s 938
+ 4572 1
= 4573 634
imp 4574 89
all 4575
imp 4576 89
imp 4577 216
= 902 938
imp 4579 89
all 4580
imp 4581 89
= 4522 1511
= 169 2286
imp 4584 89
all 4585
imp 4586 89
imp 4587 286
all 4588
all 4589
s 1120
* 4591 5
s 4592
= 902 4593
imp 4594 89
all 4595
imp 4596 89
* 1 4593
+ 4598 435
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4597 4604
imp 4605 89
imp 4606 89
imp 4590 4607
imp 4608 89
imp 4609 89
imp 247 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4547 1692
imp 4619 89
imp 4620 89
imp 4618 4621
imp 4622 89
imp 4623 89
imp 4583 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4582 4638
imp 4639 89
imp 4578 4640
imp 4641 89
imp 4571 4642
imp 4512 4643
all 4644
= 2168 112
imp 4646 89
all 4647
imp 4648 89
imp 4649 1461
= 113 761
imp 4651 89
all 4652
imp 4653 89
= 1771 1035
imp 2216 1823
imp 4656 89
imp 4657 89
imp 4655 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4654 4672
imp 4673 89
imp 4650 4674
imp 4675 89
= 2168 369
imp 4677 89
all 4678
imp 4679 89
imp 4680 191
= 736 761
imp 4682 89
all 4683
imp 4684 89
= 1912 1035
imp 2216 1951
imp 4687 89
imp 4688 89
imp 4686 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4685 4703
imp 4704 89
imp 4681 4705
imp 4706 89
s 903
+ 4708 1
= 4709 369
imp 4710 89
all 4711
imp 4712 89
imp 4713 216
= 736 903
imp 4715 89
all 4716
imp 4717 89
= 1912 1476
= 169 2512
imp 4720 89
all 4721
imp 4722 89
imp 4723 286
all 4724
all 4725
s 2189
* 4727 5
s 4728
= 902 4729
imp 4730 89
all 4731
imp 4732 89
* 1 4729
+ 4734 435
= 17 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4733 4740
imp 4741 89
imp 4742 89
imp 4726 4743
imp 4744 89
imp 4745 89
imp 247 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 2010
imp 4755 89
imp 4756 89
imp 4719 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4718 4771
imp 4772 89
imp 4714 4773
imp 4774 89
imp 4707 4775
imp 4676 4776
all 4777
all 4778
spec 2036 127 2165
spec 4779 17 4780
spec 4645 5 4781
spec 4478 1 4782
mp 4370 4783 2165
mp 4134 4784 2165
subst 4338 168 112 4339 4785
mp 4296 4297 4786
intro 4787
mp 4271 2165 4788
intro 4789
gen 4790
mp 4136 4195 4791
intro 4792
dne 4793
mp 4103 2165 4794
intro 4795
gen 4796
mp 4034 4069 4797
intro 4798
dne 4799
mp 4001 2165 4800
intro 4801
gen 4802
mp 196 3967 4803
intro 4804
dne 4805
mp 3822 2165 4806
intro 4807
+ 270 1
= 4809 5
imp 4810 89
all 4811
imp 4812 89
imp 4813 1231
= 8 168
imp 4815 89
all 4816
imp 4817 89
= 892 634
= 169 1511
imp 4820 89
all 4821
imp 4822 89
imp 4823 286
all 4824
all 4825
* 4708 5
s 4827
= 902 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 435
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
imp 4841 89
imp 4826 4842
imp 4843 89
imp 4844 89
imp 247 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 1880
imp 4854 89
imp 4855 89
imp 4819 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4818 4870
imp 4871 89
imp 4814 4872
imp 4873 89
spec 3820 51 2165
= 3764 5
imp 4876 89
all 4877
imp 4878 89
imp 4879 1231
= 8 369
imp 4881 89
all 4882
imp 4883 89
= 892 844
imp 3798 1880
imp 4886 89
imp 4887 89
imp 4885 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4884 4902
imp 4903 89
imp 4880 4904
imp 4905 89
spec 1312 6 2165
subst 4906 0 1 3954 4907
mp 4874 4875 4908
intro 4909
mp 3822 2165 4910
intro 4911
mp 192 4808 4912
intro 4913
dne 4914
gen 4915
intro 4916
gen 4917
mp 3825 3965 4918
mp 2042 3762 4919
intro 4920
imp 1765 89
= 112 17
imp 4923 89
= 17 112
imp 4925 89
= 112 1
imp 4927 89
= 633 5
imp 4929 89
all 4930
imp 4931 89
imp 4928 4932
imp 706 4933
spec 210 17 2165
spec 4934 112 4935
= 902 5
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
= 8 435
imp 4942 89
all 4943
imp 4944 89
imp 4941 4945
spec 1316 112 2165
spec 4946 17 4947
mp 4922 4948 2165
mp 1770 4936 4949
= 1 112
refl 17
law 4952
subst 4951 17 112 2165 4953
mp 4923 2165 4954
intro 4955
mp 4926 4950 4956
imp 1648 4302
imp 1614 4314
imp 4959 89
imp 4960 89
imp 1685 4961
imp 4962 89
imp 4963 89
imp 1650 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 638 4978
imp 4979 89
imp 4958 4980
imp 4981 89
imp 1572 1461
imp 1614 1544
imp 4984 89
imp 4985 89
imp 1503 4986
imp 4987 89
imp 4988 89
imp 1579 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 1577 5003
imp 5004 89
imp 4983 5005
imp 5006 89
imp 1460 2495
imp 1503 4383
imp 5009 89
imp 5010 89
imp 1468 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 1466 5025
imp 5026 89
imp 5008 5027
imp 5028 89
+ 632 5
= 5030 435
= 2434 435
imp 5032 89
all 5033
imp 5034 89
imp 5035 2681
= 4203 583
imp 5037 89
all 5038
imp 5039 89
= 4208 794
imp 2643 2755
imp 5042 89
imp 5043 89
imp 4170 5044
imp 5045 89
imp 5046 89
imp 5041 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5040 5061
imp 5062 89
imp 5036 5063
imp 5064 89
= 2434 634
imp 5066 89
all 5067
imp 5068 89
imp 5069 191
= 902 583
imp 5071 89
all 5072
imp 5073 89
= 4522 794
imp 4170 4550
imp 5076 89
imp 5077 89
imp 5075 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5074 5092
imp 5093 89
imp 5070 5094
imp 5095 89
= 4197 634
imp 5097 89
all 5098
imp 5099 89
= 113 0
imp 5100 5101
= 902 844
imp 5103 89
all 5104
imp 5105 89
= 4522 1043
+ 590 127
* 59 5108
= 5109 17
imp 5110 89
imp 999 5111
imp 5112 89
imp 5113 89
imp 4547 5114
imp 5115 89
imp 5116 89
imp 4244 5117
imp 5118 89
imp 5119 89
imp 5107 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5106 5134
imp 5135 89
imp 5102 5136
imp 5137 89
imp 5096 5138
imp 5065 5139
imp 5031 5140
+ 634 17
= 5142 583
imp 1101 1461
imp 1184 1544
imp 5145 89
imp 5146 89
imp 1147 5147
imp 5148 89
imp 5149 89
imp 1110 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 1108 5164
imp 5165 89
imp 5144 5166
imp 5167 89
= 1097 844
imp 5169 89
all 5170
imp 5171 89
imp 5172 191
= 2434 590
imp 5174 89
all 5175
imp 5176 89
+ 1043 112
= 5178 894
= 633 4219
imp 5180 89
all 5181
imp 5182 89
+ 4224 127
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 4216 5192
imp 5193 89
imp 5194 89
imp 247 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 1618
imp 5204 89
imp 5205 89
imp 1147 5206
imp 5207 89
imp 5208 89
imp 5179 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5177 5223
imp 5224 89
imp 5173 5225
imp 5226 89
= 4573 844
imp 5228 89
all 5229
imp 5230 89
imp 5231 216
= 2434 938
imp 5233 89
all 5234
imp 5235 89
= 5178 1511
imp 5203 1692
imp 5238 89
imp 5239 89
imp 4618 5240
imp 5241 89
imp 5242 89
imp 5237 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5236 5257
imp 5258 89
imp 5232 5259
imp 5260 89
imp 5227 5261
imp 5168 5262
imp 5143 5263
all 5264
+ 844 17
= 5266 590
= 2168 938
imp 5268 89
all 5269
imp 5270 89
imp 5271 191
= 1097 761
imp 5273 89
all 5274
imp 5275 89
+ 1511 112
= 5277 1035
= 633 4593
imp 5279 89
all 5280
imp 5281 89
+ 4598 127
= 17 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5282 5288
imp 5289 89
imp 5290 89
imp 4590 5291
imp 5292 89
imp 5293 89
imp 247 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 1618
imp 5303 89
imp 5304 89
imp 2216 5305
imp 5306 89
imp 5307 89
imp 5278 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5276 5322
imp 5323 89
imp 5272 5324
imp 5325 89
= 4709 938
imp 5327 89
all 5328
imp 5329 89
imp 5330 216
= 1097 903
imp 5332 89
all 5333
imp 5334 89
= 5277 1476
imp 5302 1692
imp 5337 89
imp 5338 89
imp 4754 5339
imp 5340 89
imp 5341 89
imp 5336 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5335 5356
imp 5357 89
imp 5331 5358
imp 5359 89
imp 5326 5360
imp 3630 5361
imp 5267 5362
all 5363
all 5364
= 1455 761
= 2267 127
imp 5367 89
all 5368
imp 5369 89
imp 5370 1461
= 128 794
imp 5372 89
all 5373
imp 5374 89
= 1467 1156
imp 2313 1547
imp 5377 89
imp 5378 89
imp 5376 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5375 5393
imp 5394 89
imp 5371 5395
imp 5396 89
= 2267 632
imp 5398 89
all 5399
imp 5400 89
imp 5401 191
= 633 794
imp 5403 89
all 5404
imp 5405 89
= 1578 1156
imp 2313 1621
imp 5408 89
imp 5409 89
imp 5407 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5406 5424
imp 5425 89
imp 5402 5426
imp 5427 89
+ 1921 1
= 5429 632
imp 5430 89
all 5431
imp 5432 89
imp 5433 216
= 633 1043
imp 5435 89
all 5436
imp 5437 89
= 1578 1157
= 169 2698
imp 5440 89
all 5441
imp 5442 89
imp 5443 286
all 5444
all 5445
s 2286
* 5447 5
s 5448
= 902 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 435
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
imp 5462 89
imp 5446 5463
imp 5464 89
imp 5465 89
imp 247 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 1695
imp 5475 89
imp 5476 89
imp 5439 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5438 5491
imp 5492 89
imp 5434 5493
imp 5494 89
imp 5428 5495
imp 5397 5496
imp 5366 5497
all 5498
all 5499
all 5500
spec 1723 127 2165
spec 5501 112 5502
spec 5365 1 5503
spec 5265 17 5504
spec 5141 5 5505
mp 1908 5506 2165
mp 5029 5507 2165
mp 5007 5508 2165
mp 4982 2165 5509
intro 5510
gen 5511
mp 1910 4957 5512
intro 5513
dne 5514
mp 2031 2165 5515
intro 5516
imp 1648 191
imp 1685 1621
imp 5519 89
imp 5520 89
imp 1650 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 638 5535
imp 5536 89
imp 5518 5537
imp 5538 89
= 1 18
= 13 51
= 736 112
imp 5542 89
all 5543
imp 5544 89
imp 5545 1231
= 113 112
imp 5547 89
all 5548
imp 5549 89
= 1771 583
imp 1820 1288
imp 5552 89
imp 5553 89
imp 1070 5554
imp 5555 89
imp 5556 89
imp 5551 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5550 5571
imp 5572 89
imp 5546 5573
imp 5574 89
imp 5545 1461
imp 1070 1823
imp 5577 89
imp 5578 89
imp 5551 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5550 5593
imp 5594 89
imp 5576 5595
imp 5596 89
= 633 127
imp 5598 89
all 5599
imp 5600 89
imp 5601 2495
= 128 127
imp 5603 89
all 5604
imp 5605 89
= 1467 590
imp 1796 4383
imp 5608 89
imp 5609 89
imp 5607 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5606 5624
imp 5625 89
imp 5602 5626
imp 5627 89
imp 5601 191
imp 1796 2108
imp 5630 89
imp 5631 89
imp 5607 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5606 5646
imp 5647 89
imp 5629 5648
imp 5649 89
imp 5650 3565
imp 5628 5651
= 902 435
imp 5653 89
all 5654
imp 5655 89
imp 5656 1461
= 4203 435
imp 5658 89
all 5659
imp 5660 89
= 4208 761
imp 1503 4491
imp 5663 89
imp 5664 89
imp 5662 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5661 5679
imp 5680 89
imp 5657 5681
imp 5682 89
imp 5656 191
imp 1503 4247
imp 5685 89
imp 5686 89
imp 5662 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5661 5701
imp 5702 89
imp 5684 5703
imp 5704 89
imp 5705 104
imp 5683 5706
all 5707
= 2434 112
imp 5709 89
all 5710
imp 5711 89
imp 5712 1461
= 113 583
imp 5714 89
all 5715
imp 5716 89
= 1771 794
imp 4170 1823
imp 5719 89
imp 5720 89
imp 5718 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5717 5735
imp 5736 89
imp 5713 5737
imp 5738 89
imp 5712 191
imp 4170 1848
imp 5741 89
imp 5742 89
imp 5718 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5717 5757
imp 5758 89
imp 5740 5759
imp 5760 89
imp 5761 104
imp 5739 5762
all 5763
all 5764
spec 1874 17 2165
spec 5765 17 5766
spec 5708 5 5767
spec 5652 51 5768
= 7 127
imp 5770 89
all 5771
imp 5772 89
imp 5773 2495
= 1467 127
imp 1258 4383
imp 5776 89
imp 5777 89
imp 5775 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 706 5792
imp 5793 89
imp 5774 5794
imp 5795 89
subst 5796 112 17 2165 2165
mp 5597 5769 5797
spec 1901 17 2165
mp 5575 5798 5799
subst 3540 5 51 5800 3577
= 302 51
imp 1642 191
imp 1572 5803
imp 4191 191
imp 4140 5805
all 5806
spec 1760 112 2165
spec 5807 168 5808
spec 5804 1 5809
= 7 632
imp 5811 89
all 5812
imp 5813 89
subst 3133 112 17 2165 3401
spec 92 168 2165
subst 5814 17 112 5815 5816
mp 1906 5810 5817
mp 1972 5818 2165
subst 3580 1 0 5819 3700
add0 51
law 5821
subst 5802 0 1 5820 5822
subst 5541 51 5 5801 5823
refl 8
law 5825
subst 5540 8 51 5824 5826
imp 5814 1231
= 1578 127
imp 1614 1288
imp 5830 89
imp 5831 89
imp 1258 5832
imp 5833 89
imp 5834 89
imp 5829 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 4932 5849
imp 5850 89
imp 5828 5851
imp 5852 89
= 369 193
refl 168
law 5855
subst 5854 17 112 5815 5856
spec 1901 168 2165
subst 5853 168 369 5857 5858
subst 5539 51 8 5827 5859
mp 2031 2165 5860
intro 5861
mp 4924 5517 5862
intro 5863
dne 5864
mp 2031 2165 5865
intro 5866
= 13 0
imp 2129 191
imp 1460 5869
spec 5807 17 5808
spec 5870 5 5871
mp 1765 5872 2165
mp 1844 5873 2165
subst 3540 5 0 5874 3577
= 2 0
= 113 369
imp 5877 89
all 5878
imp 5879 89
imp 706 4940
imp 1460 5881
= 2434 5
imp 5883 89
all 5884
imp 5885 89
imp 108 5886
imp 4140 5887
all 5888
spec 125 369 2165
spec 5889 17 5890
spec 5882 168 5891
mp 1765 5892 2165
spec 102 17 2165
mp 5880 5893 5894
mp 1906 5810 5895
mp 1972 5896 2165
subst 3580 1 0 5897 3700
add0 0
law 5899
subst 5876 0 1 5898 5900
subst 5868 0 5 5875 5901
subst 5540 8 0 5902 5826
= 1644 5
imp 5904 89
all 5905
imp 5906 89
imp 5907 890
= 8 634
imp 5909 89
all 5910
imp 5911 89
= 892 903
imp 1685 1008
imp 5914 89
imp 5915 89
imp 5913 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5912 5930
imp 5931 89
imp 5908 5932
imp 5933 89
imp 5907 5934
spec 1031 369 2165
spec 5935 168 5936
= 1644 6
imp 5938 89
all 5939
imp 5940 89
imp 4940 5941
spec 175 369 2165
spec 5942 17 5943
mp 1765 5944 2165
mp 1977 5937 5945
subst 5539 0 8 5903 5946
mp 2031 2165 5947
intro 5948
mp 4922 5867 5949
intro 5950
dne 5951
intro 5952
intro 5953
gen 5954
gen 5955
gen 5956
gen 5957
mp 2037 4921 5958
intro 5959
spec 888 1 2165
= 169 17
imp 5962 89
all 5963
imp 5964 89
imp 5965 1231
= 25 17
imp 5967 89
all 5968
imp 5969 89
= 1033 435
imp 1094 1288
imp 5972 89
imp 5973 89
imp 930 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5970 5991
imp 5992 89
imp 5966 5993
imp 5994 89
* 52 51
= 5996 1
+ 5 0
= 5998 5
+ 17 0
= 6000 17
= 1283 5
imp 6002 5575
imp 1341 6003
imp 1437 6004
imp 1437 6005
imp 6001 6006
+ 112 0
= 6008 112
= 902 974
imp 6010 89
all 6011
imp 6012 89
+ 979 435
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 6021 89
imp 972 6022
imp 6023 89
imp 6024 89
imp 247 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 5601 1231
imp 1538 1288
imp 6035 89
imp 6036 89
imp 1796 6037
imp 6038 89
imp 6039 89
imp 5607 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 5606 6054
imp 6055 89
imp 6034 6056
imp 6057 89
imp 1284 6058
imp 1341 6059
imp 2104 6060
imp 6033 6061
imp 6009 6062
all 6063
+ 127 0
= 6065 127
imp 5656 1231
imp 2643 1288
imp 6068 89
imp 6069 89
imp 1503 6070
imp 6071 89
imp 6072 89
imp 5662 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 5661 6087
imp 6088 89
imp 6067 6089
imp 6090 89
imp 1284 6091
imp 1341 6092
imp 965 6093
imp 1258 6094
imp 6066 6095
all 6096
all 6097
= 2434 583
imp 6099 89
all 6100
imp 6101 89
imp 6102 1231
= 1104 583
imp 6104 89
all 6105
imp 6106 89
= 1109 794
imp 1184 1288
imp 6109 89
imp 6110 89
imp 4170 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6107 6128
imp 6129 89
imp 6103 6130
imp 6131 89
imp 1284 6132
imp 999 6133
imp 1094 6134
imp 930 6135
imp 5971 6136
all 6137
all 6138
all 6139
= 1097 590
imp 6141 89
all 6142
imp 6143 89
imp 6144 1102
= 2174 590
imp 6146 89
all 6147
imp 6148 89
= 2179 894
imp 2240 1190
imp 6151 89
imp 6152 89
imp 1147 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6149 6170
imp 6171 89
imp 6145 6172
imp 6173 89
imp 1096 6174
imp 999 6175
imp 1820 6176
imp 1070 6177
imp 5551 6178
all 6179
all 6180
all 6181
all 6182
= 2168 583
imp 6184 89
all 6185
imp 6186 89
imp 6187 1102
= 1104 761
imp 6189 89
all 6190
imp 6191 89
= 1109 1035
imp 2216 1193
imp 6194 89
imp 6195 89
imp 6193 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6192 6210
imp 6211 89
imp 6188 6212
imp 6213 89
imp 1096 6214
imp 999 6215
imp 1094 6216
imp 1796 6217
imp 4011 6218
all 6219
all 6220
all 6221
all 6222
all 6223
spec 1225 5 2165
spec 6224 5 6225
spec 6183 51 6226
spec 6140 0 6227
spec 6098 1 6228
spec 6064 1 6229
spec 6007 51 6230
add0 5
law 6232
mp 5999 6231 6233
mp 843 6234 2165
mp 843 6235 2165
mp 301 6236 2165
* 5 51
* 6238 51
= 6239 1
spec 53 1 2165
= 6239 52
refl 5996
law 6243
subst 6242 52 1 6241 6244
subst 6240 52 1 6241 6245
mp 5997 6237 6246
mp 5995 2165 6247
intro 6248
gen 6249
mp 887 5961 6250
intro 6251
dne 6252
gen 6253
mp 1902 5960 6254
intro 6255
= 127 112
imp 999 89
all 6258
spec 888 17 2165
= 435 127
= 69 193
imp 6262 89
all 6263
= 59 0
imp 6265 89
spec 198 59 2165
= 0 59
imp 315 3913
spec 189 0 2165
spec 6269 59 6270
= 302 148
imp 6272 89
all 6273
imp 6274 89
imp 315 6275
imp 564 6276
spec 322 5 2165
spec 6277 1 6278
imp 2667 315
spec 1726 583 2165
spec 6280 5 6281
mp 1820 6282 2165
mp 311 6279 6283
= 736 940
imp 6285 89
all 6286
imp 6287 89
+ 945 112
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6288 6294
imp 6295 89
imp 6296 89
imp 937 6297
imp 6298 89
imp 6299 89
imp 247 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 315
spec 1726 112 2165
spec 6309 1 6310
mp 999 6311 2165
mp 315 6284 6312
mp 319 6271 6313
= 1 69
refl 59
law 6316
subst 6315 59 0 2165 6317
mp 6268 6314 6318
intro 6319
mp 6266 6267 6320
= 583 435
* 583 193
* 435 193
= 6323 6324
* 590 193
= 6326 6323
= 590 583
imp 6327 6328
* 761 193
= 6330 221
= 761 5
imp 6331 6332
all 6333
spec 229 583 2165
spec 6334 435 6335
spec 6329 1 6336
* 590 1
* 583 1
= 6338 6339
* 590 419
= 6341 1
* 69 583
* 419 590
= 6344 1
= 127 1
* 419 583
= 6347 1
* 5 3130
* 583 419
= 1 6350
= 6350 1
* 17 112
* 583 6353
= 6354 1
* 583 112
* 17 6356
= 6357 70
* 1 583
= 6339 6359
spec 66 435 2165
spec 6360 17 6361
refl 3469
law 6363
subst 6358 3468 3130 6362 6364
* 3410 17
* 17 583
* 6367 1
* 17 6339
= 6368 6369
spec 3435 435 3436
spec 6370 17 6371
* 583 17
* 6373 112
* 1 112
= 6374 6375
spec 6360 5 6361
refl 3482
law 6378
subst 6376 3444 3410 6377 6379
= 1 6374
* 6373 1
* 583 70
= 6382 6383
* 590 5
* 6385 1
* 590 59
= 6386 6387
all 6388
spec 86 435 2165
spec 6389 5 6390
spec 6384 17 6391
subst 6381 3482 3464 6392 6379
subst 6355 3482 6366 6380 6393
subst 6355 6366 3469 6372 6394
subst 6355 3469 6349 6365 6395
= 6350 6339
= 324 6375
spec 66 17 2165
spec 6398 5 6399
refl 3403
law 6401
subst 6397 69 3414 6400 6402
subst 6352 3464 6349 6396 6403
subst 6351 3403 6349 6404 6402
* 3414 435
* 6353 1
* 17 324
= 6407 6408
spec 3435 17 3436
spec 6409 435 6410
= 6347 6359
refl 3421
law 6413
subst 6412 69 3414 6400 6414
subst 6348 6406 6349 6411 6415
subst 6348 6349 3403 6405 6416
= 1 6347
= 5108 761
imp 2375 3114
* 59 794
= 6421 17
imp 6422 89
imp 999 6423
imp 6424 89
imp 6425 89
imp 2407 6426
imp 6427 89
imp 6428 89
imp 2313 6429
imp 6430 89
imp 6431 89
imp 2383 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 2381 6446
imp 6447 89
imp 6420 6448
imp 6449 89
= 583 0
imp 2494 6451
* 59 894
= 6453 17
imp 6454 89
imp 999 6455
imp 6456 89
imp 6457 89
imp 2563 6458
imp 6459 89
imp 6460 89
imp 2539 6461
imp 6462 89
imp 6463 89
imp 2503 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 2501 6478
imp 6479 89
imp 6452 6480
imp 6481 89
+ 761 435
= 6483 794
* 324 583
= 6485 127
imp 2162 6486
imp 2458 6487
imp 2619 6488
imp 6484 6489
imp 6482 6490
= 590 0
imp 2680 6492
* 59 1035
= 6494 17
imp 6495 89
imp 999 6496
imp 6497 89
imp 6498 89
imp 2749 6499
imp 6500 89
imp 6501 89
imp 2725 6502
imp 6503 89
imp 6504 89
imp 2689 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 2687 6519
imp 6520 89
imp 6493 6521
imp 6522 89
+ 794 583
= 6524 894
= 2168 1122
imp 6526 89
all 6527
imp 6528 89
+ 1127 761
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 89
imp 1118 6538
imp 6539 89
imp 6540 89
imp 247 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
= 2750 435
imp 2482 6550
imp 1184 6551
imp 6549 6552
imp 6525 6553
imp 6523 6554
all 6555
= 761 0
imp 2819 6557
* 59 1156
= 6559 17
imp 6560 89
imp 999 6561
imp 6562 89
imp 6563 89
imp 2887 6564
imp 6565 89
imp 6566 89
imp 2863 6567
imp 6568 89
imp 6569 89
imp 2827 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 2825 6584
imp 6585 89
imp 6558 6586
imp 6587 89
+ 894 590
= 6589 1035
imp 2667 1186
imp 2240 6591
imp 2216 6592
imp 6590 6593
imp 6588 6594
all 6595
all 6596
= 794 0
imp 2923 6598
* 59 1119
= 6600 17
imp 6601 89
imp 999 6602
imp 6603 89
imp 6604 89
imp 2991 6605
imp 6606 89
imp 6607 89
imp 2967 6608
imp 6609 89
imp 6610 89
imp 2931 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 2929 6625
imp 6626 89
imp 6599 6627
imp 6628 89
imp 999 6422
imp 2407 6630
imp 2313 6631
imp 2383 6632
imp 6629 6633
all 6634
all 6635
all 6636
= 3024 1119
imp 6638 89
all 6639
imp 6640 89
imp 6641 1102
+ 1119 1
= 6643 1148
imp 6644 89
all 6645
imp 6646 89
+ 2181 112
= 6648 2278
= 633 2942
imp 6650 89
all 6651
imp 6652 89
+ 2947 127
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 89
imp 2939 6662
imp 6663 89
imp 6664 89
imp 247 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 1190
imp 6674 89
imp 6675 89
imp 3070 6676
imp 6677 89
imp 6678 89
imp 6649 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6647 6693
imp 6694 89
imp 6642 6695
imp 6696 89
imp 2563 1443
imp 2539 6698
imp 2503 6699
imp 6697 6700
all 6701
all 6702
all 6703
all 6704
+ 2286 1
= 6706 583
imp 6707 89
all 6708
imp 6709 89
imp 6710 1102
= 1104 1111
imp 6712 89
all 6713
imp 6714 89
= 1109 2504
v n23
= 169 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 286
all 6722
all 6723
s 2932
* 6725 5
s 6726
= 902 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 435
= 17 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
imp 6740 89
imp 6724 6741
imp 6742 89
imp 6743 89
imp 247 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 1193
imp 6753 89
imp 6754 89
imp 6716 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6715 6769
imp 6770 89
imp 6711 6771
imp 6772 89
= 1033 1148
imp 2725 1444
imp 6774 6775
imp 6773 6776
all 6777
all 6778
all 6779
all 6780
all 6781
spec 1453 761 2165
spec 6782 590 6783
spec 6705 435 6784
spec 6637 127 6785
spec 6597 112 6786
spec 6556 17 6787
spec 6491 5 6788
mp 6450 6789 2165
mp 6419 6790 2165
mp 2458 6791 2165
mp 1796 6792 2165
mp 965 6793 2165
subst 6418 3421 112 6794 6414
subst 6346 3421 3403 6417 6795
imp 2375 6451
imp 2407 6458
imp 6798 89
imp 6799 89
imp 2313 6800
imp 6801 89
imp 6802 89
imp 2383 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 2381 6817
imp 6818 89
imp 6797 6819
imp 6820 89
imp 2494 6492
imp 2563 6499
imp 6823 89
imp 6824 89
imp 2539 6825
imp 6826 89
imp 6827 89
imp 2503 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 2501 6842
imp 6843 89
imp 6822 6844
imp 6845 89
* 324 590
= 6847 127
imp 2162 6848
imp 2458 6849
imp 2619 6850
imp 6484 6851
imp 6846 6852
imp 2680 6557
imp 2749 6564
imp 6855 89
imp 6856 89
imp 2725 6857
imp 6858 89
imp 6859 89
imp 2689 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 2687 6874
imp 6875 89
imp 6854 6876
imp 6877 89
= 1185 435
imp 2482 6879
imp 1184 6880
imp 6549 6881
imp 6525 6882
imp 6878 6883
all 6884
imp 2819 6598
imp 2887 6605
imp 6887 89
imp 6888 89
imp 2863 6889
imp 6890 89
imp 6891 89
imp 2827 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 2825 6906
imp 6907 89
imp 6886 6908
imp 6909 89
imp 2667 6422
imp 2240 6911
imp 2216 6912
imp 6590 6913
imp 6910 6914
all 6915
all 6916
= 894 0
imp 2923 6918
* 59 1148
= 6920 17
imp 6921 89
imp 999 6922
imp 6923 89
imp 6924 89
imp 2991 6925
imp 6926 89
imp 6927 89
imp 2967 6928
imp 6929 89
imp 6930 89
imp 2931 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 2929 6945
imp 6946 89
imp 6919 6947
imp 6948 89
imp 999 6454
imp 2407 6950
imp 2313 6951
imp 2383 6952
imp 6949 6953
all 6954
all 6955
all 6956
spec 6705 583 6784
spec 6957 127 6958
spec 6917 112 6959
spec 6885 17 6960
spec 6853 5 6961
mp 6821 6962 2165
mp 6419 6963 2165
mp 2458 6964 2165
mp 1796 6965 2165
mp 965 6966 2165
subst 6345 112 3403 6796 6967
* 5 6367
= 1 6344
* 3414 583
spec 6409 583 6410
* 1 590
= 6344 6973
refl 6343
law 6975
subst 6974 69 3414 6400 6976
subst 6345 6971 6969 6972 6977
subst 6970 6343 6969 6978 6976
* 583 3414
* 590 6353
= 6981 1
* 5 6373
* 590 112
* 17 6984
= 6985 70
= 6338 6973
spec 66 583 2165
spec 6987 17 6988
refl 6983
law 6990
subst 6986 6373 6367 6989 6991
* 5 583
* 6993 17
* 17 590
* 6995 1
* 17 6338
= 6996 6997
spec 3435 583 3436
spec 6998 17 6999
* 3491 17
* 590 17
* 7002 112
= 7003 6375
spec 6987 5 6988
refl 7001
law 7006
subst 7004 3491 6993 7005 7007
= 1 7003
* 7002 1
* 590 70
= 7010 7011
* 761 5
* 7013 1
* 761 59
= 7014 7015
all 7016
spec 86 583 2165
spec 7017 5 7018
spec 7012 17 7019
subst 7009 7001 6980 7020 7007
subst 6982 7001 6994 7008 7021
subst 6982 6994 6983 7000 7022
subst 6982 6983 6969 6992 7023
= 6341 6338
* 583 69
refl 7026
law 7027
subst 7025 69 3414 6400 7028
subst 6342 6980 6969 7024 7029
subst 6342 6969 6343 6979 7030
subst 6342 6343 3403 6968 7031
subst 6340 69 193 2165 7032
mp 6325 6337 7033
mp 6322 2165 7034
intro 7035
gen 7036
mp 6264 6321 7037
intro 7038
dne 7039
mp 6261 2165 7040
intro 7041
gen 7042
mp 6259 6260 7043
intro 7044
dne 7045
mp 6257 2165 7046
intro 7047
gen 7048
mp 2164 2166 7049
intro 7050
dne 7051
mp 4923 2165 7052
intro 7053
gen 7054
mp 2164 2166 7055
intro 7056
dne 7057
mp 37 2165 7058
intro 7059
gen 7060
mp 1769 4949 7061
intro 7062
dne 7063
mp 104 2165 7064
intro 7065
spec 5870 1 5871
mp 1765 7067 2165
mp 1869 7068 2165
subst 3580 1 0 7069 3700
subst 3565 0 1 7070 5874
mp 104 2165 7071
intro 7072
mp 4922 7066 7073
intro 7074
dne 7075
intro 7076
intro 7077
gen 7078
gen 7079
gen 7080
gen 7081
mp 1875 6256 7082
intro 7083
mp 1732 2165 2165
intro 7085
intro 7086
mp 1755 2165 7087
intro 7088
dne 7089
mp 1731 7090 2165
intro 7091
intro 7092
gen 7093
gen 7094
gen 7095
mp 1761 7084 7096
intro 7097
imp 1368 315
all 7099
imp 1726 7100
all 7101
imp 1341 315
all 7103
ind 1726
spec 1343 1 2165
mp 1341 7106 2165
subst 3580 1 51 7107 3700
spec 306 0 2165
subst 315 51 1 7108 7109
intro 7110
gen 7111
mp 7104 7105 7112
= 169 938
imp 7114 89
all 7115
imp 7116 89
imp 7117 286
all 7118
all 7119
* 1643 5
s 7121
= 736 7122
imp 7123 89
all 7124
imp 7125 89
* 1 7122
+ 7127 112
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7126 7133
imp 7134 89
imp 7135 89
imp 7120 7136
imp 7137 89
imp 7138 89
imp 247 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
= 5 374
imp 7148 89
imp 999 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7147 7154
spec 1412 5 2165
spec 7155 1 7156
mp 1368 7157 2165
subst 3540 5 1403 2165 3577
= 302 369
imp 7160 89
all 7161
imp 7162 89
= 302 632
imp 7164 89
all 7165
imp 7166 89
= 302 639
imp 7168 89
all 7169
imp 7170 89
imp 315 7171
imp 7167 7172
spec 322 168 2165
spec 7173 1 7174
spec 306 17 2165
mp 7163 7175 7176
imp 999 315
spec 7178 1 2165
mp 1402 7179 2165
mp 315 7177 7180
subst 315 1403 5 7159 7181
intro 7182
mp 1404 2165 2165
intro 7184
intro 7185
mp 1406 2165 7186
intro 7187
dne 7188
mp 1404 7183 7189
intro 7190
mp 1402 2165 2165
intro 7192
intro 7193
mp 1406 2165 7194
intro 7195
dne 7196
mp 1402 7191 7197
intro 7198
mp 1407 7199 2165
mp 311 2165 7200
intro 7201
gen 7202
mp 1409 7158 7203
intro 7204
dne 7205
intro 7206
gen 7207
intro 7208
gen 7209
mp 7102 7113 7210
mp 1727 7098 7211
intro 7212
imp 5100 4302
imp 4547 4314
imp 7215 89
imp 7216 89
imp 4244 7217
imp 7218 89
imp 7219 89
imp 5107 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 5106 7234
imp 7235 89
imp 7214 7236
imp 7237 89
+ 112 17
= 7239 0
imp 5231 7240
* 59 2432
= 7242 17
imp 7243 89
imp 999 7244
imp 7245 89
imp 7246 89
imp 5203 7247
imp 7248 89
imp 7249 89
imp 4618 7250
imp 7251 89
imp 7252 89
imp 5237 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 5236 7267
imp 7268 89
imp 7241 7269
imp 7270 89
imp 5330 3886
* 59 2594
= 7273 17
imp 7274 89
imp 999 7275
imp 7276 89
imp 7277 89
imp 5302 7278
imp 7279 89
imp 7280 89
imp 4754 7281
imp 7282 89
imp 7283 89
imp 5336 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 5335 7298
imp 7299 89
imp 7272 7300
imp 7301 89
* 634 1
* 973 7303
* 7304 892
* 938 17
= 7305 7306
* 903 112
s 7308
+ 7309 1
= 7310 4828
imp 7311 89
all 7312
imp 7313 89
+ 4833 7308
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 4826 7323
imp 7324 89
imp 7325 89
imp 247 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
* 1043 127
s 7335
+ 7336 1
= 7337 1923
imp 7338 89
all 7339
imp 7340 89
+ 1928 7335
= 17 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7349 89
imp 1920 7350
imp 7351 89
imp 7352 89
imp 247 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
* 1511 435
s 7362
+ 7363 1
= 7364 1589
imp 7365 89
all 7366
imp 7367 89
+ 1594 7362
= 17 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7368 7374
imp 7375 89
imp 7376 89
imp 1586 7377
imp 7378 89
imp 7379 89
imp 247 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
+ 844 634
= 7389 938
+ 938 844
= 7391 903
* 1476 583
s 7393
+ 7394 1
= 7395 1660
imp 7396 89
all 7397
imp 7398 89
+ 1665 7393
= 17 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7399 7405
imp 7406 89
imp 7407 89
imp 1657 7408
imp 7409 89
imp 7410 89
imp 247 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
= 736 1923
imp 7420 89
all 7421
imp 7422 89
+ 1928 112
= 17 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
imp 1920 7432
imp 7433 89
imp 7434 89
imp 247 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
* 7306 1
* 7444 1686
= 7445 7308
= 5429 903
imp 7447 89
all 7448
imp 7449 89
= 1686 0
imp 7450 7451
= 2168 1043
imp 7453 89
all 7454
imp 7455 89
+ 1476 112
= 7457 1157
= 633 4729
imp 7459 89
all 7460
imp 7461 89
+ 4734 127
= 17 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 7462 7468
imp 7469 89
imp 7470 89
imp 4726 7471
imp 7472 89
imp 7473 89
imp 247 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
* 59 2780
= 7483 17
imp 7484 89
imp 999 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 89
imp 5474 7491
imp 7492 89
imp 7493 89
imp 7458 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7456 7508
imp 7509 89
imp 7452 7510
imp 7511 89
imp 7446 7512
imp 7443 7513
imp 7388 7514
imp 7419 7515
imp 7392 7516
+ 903 938
= 7518 1043
* 1157 590
s 7520
+ 7521 1
= 7522 4219
imp 7523 89
all 7524
imp 7525 89
+ 4224 7520
= 17 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7526 7532
imp 7533 89
imp 7534 89
imp 4216 7535
imp 7536 89
imp 7537 89
imp 247 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
= 736 1589
imp 7547 89
all 7548
imp 7549 89
+ 1594 112
= 17 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7550 7556
imp 7557 89
imp 7558 89
imp 1586 7559
imp 7560 89
imp 7561 89
imp 247 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
= 4309 7335
+ 1587 1
= 7572 1043
imp 7573 89
all 7574
imp 7575 89
= 2370 0
imp 7576 7577
= 2267 1511
imp 7579 89
all 7580
imp 7581 89
+ 1157 112
= 7583 1120
= 169 2836
imp 7585 89
all 7586
imp 7587 89
imp 7588 286
all 7589
all 7590
s 2512
* 7592 5
s 7593
= 902 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 435
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
imp 7607 89
imp 7591 7608
imp 7609 89
imp 7610 89
imp 247 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
= 633 5449
imp 7620 89
all 7621
imp 7622 89
+ 5454 127
= 17 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7623 7629
imp 7630 89
imp 7631 89
imp 5446 7632
imp 7633 89
imp 7634 89
imp 247 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
+ 894 794
* 59 7644
= 7645 17
imp 7646 89
imp 999 7647
imp 7648 89
imp 7649 89
imp 7643 7650
imp 7651 89
imp 7652 89
imp 7619 7653
imp 7654 89
imp 7655 89
imp 7584 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7582 7670
imp 7671 89
imp 7578 7672
imp 7673 89
imp 7571 7674
imp 7570 7675
imp 4547 7676
imp 7546 7677
imp 7519 7678
all 7679
+ 1043 903
= 7681 1511
= 736 1660
imp 7683 89
all 7684
imp 7685 89
+ 1665 112
= 17 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7686 7692
imp 7693 89
imp 7694 89
imp 1657 7695
imp 7696 89
imp 7697 89
imp 247 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
+ 1658 1
= 7707 1511
imp 7708 89
all 7709
imp 7710 89
= 2432 0
imp 7711 7712
= 2490 1476
imp 7714 89
all 7715
imp 7716 89
+ 1120 112
= 7718 2189
= 169 2940
imp 7720 89
all 7721
imp 7722 89
imp 7723 286
all 7724
all 7725
s 2698
* 7727 5
s 7728
= 902 7729
imp 7730 89
all 7731
imp 7732 89
* 1 7729
+ 7734 435
= 17 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7733 7740
imp 7741 89
imp 7742 89
imp 7726 7743
imp 7744 89
imp 7745 89
imp 247 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
= 633 7594
imp 7755 89
all 7756
imp 7757 89
+ 7599 127
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 7766 89
imp 7591 7767
imp 7768 89
imp 7769 89
imp 247 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
+ 1035 894
* 59 7779
= 7780 17
imp 7781 89
imp 999 7782
imp 7783 89
imp 7784 89
imp 7778 7785
imp 7786 89
imp 7787 89
imp 7754 7788
imp 7789 89
imp 7790 89
imp 7719 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7717 7805
imp 7806 89
imp 7713 7807
imp 7808 89
imp 7243 7809
imp 7706 7810
imp 5203 7811
imp 4618 7812
imp 7682 7813
all 7814
all 7815
+ 4217 1
= 7817 1476
imp 7818 89
all 7819
imp 7820 89
= 2594 0
imp 7821 7822
= 2676 1157
imp 7824 89
all 7825
imp 7826 89
+ 2189 112
= 7828 2286
= 169 3043
imp 7830 89
all 7831
imp 7832 89
imp 7833 286
all 7834
all 7835
s 2836
* 7837 5
s 7838
= 902 7839
imp 7840 89
all 7841
imp 7842 89
* 1 7839
+ 7844 435
= 17 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 89
imp 7836 7853
imp 7854 89
imp 7855 89
imp 247 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
= 633 7729
imp 7865 89
all 7866
imp 7867 89
+ 7734 127
= 17 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7868 7874
imp 7875 89
imp 7876 89
imp 7726 7877
imp 7878 89
imp 7879 89
imp 247 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
+ 1156 1035
* 59 7889
= 7890 17
imp 7891 89
imp 999 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
imp 7897 89
imp 7864 7898
imp 7899 89
imp 7900 89
imp 7829 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7827 7915
imp 7916 89
imp 7823 7917
imp 7918 89
imp 7274 7919
imp 999 7920
imp 5302 7921
imp 4754 7922
imp 5336 7923
all 7924
all 7925
all 7926
+ 4591 1
= 7928 1157
imp 7929 89
all 7930
imp 7931 89
imp 7932 1102
= 2815 1120
imp 7934 89
all 7935
imp 7936 89
+ 2286 112
= 7938 2512
= 169 6725
imp 7940 89
all 7941
imp 7942 89
imp 7943 286
all 7944
all 7945
s 2940
* 7947 5
s 7948
= 902 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 435
= 17 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
imp 7962 89
imp 7946 7963
imp 7964 89
imp 7965 89
imp 247 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
= 633 7839
imp 7975 89
all 7976
imp 7977 89
+ 7844 127
= 17 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7978 7984
imp 7985 89
imp 7986 89
imp 7836 7987
imp 7988 89
imp 7989 89
imp 247 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 1190
imp 7999 89
imp 8000 89
imp 7974 8001
imp 8002 89
imp 8003 89
imp 7939 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 7937 8018
imp 8019 89
imp 7933 8020
imp 8021 89
imp 1096 8022
imp 999 8023
imp 7482 8024
imp 5474 8025
imp 7458 8026
all 8027
all 8028
all 8029
all 8030
= 1033 1120
+ 4727 1
= 8033 583
imp 8034 89
all 8035
imp 8036 89
imp 8037 1102
= 1104 2189
imp 8039 89
all 8040
imp 8041 89
= 1109 2698
s 3035
= 169 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 286
all 8049
all 8050
s 3043
* 8052 5
s 8053
= 902 8054
imp 8055 89
all 8056
imp 8057 89
* 1 8054
+ 8059 435
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8058 8065
imp 8066 89
imp 8067 89
imp 8051 8068
imp 8069 89
imp 8070 89
imp 247 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 1193
imp 8080 89
imp 8081 89
imp 8043 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8042 8096
imp 8097 89
imp 8038 8098
imp 8099 89
imp 1096 8100
imp 999 8101
imp 1094 8102
imp 7619 8103
imp 8032 8104
all 8105
all 8106
all 8107
all 8108
all 8109
spec 1225 938 2165
spec 8110 844 8111
spec 8031 892 8112
spec 7927 634 8113
spec 7816 7306 8114
spec 7680 973 8115
spec 7517 7303 8116
= 7391 1
+ 844 435
s 8119
+ 938 583
s 8121
= 8122 193
refl 8120
law 8124
subst 8123 8119 590 2165 8125
+ 435 583
+ 51 8127
+ 51 8128
= 1 8122
= 8122 1
+ 8128 51
+ 583 590
+ 51 8133
+ 8134 51
= 8135 1
+ 8127 51
+ 51 8137
+ 8133 51
+ 51 8139
= 8140 302
= 8139 1
+ 51 583
+ 435 8143
+ 583 302
+ 51 1104
= 8145 8146
+ 590 8
+ 5 2174
= 8148 8149
all 8150
spec 34 435 2165
spec 8151 51 8152
spec 8147 583 8153
+ 583 51
+ 435 8155
+ 590 51
+ 583 8157
= 8158 1104
+ 1 590
= 2174 8160
spec 15 583 2165
spec 8161 51 8162
refl 8156
law 8164
subst 8159 8155 8143 8163 8165
+ 8133 1
+ 583 2174
= 8167 8168
+ 590 5
+ 8170 1
= 8171 8148
all 8172
spec 23 435 2165
spec 8173 583 8174
spec 8169 51 8175
subst 8142 8156 8144 8166 8176
subst 8142 8144 8128 8154 8177
refl 8138
law 8179
subst 8141 8137 8128 8178 8180
+ 8134 1
+ 51 8167
= 8182 8183
+ 51 5
+ 8185 1
+ 51 8
= 8186 8187
all 8188
spec 23 51 2165
spec 8189 8127 8190
spec 8184 51 8191
subst 8136 8138 8129 8181 8192
s 8128
= 1 8135
+ 8128 0
s 8196
+ 8134 0
s 8198
= 8199 193
add0 8128
law 8201
refl 8197
law 8203
subst 8200 8196 8128 8202 8204
addS 8128 0
law 8206
subst 8136 8197 8194 8205 8207
refl 8132
law 8209
subst 8195 8132 8194 8208 8210
= 8121 1
+ 8143 435
+ 51 590
+ 8214 583
= 8215 1
+ 51 2370
+ 51 2432
= 8218 302
spec 8161 435 8162
refl 8217
law 8221
subst 8219 2370 8127 8220 8222
+ 8214 1
+ 51 2174
= 8224 8225
spec 8189 583 8190
spec 8226 435 8227
subst 8216 8217 8128 8223 8228
+ 1 583
= 8121 8230
= 938 1
= 1 8157
= 8157 1
+ 583 0
s 8235
+ 590 0
s 8237
= 8238 193
add0 583
law 8240
refl 8236
law 8242
subst 8239 8235 583 8241 8243
addS 583 0
law 8245
subst 8234 8236 844 8244 8246
refl 8155
law 8248
subst 8233 8155 844 8247 8249
subst 8232 8155 8143 8163 8250
refl 8119
law 8252
subst 8231 844 8143 8251 8253
subst 8212 8213 8128 8229 8254
subst 8123 8119 8128 8255 8125
subst 8131 8194 8132 8211 8256
subst 8131 8132 8129 8193 8257
subst 8130 8120 8129 8258 8125
+ 51 435
+ 8143 8260
+ 8214 8143
= 8262 1
+ 583 8260
+ 51 8264
+ 590 8143
+ 51 8266
= 8267 302
= 8266 1
+ 590 302
= 8270 8225
+ 761 8
+ 5 2377
= 8272 8273
all 8274
spec 34 583 2165
spec 8275 51 8276
spec 8271 435 8277
subst 8269 8217 8128 8223 8278
refl 8265
law 8280
subst 8268 8264 8128 8279 8281
spec 8226 8260 8227
subst 8263 8265 8129 8282 8283
+ 8143 634
+ 8214 844
= 8286 8224
= 844 1
+ 435 51
= 1104 8230
spec 15 435 2165
spec 8290 51 8291
= 1 8155
= 8155 1
+ 435 0
s 8295
= 8236 193
add0 435
law 8298
refl 8296
law 8300
subst 8297 8295 435 8299 8301
addS 435 0
law 8303
subst 8294 8296 634 8302 8304
refl 8289
law 8306
subst 8293 8289 634 8305 8307
subst 8288 8289 8260 8292 8308
refl 8285
law 8310
subst 8287 634 8260 8309 8311
+ 1 844
= 7391 8313
refl 7389
law 8315
subst 8314 844 8143 8251 8316
subst 8118 8285 8261 8312 8317
subst 8118 8261 8129 8284 8318
subst 8118 8129 8120 8259 8319
subst 8118 8120 938 8126 8320
mp 7390 8117 8321
* 1476 112
s 8323
+ 8324 1
= 8325 1660
imp 8326 89
all 8327
imp 8328 89
+ 1665 8323
= 17 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8329 8335
imp 8336 89
imp 8337 89
imp 1657 8338
imp 8339 89
imp 8340 89
imp 247 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 2805 8349
spec 884 590 2165
spec 8350 17 8351
mp 1796 8352 2165
mp 7388 8322 8353
* 1511 112
s 8355
+ 8356 1
= 8357 1589
imp 8358 89
all 8359
imp 8360 89
+ 1594 8355
= 17 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8361 8367
imp 8368 89
imp 8369 89
imp 1586 8370
imp 8371 89
imp 8372 89
imp 247 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 2667 8381
spec 884 583 2165
spec 8382 5 8383
mp 1820 8384 2165
mp 7361 8354 8385
* 1043 112
s 8387
+ 8388 1
= 8389 1923
imp 8390 89
all 8391
imp 8392 89
+ 1928 8387
= 17 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8393 8399
imp 8400 89
imp 8401 89
imp 1920 8402
imp 8403 89
imp 8404 89
imp 247 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 2482 8413
spec 884 435 2165
spec 8414 1 8415
mp 2162 8416 2165
mp 7334 8386 8417
* 7306 973
* 8419 1686
= 8420 1
* 5 7303
* 8422 127
* 844 8423
* 973 1
* 8425 112
* 634 8426
+ 8424 8427
* 17 973
* 8429 435
* 938 8430
* 7306 5
* 8432 127
* 844 8433
+ 8431 8434
= 8435 1
* 844 17
* 634 17
+ 8437 8438
* 938 112
* 844 112
+ 8440 8441
* 193 112
= 8442 8443
= 1 761
= 1 8121
subst 8446 8119 590 2165 8253
refl 590
law 8448
subst 8445 590 8119 8447 8449
= 8442 1
+ 3130 6367
+ 17 8452
+ 17 8453
* 8120 17
* 8122 112
= 1 8456
= 8456 1
* 8129 17
+ 51 8134
* 8460 112
= 8461 1
* 51 17
* 8128 17
+ 8463 8464
* 51 112
* 8134 112
+ 8466 8467
= 8468 1
+ 17 8464
+ 112 8467
= 8471 113
= 8467 1
* 8127 17
+ 8463 8474
* 8133 112
+ 8466 8476
= 8477 1
+ 17 8474
+ 112 8476
= 8480 113
= 8476 1
+ 3468 6373
+ 6356 6984
= 8484 1
+ 3130 6373
* 112 583
+ 8487 6984
+ 8487 1
= 8488 8489
refl 8486
law 8491
subst 8490 6373 6367 6989 8492
+ 1 6984
= 8484 8494
refl 8483
law 8496
subst 8495 3468 3130 6362 8497
subst 8485 8486 8452 8493 8498
* 8133 1
+ 6339 6338
= 8500 8501
* 8170 1
+ 6338 59
= 8503 8504
all 8505
spec 80 435 2165
spec 8506 583 8507
spec 8502 17 8508
subst 8482 8483 8452 8499 8509
refl 8479
law 8511
subst 8481 8474 8452 8510 8512
+ 1 8476
= 8477 8514
spec 56 17 2165
refl 8475
law 8517
subst 8515 8463 17 8516 8518
subst 8478 8479 8453 8513 8519
* 8134 1
+ 55 8500
= 8521 8522
* 8185 1
+ 55 59
= 8524 8525
all 8526
spec 80 51 2165
spec 8527 8127 8528
spec 8523 17 8529
subst 8473 8475 8453 8520 8530
refl 8470
law 8532
subst 8472 8464 8453 8531 8533
+ 1 8467
= 8468 8535
refl 8465
law 8537
subst 8536 8463 17 8516 8538
subst 8469 8470 8454 8534 8539
* 8460 1
+ 55 8521
= 8541 8542
spec 8527 8128 8528
spec 8543 17 8544
subst 8462 8465 8454 8540 8545
= 8456 6375
refl 8455
law 8548
subst 8547 8120 8129 8258 8549
subst 8458 8459 8454 8546 8550
subst 8457 8455 8454 8551 8549
+ 17 6367
+ 17 3130
+ 8553 8554
* 112 590
+ 112 8556
+ 112 8487
+ 8557 8558
= 8559 1
+ 6367 8554
+ 17 8561
+ 8556 8558
+ 112 8563
= 8564 113
= 8563 1
+ 6367 3130
+ 17 8567
+ 8556 8487
+ 112 8569
= 8570 113
+ 8556 1
+ 1 8556
= 8572 8573
spec 15 6367 2165
spec 8574 3130 8575
refl 8568
law 8577
subst 8571 8567 8452 8576 8578
+ 8556 113
+ 112 8572
= 8580 8581
* 127 761
+ 8583 8
+ 8583 1
+ 5 8585
= 8584 8586
all 8587
spec 34 6367 2165
spec 8588 17 8589
spec 8582 3130 8590
subst 8566 8568 8453 8579 8591
refl 8562
law 8593
subst 8565 8561 8453 8592 8594
+ 8557 1
= 8596 8581
+ 127 5
+ 8598 1
+ 127 8
= 8599 8600
all 8601
spec 23 17 2165
spec 8602 6367 8603
spec 8597 8554 8604
subst 8560 8562 8454 8595 8605
+ 8553 8438
+ 8557 8441
= 8608 8596
= 8441 1
* 8260 17
* 8143 112
= 8612 1
+ 8463 3468
+ 8466 6356
= 8615 1
+ 17 3468
+ 112 6356
= 8618 113
refl 8617
law 8620
subst 8619 3468 3130 6362 8621
+ 1 6356
= 8615 8623
refl 8614
law 8625
subst 8624 8463 17 8516 8626
subst 8616 8617 8554 8622 8627
* 8143 1
+ 55 6339
= 8629 8630
spec 8527 435 8528
spec 8631 17 8632
subst 8613 8614 8554 8628 8633
= 8441 6375
refl 8438
law 8636
subst 8635 634 8260 8309 8637
subst 8610 8611 8554 8634 8638
refl 8607
law 8640
subst 8609 8438 8554 8639 8641
+ 1 8441
= 8442 8643
= 8440 1
* 8143 17
* 8214 112
= 8647 1
+ 8463 6373
+ 8466 6984
= 8650 1
+ 17 6373
+ 112 6984
= 8653 113
refl 8652
law 8655
subst 8654 6373 6367 6989 8656
= 8650 8494
refl 8649
law 8659
subst 8658 8463 17 8516 8660
subst 8651 8652 8553 8657 8661
* 8214 1
+ 55 6338
= 8663 8664
spec 8527 583 8528
spec 8665 17 8666
subst 8648 8649 8553 8662 8667
= 8440 6375
refl 8437
law 8670
subst 8669 844 8143 8251 8671
subst 8645 8646 8553 8668 8672
refl 8439
law 8674
subst 8644 8437 8553 8673 8675
subst 8451 8607 8555 8642 8676
subst 8451 8555 8454 8606 8677
subst 8451 8454 8455 8552 8678
subst 8444 8119 590 8450 8679
* 938 1
+ 8681 8434
= 8682 8442
= 1 8430
+ 583 634
= 8685 590
imp 2172 1102
imp 2216 6153
imp 8688 89
imp 8689 89
imp 2180 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 2178 8704
imp 8705 89
imp 8687 8706
imp 8707 89
+ 590 844
= 8709 761
* 70 435
= 8711 112
imp 7443 8712
imp 1796 8713
imp 2458 8714
imp 8710 8715
imp 6450 8716
+ 761 938
= 8718 794
= 2564 127
imp 7570 8720
imp 2643 8721
imp 2619 8722
imp 8719 8723
imp 6482 8724
all 8725
+ 794 903
= 8727 894
imp 7706 2751
imp 1184 8729
imp 1147 8730
imp 8728 8731
imp 6523 8732
all 8733
all 8734
imp 999 1186
imp 2240 8736
imp 2216 8737
imp 2180 8738
imp 6588 8739
all 8740
all 8741
all 8742
spec 3023 127 3102
spec 8743 634 8744
spec 8735 17 8745
spec 8726 5 8746
spec 8717 7303 8747
mp 8708 8748 2165
= 8709 1
subst 8446 8119 8128 8255 8253
= 8709 2174
refl 8685
law 8753
subst 8752 634 8260 8309 8754
subst 8750 8264 8128 8279 8755
subst 8750 8128 8119 8751 8756
subst 8750 8119 590 2165 8757
mp 8686 8749 8758
mp 1796 8759 2165
mp 1820 8760 2165
mp 7334 8761 8417
refl 8423
law 8763
subst 8684 8423 17 8762 8764
* 844 1
+ 8440 8766
= 8767 8442
= 1 8433
= 8119 590
imp 5271 2681
imp 5302 2755
imp 8772 89
imp 8773 89
imp 2216 8774
imp 8775 89
imp 8776 89
imp 5278 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 5276 8791
imp 8792 89
imp 8771 8793
imp 8794 89
= 2267 903
imp 8796 89
all 8797
imp 8798 89
imp 8799 1102
= 2168 794
imp 8801 89
all 8802
imp 8803 89
= 7457 1156
imp 7482 1190
imp 8806 89
imp 8807 89
imp 2313 8808
imp 8809 89
imp 8810 89
imp 8805 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8804 8825
imp 8826 89
imp 8800 8827
imp 8828 89
= 8121 761
* 7444 127
= 8831 112
imp 2482 8832
imp 7388 8833
imp 2458 8834
imp 8830 8835
imp 8829 8836
= 2490 1043
imp 8838 89
all 8839
imp 8840 89
imp 8841 3114
= 2267 894
imp 8843 89
all 8844
imp 8845 89
= 7583 1119
imp 7643 6426
imp 8848 89
imp 8849 89
imp 2539 8850
imp 8851 89
imp 8852 89
imp 8847 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8846 8867
imp 8868 89
imp 8842 8869
imp 8870 89
+ 903 590
= 8872 794
= 1539 127
imp 2667 8874
imp 4547 8875
imp 2619 8876
imp 8873 8877
imp 8871 8878
all 8879
= 2676 1511
imp 8881 89
all 8882
imp 8883 89
imp 8884 6451
= 2490 1035
imp 8886 89
all 8887
imp 8888 89
= 7718 1148
imp 7778 6458
imp 8891 89
imp 8892 89
imp 2725 8893
imp 8894 89
imp 8895 89
imp 8890 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8889 8910
imp 8911 89
imp 8885 8912
imp 8913 89
+ 1043 761
= 8915 894
imp 2805 2565
imp 5203 8917
imp 1147 8918
imp 8916 8919
imp 8914 8920
all 8921
all 8922
= 2815 1476
imp 8924 89
all 8925
imp 8926 89
imp 8927 6492
= 2676 1156
imp 8929 89
all 8930
imp 8931 89
= 7828 1111
imp 7888 6499
imp 8934 89
imp 8935 89
imp 2863 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8932 8953
imp 8954 89
imp 8928 8955
imp 8956 89
imp 999 2751
imp 5302 8958
imp 2216 8959
imp 5278 8960
imp 8957 8961
all 8962
all 8963
all 8964
= 2919 1157
imp 8966 89
all 8967
imp 8968 89
imp 8969 1102
= 2815 1119
imp 8971 89
all 8972
imp 8973 89
= 7938 2181
imp 2967 8001
imp 8976 89
imp 8977 89
imp 8975 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8974 8992
imp 8993 89
imp 8970 8994
imp 8995 89
imp 7482 1443
imp 2313 8997
imp 8805 8998
imp 8996 8999
all 9000
all 9001
all 9002
all 9003
spec 3100 844 3101
spec 9004 112 9005
spec 8965 435 9006
spec 8923 17 9007
spec 8880 973 9008
spec 8837 1 9009
mp 8795 9010 2165
mp 8770 9011 2165
mp 1796 9012 2165
mp 7361 9013 8385
mp 2162 9014 2165
refl 8426
law 9016
subst 8769 8426 17 9015 9017
subst 8768 17 8426 9018 8675
subst 8683 17 8423 8765 9019
subst 8436 8439 7306 8680 9020
* 5 112
* 1 9022
* 112 435
* 5 9024
* 1 9025
* 435 583
* 112 9027
* 5 9028
* 1 9029
* 5 8487
* 1 9031
* 127 435
* 5 9033
* 1 9034
* 127 9027
* 5 9036
* 1 9037
* 127 583
* 5 9039
* 1 9040
+ 9038 9041
+ 9035 9042
+ 3405 9043
+ 9032 9044
+ 9030 9045
+ 9026 9046
+ 9023 9047
= 1 8435
+ 9030 9032
+ 9026 9050
+ 9023 9051
+ 9044 9052
* 17 9027
* 5 9054
* 583 590
* 435 9056
* 17 9057
* 5 9058
* 435 590
* 17 9060
* 5 9061
+ 9059 9062
+ 9055 9063
+ 6349 9064
* 17 127
* 5 9066
* 17 9039
* 5 9068
* 127 9056
* 17 9070
* 5 9071
* 127 590
* 17 9073
* 5 9074
+ 9072 9075
+ 9069 9076
+ 9067 9077
+ 9065 9078
= 9079 1
+ 9032 9043
+ 9030 9081
+ 9026 9082
+ 9023 9083
+ 3405 9084
+ 9075 9064
+ 9072 9086
+ 9069 9087
+ 9067 9088
+ 6349 9089
= 9090 1
+ 3405 9083
+ 9023 9092
+ 6349 9088
+ 9067 9094
+ 9067 1
= 9095 9096
= 9094 1
+ 3405 9082
+ 9026 9099
+ 6349 9087
+ 9069 9101
+ 9069 1
= 9102 9103
= 9101 1
+ 3405 9081
+ 9030 9106
+ 6349 9086
+ 9072 9108
+ 9072 1
= 9109 9110
+ 9075 1
+ 6349 9112
+ 6349 1
+ 9075 9114
= 9113 9115
* 17 8487
+ 9117 8
+ 9117 1
+ 5 9119
= 9118 9120
all 9121
spec 34 3405 2165
spec 9122 9032 9123
spec 9116 9043 9124
refl 9107
law 9126
subst 9111 9106 9045 9125 9127
+ 6349 9110
+ 9072 9114
= 9129 9130
spec 9122 9030 9123
spec 9131 9081 9132
subst 9105 9107 9046 9128 9133
refl 9100
law 9135
subst 9104 9099 9046 9134 9136
+ 6349 9103
+ 9069 9114
= 9138 9139
spec 9122 9026 9123
spec 9140 9082 9141
subst 9098 9100 9047 9137 9142
refl 9093
law 9144
subst 9097 9092 9047 9143 9145
+ 6349 9096
+ 9067 9114
= 9147 9148
spec 9122 9023 9123
spec 9149 9083 9150
subst 9091 9093 9048 9146 9151
+ 9043 9052
+ 3405 9153
+ 9064 9078
+ 6349 9155
= 9156 9114
= 9155 1
+ 9032 9042
+ 9030 9159
+ 9026 9160
+ 9023 9161
+ 9035 9162
+ 9075 9063
+ 9072 9164
+ 9069 9165
+ 9067 9166
+ 9055 9167
= 9168 1
+ 9035 9161
+ 9023 9170
+ 9055 9166
+ 9067 9172
= 9173 9096
= 9172 1
+ 9035 9160
+ 9026 9176
+ 9055 9165
+ 9069 9178
= 9179 9103
= 9178 1
+ 9035 9159
+ 9030 9182
+ 9055 9164
+ 9072 9184
= 9185 9110
+ 9055 9112
+ 9055 1
+ 9075 9188
= 9187 9189
* 112 9056
* 17 9191
+ 9192 8
+ 9192 1
+ 5 9194
= 9193 9195
all 9196
spec 34 9035 2165
spec 9197 9032 9198
spec 9190 9042 9199
refl 9183
law 9201
subst 9186 9182 9081 9200 9202
+ 9055 9110
+ 9072 9188
= 9204 9205
spec 9197 9030 9198
spec 9206 9159 9207
subst 9181 9183 9082 9203 9208
refl 9177
law 9210
subst 9180 9176 9082 9209 9211
+ 9055 9103
+ 9069 9188
= 9213 9214
spec 9197 9026 9198
spec 9215 9160 9216
subst 9175 9177 9083 9212 9217
refl 9171
law 9219
subst 9174 9170 9083 9218 9220
+ 9055 9096
+ 9067 9188
= 9222 9223
spec 9197 9023 9198
spec 9224 9161 9225
subst 9169 9171 9084 9221 9226
+ 9042 9052
+ 9035 9228
+ 9063 9078
+ 9055 9230
= 9231 9188
= 9230 1
+ 9032 9041
+ 9030 9234
+ 9026 9235
+ 9023 9236
+ 9038 9237
+ 9075 9062
+ 9072 9239
+ 9069 9240
+ 9067 9241
+ 9059 9242
= 9243 1
+ 9038 9236
+ 9023 9245
+ 9059 9241
+ 9067 9247
= 9248 9096
= 9247 1
+ 9038 9235
+ 9026 9251
+ 9059 9240
+ 9069 9253
= 9254 9103
= 9253 1
+ 9038 9234
+ 9030 9257
+ 9059 9239
+ 9072 9259
= 9260 9110
+ 9059 9112
+ 9059 1
+ 9075 9263
= 9262 9264
* 590 761
* 583 9266
* 112 9267
* 17 9268
+ 9269 8
+ 9269 1
+ 5 9271
= 9270 9272
all 9273
spec 34 9038 2165
spec 9274 9032 9275
spec 9265 9041 9276
refl 9258
law 9278
subst 9261 9257 9159 9277 9279
+ 9059 9110
+ 9072 9263
= 9281 9282
spec 9274 9030 9275
spec 9283 9234 9284
subst 9256 9258 9160 9280 9285
refl 9252
law 9287
subst 9255 9251 9160 9286 9288
+ 9059 9103
+ 9069 9263
= 9290 9291
spec 9274 9026 9275
spec 9292 9235 9293
subst 9250 9252 9161 9289 9294
refl 9246
law 9296
subst 9249 9245 9161 9295 9297
+ 9059 9096
+ 9067 9263
= 9299 9300
spec 9274 9023 9275
spec 9301 9236 9302
subst 9244 9246 9162 9298 9303
+ 9041 9052
+ 9038 9305
+ 9062 9078
+ 9059 9307
= 9308 9263
= 9307 1
+ 9041 9051
+ 9023 9311
+ 9062 9077
+ 9067 9313
= 9314 9096
= 9313 1
+ 9041 9050
+ 9026 9317
+ 9062 9076
+ 9069 9319
= 9320 9103
= 9319 1
+ 9041 9032
+ 9030 9323
+ 9062 9075
+ 9072 9325
= 9326 9110
+ 9062 1
+ 1 9062
= 9328 9329
spec 15 9041 2165
spec 9330 9032 9331
refl 9324
law 9333
subst 9327 9323 9234 9332 9334
+ 9062 9110
+ 9072 9328
= 9336 9337
* 583 761
* 112 9339
* 17 9340
+ 9341 8
+ 9341 1
+ 5 9343
= 9342 9344
all 9345
spec 34 9041 2165
spec 9346 9030 9347
spec 9338 9032 9348
subst 9322 9324 9235 9335 9349
refl 9318
law 9351
subst 9321 9317 9235 9350 9352
+ 9062 9103
+ 9069 9328
= 9354 9355
spec 9346 9026 9347
spec 9356 9050 9357
subst 9316 9318 9236 9353 9358
refl 9312
law 9360
subst 9315 9311 9236 9359 9361
+ 9062 9096
+ 9067 9328
= 9363 9364
spec 9346 9023 9347
spec 9365 9051 9366
subst 9310 9312 9237 9362 9367
refl 9306
law 9369
subst 9309 9305 9237 9368 9370
+ 9063 1
+ 9059 9328
= 9372 9373
+ 9269 5
+ 9375 1
= 9376 9270
all 9377
spec 23 9038 2165
spec 9378 9041 9379
spec 9374 9052 9380
subst 9233 9306 9238 9371 9381
subst 9233 9238 9162 9304 9382
refl 9229
law 9384
subst 9232 9228 9162 9383 9385
+ 9064 1
+ 9055 9372
= 9387 9388
+ 9192 5
+ 9390 1
= 9391 9193
all 9392
spec 23 9035 2165
spec 9393 9042 9394
spec 9389 9052 9395
subst 9158 9229 9163 9386 9396
subst 9158 9163 9084 9227 9397
refl 9154
law 9399
subst 9157 9153 9084 9398 9400
+ 9065 1
+ 6349 9387
= 9402 9403
+ 9117 5
+ 9405 1
= 9406 9118
all 9407
spec 23 3405 2165
spec 9408 9043 9409
spec 9404 9052 9410
subst 9080 9154 9085 9401 9411
subst 9080 9085 9048 9152 9412
+ 9044 8427
+ 9065 8434
= 9415 9402
= 8434 1
+ 9023 9032
* 8260 9418
+ 9067 9075
* 8143 9420
= 9421 1
+ 9026 9030
+ 9418 9423
+ 9069 9072
+ 9420 9425
= 9426 1
+ 9032 9423
+ 9023 9428
+ 9075 9425
+ 9067 9430
= 9431 9096
= 9430 1
+ 9032 9030
+ 9026 9434
+ 9075 9072
+ 9069 9436
= 9437 9103
+ 1 9075
= 9112 9439
spec 15 9032 2165
spec 9440 9030 9441
refl 9435
law 9443
subst 9438 9434 9050 9442 9444
+ 9075 9103
+ 9069 9112
= 9446 9447
* 435 761
* 112 9449
* 17 9450
+ 9451 8
+ 9451 1
+ 5 9453
= 9452 9454
all 9455
spec 34 9032 2165
spec 9456 9026 9457
spec 9448 9030 9458
subst 9433 9435 9051 9445 9459
refl 9429
law 9461
subst 9432 9428 9051 9460 9462
+ 9420 1
+ 9067 9112
= 9464 9465
* 17 9024
+ 9467 5
+ 9468 1
+ 9467 8
= 9469 9470
all 9471
spec 23 9023 2165
spec 9472 9032 9473
spec 9466 9423 9474
subst 9427 9429 9052 9463 9475
* 51 9418
* 435 9418
+ 9477 9478
* 51 9420
* 583 9420
+ 9480 9481
= 9482 1
+ 9418 9478
+ 9420 9481
= 9485 9464
= 9481 1
* 435 9023
* 435 9032
+ 9488 9489
* 583 9067
* 583 9075
+ 9491 9492
= 9493 1
+ 9026 9489
+ 9069 9492
= 9496 9103
= 9492 1
* 435 9031
* 1 9499
* 583 9074
* 5 9501
= 9502 59
= 9501 1
* 435 8487
* 5 9505
* 583 9073
* 17 9507
= 9508 70
= 9507 1
* 9024 583
* 9039 1
* 127 6339
= 9512 9513
all 3490
spec 86 112 2165
spec 9515 435 9516
spec 9514 583 9517
* 435 112
* 9519 583
* 583 127
* 9521 590
= 9522 6973
spec 6360 112 6361
refl 9520
law 9525
subst 9523 9519 9024 9524 9526
= 1 9522
* 9521 1
* 583 3442
= 9529 9530
spec 6389 112 6390
spec 9531 583 9532
subst 9528 9520 9505 9533 9526
subst 9510 9520 9511 9527 9534
subst 9510 9511 9028 9518 9535
refl 9506
law 9537
subst 9509 9505 9028 9536 9538
* 3410 8487
spec 6370 8487 6371
* 3444 8487
* 6373 9073
* 1 9073
= 9543 9544
refl 9542
law 9546
subst 9545 3444 3410 6377 9547
= 1 9543
spec 6384 8487 6391
subst 9549 9542 9499 9550 9547
subst 9504 9542 9540 9548 9551
subst 9504 9540 9506 9541 9552
subst 9504 9506 9029 9539 9553
refl 9500
law 9555
subst 9503 9499 9029 9554 9556
* 3422 9031
* 6993 1
* 5 6339
= 9559 9560
spec 85 435 3418
spec 9561 9031 9562
* 3129 9031
* 3491 9074
* 1 9074
= 9565 9566
spec 6360 1 6361
refl 9564
law 9569
subst 9567 3129 3422 9568 9570
= 1 9565
spec 6389 1 6390
spec 3494 9031 9573
subst 9572 9564 9489 9574 9570
subst 9498 9564 9558 9571 9575
subst 9498 9558 9500 9563 9576
subst 9498 9500 9030 9557 9577
refl 9495
law 9579
subst 9497 9489 9030 9578 9580
+ 1 9492
= 9493 9582
= 9491 1
* 435 9022
* 1 9585
* 583 9066
* 5 9587
= 9588 59
= 9587 1
* 5 9519
* 17 9521
= 9592 70
refl 9591
law 9594
subst 9593 9519 9024 9524 9595
* 3410 112
spec 6370 112 6371
* 3444 112
* 6373 127
= 9600 3408
refl 9599
law 9602
subst 9601 3444 3410 6377 9603
= 1 9600
spec 6384 112 6391
subst 9605 9599 9585 9606 9603
subst 9590 9599 9597 9604 9607
subst 9590 9597 9591 9598 9608
subst 9590 9591 9025 9596 9609
refl 9586
law 9611
subst 9589 9585 9025 9610 9612
* 3422 9022
spec 9561 9022 9562
* 3129 9022
* 3491 9066
* 1 9066
= 9617 9618
refl 9616
law 9620
subst 9619 3129 3422 9568 9621
= 1 9617
spec 3494 9022 9573
subst 9623 9616 9488 9624 9621
subst 9584 9616 9614 9622 9625
subst 9584 9614 9586 9615 9626
subst 9584 9586 9026 9613 9627
refl 9490
law 9629
subst 9583 9488 9026 9628 9630
subst 9494 9495 9423 9581 9631
* 583 9096
+ 9491 6339
= 9633 9634
* 590 8
+ 6385 6338
= 9636 9637
all 9638
spec 74 435 2165
spec 9639 9023 9640
spec 9635 9032 9641
subst 9487 9490 9423 9632 9642
refl 9484
law 9644
subst 9486 9478 9423 9643 9645
+ 1 9481
= 9482 9647
= 9480 1
* 51 9023
* 51 9032
+ 9650 9651
* 51 9067
* 51 9075
+ 9653 9654
= 9655 1
+ 9023 9651
+ 9067 9654
= 9658 9096
spec 56 9032 2165
refl 9657
law 9661
subst 9659 9651 9032 9660 9662
+ 1 9654
= 9655 9664
spec 56 9023 2165
refl 9652
law 9667
subst 9665 9650 9023 9666 9668
subst 9656 9657 9418 9663 9669
* 51 9096
+ 9653 55
= 9671 9672
* 51 8
+ 233 55
= 9674 9675
all 9676
spec 74 51 2165
spec 9677 9023 9678
spec 9673 9032 9679
subst 9649 9652 9418 9670 9680
refl 9479
law 9682
subst 9648 9477 9418 9681 9683
subst 9483 9484 9424 9646 9684
spec 8631 9418 8632
subst 9422 9479 9424 9685 9686
subst 9422 9424 9052 9476 9687
* 8260 8426
* 8143 8433
= 9690 8629
= 8433 1
* 1 6993
+ 64 9693
* 9694 112
* 5 6995
+ 3414 9696
* 9697 127
= 9698 1
* 64 112
* 9693 112
+ 9700 9701
* 3414 127
* 9696 127
+ 9703 9704
= 9705 1
+ 9023 9701
+ 9067 9704
= 9708 9096
= 9704 1
* 6993 112
* 1 9711
* 6995 127
* 5 9713
= 9714 59
= 9713 1
* 5 6356
* 590 127
* 17 9718
= 9719 70
spec 6987 112 6988
refl 9717
law 9722
subst 9720 6356 8487 9721 9723
spec 6998 112 6999
subst 9716 9717 9031 9724 9725
refl 9712
law 9727
subst 9715 9711 9031 9726 9728
* 9696 1
* 5 6996
= 9730 9731
spec 85 6993 3418
spec 9732 112 9733
subst 9710 9712 9032 9729 9734
refl 9707
law 9736
subst 9709 9701 9032 9735 9737
+ 1 9704
= 9705 9739
spec 3417 112 3419
refl 9702
law 9742
subst 9740 9700 9023 9741 9743
subst 9706 9707 9418 9738 9744
* 9697 1
+ 3415 9730
= 9746 9747
+ 6353 5
* 9749 1
+ 6407 59
= 9750 9751
all 9752
spec 80 64 2165
spec 9753 9693 9754
spec 9748 112 9755
subst 9699 9702 9418 9745 9756
= 8433 3408
= 8432 1
+ 5 6993
* 9760 1
+ 17 6995
* 9762 5
= 9763 1
+ 59 9559
* 6995 5
+ 69 9766
= 9767 1
+ 64 9559
+ 3414 9766
+ 3414 1
= 9770 9771
= 9766 1
* 5 6359
* 5 590
* 17 9775
= 9776 1
* 64 583
spec 3417 583 3419
* 69 590
= 9780 6973
refl 2564
law 9782
subst 9781 59 64 3427 9783
= 1 9780
spec 84 583 3437
subst 9785 2564 9774 9786 9783
subst 9777 2564 9778 9784 9787
subst 9777 9778 9693 9779 9788
* 17 6385
= 9790 70
spec 6987 1 6988
refl 9560
law 9793
subst 9791 6339 6359 9792 9794
spec 6998 1 6999
subst 9773 9560 9774 9795 9796
subst 9773 9774 9693 9789 9797
refl 9769
law 9799
subst 9772 9559 9693 9798 9800
+ 1 9766
= 9767 9802
refl 9765
law 9804
subst 9803 59 64 3427 9805
subst 9768 9769 9694 9801 9806
* 9762 1
+ 70 6996
= 9808 9809
* 135 1
+ 324 59
= 9811 9812
all 9813
spec 80 5 2165
spec 9814 6993 9815
spec 9810 1 9816
subst 9764 9765 9694 9807 9817
= 8432 64
= 7306 1
* 8143 5
* 8214 17
= 9822 1
+ 233 3491
+ 8463 7002
= 9825 1
+ 5 3491
+ 17 7002
= 9828 25
refl 9827
law 9830
subst 9829 3491 6993 7005 9831
+ 1 7002
= 9825 9833
spec 56 5 2165
refl 9824
law 9836
subst 9834 233 5 9835 9837
subst 9826 9827 9760 9832 9838
spec 8665 5 8666
subst 9823 9824 9760 9839 9840
= 7306 3424
refl 973
law 9843
subst 9842 844 8143 8251 9844
subst 9820 9821 9760 9841 9845
refl 8425
law 9847
subst 9819 973 9760 9846 9848
subst 9759 9761 9694 9818 9849
subst 9758 8425 9694 9850 9017
subst 9692 9695 9418 9757 9851
refl 9689
law 9853
subst 9691 8426 9418 9852 9854
* 1 8433
= 8434 9856
refl 8427
law 9858
subst 9857 634 8260 8309 9859
subst 9417 9689 9419 9855 9860
subst 9417 9419 9052 9688 9861
refl 9414
law 9863
subst 9416 8427 9052 9862 9864
+ 1 8434
= 8435 9866
= 8431 1
+ 3405 9035
* 8143 9869
+ 6349 9055
* 8214 9871
= 9872 1
+ 9869 9042
+ 9871 1
+ 6349 9188
= 9875 9876
spec 9408 9035 9409
spec 9877 9042 9878
* 51 9869
* 583 9869
+ 9880 9881
* 51 9871
* 590 9871
+ 9883 9884
= 9885 1
+ 9869 9881
+ 9871 9884
= 9888 9875
= 9884 1
+ 9041 9038
spec 9330 9038 9331
* 583 3405
* 583 9035
+ 9893 9894
* 590 6349
* 590 9055
+ 9896 9897
= 9898 1
+ 9041 9894
+ 9062 9897
= 9901 9328
= 9897 1
* 583 9034
* 1 9904
* 590 9054
* 5 9906
= 9907 59
= 9906 1
* 583 9033
* 5 9910
* 590 9027
* 17 9912
= 9913 70
= 9912 1
* 583 435
* 127 9916
* 590 583
* 435 9918
= 9919 3129
spec 6987 435 6988
refl 9917
law 9922
subst 9920 9916 9027 9921 9923
* 9039 435
* 9060 1
* 435 6338
= 9926 9927
spec 3495 583 3496
spec 9928 435 9929
* 9521 435
* 590 435
* 9932 583
= 9933 6359
spec 6987 127 6988
refl 9931
law 9936
subst 9934 9521 9039 9935 9937
= 1 9933
* 9932 1
* 590 3129
= 9940 9941
spec 7017 127 7018
spec 9942 435 9943
subst 9939 9931 9910 9944 9937
subst 9915 9931 9925 9938 9945
subst 9915 9925 9917 9930 9946
subst 9915 9917 9036 9924 9947
refl 9911
law 9949
subst 9914 9910 9036 9948 9950
* 6993 9033
spec 6998 9033 6999
* 3491 9033
* 7002 9027
* 1 9027
= 9955 9956
refl 9954
law 9958
subst 9957 3491 6993 7005 9959
= 1 9955
spec 7012 9033 7019
subst 9961 9954 9904 9962 9959
subst 9909 9954 9952 9960 9963
subst 9909 9952 9911 9953 9964
subst 9909 9911 9037 9951 9965
refl 9905
law 9967
subst 9908 9904 9037 9966 9968
* 6359 9034
* 9775 1
* 5 6338
= 9971 9972
spec 85 583 3418
spec 9973 9034 9974
* 6339 9034
* 6385 9054
* 1 9054
= 9977 9978
refl 9976
law 9980
subst 9979 6339 6359 9792 9981
= 1 9977
spec 7017 1 7018
spec 6388 9034 9984
subst 9983 9976 9894 9985 9981
subst 9903 9976 9970 9982 9986
subst 9903 9970 9905 9975 9987
subst 9903 9905 9038 9969 9988
refl 9900
law 9990
subst 9902 9894 9038 9989 9991
+ 1 9897
= 9898 9993
= 9896 1
* 583 2344
* 1 9996
* 590 3130
* 5 9998
= 9999 59
= 9998 1
* 5 9521
* 17 9932
= 10003 70
refl 10002
law 10005
subst 10004 9521 9039 9935 10006
* 6993 127
spec 6998 127 6999
* 3491 127
* 7002 435
= 10011 3422
refl 10010
law 10013
subst 10012 3491 6993 7005 10014
= 1 10011
spec 7012 127 7019
subst 10016 10010 9996 10017 10014
subst 10001 10010 10008 10015 10018
subst 10001 10008 10002 10009 10019
subst 10001 10002 9040 10007 10020
refl 9997
law 10022
subst 10000 9996 9040 10021 10023
* 6359 2344
spec 9973 2344 9974
* 6339 2344
* 6385 3130
* 1 3130
= 10028 10029
refl 10027
law 10031
subst 10030 6339 6359 9792 10032
= 1 10028
spec 6388 2344 9984
subst 10034 10027 9893 10035 10032
subst 9995 10027 10025 10033 10036
subst 9995 10025 9997 10026 10037
subst 9995 9997 9041 10024 10038
refl 9895
law 10040
subst 9994 9893 9041 10039 10041
subst 9899 9900 9891 9992 10042
* 590 9114
+ 9896 6338
= 10044 10045
* 761 8
* 761 1
+ 7013 10048
= 10047 10049
all 10050
spec 74 583 2165
spec 10051 3405 10052
spec 10046 9035 10053
subst 9890 9895 9891 10043 10054
subst 9890 9891 9042 9892 10055
refl 9887
law 10057
subst 9889 9881 9042 10056 10058
+ 1 9884
= 9885 10060
= 9883 1
* 51 3405
* 51 9035
+ 10063 10064
* 51 6349
* 51 9055
+ 10066 10067
= 10068 1
+ 3405 10064
+ 6349 10067
= 10071 9114
spec 56 9035 2165
refl 10070
law 10074
subst 10072 10064 9035 10073 10075
+ 1 10067
= 10068 10077
spec 56 3405 2165
refl 10065
law 10080
subst 10078 10063 3405 10079 10081
subst 10069 10070 9869 10076 10082
* 51 9114
+ 10066 55
= 10084 10085
spec 9677 3405 9678
spec 10086 9035 10087
subst 10062 10065 9869 10083 10088
refl 9882
law 10090
subst 10061 9880 9869 10089 10091
subst 9886 9887 9874 10059 10092
spec 8665 9869 8666
subst 9873 9882 9874 10093 10094
subst 9873 9874 9044 9879 10095
* 8143 8423
* 8214 8430
= 10098 8663
= 8430 1
* 1 3410
+ 64 10101
* 10102 127
+ 3414 6969
* 10104 435
= 10105 1
* 10101 127
+ 3413 10107
* 6969 435
+ 6406 10109
= 10110 1
+ 3405 10107
+ 6349 10109
= 10113 9114
= 10109 1
* 3410 127
* 1 10116
* 6367 435
* 5 10118
= 10119 59
= 10118 1
* 5 2342
* 17 9916
= 10123 70
spec 6360 127 6361
refl 10122
law 10126
subst 10124 2342 9033 10125 10127
spec 6370 127 6371
subst 10121 10122 9034 10128 10129
refl 10117
law 10131
subst 10120 10116 9034 10130 10132
* 6969 1
* 5 6368
= 10134 10135
spec 85 3410 3418
spec 10136 127 10137
subst 10115 10117 9035 10133 10138
refl 10112
law 10140
subst 10114 10107 9035 10139 10141
+ 1 10109
= 10110 10143
refl 10108
law 10145
subst 10144 3413 3405 3420 10146
subst 10111 10112 9869 10142 10147
* 10104 1
+ 3415 10134
= 10149 10150
spec 9753 10101 9754
spec 10151 127 10152
subst 10106 10108 9869 10148 10153
= 8430 3422
= 8429 1
+ 1 3422
* 5 10157
* 17 9760
= 10159 1
* 5 3422
+ 59 10161
* 17 6993
+ 69 10163
= 10164 1
+ 64 10161
+ 3414 10163
= 10167 9771
= 10163 1
* 64 435
spec 3417 435 3419
= 6343 6359
refl 1539
law 10173
subst 10172 59 64 3427 10174
= 1 6343
spec 84 435 3437
subst 10176 1539 10161 10177 10174
subst 10169 1539 10170 10175 10178
subst 10169 10170 10101 10171 10179
refl 10166
law 10181
subst 10168 10161 10101 10180 10182
+ 1 10163
= 10164 10184
refl 10162
law 10186
subst 10185 59 64 3427 10187
subst 10165 10166 10102 10183 10188
* 112 8
+ 148 324
= 10190 10191
all 10192
spec 74 5 2165
spec 10193 1 10194
spec 72 3422 10195
subst 10160 10162 10102 10189 10196
= 8429 70
= 973 1
* 8260 1
= 9821 1
+ 55 3129
= 9824 1
+ 1 3129
= 9827 8
refl 10204
law 10206
subst 10205 3129 3422 9568 10207
+ 1 3491
= 9824 10209
spec 56 1 2165
refl 10202
law 10212
subst 10210 55 1 10211 10213
subst 10203 10204 10157 10208 10214
spec 8631 1 8632
subst 10201 10202 10157 10215 10216
= 973 64
refl 7303
law 10219
subst 10218 634 8260 8309 10220
subst 10199 10200 10157 10217 10221
refl 8422
law 10223
subst 10198 7303 10157 10222 10224
subst 10156 10158 10102 10197 10225
subst 10155 8422 10102 10226 8764
subst 10100 10103 9869 10154 10227
refl 10097
law 10229
subst 10099 8423 9869 10228 10230
* 1 8430
= 8431 10232
refl 8424
law 10234
subst 10233 844 8143 8251 10235
subst 9868 10097 9870 10231 10236
subst 9868 9870 9044 10096 10237
refl 8428
law 10239
subst 9867 8424 9044 10238 10240
subst 8436 9414 9053 9865 10241
subst 8436 9053 9048 9413 10242
subst 9049 8428 9048 10243 10240
* 5 9027
* 1 10245
+ 10246 9693
+ 10101 10247
+ 64 10248
+ 112 127
* 10249 10250
* 17 9056
* 5 10252
+ 10253 9696
+ 6969 10254
+ 3414 10255
+ 127 435
* 10256 10257
= 10258 1
+ 9023 3405
+ 10260 9083
+ 9067 6349
+ 10262 9088
= 10263 1
+ 10262 1
= 10265 9148
spec 9472 3405 9473
spec 10266 9083 10267
subst 10264 9093 9048 9146 10268
* 64 10250
* 10248 10250
+ 10270 10271
* 3414 10257
* 10255 10257
+ 10273 10274
= 10275 1
+ 10260 10271
+ 10262 10274
= 10278 10265
= 10274 1
+ 9026 9035
+ 10281 9160
+ 9069 9055
+ 10283 9165
= 10284 1
+ 10283 1
= 10286 9214
* 112 9060
* 17 10288
+ 10289 5
+ 10290 1
+ 10289 8
= 10291 10292
all 10293
spec 23 9026 2165
spec 10294 9035 10295
spec 10287 9160 10296
subst 10285 9177 9083 9212 10297
* 10101 10250
* 10247 10250
+ 10299 10300
* 6969 10257
* 10254 10257
+ 10302 10303
= 10304 1
+ 10281 10300
+ 10283 10303
= 10307 10286
= 10303 1
+ 9030 9038
+ 10310 9234
+ 9072 9059
+ 10312 9239
= 10313 1
+ 10312 1
= 10315 9282
* 435 9266
* 112 10317
* 17 10318
+ 10319 5
+ 10320 1
+ 10319 8
= 10321 10322
all 10323
spec 23 9030 2165
spec 10324 9038 10325
spec 10316 9234 10326
subst 10314 9258 9160 9280 10327
* 10246 10250
* 9693 10250
+ 10329 10330
* 10253 10257
* 9696 10257
+ 10332 10333
= 10334 1
+ 10310 10330
+ 10312 10333
= 10337 10315
= 10333 1
* 9693 127
+ 9701 10340
* 9696 435
+ 9704 10342
= 10343 1
+ 9032 10340
+ 9075 10342
= 10346 9112
= 10342 1
* 1 10008
* 6995 435
* 5 10350
= 10351 59
= 10350 1
subst 10353 10002 9040 10007 10009
refl 10349
law 10355
subst 10352 10008 9040 10354 10356
spec 9732 127 9733
subst 10348 10349 9041 10357 10358
refl 10345
law 10360
subst 10347 10340 9041 10359 10361
+ 1 10342
= 10343 10363
refl 10341
law 10365
subst 10364 9701 9032 9735 10366
subst 10344 10345 9234 10362 10367
* 9696 128
+ 9704 9730
= 10369 10370
* 112 761
* 17 10372
* 10373 8
* 10373 5
* 10373 1
+ 10375 10376
= 10374 10377
all 10378
spec 74 9693 2165
spec 10379 112 10380
spec 10371 127 10381
subst 10339 10341 9234 10368 10382
refl 10336
law 10384
subst 10338 10330 9234 10383 10385
+ 1 10333
= 10334 10387
= 10332 1
* 10246 112
* 10246 127
+ 10390 10391
* 10253 127
* 10253 435
+ 10393 10394
= 10395 1
+ 9030 10391
+ 9072 10394
= 10398 9110
= 10394 1
* 10245 127
* 1 10401
* 10252 435
* 5 10403
= 10404 59
= 10403 1
* 9027 127
* 5 10407
* 9056 435
* 17 10409
= 10410 70
= 10409 1
* 435 9039
* 583 9060
= 10414 1
* 9033 583
* 9027 1
* 435 6339
= 10417 10418
spec 3495 435 3496
spec 10419 583 10420
* 2342 583
* 9916 590
= 10423 6973
refl 10422
law 10425
subst 10424 2342 9033 10125 10426
= 1 10423
* 9916 1
* 583 3129
= 10429 10430
spec 6389 127 6390
spec 10431 583 10432
subst 10428 10422 10413 10433 10426
subst 10415 10422 10416 10427 10434
subst 10415 10416 9036 10421 10435
* 435 9521
* 583 9932
= 10438 6339
refl 10437
law 10440
subst 10439 9521 9039 9935 10441
* 9056 1
* 583 6338
= 10443 10444
spec 6389 583 6390
spec 10445 127 10446
subst 10412 10437 10413 10442 10447
subst 10412 10413 9036 10436 10448
refl 10408
law 10450
subst 10411 10407 9036 10449 10451
* 10252 1
* 17 10443
= 10453 10454
spec 3435 9027 3436
spec 10455 127 10456
subst 10406 10408 9037 10452 10457
refl 10402
law 10459
subst 10405 10401 9037 10458 10460
* 10253 1
* 5 10453
= 10462 10463
spec 85 10245 3418
spec 10464 127 10465
subst 10400 10402 9038 10461 10466
refl 10397
law 10468
subst 10399 10391 9038 10467 10469
+ 1 10394
= 10395 10471
= 10393 1
* 10245 112
* 1 10474
* 10252 127
* 5 10476
= 10477 59
= 10476 1
* 9027 112
* 5 10480
* 9056 127
* 17 10482
= 10483 70
= 10482 1
* 435 6356
* 583 9718
= 10487 6339
refl 10486
law 10489
subst 10488 6356 8487 9721 10490
spec 10445 112 10446
subst 10485 10486 9505 10491 10492
subst 10485 9505 9028 9536 10493
refl 10481
law 10495
subst 10484 10480 9028 10494 10496
spec 10455 112 10456
subst 10479 10481 9029 10497 10498
refl 10475
law 10500
subst 10478 10474 9029 10499 10501
spec 10464 112 10465
subst 10473 10475 9030 10502 10503
refl 10392
law 10505
subst 10472 10390 9030 10504 10506
subst 10396 10397 10310 10470 10507
* 10253 128
+ 10393 10462
= 10509 10510
* 112 9266
* 17 10512
* 10513 8
* 10513 5
* 10513 1
+ 10515 10516
= 10514 10517
all 10518
spec 74 10246 2165
spec 10519 112 10520
spec 10511 127 10521
subst 10389 10392 10310 10508 10522
refl 10331
law 10524
subst 10388 10329 10310 10523 10525
subst 10335 10336 10311 10386 10526
* 10254 1
+ 10462 9730
= 10528 10529
+ 10513 5
* 10531 1
+ 10516 59
= 10532 10533
all 10534
spec 80 10246 2165
spec 10535 9693 10536
spec 10530 10250 10537
subst 10309 10331 10311 10527 10538
subst 10309 10311 9160 10328 10539
refl 10306
law 10541
subst 10308 10300 9160 10540 10542
+ 1 10303
= 10304 10544
= 10302 1
* 10101 112
+ 10547 10107
* 6969 127
+ 10549 10109
= 10550 1
+ 9026 10107
+ 9069 10109
= 10553 9103
refl 10552
law 10555
subst 10554 10107 9035 10139 10556
= 10550 10143
= 10549 1
* 1 9597
* 6367 127
* 5 10561
= 10562 59
= 10561 1
subst 10564 9591 9025 9596 9598
refl 10560
law 10566
subst 10563 9597 9025 10565 10567
spec 10136 112 10137
subst 10559 10560 9026 10568 10569
refl 10548
law 10571
subst 10558 10547 9026 10570 10572
subst 10551 10552 10281 10557 10573
* 6969 128
+ 10549 10134
= 10575 10576
* 17 8556
* 10578 8
* 10578 5
* 10578 1
+ 10580 10581
= 10579 10582
all 10583
spec 74 10101 2165
spec 10584 112 10585
spec 10577 127 10586
subst 10546 10548 10281 10574 10587
refl 10301
law 10589
subst 10545 10299 10281 10588 10590
subst 10305 10306 10282 10543 10591
* 10255 1
+ 10134 10528
= 10593 10594
+ 10578 5
* 10596 1
+ 10581 59
= 10597 10598
all 10599
spec 80 10101 2165
spec 10600 10247 10601
spec 10595 10250 10602
subst 10280 10301 10282 10592 10603
subst 10280 10282 9083 10298 10604
refl 10277
law 10606
subst 10279 10271 9083 10605 10607
+ 1 10274
= 10275 10609
= 10273 1
+ 9700 3413
+ 9703 6406
= 10613 1
+ 9023 3413
+ 9067 6406
= 10616 9096
refl 10615
law 10618
subst 10617 3413 3405 3420 10619
+ 1 6406
= 10613 10621
refl 10612
law 10623
subst 10622 9700 9023 9741 10624
subst 10614 10615 10260 10620 10625
* 3414 128
+ 9703 3415
= 10627 10628
* 6353 8
* 6353 5
+ 10631 6407
= 10630 10632
all 10633
spec 74 64 2165
spec 10634 112 10635
spec 10629 127 10636
subst 10611 10612 10260 10626 10637
refl 10272
law 10639
subst 10610 10270 10260 10638 10640
subst 10276 10277 10261 10608 10641
* 10256 1
+ 3415 10593
= 10643 10644
spec 9753 10248 9754
spec 10645 10250 10646
subst 10259 10272 10261 10642 10647
subst 10259 10261 9048 10269 10648
* 10249 892
* 10256 1686
= 10651 10643
+ 1 435
= 4203 10653
spec 15 127 2165
spec 10654 112 10655
refl 10650
law 10657
subst 10652 892 10250 10656 10658
* 1 1686
= 8420 10660
= 8419 1
* 9760 10157
* 9762 9760
= 10664 1
+ 10102 10247
+ 10104 1
+ 6969 1
+ 3414 10668
= 10667 10669
+ 9749 1
+ 6353 8
= 10671 10672
all 10673
spec 23 64 2165
spec 10674 10101 10675
spec 10670 10247 10676
* 6993 10157
+ 10158 10678
* 6995 9760
+ 10159 10680
= 10681 1
+ 10102 10678
+ 10104 10680
= 10684 10667
= 10680 1
+ 9693 10246
+ 9696 1
+ 1 9696
= 10688 10689
spec 15 9693 2165
spec 10690 10246 10691
* 6993 3422
+ 9559 10693
* 6995 6993
+ 9766 10695
= 10696 1
+ 9693 10693
+ 9696 10695
= 10699 10688
= 10695 1
* 5 9956
* 5 9056
* 17 10703
= 10704 1
* 64 9027
spec 3417 9027 3419
* 59 9027
* 69 9056
* 1 9056
= 10709 10710
refl 10708
law 10712
subst 10711 59 64 3427 10713
= 1 10709
spec 84 9027 3437
subst 10715 10708 10702 10716 10713
subst 10705 10708 10706 10714 10717
subst 10705 10706 10246 10707 10718
* 583 3422
* 5 10720
* 590 6993
* 17 10722
= 10723 70
= 10722 1
* 1 9916
* 5 9918
= 10727 59
refl 10726
law 10729
subst 10728 9916 9027 9921 10730
* 6359 435
spec 9973 435 9974
* 6339 435
* 6385 583
= 10735 6359
refl 10734
law 10737
subst 10736 6339 6359 9792 10738
= 1 10735
spec 6388 435 9984
subst 10740 10734 10720 10741 10738
subst 10725 10734 10732 10739 10742
subst 10725 10732 10726 10733 10743
subst 10725 10726 9956 10731 10744
refl 10721
law 10746
subst 10724 10720 9956 10745 10747
spec 6998 3422 6999
subst 10701 10721 10702 10748 10749
subst 10701 10702 10246 10719 10750
refl 10698
law 10752
subst 10700 10693 10246 10751 10753
+ 1 10695
= 10696 10755
refl 10694
law 10757
subst 10756 9559 9693 9798 10758
subst 10697 10698 10687 10754 10759
* 6995 8
+ 9766 6996
= 10761 10762
* 10372 8
* 10372 5
* 10372 1
+ 10765 10766
= 10764 10767
all 10768
spec 74 6993 2165
spec 10769 1 10770
spec 10763 3422 10771
subst 10686 10694 10687 10760 10772
subst 10686 10687 10247 10692 10773
refl 10683
law 10775
subst 10685 10678 10247 10774 10776
+ 1 10680
= 10681 10778
refl 10679
law 10780
subst 10779 10158 10102 10197 10781
subst 10682 10683 10666 10777 10782
spec 9810 10157 9816
subst 10665 10679 10666 10783 10784
subst 10665 10666 10249 10677 10785
* 9760 7303
* 9762 973
= 10788 9808
refl 10787
law 10790
subst 10789 7303 10157 10222 10791
* 1 973
= 8419 10793
refl 7304
law 10795
subst 10794 973 9760 9846 10796
subst 10662 10787 10663 10792 10797
subst 10662 10663 10249 10786 10798
refl 7305
law 10800
subst 10661 7304 10249 10799 10801
subst 8421 10650 10251 10659 10802
subst 8421 10251 9048 10649 10803
subst 8421 9048 8428 10244 10804
subst 8421 8428 7306 9021 10805
mp 7307 8418 10806
mp 7302 2165 10807
intro 10808
gen 10809
mp 2164 2166 10810
intro 10811
dne 10812
mp 7271 2165 10813
intro 10814
gen 10815
mp 2164 2166 10816
intro 10817
dne 10818
mp 7238 2165 10819
intro 10820
gen 10821
mp 2164 2166 10822
intro 10823
dne 10824
intro 10825
intro 10826
intro 10827
gen 10828
gen 10829
gen 10830
gen 10831
gen 10832
mp 1724 7213 10833
intro 10834
mp 1211 2165 2165
intro 10836
intro 10837
mp 1213 2165 10838
intro 10839
dne 10840
spec 1106 112 2165
mp 1034 10842 2165
intro 10843
mp 1108 10841 10844
= 3421 112
= 6347 127
* 2340 590
= 10848 435
* 2342 761
= 10850 583
* 9916 794
= 10852 1
= 1 590
= 2267 1122
imp 10855 89
all 10856
imp 10857 89
+ 1127 794
= 17 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10858 10864
imp 10865 89
imp 10866 89
imp 1118 10867
imp 10868 89
imp 10869 89
imp 247 10870
imp 10871 89
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
= 2490 2191
imp 10879 89
all 10880
imp 10881 89
+ 2196 894
= 17 10883
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 10882 10888
imp 10889 89
imp 10890 89
imp 2188 10891
imp 10892 89
imp 10893 89
imp 247 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
= 736 2191
imp 10903 89
all 10904
imp 10905 89
+ 2196 112
= 17 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
imp 10914 89
imp 2188 10915
imp 10916 89
imp 10917 89
imp 247 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
= 590 1
imp 10926 10927
imp 10902 10928
= 736 2288
imp 10930 89
all 10931
imp 10932 89
+ 2293 112
= 17 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10933 10939
imp 10940 89
imp 10941 89
imp 2285 10942
imp 10943 89
imp 10944 89
imp 247 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10953 104
imp 2563 10954
all 10955
spec 1441 894 2165
spec 10956 583 10957
spec 10929 17 10958
mp 10878 10959 2165
mp 1147 10960 2165
refl 583
law 10962
subst 10854 583 17 10961 10963
* 3422 794
= 10965 112
= 1 583
= 2168 1159
imp 10968 89
all 10969
imp 10970 89
+ 1164 761
= 17 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10971 10977
imp 10978 89
imp 10979 89
imp 1155 10980
imp 10981 89
imp 10982 89
imp 247 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
= 736 1122
imp 10992 89
all 10993
imp 10994 89
+ 1127 112
= 17 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10995 11001
imp 11002 89
imp 11003 89
imp 1118 11004
imp 11005 89
imp 11006 89
imp 247 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
= 583 1
imp 11015 11016
imp 10878 11017
imp 10926 104
imp 2407 11019
all 11020
spec 1441 794 2165
spec 11021 435 11022
spec 11018 5 11023
mp 10991 11024 2165
mp 1184 11025 2165
refl 435
law 11027
subst 10967 435 5 11026 11028
* 70 794
= 11030 112
= 1 435
= 1097 1513
imp 11033 89
all 11034
imp 11035 89
+ 1518 590
= 17 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11036 11042
imp 11043 89
imp 11044 89
imp 1510 11045
imp 11046 89
imp 11047 89
imp 247 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
= 2168 1478
imp 11057 89
all 11058
imp 11059 89
+ 1483 761
= 17 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11060 11066
imp 11067 89
imp 11068 89
imp 1475 11069
imp 11070 89
imp 11071 89
imp 247 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 2805 3538
imp 11080 11081
= 736 1159
imp 11083 89
all 11084
imp 11085 89
+ 1164 112
= 17 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11086 11092
imp 11093 89
imp 11094 89
imp 1155 11095
imp 11096 89
imp 11097 89
imp 247 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 104
imp 1184 11107
all 11108
spec 1441 590 2165
spec 11109 127 11110
spec 11082 1 11111
mp 11056 11112 2165
imp 582 286
all 11114
all 11115
* 369 5
s 11117
= 633 11118
imp 11119 89
all 11120
imp 11121 89
* 1 11118
+ 11123 127
= 17 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11122 11129
imp 11130 89
imp 11131 89
imp 11116 11132
imp 11133 89
imp 11134 89
imp 247 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
+ 794 590
= 1109 11144
+ 1 127
+ 1 761
= 11146 11147
= 127 761
imp 11148 11149
= 10653 13
= 435 5
imp 11151 11152
all 11153
spec 46 112 2165
spec 11154 590 11155
spec 11150 794 11156
+ 894 127
= 11158 1
+ 894 761
= 1 11160
refl 11144
law 11162
subst 11161 11144 894 2165 11163
subst 11159 894 11144 11164 2165
mp 11145 11157 11165
subst 11143 112 590 11166 2165
mp 2667 11113 11167
refl 127
law 11169
subst 11032 127 1 11168 11170
subst 11031 1 127 11171 2165
subst 10966 5 435 11029 11172
subst 10853 17 583 10964 11173
intro 11174
mp 1186 2165 2165
intro 11176
intro 11177
mp 1188 2165 11178
intro 11179
dne 11180
mp 1186 11175 11181
intro 11182
mp 999 2165 2165
intro 11184
intro 11185
mp 1188 2165 11186
intro 11187
dne 11188
mp 999 11183 11189
intro 11190
mp 1189 2165 2165
intro 11192
intro 11193
mp 1191 2165 11194
intro 11195
dne 11196
mp 1189 11191 11197
intro 11198
mp 1184 2165 2165
intro 11200
intro 11201
mp 1191 2165 11202
intro 11203
dne 11204
mp 1184 11199 11205
intro 11206
mp 1192 2165 2165
intro 11208
intro 11209
mp 1194 2165 11210
intro 11211
dne 11212
mp 1192 11207 11213
intro 11214
mp 1147 2165 2165
intro 11216
intro 11217
mp 1194 2165 11218
intro 11219
dne 11220
mp 1147 11215 11221
intro 11222
mp 1195 2165 2165
intro 11224
intro 11225
mp 1197 2165 11226
intro 11227
dne 11228
mp 1195 11223 11229
intro 11230
mp 1110 2165 2165
intro 11232
intro 11233
mp 1197 2165 11234
intro 11235
dne 11236
mp 1110 11231 11237
intro 11238
mp 1198 11239 2165
mp 10851 2165 11240
intro 11241
gen 11242
mp 1200 2165 11243
intro 11244
dne 11245
mp 10849 2165 11246
intro 11247
gen 11248
mp 1203 2165 11249
intro 11250
dne 11251
mp 10847 2165 11252
intro 11253
gen 11254
mp 1206 2165 11255
intro 11256
dne 11257
mp 10846 2165 11258
intro 11259
gen 11260
mp 1209 10845 11261
intro 11262
dne 11263
intro 11264
intro 11265
intro 11266
intro 11267
intro 11268
gen 11269
gen 11270
gen 11271
gen 11272
gen 11273
gen 11274
gen 11275
mp 1454 10835 11276
intro 11277
= 633 7122
imp 11279 89
all 11280
imp 11281 89
+ 7127 127
= 17 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11282 11288
imp 11289 89
imp 11290 89
imp 7120 11291
imp 11292 89
imp 11293 89
imp 247 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 7147 104
imp 11302 11303
all 11304
all 11305
imp 1441 11306
all 11307
imp 1341 104
imp 1282 11309
all 11310
all 11311
ind 1441
spec 1343 5 2165
mp 1282 11314 2165
subst 3565 51 1 7108 11315
intro 11316
intro 11317
gen 11318
gen 11319
mp 11312 11313 11320
= 17 374
imp 11322 89
imp 999 11323
imp 11324 89
imp 11325 89
all 11326
= 169 903
imp 11328 89
all 11329
imp 11330 89
imp 11331 286
all 11332
all 11333
* 4196 5
s 11335
= 736 11336
imp 11337 89
all 11338
imp 11339 89
* 1 11336
+ 11341 112
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11340 11347
imp 11348 89
imp 11349 89
imp 11334 11350
imp 11351 89
imp 11352 89
imp 247 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
= 5 642
imp 11362 89
imp 6308 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11361 11368
spec 1412 17 2165
spec 11369 5 11370
mp 11302 11371 2165
= 17 642
imp 11373 89
imp 6308 11374
imp 11375 89
imp 11376 89
all 11377
= 633 11336
imp 11379 89
all 11380
imp 11381 89
+ 11341 127
= 17 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11382 11388
imp 11389 89
imp 11390 89
imp 11334 11391
imp 11392 89
imp 11393 89
imp 247 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
= 169 1043
imp 11403 89
all 11404
imp 11405 89
imp 11406 286
all 11407
all 11408
* 4572 5
s 11410
= 736 11411
imp 11412 89
all 11413
imp 11414 89
* 1 11411
+ 11416 112
= 17 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11415 11422
imp 11423 89
imp 11424 89
imp 11409 11425
imp 11426 89
imp 11427 89
imp 247 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
= 5 7303
imp 11437 89
imp 2162 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11436 11443
spec 1412 112 2165
spec 11444 5 11445
mp 11402 11446 2165
= 8438 1
mp 11373 2165 2165
intro 11449
intro 11450
mp 11375 2165 11451
intro 11452
dne 11453
subst 4951 17 642 11454 4953
= 8438 7303
imp 2162 3565
imp 930 11457
imp 2482 104
imp 1820 11459
all 11460
spec 11461 5 2165
spec 11458 1 11462
= 112 639
imp 11464 89
imp 965 11465
mp 965 2165 2165
intro 11467
intro 11468
mp 11466 2165 11469
intro 11470
dne 11471
mp 965 11463 11472
mp 6308 2165 2165
intro 11474
intro 11475
mp 11375 2165 11476
intro 11477
dne 11478
mp 6308 11473 11479
refl 639
law 11481
subst 11456 5 1 11480 11482
subst 11448 642 17 11455 11483
mp 11464 2165 2165
intro 11485
intro 11486
mp 11466 2165 11487
intro 11488
dne 11489
subst 6346 639 17 11484 11490
mp 4923 2165 11491
intro 11492
gen 11493
mp 11378 11447 11494
intro 11495
dne 11496
mp 37 2165 11497
intro 11498
gen 11499
mp 11327 11372 11500
intro 11501
dne 11502
intro 11503
intro 11504
gen 11505
gen 11506
intro 11507
gen 11508
mp 11308 11321 11509
mp 1442 11278 11510
intro 11511
imp 11327 89
= 112 642
imp 11514 89
imp 6308 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
s 8438
= 7 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 5
= 112 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
imp 11534 89
all 11535
= 435 259
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 257 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
all 11546
spec 406 5 2165
spec 11547 1 11548
spec 404 112 11549
= 127 7303
imp 11551 89
imp 2162 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
spec 11555 1 2165
= 127 240
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 238 11563
imp 11564 89
= 583 259
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 257 11570
imp 11571 89
= 583 278
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 276 11577
imp 11578 89
imp 11572 11579
imp 969 11580
all 11581
all 11582
= 169 974
imp 11584 89
all 11585
imp 11586 89
+ 979 17
= 127 11588
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 11587 11593
imp 11594 89
imp 11595 89
imp 11583 11596
imp 11597 89
imp 11598 89
imp 11565 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
spec 6306 17 2165
s 8463
= 232 11606
imp 11607 89
all 11608
imp 11609 89
* 1 11606
+ 11611 51
= 112 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11610 11617
imp 11618 89
* 270 127
s 11620
= 269 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 267
= 435 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
imp 818 11634
imp 1372 11635
all 11636
all 11637
imp 11638 11535
imp 11639 89
imp 11640 89
imp 11619 11641
imp 11642 89
spec 11602 5 2165
mp 11619 2165 2165
= 7 455
imp 11646 89
all 11647
imp 11648 89
* 1 455
+ 11650 5
= 583 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11649 11656
imp 11657 89
+ 11118 1
* 3763 435
s 11660
= 11659 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 11117
= 583 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
imp 11658 11674
imp 4718 11675
* 270 583
s 11677
= 269 11678
imp 11679 89
all 11680
imp 11681 89
* 1 11678
+ 11683 267
= 590 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11682 11689
imp 11690 89
imp 599 11691
imp 11406 11692
all 11693
spec 11694 5 2165
spec 11676 1 11695
= 2174 938
imp 11697 89
all 11698
imp 11699 89
= 2377 5
imp 11701 89
all 11702
imp 11703 89
= 736 5
imp 11705 89
all 11706
imp 11707 89
imp 11704 11708
imp 4685 11709
imp 108 4932
imp 4005 11711
all 11712
spec 125 6 2165
spec 11713 583 11714
spec 11710 844 11715
mp 1372 11716 2165
spec 102 583 2165
mp 11700 11717 11718
mp 7117 11696 11719
mp 818 11720 2165
intro 11721
intro 11722
gen 11723
gen 11724
mp 11638 2165 11725
mp 11534 11726 2165
intro 11727
mp 11640 11645 11728
intro 11729
mp 11643 11644 11730
intro 11731
mp 11604 11605 11732
intro 11733
mp 6308 2165 11734
+ 1377 1
* 1643 17
s 11737
= 11736 11738
imp 11739 89
all 11740
imp 11741 89
* 1 11738
+ 11743 1376
= 112 11744
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 11742 11749
imp 11750 89
= 633 11738
imp 11752 89
all 11753
imp 11754 89
+ 11743 127
= 112 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11755 11761
imp 11762 89
* 4196 112
s 11764
= 902 11765
imp 11766 89
all 11767
imp 11768 89
* 1 11765
+ 11770 435
= 127 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11769 11776
imp 11777 89
= 7 11765
imp 11779 89
all 11780
imp 11781 89
+ 11770 5
= 127 11783
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
imp 11782 11788
imp 11789 89
imp 11790 6346
imp 11778 11791
* 4572 127
s 11793
= 169 11794
imp 11795 89
all 11796
imp 11797 89
* 1 11794
+ 11799 17
= 435 11800
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
imp 11798 11805
imp 11806 89
= 7 11794
imp 11808 89
all 11809
imp 11810 89
+ 11799 5
= 435 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11811 11817
imp 11818 89
imp 11819 104
imp 11807 11820
all 11821
= 169 455
imp 11823 89
all 11824
imp 11825 89
+ 11650 17
= 583 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11826 11832
imp 11833 89
imp 11658 104
imp 11834 11835
all 11836
all 11837
= 590 533
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 531 11843
imp 11844 89
= 590 688
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 687 11850
imp 11851 89
imp 11852 104
imp 11845 11853
all 11854
all 11855
all 11856
spec 701 17 2165
spec 11857 5 11858
spec 11838 632 11859
spec 11822 112 11860
spec 11792 642 11861
mp 11763 11862 2165
= 902 634
imp 11864 89
all 11865
imp 11866 89
= 2434 844
imp 11868 89
all 11869
imp 11870 89
s 8441
= 7 11872
imp 11873 89
all 11874
imp 11875 89
* 1 11872
+ 11877 5
= 127 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11876 11883
imp 11884 89
+ 974 1
= 11886 11765
imp 11887 89
all 11888
imp 11889 89
+ 11770 973
= 127 11891
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 11890 11896
imp 11897 89
imp 11885 11898
imp 11871 11899
imp 7117 11635
all 11901
spec 11902 127 2165
spec 11900 1 11903
spec 92 632 2165
mp 11867 11904 11905
mp 11534 11906 2165
mp 11751 11863 11907
mp 11514 11735 11908
intro 11909
mp 11517 11558 11910
intro 11911
mp 11557 2165 11912
intro 11913
gen 11914
mp 11536 11550 11915
intro 11916
dne 11917
intro 11918
mp 1356 2165 2165
intro 11920
intro 11921
mp 1358 2165 11922
intro 11923
dne 11924
mp 1356 11919 11925
intro 11926
mp 851 2165 2165
intro 11928
intro 11929
mp 1358 2165 11930
intro 11931
dne 11932
mp 851 11927 11933
intro 11934
mp 1359 2165 2165
intro 11936
intro 11937
mp 1361 2165 11938
intro 11939
dne 11940
mp 1359 11935 11941
intro 11942
mp 247 2165 2165
intro 11944
intro 11945
mp 1361 2165 11946
intro 11947
dne 11948
mp 247 11943 11949
intro 11950
mp 1362 11951 2165
mp 11520 2165 11952
intro 11953
gen 11954
mp 1364 2165 11955
intro 11956
dne 11957
mp 11513 2165 11958
intro 11959
gen 11960
mp 1367 2165 11961
intro 11962
dne 11963
intro 11964
gen 11965
gen 11966
mp 1413 11512 11967
intro 11968
= 5 51
= 17 51
= 633 11606
imp 11972 89
all 11973
imp 11974 89
+ 11611 127
= 112 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11975 11981
imp 11982 89
= 7 11606
imp 11984 89
all 11985
imp 11986 89
+ 11611 5
= 112 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
imp 11995 4927
imp 11983 11996
s 8466
= 169 11998
imp 11999 89
all 12000
imp 12001 89
* 1 11998
+ 12003 17
= 127 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12002 12009
imp 12010 89
= 7 11998
imp 12012 89
all 12013
imp 12014 89
+ 12003 5
= 127 12016
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
imp 12015 12021
imp 12022 89
imp 12023 104
imp 12011 12024
all 12025
= 583 533
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 531 12031
imp 12032 89
= 583 688
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 687 12038
imp 12039 89
imp 12040 104
imp 12033 12041
all 12042
all 12043
all 12044
spec 701 5 2165
spec 12045 1 12046
spec 699 0 12047
spec 12026 17 12048
spec 11997 51 12049
mp 1329 12050 2165
mp 247 12051 2165
intro 12052
mp 1329 2165 2165
intro 12054
intro 12055
mp 1331 2165 12056
intro 12057
dne 12058
mp 1329 12053 12059
intro 12060
mp 289 2165 2165
intro 12062
intro 12063
mp 1331 2165 12064
intro 12065
dne 12066
mp 289 12061 12067
intro 12068
mp 1332 2165 2165
intro 12070
intro 12071
mp 1334 2165 12072
intro 12073
dne 12074
mp 1332 12069 12075
intro 12076
mp 1334 2165 11946
intro 12078
dne 12079
mp 247 12077 12080
intro 12081
mp 1335 12082 2165
mp 11971 2165 12083
intro 12084
gen 12085
mp 1337 2165 12086
intro 12087
dne 12088
mp 11970 2165 12089
intro 12090
gen 12091
mp 1340 2165 12092
intro 12093
dne 12094
intro 12095
gen 12096
mp 1344 11969 12097
intro 12098
imp 204 89
spec 630 1 2165
spec 629 5 12101
mp 12100 12102 2165
mp 186 2165 12103
intro 12104
dne 12105
intro 12106
gen 12107
gen 12108
mp 1317 12099 12109
intro 12110
imp 251 1231
= 2 17
imp 12113 89
all 12114
imp 12115 89
= 1233 435
imp 930 1291
imp 12118 89
imp 12119 89
imp 12117 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12116 12134
imp 12135 89
imp 12112 12136
imp 12137 89
* 55 51
= 12139 1
+ 0 5
= 12141 5
+ 0 17
= 12143 17
= 12139 5
= 736 0
imp 12146 89
all 12147
imp 12148 89
imp 12149 1231
= 2 112
imp 12151 89
all 12152
imp 12153 89
= 1233 583
imp 1070 1291
imp 12156 89
imp 12157 89
imp 12155 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12154 12172
imp 12173 89
imp 12150 12174
imp 12175 89
imp 12145 12176
imp 1402 12177
imp 301 12178
imp 1437 12179
imp 12144 12180
= 1233 112
= 633 0
imp 12183 89
all 12184
imp 12185 89
imp 12186 1231
= 2 127
imp 12188 89
all 12189
imp 12190 89
= 1233 590
imp 1796 1291
imp 12193 89
imp 12194 89
imp 12192 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12191 12209
imp 12210 89
imp 12187 12211
imp 12212 89
imp 1284 12213
imp 999 12214
imp 1282 12215
imp 6033 12216
imp 12182 12217
all 12218
+ 0 127
= 12220 127
= 902 0
imp 12222 89
all 12223
imp 12224 89
imp 12225 1231
= 2 435
imp 12227 89
all 12228
imp 12229 89
= 1233 761
imp 1503 1291
imp 12232 89
imp 12233 89
imp 12231 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12230 12248
imp 12249 89
imp 12226 12250
imp 12251 89
imp 1284 12252
imp 6308 12253
imp 1282 12254
imp 1258 12255
imp 12221 12256
all 12257
all 12258
= 2434 0
imp 12260 89
all 12261
imp 12262 89
imp 12263 1231
= 2 583
imp 12265 89
all 12266
imp 12267 89
= 1233 794
imp 4170 1291
imp 12270 89
imp 12271 89
imp 12269 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12268 12286
imp 12287 89
imp 12264 12288
imp 12289 89
imp 1284 12290
imp 999 12291
imp 1282 12292
imp 930 12293
imp 12117 12294
all 12295
all 12296
all 12297
= 1097 0
imp 12299 89
all 12300
imp 12301 89
imp 12302 1102
= 2 590
imp 12304 89
all 12305
imp 12306 89
= 1233 894
imp 1282 1190
imp 12309 89
imp 12310 89
imp 1147 12311
imp 12312 89
imp 12313 89
imp 12308 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12307 12328
imp 12329 89
imp 12303 12330
imp 12331 89
imp 1096 12332
imp 999 12333
imp 1282 12334
imp 1070 12335
imp 12155 12336
all 12337
all 12338
all 12339
all 12340
spec 6224 0 6225
spec 12341 51 12342
spec 12298 5 12343
spec 12259 1 12344
spec 12219 51 12345
spec 12181 1 12346
spec 3 5 2165
mp 12142 12347 12348
mp 843 12349 2165
mp 301 12350 2165
mp 843 12351 2165
* 233 51
= 12353 1
= 12353 52
refl 12139
law 12356
subst 12355 55 1 10211 12357
subst 12354 52 1 6241 12358
mp 12140 12352 12359
mp 12138 2165 12360
intro 12361
gen 12362
mp 887 5961 12363
intro 12364
dne 12365
gen 12366
mp 1313 12111 12367
intro 12368
spec 181 583 2165
= 2174 5
imp 12371 89
all 12372
imp 12373 89
= 2168 5
imp 12375 89
all 12376
imp 12377 89
imp 12374 12378
imp 2172 12379
= 2267 5
imp 12381 89
all 12382
imp 12383 89
imp 108 12384
imp 2271 12385
all 12386
spec 125 844 2165
spec 12387 435 12388
spec 12380 583 12389
mp 1101 12390 2165
mp 1108 12391 10844
mp 6144 12370 12392
intro 12393
dne 12394
intro 12395
mp 1103 2165 12396
+ 761 583
= 12398 794
imp 2482 2752
imp 12400 89
imp 12401 89
imp 2643 12402
imp 12403 89
imp 12404 89
imp 4170 12405
imp 12406 89
imp 12407 89
imp 12399 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
spec 1208 112 2165
+ 590 435
= 12421 761
= 1097 1478
imp 12423 89
all 12424
imp 12425 89
+ 1483 590
= 17 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12426 12432
imp 12433 89
imp 12434 89
imp 1475 12435
imp 12436 89
imp 12437 89
imp 247 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 8720 89
imp 2162 12447
imp 12448 89
imp 12449 89
imp 1538 12450
imp 12451 89
imp 12452 89
imp 12446 12453
imp 12454 89
imp 12455 89
imp 12422 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
spec 12417 17 2165
= 4446 590
= 2434 1513
imp 12467 89
all 12468
imp 12469 89
+ 1518 583
= 17 12471
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 12470 12476
imp 12477 89
imp 12478 89
imp 1510 12479
imp 12480 89
imp 12481 89
imp 247 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 8712 89
imp 6308 12491
imp 12492 89
imp 12493 89
imp 1070 12494
imp 12495 89
imp 12496 89
imp 12490 12497
imp 12498 89
imp 12499 89
imp 12466 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
spec 12462 5 2165
spec 12503 1 2165
mp 1034 2165 2165
mp 1070 2165 2165
mp 1096 11184 2165
intro 12510
mp 1617 3732 12511
intro 12512
mp 1734 12509 12513
intro 12514
mp 1737 12508 12515
intro 12516
mp 1740 12507 12517
intro 12518
mp 12505 12506 12519
intro 12520
mp 12464 12465 12521
intro 12522
mp 12419 12420 12523
intro 12524
intro 12525
mp 1211 12397 12526
intro 12527
intro 12528
intro 12529
intro 12530
intro 12531
intro 12532
gen 12533
gen 12534
gen 12535
gen 12536
gen 12537
gen 12538
gen 12539
mp 1226 12369 12540
intro 12541
intro 3921
mp 891 2165 12543
spec 181 5 2165
imp 108 11708
imp 1731 12546
spec 11713 1 11714
spec 12547 5 12548
mp 186 12549 2165
mp 204 12550 2165
mp 5965 12545 12551
intro 12552
dne 12553
intro 12554
mp 1026 12544 12555
intro 12556
intro 12557
gen 12558
gen 12559
mp 1032 12542 12560
intro 12561
imp 1368 89
all 12563
imp 12564 89
imp 888 12565
all 12566
imp 1341 89
all 12568
imp 12569 89
ind 888
spec 12568 51 2165
mp 301 12572 2165
intro 12573
mp 12570 12571 12574
imp 7147 89
all 12576
imp 12577 89
spec 12576 58 2165
* 634 112
s 12580
+ 12581 1
= 12582 7122
imp 12583 89
all 12584
imp 12585 89
+ 7127 12580
= 17 12587
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
imp 12586 12592
imp 12593 89
imp 12594 89
imp 7120 12595
imp 12596 89
imp 12597 89
imp 247 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 1402 12606
spec 884 5 2165
spec 12607 1 12608
mp 843 12609 2165
mp 882 12579 12610
intro 12611
mp 12578 2165 12612
intro 12613
gen 12614
mp 887 2165 12615
intro 12616
dne 12617
intro 12618
gen 12619
mp 12567 12575 12620
mp 889 12562 12621
intro 12622
* 634 127
s 12624
+ 12625 1
= 12626 7122
imp 12627 89
all 12628
imp 12629 89
+ 7127 12624
= 17 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12630 12636
imp 12637 89
imp 12638 89
imp 7120 12639
imp 12640 89
imp 12641 89
imp 247 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
* 844 435
s 12651
+ 12652 1
= 12653 11336
imp 12654 89
all 12655
imp 12656 89
+ 11341 12651
= 17 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 12657 12663
imp 12664 89
imp 12665 89
imp 11334 12666
imp 12667 89
imp 12668 89
imp 247 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
= 7 452
imp 12678 89
all 12679
imp 12680 89
* 1 452
+ 12682 5
= 583 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12681 12688
imp 12689 89
imp 12690 266
imp 11331 12691
all 12692
all 12693
imp 12694 89
imp 12665 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 599 266
imp 11406 12703
all 12704
all 12705
imp 12706 89
imp 11424 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 12712 89
all 12713
imp 12714 89
* 369 17
= 794 763
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 760 12721
imp 12722 89
imp 12723 266
imp 754 12724
all 12725
all 12726
imp 12727 89
imp 750 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
all 12736
all 12737
spec 786 5 2165
spec 12738 1 12739
spec 784 369 12740
spec 12715 12716 12741
* 938 583
s 12743
+ 12744 1
= 12745 11411
imp 12746 89
all 12747
imp 12748 89
+ 11416 12743
= 17 12750
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 12749 12755
imp 12756 89
imp 12757 89
imp 11409 12758
imp 12759 89
imp 12760 89
imp 247 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
* 903 590
s 12770
+ 12771 1
= 12772 4828
imp 12773 89
all 12774
imp 12775 89
+ 4833 12770
= 17 12777
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 12776 12782
imp 12783 89
imp 12784 89
imp 4826 12785
imp 12786 89
imp 12787 89
imp 247 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
= 112 240
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 238 12801
imp 12802 89
= 435 278
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 276 12808
imp 12809 89
imp 11543 12810
imp 11406 12811
all 12812
all 12813
= 112 12750
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12749 12819
imp 12820 89
imp 12821 89
imp 12814 12822
imp 12823 89
imp 12824 89
imp 12803 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
spec 12794 5 2165
spec 12828 1 2165
= 232 11998
imp 12833 89
all 12834
imp 12835 89
+ 12003 51
= 127 12837
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
imp 12836 12842
imp 12843 89
= 302 844
imp 12845 89
all 12846
imp 12847 89
= 302 938
imp 12849 89
all 12850
imp 12851 89
* 51 127
s 12853
= 7 12854
imp 12855 89
all 12856
imp 12857 89
* 1 12854
+ 12859 5
= 435 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12858 12865
imp 12866 89
imp 12867 11995
imp 12852 12868
spec 12693 0 2165
spec 12869 51 12870
spec 306 435 2165
mp 12848 12871 12872
mp 12844 12873 2165
mp 247 2165 12874
= 5 590
imp 12876 89
* 270 435
s 12878
= 269 12879
imp 12880 89
all 12881
imp 12882 89
* 1 12879
+ 12884 267
= 583 12885
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
imp 12883 12890
imp 12891 89
= 4809 903
imp 12893 89
all 12894
imp 12895 89
= 3764 1043
imp 12897 89
all 12898
imp 12899 89
* 3763 583
s 12901
= 7 12902
imp 12903 89
all 12904
imp 12905 89
* 1 12902
+ 12907 5
= 590 12908
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 12906 12913
imp 12914 89
* 3763 127
s 12916
= 7 12917
imp 12918 89
all 12919
imp 12920 89
* 1 12917
+ 12922 5
= 435 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12921 12928
imp 12929 89
imp 12915 12930
imp 12900 12931
imp 770 12690
imp 4823 12933
all 12934
spec 12935 6 2165
spec 12932 58 12936
= 3764 6
imp 12938 89
all 12939
imp 12940 89
imp 11708 12941
spec 175 6 2165
spec 12942 590 12943
mp 969 12944 2165
mp 12896 12937 12945
= 736 794
imp 12947 89
all 12948
imp 12949 89
* 369 583
s 12951
= 7 12952
imp 12953 89
all 12954
imp 12955 89
* 1 12952
+ 12957 5
= 590 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12956 12963
imp 12964 89
= 11659 12902
imp 12966 89
all 12967
imp 12968 89
+ 12907 11117
= 590 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12969 12975
imp 12976 89
imp 12965 12977
imp 12950 12978
* 270 590
s 12980
= 269 12981
imp 12982 89
all 12983
imp 12984 89
* 1 12981
+ 12986 267
= 761 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12985 12992
imp 12993 89
imp 770 12994
imp 898 12995
all 12996
spec 12997 5 2165
spec 12979 1 12998
mp 969 12999 2165
all 12935
imp 1917 804
all 13002
all 13003
= 736 1043
imp 13005 89
all 13006
imp 13007 89
imp 695 12965
imp 13008 13009
imp 13004 13010
* 168 794
s 13012
= 7 13013
imp 13014 89
all 13015
imp 13016 89
* 1 13013
+ 13018 5
= 894 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 13017 13024
imp 13025 89
imp 13026 770
imp 1583 13027
all 13028
all 13029
imp 12690 770
imp 4823 13031
imp 13030 13032
all 13033
* 168 894
s 13035
= 7 13036
imp 13037 89
all 13038
imp 13039 89
* 1 13036
+ 13041 5
= 1035 13042
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 13040 13047
imp 13048 89
imp 13049 803
imp 582 13050
all 13051
all 13052
imp 599 803
imp 811 13054
imp 13053 13055
all 13056
all 13057
* 168 1035
s 13059
= 7 13060
imp 13061 89
all 13062
imp 13063 89
* 1 13060
+ 13065 5
= 1156 13066
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13064 13071
imp 13072 89
= 894 592
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 589 13078
imp 13079 89
imp 13073 13080
imp 582 13081
all 13082
all 13083
= 761 714
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 712 13089
imp 13090 89
imp 13091 13026
imp 811 13092
imp 13084 13093
all 13094
all 13095
all 13096
* 168 1156
s 13098
= 7 13099
imp 13100 89
all 13101
imp 13102 89
* 1 13099
+ 13104 5
= 1119 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 13103 13110
imp 13111 89
imp 13112 599
imp 582 13113
all 13114
all 13115
imp 818 13049
imp 811 13117
imp 13116 13118
all 13119
all 13120
all 13121
all 13122
= 1148 796
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 793 13128
imp 13129 89
imp 13130 599
imp 582 13131
all 13132
all 13133
= 1156 592
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 589 13139
imp 13140 89
imp 818 13141
imp 811 13142
imp 13134 13143
all 13144
all 13145
all 13146
all 13147
all 13148
spec 827 435 2165
spec 13149 127 13150
spec 13123 112 13151
spec 13097 17 13152
spec 13058 938 13153
spec 13034 5 13154
spec 13011 1 13155
mp 13001 13156 2165
mp 11331 13157 2165
mp 266 13158 2165
mp 12690 13000 13159
mp 12892 12946 13160
intro 13161
= 25 761
imp 13163 89
all 13164
imp 13165 89
imp 3565 89
imp 13167 11708
imp 121 13168
spec 210 5 2165
spec 13169 590 13170
= 736 6
imp 13172 89
all 13173
imp 13174 89
imp 13175 121
spec 338 5 2165
spec 13176 590 13177
mp 11331 13178 2165
mp 13166 13171 13179
mp 12877 13180 2165
mp 969 13162 13181
mp 285 2165 13182
intro 13183
* 6 17
s 13185
+ 13186 1
s 6
* 13188 127
s 13189
= 13187 13190
imp 13191 89
all 13192
imp 13193 89
* 1 13190
+ 13195 13185
= 435 13196
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 13194 13201
imp 13202 89
subst 3540 5 590 2165 3577
+ 1045 1
* 1921 127
s 13206
= 13205 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 1044
= 435 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
= 7 7309
imp 13221 89
all 13222
imp 13223 89
* 1 7309
+ 13225 5
= 127 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13224 13231
imp 13232 89
= 1097 7309
imp 13234 89
all 13235
imp 13236 89
+ 13225 590
= 127 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
= 2168 7336
imp 13246 89
all 13247
imp 13248 89
* 1 7336
+ 13250 761
= 435 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 13249 13256
imp 13257 89
= 7 7336
imp 13259 89
all 13260
imp 13261 89
+ 13250 5
= 435 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13262 13268
imp 13269 89
imp 13270 10927
imp 13258 13271
= 169 7363
imp 13273 89
all 13274
imp 13275 89
* 1 7363
+ 13277 17
= 583 13278
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 13276 13283
imp 13284 89
= 7 7363
imp 13286 89
all 13287
imp 13288 89
+ 13277 5
= 583 13290
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 13289 13295
imp 13296 89
imp 13297 104
imp 13285 13298
all 13299
= 169 12952
imp 13301 89
all 13302
imp 13303 89
+ 12957 17
= 590 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13304 13310
imp 13311 89
imp 12965 104
imp 13312 13313
all 13314
all 13315
= 761 533
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 531 13321
imp 13322 89
= 761 688
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 687 13328
imp 13329 89
imp 13330 104
imp 13323 13331
all 13332
all 13333
all 13334
spec 701 112 2165
spec 13335 17 13336
spec 13316 590 13337
spec 13300 583 13338
spec 13272 1 13339
* 903 435
s 13341
= 1097 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 590
= 583 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
= 2168 903
imp 13356 89
all 13357
imp 13358 89
= 2267 1043
imp 13360 89
all 13361
imp 13362 89
* 1043 583
s 13364
= 7 13365
imp 13366 89
all 13367
imp 13368 89
* 1 13365
+ 13370 5
= 590 13371
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
imp 13369 13376
imp 13377 89
imp 13378 13270
imp 13363 13379
spec 12935 590 2165
spec 13380 583 13381
spec 92 938 2165
mp 13359 13382 13383
mp 13355 13384 2165
mp 13245 13340 13385
= 169 496
imp 13387 89
all 13388
imp 13389 89
* 1 496
+ 13391 17
= 435 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13390 13397
imp 13398 89
subst 13399 5 590 2165 2165
mp 13233 13386 13400
subst 13220 583 1 13401 2165
subst 13203 590 5 13204 13402
mp 285 2165 13403
intro 13404
mp 12877 13184 13405
intro 13406
dne 13407
intro 13408
intro 13409
gen 13410
gen 13411
mp 11334 2165 13412
mp 12665 13413 2165
intro 13414
mp 12668 12875 13415
intro 13416
mp 12671 12832 13417
intro 13418
mp 12830 12831 13419
intro 13420
intro 13421
mp 12694 2165 2165
intro 13423
intro 13424
mp 12696 2165 13425
intro 13426
dne 13427
mp 12694 13422 13428
intro 13429
mp 12665 2165 2165
intro 13431
intro 13432
mp 12696 2165 13433
intro 13434
dne 13435
mp 12665 13430 13436
intro 13437
mp 12697 13438 2165
mp 12796 2165 13439
intro 13440
gen 13441
mp 12699 2165 13442
intro 13443
dne 13444
mp 12769 2165 13445
intro 13446
gen 13447
mp 12702 12742 13448
intro 13449
dne 13450
intro 13451
mp 750 2165 2165
intro 13453
intro 13454
mp 833 2165 13455
intro 13456
dne 13457
mp 750 13452 13458
intro 13459
mp 831 2165 2165
intro 13461
intro 13462
mp 833 2165 13463
intro 13464
dne 13465
mp 831 13460 13466
intro 13467
mp 834 2165 2165
intro 13469
intro 13470
mp 836 2165 13471
intro 13472
dne 13473
mp 834 13468 13474
intro 13475
mp 836 2165 11946
intro 13477
dne 13478
mp 247 13476 13479
intro 13480
mp 837 13481 2165
mp 12677 2165 13482
intro 13483
gen 13484
mp 839 2165 13485
intro 13486
dne 13487
mp 12650 2165 13488
intro 13489
gen 13490
mp 842 2165 13491
intro 13492
dne 13493
intro 13494
gen 13495
gen 13496
mp 885 12623 13497
intro 13498
* 369 590
s 13500
= 7 13501
imp 13502 89
all 13503
imp 13504 89
* 1 13501
+ 13506 5
= 761 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13505 13512
imp 13513 89
imp 13514 89
all 13515
imp 803 89
all 13517
imp 13518 89
= 894 259
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 257 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
all 13529
spec 406 583 2165
spec 13530 435 13531
spec 13519 5 13532
= 169 13501
imp 13534 89
all 13535
imp 13536 89
+ 13506 17
= 761 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13537 13543
imp 13544 89
* 632 761
s 13546
= 7 13547
imp 13548 89
all 13549
imp 13550 89
* 1 13547
+ 13552 5
= 794 13553
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 13551 13558
imp 13559 89
* 632 583
s 13561
= 169 13562
imp 13563 89
all 13564
imp 13565 89
* 1 13562
+ 13567 17
= 590 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13566 13573
imp 13574 89
= 7 13562
imp 13576 89
all 13577
imp 13578 89
+ 13567 5
= 590 13580
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 13579 13585
imp 13586 89
imp 13587 104
imp 13575 13588
* 634 590
s 13590
= 169 13591
imp 13592 89
all 13593
imp 13594 89
* 1 13591
+ 13596 17
= 761 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13595 13602
imp 13603 89
= 7 13591
imp 13605 89
all 13606
imp 13607 89
+ 13596 5
= 761 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13608 13614
imp 13615 89
imp 13616 104
imp 13604 13617
all 13618
* 369 761
s 13620
= 169 13621
imp 13622 89
all 13623
imp 13624 89
* 1 13621
+ 13626 17
= 794 13627
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 13625 13632
imp 13633 89
= 7 13621
imp 13635 89
all 13636
imp 13637 89
+ 13626 5
= 794 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13638 13644
imp 13645 89
imp 13646 104
imp 13634 13647
all 13648
all 13649
= 894 533
imp 13651 89
all 13652
imp 13653 89
imp 13654 89
imp 531 13655
imp 13656 89
= 894 688
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 687 13662
imp 13663 89
imp 13664 104
imp 13657 13665
all 13666
all 13667
all 13668
spec 701 435 2165
spec 13669 127 13670
spec 13650 17 13671
spec 13619 1 13672
spec 13589 5 13673
imp 13560 13587
imp 1577 13675
imp 754 13027
all 13677
spec 13678 17 2165
spec 13676 1 13679
mp 1911 13680 2165
mp 13514 13681 2165
mp 11658 13674 13682
mp 11834 13683 2165
subst 13560 1 5 13684 2165
mp 13545 2165 13685
intro 13686
gen 13687
mp 13516 13533 13688
intro 13689
dne 13690
intro 13691
intro 13692
intro 13693
gen 13694
gen 13695
gen 13696
gen 13697
gen 13698
gen 13699
gen 13700
mp 828 13499 13701
intro 13702
imp 434 354
imp 315 13704
all 13705
+ 435 17
+ 13707 1
= 13708 5
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13706 13713
imp 13714 89
imp 13715 89
imp 315 13716
imp 13717 89
imp 13718 89
all 13719
+ 1771 1
= 13721 5
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 357 13726
imp 13727 89
imp 13728 89
imp 315 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
spec 367 113 2165
spec 13734 5 13735
imp 803 266
imp 1372 13737
all 13738
all 13739
imp 13740 89
imp 1425 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 770 721
imp 754 13750
all 13751
all 13752
imp 13753 89
all 13754
= 4203 5
imp 13756 89
all 13757
imp 13758 89
imp 4945 354
imp 315 13760
all 13761
= 1104 5
imp 13763 89
all 13764
imp 13765 89
imp 803 721
imp 1372 13767
all 13768
all 13769
imp 13770 89
all 13771
imp 13772 89
imp 13766 13773
imp 13762 13774
imp 315 13775
imp 13026 721
imp 582 13777
all 13778
all 13779
imp 13780 89
all 13781
imp 13782 89
imp 12374 13783
imp 357 13784
imp 315 13785
all 13786
= 1035 592
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 589 13792
imp 13793 89
imp 13794 721
imp 582 13795
all 13796
all 13797
imp 13798 89
all 13799
imp 13800 89
imp 11704 13801
imp 357 13802
imp 315 13803
all 13804
all 13805
spec 734 127 2165
spec 13806 112 13807
spec 13787 17 13808
spec 13776 1 13809
mp 315 13810 2165
mp 13706 13811 2165
= 4203 13707
imp 13813 89
all 13814
imp 13815 89
= 1104 1771
imp 13817 89
all 13818
imp 13819 89
imp 13725 13766
imp 13820 13821
= 2174 17
imp 13823 89
all 13824
imp 13825 89
imp 108 12374
imp 13826 13827
all 13828
spec 125 127 2165
spec 13829 8598 13830
spec 13822 1 13831
= 8598 8598
spec 13814 5 2165
refl 8598
law 13835
mp 13833 13834 13836
intro 13837
mp 13816 13832 13838
mp 13712 13839 2165
mp 13759 13812 13840
imp 13026 266
imp 969 13842
all 13843
all 13844
imp 13845 89
imp 6021 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
= 633 12581
imp 13855 89
all 13856
imp 13857 89
* 1 12581
+ 13859 127
= 5 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13858 13865
imp 13866 89
= 127 12683
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 12681 13872
imp 13873 89
= 112 12683
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 12681 13879
imp 13880 89
imp 13874 13881
imp 1372 13882
all 13883
all 13884
imp 13885 89
imp 13867 13886
imp 13887 89
imp 13888 89
all 13889
imp 4945 487
imp 315 13891
all 13892
= 8 583
imp 13894 89
all 13895
imp 13896 89
imp 13897 568
imp 315 13898
all 13899
* 844 127
s 13901
= 169 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 17
= 5 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
= 435 592
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 589 13920
imp 13921 89
imp 13922 606
imp 969 13923
all 13924
all 13925
imp 13926 89
imp 13915 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 350 13932
imp 13900 13933
imp 564 13934
imp 350 439
imp 315 13936
all 13937
= 5 11827
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 11826 13943
imp 13944 89
= 583 763
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 760 13950
imp 13951 89
= 112 763
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 760 13957
imp 13958 89
imp 13952 13959
imp 582 13960
all 13961
all 13962
imp 13963 89
imp 13945 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 434 13969
imp 13938 13970
imp 430 13971
all 13972
spec 622 1 2165
spec 621 5 13974
spec 13973 112 13975
spec 13935 17 13976
mp 311 13977 2165
mp 13893 13978 2165
= 13721 17
imp 13980 89
all 13981
imp 13982 89
= 113 1771
imp 13984 89
all 13985
imp 13986 89
= 128 5108
imp 13988 89
all 13989
imp 13990 89
+ 5108 1
= 13992 5
imp 13993 89
all 13994
imp 13995 89
imp 13996 706
imp 13991 13997
= 4203 17
imp 13999 89
all 14000
imp 14001 89
imp 108 13759
imp 14002 14003
all 14004
spec 125 17 2165
spec 14005 13707 14006
spec 13998 5 14007
+ 17 435
= 14009 13707
spec 13985 435 2165
+ 1 112
= 113 14012
spec 15 17 2165
spec 14013 435 14014
mp 14010 14011 14015
intro 14016
mp 13987 14008 14017
mp 13983 14018 2165
mp 117 13979 14019
= 2434 940
imp 14021 89
all 14022
imp 14023 89
+ 945 583
= 17 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14024 14030
imp 14031 89
imp 13049 266
imp 934 14033
all 14034
all 14035
imp 14036 89
imp 14032 14037
imp 14038 89
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
spec 14043 1 2165
imp 803 13881
imp 1372 14047
all 14048
all 14049
imp 14050 89
imp 13867 14051
imp 14052 89
spec 13849 17 2165
mp 13867 2165 2165
= 435 12958
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 12956 14060
imp 14061 89
= 127 12958
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 12956 14067
imp 14068 89
imp 14062 14069
imp 4685 14070
= 435 763
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 760 14076
imp 14077 89
imp 13952 14078
imp 934 14079
all 14080
spec 14081 5 2165
spec 14071 1 14082
mp 1372 14083 2165
* 369 794
s 14085
= 7 14086
imp 14087 89
all 14088
imp 14089 89
* 1 14086
+ 14091 5
= 894 14092
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 14090 14097
imp 14098 89
imp 14099 14062
imp 4685 14100
imp 13049 13952
imp 934 14102
all 14103
spec 14104 5 2165
spec 14101 1 14105
mp 1372 14106 2165
mp 803 14107 2165
mp 13874 14084 14108
intro 14109
intro 14110
gen 14111
gen 14112
mp 14050 14055 14113
intro 14114
mp 14053 14054 14115
intro 14116
mp 13851 14046 14117
intro 14118
intro 14119
mp 13885 2165 2165
intro 14121
intro 14122
mp 13887 2165 14123
intro 14124
dne 14125
mp 13885 14120 14126
intro 14127
intro 14055
intro 14129
mp 13887 2165 14130
intro 14131
dne 14132
mp 13867 14128 14133
intro 14134
mp 13888 14135 2165
mp 14045 2165 14136
intro 14137
gen 14138
mp 13890 14020 14139
intro 14140
dne 14141
mp 13854 2165 14142
intro 14143
gen 14144
mp 13755 13841 14145
intro 14146
dne 14147
intro 14148
mp 13712 2165 2165
intro 14150
intro 14151
mp 13714 2165 14152
intro 14153
dne 14154
mp 13712 14149 14155
intro 14156
mp 13706 2165 2165
intro 14158
intro 14159
mp 13714 2165 14160
intro 14161
dne 14162
mp 13706 14157 14163
intro 14164
mp 13715 2165 2165
intro 14166
intro 14167
mp 13717 2165 14168
intro 14169
dne 14170
mp 13715 14165 14171
intro 14172
mp 315 2165 2165
intro 14174
intro 14175
mp 13717 2165 14176
intro 14177
dne 14178
mp 315 14173 14179
intro 14180
mp 13718 14181 2165
mp 13749 2165 14182
intro 14183
gen 14184
mp 13720 13736 14185
intro 14186
dne 14187
gen 14188
gen 14189
gen 14190
gen 14191
mp 787 13703 14192
intro 14193
= 169 127
imp 14195 89
all 14196
imp 14197 89
imp 770 13881
imp 14198 14199
all 14200
all 14201
imp 14202 89
all 14203
imp 14204 89
imp 350 14205
all 14206
spec 14206 5 2165
spec 92 5 2165
mp 5970 14208 14209
intro 14210
= 169 632
imp 14212 89
all 14213
imp 14214 89
imp 14215 14199
all 14216
all 14217
imp 14218 89
all 14219
imp 14220 89
imp 494 14221
imp 14206 14222
all 14223
imp 251 722
all 14225
all 14226
imp 14227 89
all 14228
imp 14229 89
imp 12116 14230
ind 14206
= 0 259
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 257 14237
imp 14238 89
imp 12690 14239
imp 251 14240
all 14241
all 14242
spec 14228 0 2165
imp 97 11708
imp 12149 14245
spec 11713 0 11714
spec 14246 5 14247
mp 251 14248 2165
spec 97 5 2165
mp 12116 14249 14250
mp 5965 12545 14251
intro 14252
dne 14253
intro 14254
intro 14255
gen 14256
gen 14257
mp 14243 14244 14258
intro 14259
intro 14260
mp 14231 14232 14261
mp 350 2165 2165
= 169 634
imp 14264 89
all 14265
imp 14266 89
imp 803 606
imp 14267 14268
all 14269
all 14270
imp 14271 89
all 14272
imp 14273 89
imp 12965 89
all 14275
imp 770 89
all 14277
imp 14278 89
= 794 259
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 257 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
all 14289
spec 406 435 2165
spec 14290 127 14291
spec 14279 5 14292
imp 13026 13959
imp 848 14294
all 14295
all 14296
imp 14297 89
all 14298
imp 14299 89
* 632 435
s 14301
= 169 14302
imp 14303 89
all 14304
imp 14305 89
* 1 14302
+ 14307 17
= 5 14308
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 14306 14313
imp 14314 89
imp 14078 13959
imp 754 14316
all 14317
all 14318
imp 14319 89
imp 14315 14320
imp 14321 89
imp 14322 89
all 14323
= 302 435
imp 14325 89
all 14326
imp 14327 89
= 59 583
imp 14329 89
all 14330
imp 14331 89
imp 4945 14332
imp 315 14333
all 14334
* 634 583
s 14336
= 169 14337
imp 14338 89
all 14339
imp 14340 89
* 1 14337
+ 14342 17
= 5 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14341 14348
imp 14349 89
= 583 796
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 793 14355
imp 14356 89
= 112 796
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 793 14362
imp 14363 89
imp 14357 14364
imp 1372 14365
all 14366
all 14367
imp 14368 89
imp 14350 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 4945 14374
imp 14335 14375
imp 14328 14376
= 302 583
imp 14378 89
all 14379
imp 14380 89
= 59 590
imp 14382 89
all 14383
imp 14384 89
imp 350 14385
imp 315 14386
all 14387
= 5 13538
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 13537 14393
imp 14394 89
= 590 13019
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 13017 14400
imp 14401 89
= 112 13019
imp 14403 89
all 14404
imp 14405 89
imp 14406 89
imp 13017 14407
imp 14408 89
imp 14402 14409
imp 582 14410
all 14411
all 14412
imp 14413 89
imp 14395 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 13897 14419
imp 14388 14420
imp 14381 14421
all 14422
= 761 592
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
imp 589 14428
imp 14429 89
imp 14430 606
imp 582 14431
all 14432
all 14433
imp 14434 89
imp 578 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 350 14440
imp 571 14441
imp 564 14442
all 14443
all 14444
spec 622 5 2165
spec 14445 112 14446
spec 14423 17 14447
spec 14377 1 14448
mp 430 14449 2165
= 8 590
imp 14451 89
all 14452
imp 14453 89
imp 14454 14332
imp 315 14455
spec 14456 1 2165
mp 315 14457 2165
imp 13759 108
imp 4043 14459
spec 125 1 2165
spec 124 112 14461
spec 14460 435 14462
mp 434 14463 2165
mp 4379 14464 2165
mp 13897 14458 14465
intro 14466
intro 14467
gen 14468
mp 442 14450 14469
= 2174 127
imp 14471 89
all 14472
imp 14473 89
imp 11704 108
imp 13166 14475
spec 124 583 14461
spec 14476 112 14477
* 632 590
s 14479
= 7 14480
imp 14481 89
all 14482
imp 14483 89
* 1 14480
+ 14485 5
= 761 14486
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 14484 14491
imp 14492 89
= 8 761
imp 14494 89
all 14495
imp 14496 89
imp 14493 14497
= 8 794
imp 14499 89
all 14500
imp 14501 89
imp 803 14502
all 14503
= 8 894
imp 14505 89
all 14506
imp 14507 89
imp 13526 14508
all 14509
all 14510
spec 627 583 2165
spec 14511 435 14512
spec 14504 17 14513
spec 14498 1 14514
mp 12965 14515 2165
mp 14454 14478 14516
mp 14474 14517 2165
mp 434 14470 14518
imp 13049 14364
imp 7117 14520
all 14521
all 14522
imp 14523 89
all 14524
imp 14525 89
spec 14524 1 2165
= 5 435
imp 14528 89
= 736 590
imp 14530 89
all 14531
imp 14532 89
= 583 13639
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 13638 14538
imp 14539 89
= 127 13639
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 13638 14545
imp 14546 89
imp 14540 14547
imp 14533 14548
= 435 13019
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 13017 14554
imp 14555 89
imp 14402 14556
imp 969 14557
all 14558
spec 14559 5 2165
spec 14549 1 14560
mp 754 14561 2165
* 369 894
s 14563
= 7 14564
imp 14565 89
all 14566
imp 14567 89
* 1 14564
+ 14569 5
= 1035 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14568 14575
imp 14576 89
imp 14577 14540
imp 14533 14578
imp 13073 14402
imp 969 14580
all 14581
spec 14582 5 2165
spec 14579 1 14583
mp 754 14584 2165
mp 13026 14585 2165
mp 14078 14562 14586
intro 14587
spec 13169 435 13170
spec 13176 435 13177
mp 848 14590 2165
mp 4145 14589 14591
mp 14529 14592 2165
mp 754 14588 14593
mp 13959 2165 14594
intro 14595
* 6 761
s 14597
= 169 14598
imp 14599 89
all 14600
imp 14601 89
* 1 14598
+ 14603 17
= 127 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 14602 14609
imp 14610 89
subst 3540 5 435 2165 3577
* 844 794
s 14613
= 7 14614
imp 14615 89
all 14616
imp 14617 89
* 1 14614
+ 14619 5
= 894 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 14618 14625
imp 14626 89
* 938 761
s 14628
= 7 14629
imp 14630 89
all 14631
imp 14632 89
* 1 14629
+ 14634 5
= 127 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14633 14640
imp 14641 89
= 633 14614
imp 14643 89
all 14644
imp 14645 89
+ 14619 127
= 894 14647
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
* 938 894
s 14655
= 902 14656
imp 14657 89
all 14658
imp 14659 89
* 1 14656
+ 14661 435
= 1035 14662
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 14660 14667
imp 14668 89
= 7 14656
imp 14670 89
all 14671
imp 14672 89
+ 14661 5
= 1035 14674
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
imp 14673 14679
imp 14680 89
imp 14681 6346
imp 14669 14682
* 903 1035
s 14684
= 169 14685
imp 14686 89
all 14687
imp 14688 89
* 1 14685
+ 14690 17
= 1156 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
imp 14689 14696
imp 14697 89
= 7 14685
imp 14699 89
all 14700
imp 14701 89
+ 14690 5
= 1156 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14702 14708
imp 14709 89
imp 14710 104
imp 14698 14711
all 14712
* 369 1156
s 14714
= 169 14715
imp 14716 89
all 14717
imp 14718 89
* 1 14715
+ 14720 17
= 1119 14721
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 14719 14726
imp 14727 89
= 7 14715
imp 14729 89
all 14730
imp 14731 89
+ 14720 5
= 1119 14733
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14732 14738
imp 14739 89
imp 14740 104
imp 14728 14741
all 14742
all 14743
= 1148 533
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 531 14749
imp 14750 89
= 1148 688
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 687 14756
imp 14757 89
imp 14758 104
imp 14751 14759
all 14760
all 14761
all 14762
spec 701 794 2165
spec 14763 761 14764
spec 14744 435 14765
spec 14713 112 14766
spec 14683 1 14767
mp 14654 14768 2165
mp 14627 14769 2165
subst 14642 112 1 14770 2165
intro 14771
* 6 894
s 14773
= 169 14774
imp 14775 89
all 14776
imp 14777 89
* 1 14774
+ 14779 17
= 1035 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14778 14785
imp 14786 89
subst 10967 435 5 14612 11028
subst 14787 5 435 14788 2165
mp 14627 14772 14789
subst 14611 435 5 14612 14790
mp 13959 2165 14791
intro 14792
mp 14529 14596 14793
intro 14794
dne 14795
intro 14796
intro 14797
gen 14798
gen 14799
mp 14297 14527 14800
intro 14801
intro 14802
mp 14319 2165 2165
intro 14804
intro 14805
mp 14321 2165 14806
intro 14807
dne 14808
mp 14319 14803 14809
intro 14810
mp 14315 2165 2165
intro 14812
intro 14813
mp 14321 2165 14814
intro 14815
dne 14816
mp 14315 14811 14817
intro 14818
mp 14322 14819 2165
mp 14526 2165 14820
intro 14821
gen 14822
mp 14324 14519 14823
intro 14824
dne 14825
mp 14300 2165 14826
intro 14827
gen 14828
mp 14276 14293 14829
intro 14830
dne 14831
mp 14274 2165 14832
intro 14833
gen 14834
mp 14204 14263 14835
intro 14836
dne 14837
intro 14838
= 25 168
imp 14840 89
all 14841
imp 14842 89
imp 186 108
imp 14843 14844
spec 124 193 14461
spec 14845 17 14846
spec 102 1 2165
mp 102 14847 14848
mp 494 14849 2165
mp 350 14839 14850
intro 14851
intro 14852
gen 14853
mp 14224 14262 14854
mp 14207 14211 14855
intro 14856
intro 14857
intro 14858
gen 14859
gen 14860
gen 14861
gen 14862
mp 735 14194 14863
intro 14864
+ 541 5
= 14866 435
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 687 14871
imp 14872 89
+ 541 17
= 14874 435
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 531 14879
imp 14880 89
= 736 14302
imp 14882 89
all 14883
imp 14884 89
* 14302 1
+ 14886 112
= 14887 583
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14885 14892
imp 14893 89
= 7 14302
imp 14895 89
all 14896
imp 14897 89
+ 14886 5
= 14899 583
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
imp 14906 3565
imp 14894 14907
* 14337 1
+ 14909 17
= 14910 590
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 14341 14915
imp 14916 89
= 7 14337
imp 14918 89
all 14919
imp 14920 89
+ 14909 5
= 14922 590
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 14921 14927
imp 14928 89
imp 14929 104
imp 14917 14930
all 14931
= 658 761
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 657 14937
imp 14938 89
= 375 761
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 373 14944
imp 14945 89
imp 14946 104
imp 14939 14947
all 14948
all 14949
spec 677 127 2165
spec 14950 252 14951
spec 14932 5 14952
spec 14908 1 14953
+ 14307 5
= 583 14955
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 14898 14960
imp 14961 89
imp 14962 14906
* 585 1
+ 14964 5
= 14965 590
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
imp 589 14970
imp 14971 89
imp 599 14972
all 14973
= 761 259
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
imp 257 14979
imp 14980 89
= 389 761
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 257 14986
imp 14987 89
imp 14981 14988
all 14989
all 14990
spec 682 127 2165
spec 14991 112 14992
spec 14974 17 14993
spec 14963 5 14994
mp 540 14995 2165
mp 14881 14954 14996
spec 14963 1 14994
mp 695 14998 2165
mp 14873 14997 14999
intro 15000
intro 15001
gen 15002
gen 15003
gen 15004
gen 15005
gen 15006
mp 702 14865 15007
intro 15008
mp 257 2165 2165
intro 15010
intro 15011
mp 265 2165 15012
intro 15013
dne 15014
mp 257 2165 15015
mp 263 2165 2165
intro 15017
intro 15018
mp 265 2165 15019
intro 15020
dne 15021
spec 14876 1 2165
* 499 5
+ 15024 17
= 15025 1
subst 11032 127 259 2165 11170
= 15025 42
= 541 532
spec 66 253 2165
spec 15029 1 15030
refl 389
law 15032
subst 15028 388 258 15031 15033
subst 15026 259 127 15027 15034
mp 390 15023 15035
intro 15036
mp 14878 2165 15037
intro 15038
gen 15039
mp 262 15022 15040
intro 15041
dne 15042
mp 393 15016 15043
intro 15044
intro 15045
gen 15046
gen 15047
gen 15048
gen 15049
mp 683 15009 15050
intro 15051
imp 644 89
all 15053
+ 639 17
= 640 15055
= 11146 14012
imp 15057 6257
spec 11154 17 11155
spec 15058 639 15059
+ 8438 127
= 15061 1
+ 7303 112
+ 8438 112
= 15063 15064
imp 350 3565
imp 121 15066
spec 214 5 2165
spec 15067 1 15068
= 736 634
imp 15070 89
all 15071
imp 15072 89
+ 1376 112
= 15074 583
+ 7303 127
= 15076 583
imp 15077 204
imp 15075 15078
imp 4444 15079
+ 973 127
= 15081 590
+ 8766 435
= 15083 590
imp 15084 204
imp 15082 15085
imp 4582 15086
all 15087
= 2434 903
imp 15089 89
all 15090
imp 15091 89
+ 939 435
= 15093 761
+ 8681 17
= 15095 761
imp 15096 204
imp 15094 15097
imp 15092 15098
all 15099
all 15100
+ 904 112
= 15102 794
* 903 1
+ 15104 17
= 15105 794
imp 15106 204
imp 15103 15107
imp 5438 15108
all 15109
all 15110
all 15111
= 640 894
= 643 894
imp 15114 204
imp 15113 15115
imp 638 15116
all 15117
all 15118
all 15119
all 15120
spec 652 435 2165
spec 15121 127 15122
spec 15112 17 15123
spec 15101 112 15124
spec 15088 1 15125
spec 15080 5 15126
mp 15073 15127 2165
mp 644 15128 2165
mp 641 15129 2165
mp 108 15069 15130
= 15061 583
= 15063 583
imp 15133 350
imp 15132 15134
imp 5106 15135
+ 973 435
= 15137 590
+ 8766 127
= 15139 590
imp 15140 204
imp 15138 15141
imp 5236 15142
all 15143
+ 939 583
= 15145 761
imp 15146 15097
imp 5335 15147
all 15148
all 15149
spec 15112 112 15123
spec 15150 17 15151
spec 15144 5 15152
spec 15136 1 15153
mp 638 15154 2165
mp 641 15155 2165
mp 644 15156 2165
mp 204 15131 15157
subst 3540 5 1 15158 3577
subst 3580 1 5 15159 3700
refl 15055
law 15161
subst 15065 5 1 15160 15162
= 1 15074
refl 643
law 15165
subst 15164 643 435 2165 15166
subst 11016 643 15055 15163 15167
subst 15062 435 15055 15168 2165
mp 15056 15060 15169
mp 4923 2165 15170
intro 15171
gen 15172
mp 15054 2165 15173
intro 15174
dne 15175
mp 37 2165 15176
intro 15177
gen 15178
mp 661 2165 15179
intro 15180
dne 15181
intro 15182
mp 669 2165 2165
intro 15184
intro 15185
mp 671 2165 15186
intro 15187
dne 15188
mp 669 15183 15189
intro 15190
mp 373 2165 2165
intro 15192
intro 15193
mp 671 2165 15194
intro 15195
dne 15196
mp 373 15191 15197
intro 15198
mp 672 15199 2165
intro 15200
mp 662 2165 2165
intro 15202
intro 15203
mp 664 2165 15204
intro 15205
dne 15206
mp 662 15201 15207
intro 15208
mp 657 2165 2165
intro 15210
intro 15211
mp 664 2165 15212
intro 15213
dne 15214
mp 657 15209 15215
intro 15216
mp 665 15217 2165
intro 15218
intro 15219
gen 15220
gen 15221
gen 15222
gen 15223
mp 678 15052 15224
intro 15225
s 15061
+ 15227 1
= 15228 15061
imp 15229 89
all 15230
imp 15231 89
spec 181 640 2165
+ 15074 1
= 15234 15061
imp 15235 89
all 15236
imp 15237 89
= 15228 15074
imp 15239 89
all 15240
imp 15241 89
+ 8441 435
s 15243
+ 15244 1
+ 8437 127
= 15245 15246
imp 15247 89
all 15248
imp 15249 89
+ 15246 1
= 15251 5
imp 15252 89
all 15253
imp 15254 89
= 15245 5
imp 15256 89
all 15257
imp 15258 89
imp 15255 15259
imp 15250 15260
* 938 127
+ 15262 583
s 15263
+ 15264 1
= 15265 17
imp 15266 89
all 15267
imp 15268 89
= 15265 5
imp 15270 89
all 15271
imp 15272 89
imp 108 15273
imp 15269 15274
all 15275
s 640
spec 125 15277 2165
spec 15276 643 15278
spec 15261 640 15279
+ 8438 634
+ 15281 1
= 15282 15074
imp 15283 89
all 15284
imp 15285 89
= 15228 15281
imp 15287 89
all 15288
imp 15289 89
+ 8441 844
= 15245 15291
imp 15292 89
all 15293
imp 15294 89
+ 15291 1
= 15296 5
imp 15297 89
all 15298
imp 15299 89
imp 15300 15259
imp 15295 15301
+ 639 632
spec 15276 15303 15278
spec 15302 643 15304
+ 8438 632
+ 15306 1
= 15307 15281
imp 15308 89
all 15309
imp 15310 89
= 15228 15306
imp 15312 89
all 15313
imp 15314 89
+ 8441 634
= 15245 15316
imp 15317 89
all 15318
imp 15319 89
+ 15316 1
= 15321 5
imp 15322 89
all 15323
imp 15324 89
imp 15325 15259
imp 15320 15326
+ 639 369
spec 15276 15328 15278
spec 15327 15303 15329
= 15277 15328
= 15227 1
imp 15332 15259
spec 110 15277 2165
spec 15333 15328 15334
= 1 15306
addS 639 112
law 15337
refl 15328
law 15339
subst 15336 15328 15277 15338 15340
mp 15331 15335 15341
mp 15315 15330 15342
+ 8438 1
= 15344 8438
imp 15345 89
all 15346
imp 15347 89
+ 8441 1
= 15349 8441
imp 15350 89
all 15351
imp 15352 89
+ 8441 5
= 15321 15354
imp 15355 89
all 15356
imp 15357 89
imp 4940 15358
imp 15353 15359
+ 15262 1
= 15361 15262
imp 15362 89
all 15363
imp 15364 89
+ 15262 17
+ 15366 1
+ 15262 5
= 15367 15368
imp 15369 89
all 15370
imp 15371 89
imp 108 15372
imp 15365 15373
all 15374
+ 13341 1
= 15376 112
imp 15377 89
all 15378
imp 15379 89
+ 13341 17
+ 15381 1
= 15382 135
imp 15383 89
all 15384
imp 15385 89
imp 108 15386
imp 15380 15387
all 15388
all 15389
spec 144 639 2165
spec 15390 639 15391
spec 15375 369 15392
spec 15360 632 15393
spec 92 639 2165
mp 15348 15394 15395
mp 638 15396 2165
mp 15311 15343 15397
mp 15290 15305 15398
+ 1376 1
= 15400 15074
imp 15401 89
all 15402
imp 15403 89
= 15282 1376
imp 15405 89
all 15406
imp 15407 89
= 15296 8437
imp 15409 89
all 15410
imp 15411 89
+ 8437 1
= 15413 5
imp 15414 89
all 15415
imp 15416 89
imp 15417 15300
imp 15412 15418
+ 15262 938
+ 15420 1
= 15421 17
imp 15422 89
all 15423
imp 15424 89
= 15421 5
imp 15426 89
all 15427
imp 15428 89
imp 108 15429
imp 15425 15430
all 15431
spec 125 15303 2165
spec 15432 642 15433
spec 15419 643 15434
* 634 168
+ 15436 1
= 15437 1376
imp 15438 89
all 15439
imp 15440 89
= 15282 15436
imp 15442 89
all 15443
imp 15444 89
* 844 369
= 15296 15446
imp 15447 89
all 15448
imp 15449 89
+ 15446 1
= 15451 5
imp 15452 89
all 15453
imp 15454 89
imp 15455 15300
imp 15450 15456
* 632 6
spec 15432 15458 15433
spec 15457 642 15459
= 15303 15458
= 15281 1
imp 15462 15300
spec 110 15303 2165
spec 15463 15458 15464
= 1 15436
mulS 632 5
law 15467
refl 15458
law 15469
subst 15466 15458 15303 15468 15470
mp 15461 15465 15471
mp 15445 15460 15472
= 15451 973
imp 15474 89
all 15475
imp 15476 89
imp 11708 15477
imp 11871 15478
= 1097 938
imp 15480 89
all 15481
imp 15482 89
+ 7306 1
= 15484 939
imp 15485 89
all 15486
imp 15487 89
imp 108 15488
imp 15483 15489
all 15490
* 903 17
+ 15492 1
= 15493 148
imp 15494 89
all 15495
imp 15496 89
imp 108 15497
imp 4649 15498
all 15499
all 15500
spec 157 632 2165
spec 15501 632 15502
spec 15491 6 15503
spec 15479 1 15504
mp 11867 15505 11905
mp 186 15506 2165
mp 15441 15473 15507
mp 15408 15435 15508
= 643 643
spec 15402 17 2165
mp 15510 15511 15166
intro 15512
mp 15404 15509 15513
mp 15286 15399 15514
mp 15242 15280 15515
= 643 640
= 15074 1
imp 15518 15255
spec 110 643 2165
spec 15519 640 15520
= 1 15061
refl 640
law 15523
subst 15522 640 435 2165 15524
subst 15518 435 640 15525 2165
mp 15517 15521 15526
mp 15238 15516 15527
mp 15232 15233 15528
intro 15529
mp 186 15530 12103
intro 15531
dne 15532
intro 15533
intro 15534
intro 15535
gen 15536
gen 15537
gen 15538
gen 15539
gen 15540
gen 15541
mp 653 15226 15542
intro 15543
imp 3580 89
spec 210 1 2165
spec 209 5 15546
imp 358 350
spec 206 5 2165
spec 15548 1 15549
mp 200 15550 2165
mp 204 15547 15551
imp 3565 121
spec 110 5 2165
spec 15553 1 15554
subst 3580 1 5 2165 3700
mp 104 15555 15556
mp 108 2165 15557
intro 15558
mp 15545 15552 15559
intro 15560
gen 15561
gen 15562
mp 631 15544 15563
intro 15564
+ 5 258
= 15566 127
spec 4041 258 2165
* 5 499
+ 17 15569
= 15570 1
= 25 42
spec 15 5 2165
spec 15572 258 15573
subst 15571 259 127 15027 15574
mp 15567 15568 15575
intro 15576
mp 4043 2165 15577
intro 15578
gen 15579
mp 262 15022 15580
intro 15581
dne 15582
intro 15583
gen 15584
gen 15585
gen 15586
gen 15587
mp 628 15565 15588
intro 15589
* 6 435
s 15591
* 15592 1
* 14302 17
s 15594
= 15593 15595
imp 15596 89
all 15597
imp 15598 89
imp 5773 15599
all 15600
imp 15601 89
all 15602
imp 204 439
imp 315 15604
all 15605
* 6 583
s 15607
* 15608 1
* 12952 17
s 15610
= 15609 15611
imp 15612 89
all 15613
imp 15614 89
imp 494 15615
all 15616
imp 15617 89
all 15618
imp 15619 89
imp 15606 15620
imp 430 15621
spec 513 17 2165
spec 15622 5 15623
mp 564 15624 2165
mp 571 15625 2165
+ 14307 112
= 5 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 14885 15632
imp 15633 89
imp 770 13959
imp 754 15635
all 15636
all 15637
imp 15638 89
imp 15634 15639
imp 15640 89
imp 15641 89
all 15642
imp 15643 89
s 15024
* 498 435
+ 15646 17
* 15645 15647
+ 435 15648
= 15649 533
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 531 15654
imp 15655 89
* 14337 112
s 15657
* 14336 590
+ 15659 127
* 15658 15660
+ 590 15661
= 15662 592
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 589 15667
imp 15668 89
imp 599 15669
imp 582 15670
all 15671
all 15672
imp 15673 89
imp 15656 15674
imp 15675 89
s 388
* 252 127
+ 15678 5
* 15677 15679
+ 127 15680
spec 15642 15681 2165
= 25 498
imp 15683 89
all 15684
imp 15685 89
imp 121 13175
spec 175 5 2165
spec 15687 252 15688
= 128 498
imp 15690 89
all 15691
imp 15692 89
imp 13759 121
imp 4348 15694
= 128 17
imp 15696 89
all 15697
imp 15698 89
imp 108 706
imp 15699 15700
all 15701
spec 125 5 2165
spec 15702 112 15703
spec 15695 252 15704
mp 4010 15705 2165
+ 12853 1
= 15707 498
imp 15708 89
all 15709
imp 15710 89
= 128 12853
imp 15712 89
all 15713
imp 15714 89
* 51 435
= 4203 15716
imp 15717 89
all 15718
imp 15719 89
+ 15716 1
= 15721 5
imp 15722 89
all 15723
imp 15724 89
imp 15725 13759
imp 15720 15726
= 1104 17
imp 15728 89
all 15729
imp 15730 89
imp 108 13766
imp 15731 15732
all 15733
spec 125 112 2165
spec 15734 8466 15735
spec 15727 252 15736
= 112 8466
imp 6346 13759
spec 110 112 2165
spec 15739 8466 15740
= 1 12853
spec 56 112 2165
refl 8466
law 15744
subst 15742 8466 112 15743 15745
mp 15738 15741 15746
mp 15715 15737 15747
= 15721 639
imp 15749 89
all 15750
imp 15751 89
imp 13759 15752
imp 7167 15753
= 302 634
imp 15755 89
all 15756
imp 15757 89
+ 8463 1
= 15759 1376
imp 15760 89
all 15761
imp 15762 89
imp 108 15763
imp 15758 15764
all 15765
= 15759 148
imp 15767 89
all 15768
imp 15769 89
imp 108 15770
imp 564 15771
all 15772
all 15773
spec 157 51 2165
spec 15774 168 15775
spec 15766 112 15776
spec 15754 112 15777
mp 7163 15778 7176
spec 92 112 2165
mp 5606 15779 15780
mp 15711 15748 15781
mp 15693 15706 15782
mp 15686 15689 15783
mp 531 2165 15784
* 1 15679
+ 15786 127
* 15787 253
+ 15788 5
= 15681 15789
spec 15651 15787 2165
s 541
* 15792 15647
+ 435 15793
* 1 15647
+ 15795 435
* 15796 499
+ 15797 17
= 15794 15798
s 14886
* 14301 583
+ 15801 5
* 15800 15802
+ 583 15803
* 1 15802
+ 15805 583
* 15806 14302
+ 15807 5
= 15804 15808
all 15809
s 14909
* 14336 17
+ 15812 5
* 15811 15813
+ 17 15814
* 1 15813
+ 15816 17
* 15817 14337
+ 15818 5
= 15815 15819
all 15820
all 15821
spec 526 252 2165
spec 15822 127 15823
spec 15810 5 15824
spec 15799 1 15825
mp 15790 15791 15826
intro 15827
mp 15653 15785 15828
intro 15829
mp 15656 2165 15830
= 14964 15661
imp 15832 89
all 15833
imp 15834 89
* 13501 1
= 15836 5
imp 15837 89
all 15838
imp 15839 89
+ 761 5
= 15841 13538
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 13537 15846
imp 15847 89
imp 15840 15848
imp 13545 15849
+ 15801 112
* 15595 15851
= 169 13547
imp 15853 89
all 15854
imp 15855 89
+ 13552 17
= 794 15857
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15856 15862
imp 15863 89
* 13547 1
= 15865 5
imp 15866 89
all 15867
imp 15868 89
+ 794 5
= 15870 15857
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 15856 15875
imp 15876 89
imp 15869 15877
imp 15864 15878
all 15879
= 169 14086
imp 15881 89
all 15882
imp 15883 89
+ 14091 17
= 894 15885
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 15884 15890
imp 15891 89
* 14086 1
= 15893 5
imp 15894 89
all 15895
imp 15896 89
+ 894 5
= 15898 15885
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15884 15903
imp 15904 89
imp 15897 15905
imp 15892 15906
all 15907
all 15908
= 1035 533
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 531 15914
imp 15915 89
+ 1035 5
= 15917 533
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 531 15922
imp 15923 89
imp 545 15924
imp 15916 15925
all 15926
all 15927
all 15928
spec 559 583 2165
spec 15929 435 15930
spec 15909 5 15931
spec 15880 1 15932
spec 15850 15852 15933
mp 599 15934 2165
= 14964 15658
imp 15936 89
all 15937
imp 15938 89
* 844 590
s 15940
* 15941 127
s 15942
= 15836 15943
imp 15944 89
all 15945
imp 15946 89
* 15943 5
= 15836 15948
imp 15949 89
all 15950
imp 15951 89
imp 15947 15952
= 15865 17
imp 15954 89
all 15955
imp 15956 89
= 15865 69
imp 15958 89
all 15959
imp 15960 89
imp 15957 15961
all 15962
spec 335 15592 2165
spec 15963 15595 15964
spec 15953 15851 15965
= 7 583
imp 15967 89
all 15968
imp 15969 89
* 6 590
s 15971
* 15972 1
= 15973 15943
imp 15974 89
all 15975
imp 15976 89
imp 15970 15977
spec 15978 5 2165
mp 582 15979 2165
mp 15939 15966 15980
mp 15835 15935 15981
intro 15982
intro 15983
gen 15984
gen 15985
mp 15673 15831 15986
intro 15987
mp 15676 15682 15988
intro 15989
mp 15644 2165 15990
intro 15991
gen 15992
mp 15603 15626 15993
intro 15994
dne 15995
intro 15996
intro 15997
intro 15998
gen 15999
gen 16000
gen 16001
gen 16002
mp 623 15590 16003
intro 16004
mp 531 2165 2165
intro 16006
intro 16007
mp 539 2165 16008
intro 16009
dne 16010
mp 531 2165 16011
mp 537 2165 2165
intro 16013
intro 16014
mp 539 2165 16015
intro 16016
dne 16017
+ 583 17
= 16019 15627
imp 16020 89
all 16021
imp 16022 89
= 14886 17
imp 16024 89
all 16025
+ 14342 127
= 1467 16027
imp 16028 89
all 16029
imp 16030 89
* 8 14302
+ 16032 112
= 16019 16033
spec 16029 8 2165
* 18 14337
+ 16036 127
= 14012 16037
* 5 14302
+ 16039 112
subst 10854 583 16040 2165 10963
* 17 14337
+ 16042 127
+ 16043 1
= 16044 16037
* 14337 5
= 1 16046
refl 14886
law 16048
subst 16047 14886 17 2165 16049
subst 4951 17 14886 16050 4953
+ 16043 16046
= 16052 1
* 1 9033
+ 3410 112
+ 9034 16055
+ 5 16056
+ 3422 16057
+ 16054 16058
+ 1 16059
= 1 16037
= 16037 1
+ 9034 3410
+ 5 16063
+ 3422 16064
+ 16054 16065
+ 1 16066
+ 16067 112
+ 9054 6367
+ 17 16069
+ 6993 16070
+ 10245 16071
+ 5 16072
+ 16073 127
= 16074 1
+ 16066 112
+ 1 16076
+ 16072 127
+ 5 16078
= 16079 8
= 16078 1
+ 16065 112
+ 16054 16082
+ 16071 127
+ 10245 16084
+ 10245 1
= 16085 16086
= 16084 1
+ 16064 112
+ 3422 16089
+ 16070 127
+ 6993 16091
+ 6993 1
= 16092 16093
= 16091 1
+ 16063 112
+ 5 16096
+ 16069 127
+ 17 16098
= 16099 25
+ 16069 1
+ 6367 1
+ 9054 16102
= 16101 16103
+ 9191 5
+ 16105 1
+ 9191 8
= 16106 16107
all 16108
spec 23 9034 2165
spec 16109 3410 16110
spec 16104 112 16111
refl 16097
law 16113
subst 16100 16096 16056 16112 16114
+ 16070 1
+ 17 16101
= 16116 16117
+ 112 8
= 159 16119
all 16120
spec 23 5 2165
spec 16121 16063 16122
spec 16118 112 16123
subst 16095 16097 16057 16115 16124
refl 16090
law 16126
subst 16094 16089 16057 16125 16127
+ 16071 1
+ 6993 16116
= 16129 16130
+ 6995 5
+ 16132 1
+ 6995 8
= 16133 16134
all 16135
spec 23 3422 2165
spec 16136 16064 16137
spec 16131 112 16138
subst 16088 16090 16058 16128 16139
refl 16083
law 16141
subst 16087 16082 16058 16140 16142
+ 16072 1
+ 10245 16129
= 16144 16145
+ 10252 5
+ 16147 1
+ 10252 8
= 16148 16149
all 16150
spec 23 16054 2165
spec 16151 16065 16152
spec 16146 112 16153
subst 16081 16083 16059 16143 16154
refl 16077
law 16156
subst 16080 16076 16059 16155 16157
+ 16073 1
+ 5 16144
= 16159 16160
spec 23 1 2165
spec 22 16066 16162
spec 16161 112 16163
subst 16075 16077 16060 16158 16164
= 16037 11146
= 16036 1
+ 9033 435
+ 51 16168
* 13 16169
+ 5 17
+ 9027 583
+ 51 16172
* 16171 16173
= 16174 1
+ 16054 3422
+ 1 16176
+ 16177 16064
+ 10245 6993
+ 5 16179
+ 16180 16070
= 16181 1
+ 16176 16064
+ 1 16183
+ 16179 16070
+ 5 16185
= 16186 8
+ 16179 1
+ 10245 16093
= 16188 16189
spec 16151 3422 16152
spec 16190 16064 16191
refl 16184
law 16193
subst 16187 16183 16066 16192 16194
+ 16180 1
+ 5 16188
= 16196 16197
spec 22 16176 16162
spec 16198 16064 16199
subst 16182 16184 16067 16195 16200
* 1 16169
* 5 16169
+ 16202 16203
* 5 16173
* 17 16173
+ 16205 16206
= 16207 1
+ 16177 16203
+ 16180 16206
= 16210 16196
= 16206 1
* 5 16168
+ 6238 16213
* 17 51
* 17 16172
+ 16215 16216
= 16217 1
+ 5 16213
+ 17 16216
= 16220 25
+ 9027 1
* 17 16222
+ 9054 70
= 16223 16224
spec 10193 9033 10194
spec 16225 435 16226
refl 16219
law 16228
subst 16221 16213 16063 16227 16229
+ 1 16216
= 16217 16231
spec 53 5 2165
refl 16214
law 16234
subst 16232 6238 5 16233 16235
subst 16218 16219 16064 16230 16236
* 17 302
+ 16215 70
= 16238 16239
spec 10193 51 10194
spec 16240 16168 16241
subst 16212 16214 16064 16237 16242
refl 16209
law 16244
subst 16211 16203 16064 16243 16245
+ 1 16206
= 16207 16247
= 16205 1
* 1 16168
+ 52 16250
* 5 16172
+ 6238 16252
= 16253 1
+ 1 16250
+ 5 16252
= 16256 8
* 5 16222
+ 10245 59
= 16258 16259
spec 74 1 2165
spec 73 9033 16261
spec 16260 435 16262
refl 16255
law 16264
subst 16257 16250 16176 16263 16265
+ 1 16252
= 16253 16267
refl 16251
law 16269
subst 16268 52 1 6241 16270
subst 16254 16255 16177 16266 16271
* 5 302
+ 6238 59
= 16273 16274
spec 73 51 16261
spec 16275 16168 16276
subst 16249 16251 16177 16272 16277
refl 16204
law 16279
subst 16248 16202 16177 16278 16280
subst 16208 16209 16178 16246 16281
* 16171 1
+ 59 70
= 16283 16284
spec 80 1 2165
spec 79 5 16286
spec 16285 16169 16287
subst 16175 16204 16178 16282 16288
subst 16175 16178 16067 16201 16289
* 13 14302
* 16171 14337
= 16292 16283
= 14337 1
+ 16168 51
+ 16172 51
= 16296 1
+ 9033 8260
+ 9027 302
+ 51 16222
= 16299 16300
+ 9056 8
+ 9056 1
+ 5 16303
= 16302 16304
all 16305
spec 34 9033 2165
spec 16306 51 16307
spec 16301 435 16308
+ 9033 8289
+ 9027 8155
= 16311 16222
refl 16310
law 16313
subst 16312 8289 8260 8292 16314
+ 16172 1
+ 9027 1104
= 16316 16317
+ 9056 5
+ 16319 1
= 16320 16302
all 16321
spec 23 9033 2165
spec 16322 435 16323
spec 16318 51 16324
subst 16297 16310 16298 16315 16325
subst 16297 16298 16169 16309 16326
s 16168
= 1 16296
+ 16168 0
s 16330
+ 16172 0
s 16332
= 16333 193
add0 16168
law 16335
refl 16331
law 16337
subst 16334 16330 16168 16336 16338
addS 16168 0
law 16340
subst 16297 16331 16328 16339 16341
refl 16295
law 16343
subst 16329 16295 16328 16342 16344
= 14337 193
= 14336 1
+ 51 127
* 16348 435
* 8260 583
= 16350 1
+ 435 9033
spec 8290 9033 8291
+ 15716 9033
* 51 583
+ 16355 9027
+ 1 9027
= 16356 16357
spec 56 435 2165
refl 16354
law 16360
subst 16358 15716 435 16359 16361
= 10200 10202
spec 8527 127 8528
spec 16363 435 16364
subst 16351 16354 16352 16362 16365
subst 16351 16352 16168 16353 16366
= 14336 6359
= 634 1
+ 127 51
spec 10654 51 10655
= 1 8289
= 8289 1
s 6065
= 8296 193
add0 127
law 16376
refl 16374
law 16378
subst 16375 6065 127 16377 16379
addS 127 0
law 16381
subst 16373 16374 632 16380 16382
refl 16370
law 16384
subst 16372 16370 632 16383 16385
subst 16369 16370 16348 16371 16386
refl 14301
law 16388
subst 16368 632 16348 16387 16389
subst 16347 16349 16168 16367 16390
refl 14302
law 16392
subst 16346 14301 16168 16391 16393
subst 16294 16328 16295 16345 16394
subst 16294 16295 16169 16327 16395
refl 16291
law 16397
subst 16293 14302 16169 16396 16398
= 16036 14342
spec 15572 1 15573
refl 16032
law 16402
subst 16400 8 13 16401 16403
subst 16167 16291 16170 16399 16404
subst 16167 16170 16067 16290 16405
refl 16033
law 16407
subst 16166 16032 16067 16406 16408
subst 16062 16068 16060 16165 16409
subst 16061 16033 16060 16410 16408
+ 16057 16177
+ 6367 127
+ 9054 16413
+ 17 16414
+ 16415 16180
= 16416 1
+ 3422 16056
+ 16054 16418
+ 1 16419
+ 5 16420
+ 6993 16414
+ 10245 16422
+ 5 16423
+ 17 16424
= 16425 1
+ 5 16419
+ 1 16427
+ 17 16423
+ 5 16429
= 16430 8
= 16429 1
+ 5 16418
+ 16054 16433
+ 17 16422
+ 10245 16435
= 16436 16086
+ 17 16093
+ 6993 25
= 16438 16439
+ 5 113
= 16119 16441
all 16442
spec 34 5 2165
spec 16443 3422 16444
spec 16440 16056 16445
refl 16434
law 16447
subst 16437 16433 16058 16446 16448
+ 17 16086
+ 10245 25
= 16450 16451
spec 16443 16054 16444
spec 16452 16418 16453
subst 16432 16434 16059 16449 16454
refl 16428
law 16456
subst 16431 16427 16059 16455 16457
spec 16443 1 16444
spec 32 16419 16459
subst 16426 16428 16060 16458 16460
+ 16056 16177
+ 5 16462
+ 16414 16180
+ 17 16464
= 16465 25
= 16464 1
+ 3422 16055
+ 16054 16468
+ 1 16469
+ 9034 16470
+ 6993 16413
+ 10245 16472
+ 5 16473
+ 9054 16474
= 16475 1
+ 9034 16469
+ 1 16477
+ 9054 16473
+ 5 16479
= 16480 8
= 16479 1
+ 9034 16468
+ 16054 16483
+ 9054 16472
+ 10245 16485
= 16486 16086
+ 9054 16093
+ 9054 1
+ 6993 16489
= 16488 16490
+ 9191 1
+ 5 16492
= 16107 16493
all 16494
spec 34 9034 2165
spec 16495 3422 16496
spec 16491 16055 16497
refl 16484
law 16499
subst 16487 16483 16418 16498 16500
+ 9054 16086
+ 10245 16489
= 16502 16503
spec 16495 16054 16496
spec 16504 16468 16505
subst 16482 16484 16419 16501 16506
refl 16478
law 16508
subst 16481 16477 16419 16507 16509
+ 9054 8
+ 5 16489
= 16511 16512
spec 16495 1 16496
spec 16513 16469 16514
subst 16476 16478 16420 16510 16515
+ 16055 16177
+ 9034 16517
+ 16413 16180
+ 9054 16519
= 16520 16489
= 16519 1
+ 3422 112
+ 16054 16523
+ 1 16524
+ 3410 16525
+ 6993 127
+ 10245 16527
+ 5 16528
+ 6367 16529
= 16530 1
+ 3410 16524
+ 1 16532
+ 6367 16528
+ 5 16534
= 16535 8
= 16534 1
+ 3410 16523
+ 16054 16538
+ 6367 16527
+ 10245 16540
= 16541 16086
+ 6367 16093
+ 6993 16102
= 16543 16544
+ 8556 8
+ 5 8572
= 16546 16547
all 16548
spec 34 3410 2165
spec 16549 3422 16550
spec 16545 112 16551
refl 16539
law 16553
subst 16542 16538 16468 16552 16554
+ 6367 16086
+ 10245 16102
= 16556 16557
spec 16549 16054 16550
spec 16558 16523 16559
subst 16537 16539 16469 16555 16560
refl 16533
law 16562
subst 16536 16532 16469 16561 16563
+ 6367 8
+ 5 16102
= 16565 16566
spec 16549 1 16550
spec 16567 16524 16568
subst 16531 16533 16470 16564 16569
+ 112 16177
+ 3410 16571
+ 127 16180
+ 6367 16573
= 16574 16102
= 16573 1
+ 112 16176
+ 1 16577
+ 127 16179
+ 5 16579
= 16580 8
= 16579 1
+ 112 3422
+ 16054 16583
+ 127 6993
+ 10245 16585
= 16586 16086
= 128 11146
spec 15 112 2165
spec 16588 3422 16589
refl 16584
law 16591
subst 16587 16583 16523 16590 16592
+ 127 16086
+ 10245 128
= 16594 16595
+ 435 8
+ 5 4203
= 16597 16598
all 16599
spec 34 112 2165
spec 16600 16054 16601
spec 16596 3422 16602
subst 16582 16584 16524 16593 16603
refl 16578
law 16605
subst 16581 16577 16524 16604 16606
+ 5 128
= 8600 16608
spec 16600 1 16601
spec 16609 16176 16610
subst 16576 16578 16525 16607 16611
refl 16572
law 16613
subst 16575 16571 16525 16612 16614
+ 16413 1
+ 6367 128
= 16616 16617
+ 8556 5
+ 16619 1
= 16620 16546
all 16621
spec 23 3410 2165
spec 16622 112 16623
spec 16618 16177 16624
subst 16522 16572 16526 16615 16625
subst 16522 16526 16470 16570 16626
refl 16518
law 16628
subst 16521 16517 16470 16627 16629
+ 16414 1
+ 9054 16616
= 16631 16632
spec 16109 16055 16110
spec 16633 16177 16634
subst 16467 16518 16471 16630 16635
subst 16467 16471 16420 16516 16636
refl 16463
law 16638
subst 16466 16462 16420 16637 16639
+ 16415 1
+ 17 16631
= 16641 16642
spec 16121 16056 16122
spec 16643 16177 16644
subst 16417 16463 16421 16640 16645
subst 16417 16421 16060 16461 16646
+ 16057 14886
+ 16415 16046
= 16649 16641
= 16046 1
* 16169 1
* 16173 5
= 16653 1
* 16168 1
+ 55 16655
* 16172 5
+ 233 16657
= 16658 1
+ 1 16655
+ 5 16657
= 16661 8
= 16657 1
* 9033 1
+ 16664 3129
* 9027 5
+ 16666 3491
= 16667 1
+ 16054 3129
+ 10245 3491
= 16670 16086
refl 16669
law 16672
subst 16671 3129 3422 9568 16673
= 16667 10209
= 16666 1
* 127 3422
* 435 6993
= 16678 1
* 3408 435
spec 3478 435 3479
* 3442 435
* 3444 583
= 16683 6359
refl 16682
law 16685
subst 16684 3442 3408 3449 16686
= 1 16683
spec 3490 435 3497
subst 16688 16682 16677 16689 16686
subst 16679 16682 16680 16687 16690
subst 16679 16680 16054 16681 16691
* 127 3129
* 435 3491
= 16694 3129
refl 16693
law 16696
subst 16695 3129 3422 9568 16697
spec 10419 1 10420
subst 16676 16693 16677 16698 16699
subst 16676 16677 16054 16692 16700
refl 16665
law 16702
subst 16675 16664 16054 16701 16703
subst 16668 16669 16176 16674 16704
* 16172 1
+ 10417 6339
= 16706 16707
* 16319 1
+ 10443 59
= 16709 16710
all 16711
spec 80 9033 2165
spec 16712 435 16713
spec 16708 1 16714
subst 16663 16665 16176 16705 16715
refl 16660
law 16717
subst 16662 16655 16176 16716 16718
+ 1 16657
= 16658 16720
refl 16656
law 16722
subst 16721 55 1 10211 16723
subst 16659 16660 16177 16719 16724
* 16173 1
+ 55 16706
= 16726 16727
spec 8527 16168 8528
spec 16728 1 16729
subst 16654 16656 16177 16725 16730
= 16046 64
subst 16732 14302 16169 16396 16049
subst 16651 16652 16177 16731 16733
refl 16648
law 16735
subst 16650 14886 16177 16734 16736
+ 1 16046
= 16052 16738
= 16043 1
= 16043 11146
= 16042 1
= 16042 70
refl 16039
law 16744
subst 16743 14302 16169 16396 16745
subst 16742 16203 16064 16243 16746
refl 16040
law 16748
subst 16741 16039 16064 16747 16749
subst 16740 16089 16057 16125 16750
+ 16040 14886
refl 16752
law 16753
subst 16739 16040 16057 16751 16754
subst 16053 16648 16412 16737 16755
subst 16053 16412 16060 16647 16756
subst 16053 16060 16033 16411 16757
subst 16045 14886 17 16051 16758
subst 16038 16040 583 16041 16759
mp 16034 16035 16760
intro 16761
mp 16031 2165 16762
intro 16763
gen 16764
mp 16026 2165 16765
intro 16766
dne 16767
mp 16023 2165 16768
intro 16769
gen 16770
mp 536 16018 16771
intro 16772
dne 16773
mp 550 16012 16774
intro 16775
intro 16776
intro 16777
gen 16778
gen 16779
gen 16780
gen 16781
gen 16782
mp 560 16005 16783
intro 16784
+ 2340 17
* 737 16786
+ 112 16787
= 16788 1
* 1 6353
* 112 112
* 17 16791
* 1 16792
+ 17 6353
+ 5 16794
+ 16793 16795
+ 16790 16796
+ 9023 16797
+ 64 16798
* 5 16786
+ 16800 112
* 16801 632
+ 16802 17
= 1 16803
= 16803 1
+ 16793 16794
+ 16790 16806
+ 9023 16807
+ 64 16808
+ 16809 5
* 112 127
* 5 16811
* 127 127
* 112 16813
* 5 16814
+ 112 16811
+ 16815 16816
+ 16812 16817
+ 9067 16818
+ 3414 16819
+ 16820 17
= 16821 1
+ 16808 5
+ 64 16823
+ 16819 17
+ 3414 16825
= 16826 9771
= 16825 1
+ 16807 5
+ 9023 16829
+ 16818 17
+ 9067 16831
= 16832 9096
= 16831 1
+ 16806 5
+ 16790 16835
+ 16817 17
+ 16812 16837
+ 16812 1
= 16838 16839
= 16837 1
+ 16794 5
+ 16793 16842
+ 16816 17
+ 16815 16844
+ 16815 1
= 16845 16846
= 16844 1
+ 5 6353
+ 17 16849
+ 112 25
+ 17 113
= 16851 16852
all 16609
spec 34 17 2165
spec 16854 5 16855
spec 16853 6353 16856
+ 17 9749
+ 16811 17
+ 112 16859
= 16860 113
+ 16811 1
+ 1 16811
= 16862 16863
spec 15 6353 2165
spec 16864 5 16865
refl 16858
law 16867
subst 16861 9749 16849 16866 16868
+ 16816 1
+ 112 16862
= 16870 16871
spec 8602 6353 8603
spec 16872 5 16873
subst 16848 16858 16850 16869 16874
subst 16848 16850 16795 16857 16875
refl 16843
law 16877
subst 16847 16842 16795 16876 16878
+ 16817 1
+ 16815 16870
= 16880 16881
* 435 435
* 127 16883
* 17 16884
+ 16885 5
+ 16886 1
+ 16885 8
= 16887 16888
all 16889
spec 23 16793 2165
spec 16890 16794 16891
spec 16882 5 16892
subst 16841 16843 16796 16879 16893
refl 16836
law 16895
subst 16840 16835 16796 16894 16896
+ 16818 1
+ 16812 16880
= 16898 16899
* 17 9033
+ 16901 5
+ 16902 1
+ 16901 8
= 16903 16904
all 16905
spec 23 16790 2165
spec 16906 16806 16907
spec 16900 5 16908
subst 16834 16836 16797 16897 16909
refl 16830
law 16911
subst 16833 16829 16797 16910 16912
+ 16819 1
+ 9067 16898
= 16914 16915
spec 9472 16807 9473
spec 16916 5 16917
subst 16828 16830 16798 16913 16918
refl 16824
law 16920
subst 16827 16823 16798 16919 16921
+ 16820 1
+ 3414 16914
= 16923 16924
spec 10674 16808 10675
spec 16925 5 16926
subst 16822 16824 16799 16922 16927
= 16803 42
= 16802 1
+ 16790 17
+ 64 16931
+ 51 112
* 16932 16933
+ 16812 112
+ 3414 16935
* 16936 16348
= 16937 1
+ 64 9023
+ 16939 16807
+ 3414 9067
+ 16941 1
+ 3414 9096
= 16942 16943
spec 10674 9023 10675
spec 16944 16807 16945
* 64 16933
* 16931 16933
+ 16947 16948
* 3414 16348
* 16935 16348
+ 16950 16951
= 16952 1
+ 16939 16948
+ 16941 16951
= 16955 16942
= 16951 1
+ 16790 16793
+ 16958 16794
+ 16812 16815
+ 16960 1
+ 16812 16846
= 16961 16962
spec 16906 16793 16907
spec 16963 16794 16964
* 16790 16933
* 17 16933
+ 16966 16967
* 16812 16348
* 112 16348
+ 16969 16970
= 16971 1
+ 16958 16967
+ 16960 16970
= 16974 16961
= 16970 1
+ 16215 6353
* 112 51
+ 16978 16811
= 16979 16863
spec 53 17 2165
refl 16977
law 16982
subst 16980 16215 17 16981 16983
* 112 302
+ 16978 324
= 16985 16986
* 127 8
+ 3466 3442
= 16988 16989
all 16990
spec 74 17 2165
spec 16991 51 16992
spec 16987 112 16993
subst 16976 16977 16794 16984 16994
refl 16973
law 16996
subst 16975 16967 16794 16995 16997
+ 1 16970
= 16971 16999
= 16969 1
* 16790 51
* 16790 112
+ 17002 17003
* 16812 51
* 16812 127
+ 17005 17006
= 17007 1
+ 16790 17003
+ 16812 17006
= 17010 16839
= 17006 1
* 6353 112
* 1 17013
* 16811 127
* 5 17015
= 17016 59
* 16811 1
* 112 3442
= 17018 17019
* 3466 1
= 17021 3504
all 17022
spec 86 17 2165
spec 17023 112 17024
spec 17020 112 17025
refl 17014
law 17027
subst 17017 17013 16792 17026 17028
* 16812 1
* 5 17018
= 17030 17031
spec 85 6353 3418
spec 17032 112 17033
subst 17012 17014 16793 17029 17034
refl 17009
law 17036
subst 17011 17003 16793 17035 17037
+ 1 17006
= 17007 17039
spec 53 16790 2165
refl 17004
law 17042
subst 17040 17002 16790 17041 17043
subst 17008 17009 16958 17038 17044
* 16812 302
+ 17005 17030
= 17046 17047
* 16901 8
* 16901 5
* 16901 1
+ 17050 17051
= 17049 17052
all 17053
spec 74 16790 2165
spec 17054 51 17055
spec 17048 112 17056
subst 17001 17004 16958 17045 17057
refl 16968
law 17059
subst 17000 16966 16958 17058 17060
subst 16972 16973 16959 16998 17061
* 16935 1
+ 17030 324
= 17063 17064
* 16902 1
+ 17051 59
= 17066 17067
all 17068
spec 80 16790 2165
spec 17069 17 17070
spec 17065 16933 17071
subst 16957 16968 16959 17062 17072
subst 16957 16959 16807 16965 17073
refl 16954
law 17075
subst 16956 16948 16807 17074 17076
+ 1 16951
= 16952 17078
= 16950 1
* 64 51
+ 17081 9700
* 3414 51
+ 17083 9703
= 17084 1
+ 64 9700
+ 3414 9703
= 17087 9771
refl 17086
law 17089
subst 17088 9700 9023 9741 17090
+ 1 9703
= 17084 17092
spec 53 64 2165
refl 17082
law 17095
subst 17093 17081 64 17094 17096
subst 17085 17086 16939 17091 17097
* 3414 302
+ 17083 3415
= 17099 17100
spec 10634 51 10635
spec 17101 112 17102
subst 17080 17082 16939 17098 17103
refl 16949
law 17105
subst 17079 16947 16939 17104 17106
subst 16953 16954 16940 17077 17107
* 16936 1
+ 3415 17063
= 17109 17110
spec 9753 16931 9754
spec 17111 16933 17112
subst 16938 16949 16940 17108 17113
subst 16938 16940 16809 16946 17114
* 16932 369
* 16936 632
= 17117 17109
= 632 1
+ 112 51
spec 16588 51 16589
= 1 16370
= 16370 1
s 6008
= 16374 193
add0 112
law 17126
refl 17124
law 17128
subst 17125 6008 112 17127 17129
addS 112 0
law 17131
subst 17123 17124 369 17130 17132
refl 17120
law 17134
subst 17122 17120 369 17133 17135
subst 17119 17120 16933 17121 17136
refl 17116
law 17138
subst 17118 369 16933 17137 17139
* 1 632
= 16802 17141
= 16801 1
+ 64 16790
+ 17144 17
+ 3414 16812
+ 17146 1
+ 3414 16839
= 17147 17148
spec 10674 16790 10675
spec 17149 17 17150
= 16801 14012
= 16800 1
* 1 16849
* 5 25
+ 3414 59
= 17155 17156
spec 73 5 16261
spec 17157 6353 17158
= 16800 59
= 16786 1
= 16786 42
= 3442 3408
spec 66 112 2165
spec 17163 17 17164
refl 516
law 17166
subst 17162 419 6353 17165 17167
subst 17161 9749 16849 16866 17168
refl 519
law 17170
subst 17160 516 16849 17169 17171
subst 17153 17154 17144 17159 17172
refl 520
law 17174
subst 17152 519 17144 17173 17175
subst 17143 17145 16932 17151 17176
refl 521
law 17178
subst 17142 520 16932 17177 17179
subst 16930 17116 16934 17140 17180
subst 16930 16934 16809 17115 17181
refl 522
law 17183
subst 16929 521 16809 17182 17184
subst 16805 16810 16799 16928 17185
subst 16804 522 16799 17186 17184
+ 16793 16849
+ 16790 17188
+ 9023 17189
+ 64 17190
+ 17 17191
+ 17 16811
+ 16815 17193
+ 16812 17194
+ 9067 17195
+ 3414 17196
+ 112 17197
= 17198 1
+ 17 17190
+ 64 17200
+ 112 17196
+ 3414 17202
= 17203 9771
= 17202 1
+ 17 17189
+ 9023 17206
+ 112 17195
+ 9067 17208
= 17209 9096
= 17208 1
+ 17 17188
+ 16790 17212
+ 112 17194
+ 16812 17214
= 17215 16839
= 17214 1
+ 16793 16850
+ 112 17193
+ 16815 17219
= 17220 16846
refl 17218
law 17222
subst 17221 16850 16795 16857 17223
+ 112 16846
+ 16815 113
= 17225 17226
spec 16854 16793 16855
spec 17227 16849 17228
subst 17217 17218 16796 17224 17229
refl 17213
law 17231
subst 17216 17212 16796 17230 17232
+ 112 16839
+ 16812 113
= 17234 17235
spec 16854 16790 16855
spec 17236 17188 17237
subst 17211 17213 16797 17233 17238
refl 17207
law 17240
subst 17210 17206 16797 17239 17241
+ 112 9096
+ 9067 113
= 17243 17244
spec 16854 9023 16855
spec 17245 17189 17246
subst 17205 17207 16798 17242 17247
refl 17201
law 17249
subst 17204 17200 16798 17248 17250
+ 112 9771
+ 3414 113
= 17252 17253
spec 16854 64 16855
spec 17254 17190 17255
subst 17199 17201 16799 17251 17256
= 16788 113
= 16787 1
+ 1 6375
+ 51 17260
* 17261 16849
+ 5 2344
+ 51 17263
* 17264 17193
= 17265 1
+ 9023 16958
+ 64 17267
+ 16849 17268
+ 9067 16960
+ 3414 17270
+ 17193 17271
= 17272 1
+ 16793 6353
+ 16790 17274
+ 9023 17275
+ 64 17276
+ 5 17277
+ 16815 16811
+ 16812 17279
+ 9067 17280
+ 3414 17281
+ 17 17282
= 17283 1
+ 5 17276
+ 64 17285
+ 17 17281
+ 3414 17287
= 17288 9771
= 17287 1
+ 5 17275
+ 9023 17291
+ 17 17280
+ 9067 17293
= 17294 9096
= 17293 1
+ 5 17274
+ 16790 17297
+ 17 17279
+ 16812 17299
= 17300 16839
+ 17 16846
+ 16815 25
= 17302 17303
spec 16443 16793 16444
spec 17304 6353 17305
refl 17298
law 17307
subst 17301 17297 17188 17306 17308
+ 17 16839
+ 16812 25
= 17310 17311
spec 16443 16790 16444
spec 17312 17274 17313
subst 17296 17298 17189 17309 17314
refl 17292
law 17316
subst 17295 17291 17189 17315 17317
+ 17 9096
+ 9067 25
= 17319 17320
spec 16443 9023 16444
spec 17321 17275 17322
subst 17290 17292 17190 17318 17323
refl 17286
law 17325
subst 17289 17285 17190 17324 17326
+ 17 9771
+ 3414 25
= 17328 17329
spec 16443 64 16444
spec 17330 17276 17331
subst 17284 17286 17191 17327 17332
+ 6353 17268
+ 5 17334
+ 16811 17271
+ 17 17336
= 17337 25
= 17336 1
+ 6353 17267
+ 64 17340
+ 16811 17270
+ 3414 17342
= 17343 9771
= 17342 1
+ 6353 16958
+ 9023 17346
+ 16811 16960
+ 9067 17348
= 17349 9096
= 17348 1
+ 6353 16793
+ 16790 17352
+ 16811 16815
+ 16812 17354
= 17355 16839
spec 16864 16793 16865
refl 17353
law 17358
subst 17356 17352 17274 17357 17359
+ 16811 16839
+ 16812 16862
= 17361 17362
+ 9033 8
+ 9033 1
+ 5 17365
= 17364 17366
all 17367
spec 34 6353 2165
spec 17368 16790 17369
spec 17363 16793 17370
subst 17351 17353 17275 17360 17371
refl 17347
law 17373
subst 17350 17346 17275 17372 17374
+ 16811 9096
+ 9067 16862
= 17376 17377
spec 17368 9023 17369
spec 17378 16958 17379
subst 17345 17347 17276 17375 17380
refl 17341
law 17382
subst 17344 17340 17276 17381 17383
+ 16811 9771
+ 3414 16862
= 17385 17386
spec 17368 64 17369
spec 17387 17267 17388
subst 17339 17341 17277 17384 17389
refl 17335
law 17391
subst 17338 17334 17277 17390 17392
+ 17193 1
+ 17 16862
= 17394 17395
spec 16121 6353 16122
spec 17396 17268 17397
subst 17273 17335 17278 17393 17398
subst 17273 17278 17191 17333 17399
* 51 16849
* 17260 16849
+ 17401 17402
* 51 17193
* 17263 17193
+ 17404 17405
= 17406 1
+ 16849 17402
+ 17193 17405
= 17409 17394
= 17405 1
+ 9023 16793
+ 17144 17412
+ 9067 16815
+ 17146 17414
= 17415 1
+ 16790 17412
+ 64 17417
+ 16812 17414
+ 3414 17419
= 17420 9771
+ 16812 9096
+ 9067 16839
= 17422 17423
+ 16901 1
+ 5 17425
= 16904 17426
all 17427
spec 34 16790 2165
spec 17428 9023 17429
spec 17424 16793 17430
refl 17418
law 17432
subst 17421 17417 17267 17431 17433
spec 17149 17412 17150
subst 17416 17418 17268 17434 17435
* 6375 16849
+ 17154 17437
* 5 17193
* 2344 17193
+ 17439 17440
= 17441 1
+ 17144 17437
+ 17146 17440
= 17444 17147
= 17440 1
* 6375 5
* 6375 6353
+ 17447 17448
* 2344 17
* 2344 16811
+ 17450 17451
= 17452 1
+ 9023 17448
+ 9067 17451
= 17455 9096
= 17451 1
* 112 6353
* 1 17458
* 127 16811
* 5 17460
= 17461 59
= 17460 1
* 419 112
* 2340 127
= 17465 3408
refl 17464
law 17467
subst 17466 419 6353 17165 17468
= 1 17465
* 2340 1
* 127 324
= 17471 17472
spec 9515 17 9516
spec 17473 112 17474
subst 17470 17464 17458 17475 17468
subst 17463 17464 17013 17469 17476
subst 17463 17013 16792 17026 17477
refl 17459
law 17479
subst 17462 17458 16792 17478 17480
= 2345 3443
spec 85 112 3418
spec 17482 6353 17483
subst 17457 17459 16793 17481 17484
refl 17454
law 17486
subst 17456 17448 16793 17485 17487
+ 1 17451
= 17452 17489
= 17450 1
* 1 148
* 5 146
= 17493 59
spec 17163 5 17164
refl 17492
law 17496
subst 17494 148 9022 17495 17497
spec 17482 5 17483
subst 17491 17492 9023 17498 17499
refl 17449
law 17501
subst 17490 17447 9023 17500 17502
subst 17453 17454 17412 17488 17503
* 2344 25
+ 17450 2345
= 17505 17506
* 3130 8
+ 3131 3453
= 17508 17509
all 17510
spec 74 6375 2165
spec 17511 5 17512
spec 17507 6353 17513
subst 17446 17449 17412 17504 17514
refl 17443
law 17516
subst 17445 17437 17412 17515 17517
+ 1 17440
= 17441 17519
refl 17438
law 17521
subst 17520 17154 17144 17159 17522
subst 17442 17443 17413 17518 17523
* 17263 1
+ 59 2345
= 17525 17526
spec 79 6375 16286
spec 17527 16849 17528
subst 17411 17438 17413 17524 17529
subst 17411 17413 17268 17436 17530
refl 17408
law 17532
subst 17410 17402 17268 17531 17533
+ 1 17405
= 17406 17535
= 17404 1
* 51 6353
+ 233 17538
* 51 16811
+ 8463 17540
= 17541 1
+ 5 17538
+ 17 17540
= 17544 25
spec 56 6353 2165
refl 17543
law 17547
subst 17545 17538 6353 17546 17548
+ 1 17540
= 17541 17550
refl 17539
law 17552
subst 17551 233 5 9835 17553
subst 17542 17543 16849 17549 17554
* 51 25
+ 8463 55
= 17556 17557
spec 9677 5 9678
spec 17558 6353 17559
subst 17537 17539 16849 17555 17560
refl 17403
law 17562
subst 17536 17401 16849 17561 17563
subst 17407 17408 17269 17534 17564
* 17264 1
+ 55 17525
= 17566 17567
spec 8527 17260 8528
spec 17568 16849 17569
subst 17266 17403 17269 17565 17570
subst 17266 17269 17191 17400 17571
* 17261 516
* 17264 16786
= 17574 17566
refl 17573
law 17576
subst 17575 516 16849 17169 17577
* 1 16786
= 16787 17579
= 737 1
+ 17260 51
+ 17263 51
= 17583 1
+ 51 6375
+ 1 17585
+ 5 302
= 17587 8187
spec 34 1 2165
spec 33 51 17589
spec 17588 6375 17590
+ 6375 51
+ 1 17592
+ 2344 51
+ 5 17594
= 17595 8
+ 2344 1
+ 1 2344
= 17597 17598
spec 15 6375 2165
spec 17599 51 17600
refl 17593
law 17602
subst 17596 17592 17585 17601 17603
+ 17263 1
+ 5 17597
= 17605 17606
spec 22 6375 16162
spec 17607 51 17608
subst 17584 17593 17586 17604 17609
subst 17584 17586 17261 17591 17610
s 17260
= 1 17583
+ 17260 0
s 17614
+ 17263 0
s 17616
= 17617 193
add0 17260
law 17619
refl 17615
law 17621
subst 17618 17614 17260 17620 17622
addS 17260 0
law 17624
subst 17584 17615 17612 17623 17625
refl 17582
law 17627
subst 17613 17582 17612 17626 17628
= 737 193
= 639 1
* 16933 1
* 16348 5
= 17633 1
+ 55 324
+ 233 3466
= 17636 1
+ 1 324
+ 5 3466
= 17639 8
spec 17163 1 17164
refl 17638
law 17642
subst 17640 324 6375 17641 17643
+ 1 3466
= 17636 17645
refl 17635
law 17647
subst 17646 55 1 10211 17648
subst 17637 17638 17260 17644 17649
* 16348 1
+ 55 3442
= 17651 17652
spec 8527 112 8528
spec 17653 1 17654
subst 17634 17635 17260 17650 17655
= 639 64
refl 374
law 17658
subst 17657 369 16933 17137 17659
subst 17631 17632 17260 17656 17660
refl 515
law 17662
subst 17630 374 17260 17661 17663
subst 17581 17612 17582 17629 17664
subst 17581 17582 17261 17611 17665
refl 517
law 17667
subst 17580 515 17261 17666 17668
subst 17259 17573 17262 17578 17669
subst 17259 17262 17191 17572 17670
refl 518
law 17672
subst 17258 517 17191 17671 17673
subst 16789 17192 16799 17257 17674
subst 16789 16799 522 17187 17675
gen 17676
gen 17677
gen 17678
gen 17679
mp 527 16785 17680
intro 17681
imp 494 15599
all 17683
imp 17684 89
all 17685
imp 17686 89
imp 204 17687
all 17688
spec 17688 1 2165
spec 92 1 2165
mp 92 17690 17691
intro 17692
imp 373 15599
all 17694
imp 17695 89
all 17696
imp 17697 89
imp 450 17698
imp 17688 17699
all 17700
imp 1230 505
all 17702
imp 17703 89
all 17704
imp 17705 89
imp 97 17706
ind 17688
* 6 112
s 17709
* 17710 1
* 253 0
s 17712
= 17711 17713
imp 17714 89
all 17715
imp 17716 89
imp 1230 17717
all 17718
spec 17704 0 2165
spec 181 1 2165
imp 97 186
imp 251 17722
all 12547
spec 125 193 2165
spec 17724 0 17725
spec 17723 1 17726
mp 1230 17727 2165
mp 97 17728 3918
mp 180 17721 17729
intro 17730
dne 17731
intro 17732
gen 17733
mp 17719 17720 17734
intro 17735
intro 17736
mp 17707 17708 17737
spec 14845 5 14846
mp 102 17739 14848
mp 450 17740 2165
mp 204 2165 17741
* 14337 17
s 17743
= 15609 17744
imp 17745 89
all 17746
imp 17747 89
imp 5814 17748
all 17749
imp 17750 89
all 17751
imp 17752 89
* 455 5
= 17754 15800
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
* 585 5
= 17761 15811
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 5773 17768
imp 5606 17769
imp 14335 17770
imp 14328 17771
imp 13897 14385
imp 315 17773
all 17774
* 756 5
s 15836
= 17776 17777
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 450 17784
imp 4043 17785
imp 17775 17786
imp 14381 17787
all 17788
= 302 590
imp 17790 89
all 17791
imp 17792 89
= 59 761
imp 17794 89
all 17795
imp 17796 89
imp 434 17797
imp 315 17798
all 17799
* 789 5
* 13621 1
s 17802
= 17801 17803
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 450 17810
imp 446 17811
imp 17800 17812
imp 17793 17813
all 17814
all 17815
spec 471 112 2165
spec 17816 17 17817
spec 17789 17 17818
spec 17772 5 17819
mp 430 17820 2165
mp 442 17821 2165
spec 92 17 2165
mp 5550 17822 17823
mp 811 17824 2165
= 7 634
imp 17826 89
all 17827
imp 17828 89
* 15941 17
s 17830
= 15973 17831
imp 17832 89
all 17833
imp 17834 89
imp 17829 17835
all 17836
imp 17837 89
all 17838
imp 17839 89
= 7 844
imp 17841 89
all 17842
imp 17843 89
* 14598 1
* 14629 17
s 17846
= 17845 17847
imp 17848 89
all 17849
imp 17850 89
imp 17844 17851
all 17852
imp 17853 89
all 17854
imp 17855 89
* 127 17831
+ 17857 17
* 15941 17858
s 17859
= 15973 17860
imp 17861 89
all 17862
imp 17863 89
imp 17829 17864
all 17865
* 17 15800
+ 17867 1
spec 17854 17868 2165
* 789 1
= 17870 5
imp 17871 89
all 17872
imp 17873 89
s 16046
* 15658 17875
* 112 17875
+ 17877 5
* 14337 17878
s 17879
= 1 17860
* 15941 1
s 17882
* 127 17883
+ 17884 1
* 15941 17885
s 17886
* 15943 17883
= 17887 17888
* 14629 1
s 17890
* 5 17891
+ 17892 1
* 14629 17893
s 17894
* 14629 5
s 17896
* 17897 17891
= 17895 17898
all 17899
spec 482 14337 2165
spec 17900 112 17901
spec 17889 5 17902
refl 17880
law 17904
subst 17881 17880 17876 17903 17905
imp 3133 89
* 15943 17831
= 15973 17908
imp 17909 89
all 17910
imp 17911 89
* 14629 435
s 17913
= 17870 17914
imp 17915 89
all 17916
imp 17917 89
* 17914 5
= 17870 17919
imp 17920 89
all 17921
imp 17922 89
imp 17918 17923
= 15893 17
imp 17925 89
all 17926
imp 17927 89
= 15893 69
imp 17929 89
all 17930
imp 17931 89
imp 17928 17932
all 17933
* 193 583
s 17935
spec 335 17936 2165
spec 17934 15658 17937
spec 17924 17875 17938
= 7 435
imp 17940 89
all 17941
imp 17942 89
= 17845 17914
imp 17944 89
all 17945
imp 17946 89
imp 15970 17947
spec 17948 1 2165
spec 209 127 15546
spec 338 1 2165
spec 337 127 17951
mp 17829 17952 2165
mp 4945 17950 17953
mp 17907 17954 2165
mp 17943 17949 17955
mp 15977 17939 17956
mp 17912 2165 17957
intro 17958
* 14629 112
s 17960
* 17914 17961
= 17845 17962
imp 17963 89
all 17964
imp 17965 89
subst 3580 1 127 2165 3700
* 844 761
s 17968
* 17969 1
= 17970 5
imp 17971 89
all 17972
imp 17973 89
* 17875 15658
= 1 17908
* 15943 1
* 1 15943
= 17977 17978
spec 66 15658 2165
spec 17979 17875 17980
refl 17876
law 17982
subst 17976 17876 17975 17981 17983
* 13591 1
= 17985 17831
imp 17986 89
all 17987
imp 17988 89
= 17970 17961
imp 17990 89
all 17991
imp 17992 89
* 17961 5
= 17970 17994
imp 17995 89
all 17996
imp 17997 89
imp 17993 17998
* 938 794
s 18000
* 18001 1
= 18002 17
imp 18003 89
all 18004
imp 18005 89
= 18002 69
imp 18007 89
all 18008
imp 18009 89
imp 18006 18010
all 18011
spec 335 13562 2165
spec 18012 17875 18013
spec 17999 15658 18014
* 13562 17
= 18016 17875
spec 17987 17 2165
mp 18017 18018 2165
intro 18019
mp 17989 18015 18020
subst 17974 17975 17876 17984 18021
subst 17966 127 1 17967 18022
mp 17912 2165 18023
intro 18024
mp 17907 17959 18025
intro 18026
dne 18027
subst 17874 17876 17880 17906 18028
intro 18029
gen 18030
mp 17866 17869 18031
intro 18032
mp 17856 2165 18033
intro 18034
gen 18035
mp 17757 2165 18036
intro 18037
dne 18038
mp 17840 2165 18039
intro 18040
gen 18041
mp 17760 17825 18042
intro 18043
dne 18044
mp 17753 2165 18045
intro 18046
gen 18047
mp 17686 17742 18048
intro 18049
dne 18050
intro 18051
intro 18052
gen 18053
mp 17701 17738 18054
mp 17689 17693 18055
intro 18056
intro 18057
gen 18058
gen 18059
mp 514 17682 18060
intro 18061
s 148
* 17 18063
+ 18064 5
* 112 18065
s 18066
= 18067 1
* 17 17
* 5 18069
* 1 18070
+ 3424 3414
+ 18071 18072
+ 51 18073
s 419
* 18075 18063
= 1 18076
= 18076 1
+ 51 3414
+ 51 3424
* 18079 18080
+ 51 6353
+ 51 9022
* 18082 18083
= 18084 1
+ 18071 3414
+ 18080 18086
* 5 16792
+ 18088 6353
+ 18083 18089
= 18090 1
+ 3424 18086
+ 51 18092
+ 9022 18089
+ 51 18094
= 18095 302
+ 18088 1
+ 9022 18097
+ 9022 1
+ 18088 18099
= 18098 18100
+ 9066 8
+ 9066 1
+ 5 18103
= 18102 18104
all 18105
spec 34 3424 2165
spec 18106 18071 18107
spec 18101 3414 18108
refl 18093
law 18110
subst 18096 18092 18073 18109 18111
+ 18083 1
+ 51 18099
= 18113 18114
spec 8189 3424 8190
spec 18115 18086 18116
subst 18091 18093 18074 18112 18117
* 51 18080
* 3414 18080
+ 18119 18120
* 51 18083
* 6353 18083
+ 18122 18123
= 18124 1
+ 18080 18120
+ 18083 18123
= 18127 18113
= 18123 1
+ 3414 18071
+ 6353 1
+ 1 6353
= 18131 18132
spec 15 3414 2165
spec 18133 18071 18134
* 3414 3424
+ 17083 18136
* 6353 51
* 6353 9022
+ 18138 18139
= 18140 1
+ 3414 18136
+ 6353 18139
= 18143 18131
= 18139 1
* 1 18069
* 5 18146
* 5 16791
* 17 18148
= 18149 1
* 64 18069
spec 3417 18069 3419
* 59 18069
* 69 16791
* 1 16791
= 18154 18155
refl 18153
law 18157
subst 18156 59 64 3427 18158
= 1 18154
spec 84 18069 3437
subst 18160 18153 18147 18161 18158
subst 18150 18153 18151 18159 18162
subst 18150 18151 18071 18152 18163
* 17 3424
* 5 18165
* 112 9022
* 17 18167
= 18168 70
= 18167 1
* 3424 17
* 9022 1
* 5 324
= 18172 18173
spec 85 17 3418
spec 18174 17 18175
* 70 17
* 148 112
= 18178 6375
spec 6398 1 6399
refl 18177
law 18181
subst 18179 70 3424 18180 18182
= 1 18178
spec 17023 1 17024
spec 3434 17 18185
subst 18184 18177 18165 18186 18182
subst 18170 18177 18171 18183 18187
subst 18170 18171 18146 18176 18188
refl 18166
law 18190
subst 18169 18165 18146 18189 18191
spec 6409 3424 6410
subst 18145 18166 18147 18192 18193
subst 18145 18147 18071 18164 18194
refl 18142
law 18196
subst 18144 18136 18071 18195 18197
+ 1 18139
= 18140 18199
spec 53 3414 2165
refl 18137
law 18202
subst 18200 17083 3414 18201 18203
subst 18141 18142 18130 18198 18204
* 6353 302
+ 18138 6407
= 18206 18207
* 16811 8
* 16811 5
+ 18210 17018
= 18209 18211
all 18212
spec 74 3414 2165
spec 18213 51 18214
spec 18208 3424 18215
subst 18129 18137 18130 18205 18216
subst 18129 18130 18086 18135 18217
refl 18126
law 18219
subst 18128 18120 18086 18218 18220
+ 1 18123
= 18124 18222
= 18122 1
* 51 51
* 51 3424
+ 18225 18226
* 51 9022
+ 18225 18228
= 18229 1
+ 51 18226
+ 51 18228
= 18232 302
spec 56 3424 2165
refl 18231
law 18235
subst 18233 18226 3424 18234 18236
+ 1 18228
= 18229 18238
spec 56 51 2165
refl 18227
law 18241
subst 18239 18225 51 18240 18242
subst 18230 18231 18080 18237 18243
* 51 302
+ 18225 55
= 18245 18246
spec 9677 51 9678
spec 18247 3424 18248
subst 18224 18227 18080 18244 18249
refl 18121
law 18251
subst 18223 18119 18080 18250 18252
subst 18125 18126 18087 18221 18253
* 18082 1
+ 55 6407
= 18255 18256
spec 8527 3414 8528
spec 18257 18080 18258
subst 18085 18121 18087 18254 18259
subst 18085 18087 18074 18118 18260
* 18079 473
* 18082 18063
= 18263 18255
= 18063 1
+ 3424 51
+ 1 9022
= 18099 18267
spec 15 3424 2165
spec 18268 51 18269
s 3424
+ 9022 51
= 1 18272
= 18272 1
+ 3424 0
s 18275
+ 9022 0
s 18277
= 18278 193
add0 3424
law 18280
refl 18276
law 18282
subst 18279 18275 3424 18281 18283
addS 3424 0
law 18285
subst 18274 18276 18271 18284 18286
refl 18266
law 18288
subst 18273 18266 18271 18287 18289
= 18063 193
refl 473
law 18292
subst 18291 70 3424 18180 18293
subst 18265 18271 18266 18290 18294
subst 18265 18266 18080 18270 18295
refl 18262
law 18297
subst 18264 473 18080 18296 18298
* 1 18063
= 18076 18300
= 18075 1
+ 3414 51
spec 18133 51 18134
s 3414
+ 6353 51
= 1 18306
= 18306 1
+ 3414 0
s 18309
+ 6353 0
s 18311
= 18312 193
add0 3414
law 18314
refl 18310
law 18316
subst 18313 18309 3414 18315 18317
addS 3414 0
law 18319
subst 18308 18310 18305 18318 18320
refl 18303
law 18322
subst 18307 18303 18305 18321 18323
= 18075 193
refl 478
law 18326
subst 18325 69 3414 6400 18327
subst 18302 18305 18303 18324 18328
subst 18302 18303 18079 18304 18329
refl 479
law 18331
subst 18301 478 18079 18330 18332
subst 18078 18262 18081 18299 18333
subst 18078 18081 18074 18261 18334
subst 18077 479 18074 18335 18332
+ 18073 51
+ 9022 6353
+ 18088 18338
+ 18339 51
= 18340 1
+ 51 18072
+ 18071 18342
+ 18088 302
+ 51 18097
= 18344 18345
* 17 16814
+ 18347 8
+ 18347 1
+ 5 18349
= 18348 18350
all 18351
spec 34 18071 2165
spec 18352 51 18353
spec 18346 18072 18354
+ 18072 51
+ 18071 18356
+ 18338 51
+ 18088 18358
= 18359 18097
= 18358 1
+ 3424 18079
+ 9022 302
= 18363 18114
spec 18106 51 18107
spec 18364 3414 18365
+ 3424 18303
+ 9022 18306
= 18368 18099
refl 18367
law 18370
subst 18369 18303 18079 18304 18371
+ 18338 1
+ 9022 18131
= 18373 18374
+ 9066 5
+ 18376 1
= 18377 18102
all 18378
spec 23 3424 2165
spec 18379 3414 18380
spec 18375 51 18381
subst 18361 18367 18362 18372 18382
subst 18361 18362 18342 18366 18383
refl 18357
law 18385
subst 18360 18356 18342 18384 18386
+ 18339 1
+ 18088 18373
= 18388 18389
+ 18347 5
+ 18391 1
= 18392 18348
all 18393
spec 23 18071 2165
spec 18394 18072 18395
spec 18390 51 18396
subst 18341 18357 18343 18387 18397
subst 18341 18343 18074 18355 18398
s 18073
= 1 18340
+ 18073 0
s 18402
+ 18339 0
s 18404
= 18405 193
add0 18073
law 18407
refl 18403
law 18409
subst 18406 18402 18073 18408 18410
addS 18073 0
law 18412
subst 18341 18403 18400 18411 18413
refl 18337
law 18415
subst 18401 18337 18400 18414 18416
= 18067 193
= 18066 1
* 1 3414
+ 18420 5
+ 1 18421
* 17 18422
* 5 6353
+ 18424 17
+ 5 18425
* 112 18426
= 18427 1
* 17 18421
+ 70 18429
* 112 18425
+ 148 18431
= 18432 1
+ 3424 18429
+ 9022 18431
= 18435 18099
= 18431 1
* 17 18420
+ 18438 69
* 112 18424
+ 18440 419
= 18441 1
+ 18071 69
+ 18088 419
= 18444 18097
refl 18443
law 18446
subst 18445 69 3414 6400 18447
+ 1 419
= 18441 18449
= 18440 1
* 17 3414
* 1 18452
* 5 17458
= 18454 59
= 17458 1
* 3414 17
spec 6409 17 6410
* 69 17
= 17464 6375
refl 18459
law 18461
subst 18460 69 3414 6400 18462
= 1 17464
* 419 1
* 112 70
= 18465 18466
spec 17023 5 17024
spec 18467 17 18468
subst 18464 18459 18452 18469 18462
subst 18456 18459 18457 18463 18470
subst 18456 18457 18070 18458 18471
refl 18453
law 18473
subst 18455 18452 18070 18472 18474
* 3424 3414
spec 18174 3414 18175
* 70 3414
* 148 6353
= 18479 16790
refl 18478
law 18481
subst 18480 70 3424 18180 18482
= 1 18479
spec 3434 3414 18185
subst 18484 18478 18438 18485 18482
subst 18451 18478 18476 18483 18486
subst 18451 18476 18453 18477 18487
subst 18451 18453 18071 18475 18488
refl 18439
law 18490
subst 18450 18438 18071 18489 18491
subst 18442 18443 18086 18448 18492
+ 18424 1
* 112 18494
+ 18440 324
= 18495 18496
spec 16991 18420 16992
spec 18497 5 18498
subst 18437 18439 18086 18493 18499
refl 18434
law 18501
subst 18436 18429 18086 18500 18502
+ 1 18431
= 18432 18504
refl 18430
law 18506
subst 18505 70 3424 18180 18507
subst 18433 18434 18092 18503 18508
spec 16991 1 16992
spec 10192 18421 18510
subst 18428 18430 18092 18509 18511
subst 18428 18092 18073 18109 18512
= 18066 324
= 18065 1
+ 18421 1
+ 18425 5
= 18517 1
+ 18420 13
+ 18424 8
+ 5 18494
= 18520 18521
* 17 16811
+ 18523 8
+ 18523 1
+ 5 18525
= 18524 18526
all 18527
spec 34 18420 2165
spec 18528 1 18529
spec 18522 5 18530
+ 18420 8
+ 18424 18
= 18533 18494
refl 18532
law 18535
subst 18534 8 13 16401 18536
+ 18425 1
+ 18424 25
= 18538 18539
+ 18523 5
+ 18541 1
= 18542 18524
all 18543
spec 23 18420 2165
spec 18544 5 18545
spec 18540 1 18546
subst 18518 18532 18519 18537 18547
subst 18518 18519 18422 18531 18548
= 18065 13
= 18064 1
* 5 18080
* 17 18083
= 18553 1
+ 5 18420
spec 15572 18420 15573
* 5 3424
+ 6238 18557
* 17 9022
+ 16215 18559
= 18560 1
+ 5 18557
+ 17 18559
= 18563 25
= 18559 1
* 64 17
spec 3417 17 3419
* 69 112
= 18568 6375
refl 2668
law 18570
subst 18569 59 64 3427 18571
= 1 18568
spec 84 17 3437
subst 18573 2668 18557 18574 18571
subst 18565 2668 18566 18572 18575
subst 18565 18566 18420 18567 18576
refl 18562
law 18578
subst 18564 18557 18420 18577 18579
+ 1 18559
= 18560 18581
refl 18558
law 18583
subst 18582 6238 5 16233 18584
subst 18561 18562 18555 18580 18585
spec 16240 3424 16241
subst 18554 18558 18555 18586 18587
subst 18554 18555 18421 18556 18588
= 18064 70
refl 474
law 18591
subst 18590 473 18080 18296 18592
subst 18551 18552 18421 18589 18593
refl 475
law 18595
subst 18550 474 18421 18594 18596
subst 18515 18516 18422 18549 18597
refl 476
law 18599
subst 18514 475 18422 18598 18600
subst 18419 18423 18073 18513 18601
refl 477
law 18603
subst 18418 476 18073 18602 18604
subst 18068 18400 18337 18417 18605
subst 18068 18337 18074 18399 18606
subst 18068 18074 479 18336 18607
gen 18608
gen 18609
gen 18610
mp 483 18062 18611
intro 18612
* 12952 5
* 13562 1
s 18615
= 18614 18616
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
= 58 435
imp 18624 89
all 18625
spec 14334 193 2165
spec 306 1 2165
mp 306 18627 18628
imp 706 186
imp 14198 18630
spec 17724 17 17725
spec 18631 112 18632
+ 193 5
= 18634 17
spec 492 5 2165
+ 6 17
= 18637 1
+ 51 13
+ 168 5
= 1 18640
= 18640 1
+ 51 17
+ 18643 5
= 18644 1
+ 51 18
= 18646 302
refl 8187
law 18648
subst 18647 8 13 16401 18649
+ 18643 1
+ 51 25
= 18651 18652
spec 8189 5 8190
spec 18653 1 18654
subst 18645 8187 18639 18650 18655
= 18640 13
= 168 1
+ 5 51
spec 15572 51 15573
+ 17 51
= 1 18661
= 18661 1
s 5998
s 6000
= 18665 193
refl 18664
law 18667
subst 18666 5998 5 6233 18668
addS 5 0
law 18670
subst 18663 18664 6 18669 18671
refl 18659
law 18673
subst 18662 18659 6 18672 18674
subst 18658 18659 8185 18660 18675
refl 7
law 18677
subst 18657 6 8185 18676 18678
subst 18642 8186 18639 18656 18679
subst 18641 7 18639 18680 18678
+ 302 5
spec 8189 1 8190
spec 8188 5 18683
= 18637 42
= 6 1
+ 1 51
spec 15 1 2165
spec 14 51 18688
= 1 18659
= 18659 1
+ 1 0
s 18692
= 18664 193
add0 1
law 18695
refl 18693
law 18697
subst 18694 18692 1 18696 18698
addS 1 0
law 18700
subst 18691 18693 193 18699 18701
refl 18687
law 18703
subst 18690 18687 193 18702 18704
subst 18686 18687 302 18689 18705
refl 18634
law 18707
subst 18685 193 302 18706 18708
subst 18638 18682 18639 18684 18709
subst 18638 18639 7 18681 18710
subst 18638 7 17 2165 18711
mp 18635 18636 18712
intro 18713
mp 494 18633 18714
mp 1770 18715 2165
mp 5773 18629 18716
* 14480 5
s 17985
= 18718 18719
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
* 12952 1
* 12951 12951
* 12951 18728
s 18729
= 18727 18730
imp 18731 89
all 18732
= 302 12951
imp 18734 89
all 18735
imp 18736 89
spec 417 451 2165
spec 7173 435 7174
mp 7163 18739 7176
mp 14381 18740 2165
mp 18737 18738 18741
* 634 761
s 18743
* 18744 5
s 17970
= 18745 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
* 632 17
* 632 14479
* 18754 18755
+ 18756 5
* 14480 18757
= 18758 18719
imp 18759 89
all 18760
imp 18761 89
* 369 12951
* 11117 18763
+ 18764 1
spec 18751 18765 2165
* 12952 18765
* 13562 18764
s 18768
= 18767 18769
spec 18760 18764 2165
= 18758 1
* 12952 18764
+ 18773 18727
* 14480 18756
+ 18775 18718
= 18776 1
+ 18773 18730
* 14479 14479
* 14479 18779
s 18780
+ 18775 18781
= 18782 1
* 584 18764
s 18784
+ 18773 18785
* 13500 18756
s 18787
+ 18775 18788
= 18789 1
+ 12952 584
* 18791 18764
s 18792
+ 14480 13500
* 18794 18756
s 18795
* 1 18756
s 18797
= 18796 18798
= 1 13591
= 13591 1
+ 369 168
* 18802 583
s 18803
+ 632 369
* 18805 590
s 18806
= 18807 1
+ 12951 584
s 18809
= 1 18794
+ 14480 1
+ 14479 1
s 18813
= 18812 18814
spec 11 12951 2165
spec 18815 584 18816
refl 18791
law 18818
subst 18811 18791 18810 18817 18819
= 18807 193
* 18805 1
+ 642 374
= 18822 18823
+ 634 5
* 18825 1
+ 7303 59
= 18826 18827
all 18828
spec 80 369 2165
spec 18829 168 18830
spec 18824 583 18831
refl 18804
law 18833
subst 18821 18803 18809 18832 18834
subst 18808 18810 18791 18820 18835
s 6973
= 13591 18837
s 1455
= 1 18805
addS 369 17
law 18841
refl 18802
law 18843
subst 18840 18802 18839 18842 18844
= 634 193
+ 632 112
= 1 18847
refl 1455
law 18849
subst 18848 1455 127 2165 18850
refl 632
law 18852
subst 18846 127 1455 18851 18853
subst 16369 18839 18802 18845 18854
refl 13562
law 18856
subst 18838 632 18802 18855 18857
subst 18801 18804 18791 18836 18858
subst 18800 13562 18791 18859 18857
refl 18793
law 18861
subst 18799 18791 13562 18860 18862
+ 18773 18784
s 18864
+ 18775 18787
s 18866
= 18867 193
= 1 18795
* 18794 1
* 14480 1
* 13500 1
+ 18871 18872
= 18870 18873
+ 18744 5
* 18875 1
* 18744 1
+ 18877 59
= 18876 18878
all 18879
spec 80 12952 2165
spec 18880 584 18881
spec 18874 18764 18882
refl 18792
law 18884
subst 18869 18792 18864 18883 18885
refl 18865
law 18887
subst 18868 18864 18792 18886 18888
addS 18773 18784
law 18890
subst 18790 18865 18793 18889 18891
subst 18790 18793 18769 18863 18892
+ 18775 193
= 18782 18894
= 1 18787
= 18787 1
* 168 11117
* 583 18763
* 18898 18899
* 590 18755
* 1 18901
= 18902 18780
* 369 18754
= 1 18904
= 18904 1
* 369 267
* 632 12716
= 18908 642
refl 18907
law 18910
subst 18909 267 583 2165 18911
+ 18424 9022
+ 3414 18913
+ 5 18914
= 1 18908
= 18908 1
+ 5 3414
* 16933 18918
* 16348 16794
= 18920 1
+ 18918 18913
+ 16794 1
+ 17 18131
= 18923 18924
spec 16121 3414 16122
spec 18925 18913 18926
* 51 18918
* 112 18918
+ 18928 18929
* 51 16794
* 127 16794
+ 18931 18932
= 18933 1
+ 18918 18929
+ 16794 18932
= 18936 18923
= 18932 1
+ 9022 18424
+ 1 9066
= 18103 18940
spec 15 9022 2165
spec 18941 18424 18942
* 112 3414
+ 148 18944
* 127 6353
+ 146 18946
= 18947 1
+ 9022 18944
+ 9066 18946
= 18950 18103
= 18946 1
* 5 419
* 17 2340
= 18954 70
refl 18953
law 18956
subst 18955 419 6353 17165 18957
* 9022 17
* 9066 1
* 17 3442
= 18960 18961
spec 3435 112 3436
spec 18962 17 18963
* 148 17
* 146 112
= 18966 6375
refl 18965
law 18968
subst 18967 148 9022 17495 18969
= 1 18966
* 146 1
* 127 70
= 18972 18973
spec 9515 5 9516
spec 18974 17 18975
subst 18971 18965 18944 18976 18969
subst 18952 18965 18959 18970 18977
subst 18952 18959 18953 18964 18978
subst 18952 18953 18424 18958 18979
refl 18949
law 18981
subst 18951 18944 18424 18980 18982
+ 1 18946
= 18947 18984
refl 18945
law 18986
subst 18985 148 9022 17495 18987
subst 18948 18949 18939 18983 18988
* 127 25
+ 146 3442
= 18990 18991
* 435 8
+ 3444 3129
= 18993 18994
all 18995
spec 74 112 2165
spec 18996 5 18997
spec 18992 3414 18998
subst 18938 18945 18939 18989 18999
subst 18938 18939 18913 18943 19000
refl 18935
law 19002
subst 18937 18929 18913 19001 19003
+ 1 18932
= 18933 19005
= 18931 1
* 51 3414
+ 233 19008
+ 8463 17538
= 19010 1
+ 5 19008
+ 17 17538
= 19013 25
spec 56 3414 2165
refl 19012
law 19016
subst 19014 19008 3414 19015 19017
+ 1 17538
= 19010 19019
refl 19009
law 19021
subst 19020 233 5 9835 19022
subst 19011 19012 18918 19018 19023
spec 17558 3414 17559
subst 19007 19009 18918 19024 19025
refl 18930
law 19027
subst 19006 18928 18918 19026 19028
subst 18934 18935 18922 19004 19029
spec 17653 18918 17654
subst 18921 18930 18922 19030 19031
subst 18921 18922 18915 18927 19032
* 16933 267
* 16348 12716
= 19035 17651
= 12716 1
* 18643 5
* 16933 17
= 19039 1
+ 233 69
+ 8463 419
= 19042 1
+ 5 69
+ 17 419
= 19045 25
refl 19044
law 19047
subst 19046 69 3414 6400 19048
= 19042 18449
refl 19041
law 19051
subst 19050 233 5 9835 19052
subst 19043 19044 18918 19049 19053
= 17632 17635
spec 8527 17 8528
spec 19055 5 19056
subst 19040 19041 18918 19054 19057
= 12716 3424
= 369 1
spec 14013 51 14014
= 1 17120
= 17120 1
= 17124 193
add0 17
law 19065
refl 18665
law 19067
subst 19064 6000 17 19066 19068
addS 17 0
law 19070
subst 19063 18665 168 19069 19071
refl 18661
law 19073
subst 19062 18661 168 19072 19074
subst 19060 18661 18643 19061 19075
refl 267
law 19077
subst 19059 168 18643 19076 19078
subst 19037 19038 18918 19058 19079
refl 19034
law 19081
subst 19036 267 18918 19080 19082
* 1 12716
= 18908 19084
subst 19085 369 16933 17137 18911
subst 18917 19034 18919 19083 19086
subst 18917 18919 18915 19033 19087
subst 18916 18907 18915 19088 18911
+ 5 9022
* 18643 19090
+ 17 9066
* 16933 19092
= 19093 1
+ 3414 18424
+ 19090 19095
+ 6353 18523
+ 19092 19097
= 19098 1
+ 9022 19095
+ 5 19100
+ 9066 19097
+ 17 19102
= 19103 25
= 19102 1
+ 3414 18939
+ 9066 18523
+ 6353 19107
= 19108 18131
refl 19106
law 19110
subst 19109 18939 18913 18943 19111
+ 9066 18131
+ 6353 18103
= 19113 19114
+ 9024 8
+ 9024 1
+ 5 19117
= 19116 19118
all 19119
spec 34 9022 2165
spec 19120 3414 19121
spec 19115 18424 19122
subst 19105 19106 18914 19112 19123
refl 19101
law 19125
subst 19104 19100 18914 19124 19126
+ 19092 1
+ 17 18103
= 19128 19129
spec 16121 9022 16122
spec 19130 19095 19131
subst 19099 19101 18915 19127 19132
* 51 19090
* 17 19090
+ 19134 19135
* 51 19092
* 112 19092
+ 19137 19138
= 19139 1
+ 19090 19135
+ 19092 19138
= 19142 19128
= 19138 1
+ 69 18559
* 112 9066
+ 419 19146
= 19147 1
+ 3414 18559
+ 6353 19146
= 19150 18131
= 19146 1
* 3414 112
spec 6409 112 6410
* 419 127
= 19155 3408
refl 18568
law 19157
subst 19156 69 3414 6400 19158
= 1 19155
spec 18467 112 18468
subst 19160 18568 18559 19161 19158
subst 19152 18568 19153 19159 19162
subst 19152 19153 18424 19154 19163
refl 19149
law 19165
subst 19151 18559 18424 19164 19166
+ 1 19146
= 19147 19168
refl 19145
law 19170
subst 19169 69 3414 6400 19171
subst 19148 19149 19095 19167 19172
* 112 25
+ 419 324
= 19174 19175
spec 16991 5 16992
spec 19176 9022 19177
subst 19144 19145 19095 19173 19178
refl 19141
law 19180
subst 19143 19135 19095 19179 19181
+ 1 19138
= 19139 19183
= 19137 1
+ 233 18228
* 51 9066
+ 8463 19187
= 19188 1
+ 5 18228
+ 17 19187
= 19191 25
spec 56 9022 2165
refl 19190
law 19194
subst 19192 18228 9022 19193 19195
+ 1 19187
= 19188 19197
refl 19186
law 19199
subst 19198 233 5 9835 19200
subst 19189 19190 19090 19196 19201
spec 17558 9022 17559
subst 19185 19186 19090 19202 19203
refl 19136
law 19205
subst 19184 19134 19090 19204 19206
subst 19140 19141 19096 19182 19207
spec 19055 19090 19056
subst 19094 19136 19096 19208 19209
subst 19094 19096 18915 19133 19210
* 18643 11117
* 16933 18754
= 19213 17632
= 18754 1
* 16933 5
* 16348 17
= 19217 1
+ 233 148
+ 8463 146
= 19220 1
+ 5 148
+ 17 146
= 19223 25
refl 19222
law 19225
subst 19224 148 9022 17495 19226
+ 1 146
= 19220 19228
refl 19219
law 19230
subst 19229 233 5 9835 19231
subst 19221 19222 19090 19227 19232
spec 17653 5 17654
subst 19218 19219 19090 19233 19234
= 18754 3424
refl 11117
law 19237
subst 19236 369 16933 17137 19238
subst 19215 19216 19090 19235 19239
refl 19212
law 19241
subst 19214 11117 19090 19240 19242
* 1 18754
= 18904 19244
refl 18898
law 19246
subst 19245 168 18643 19076 19247
subst 18906 19212 19091 19243 19248
subst 18906 19091 18915 19211 19249
subst 18906 18915 18907 19089 19250
subst 18906 18907 12951 18912 19251
subst 18905 18898 12951 19252 19247
* 14479 1
= 19254 18780
= 1 18901
= 18901 1
* 583 369
* 19258 12951
* 590 632
* 19260 14479
* 1 14479
= 19261 19262
spec 6987 369 6988
refl 19259
law 19265
subst 19263 19258 12951 19264 19266
= 1 19261
* 19260 1
* 590 642
= 19269 19270
spec 7017 369 7018
spec 19271 12951 19272
subst 19268 19259 18899 19273 19266
subst 19257 19259 18728 19267 19274
refl 18899
law 19276
subst 19256 18899 18728 19275 19277
refl 18729
law 19279
subst 19255 18728 18899 19278 19280
subst 18903 12951 18898 19253 19281
* 18754 1
* 13500 19283
* 18904 6338
= 19284 19285
* 13546 59
* 639 10048
= 19287 19288
all 19289
* 8438 59
* 1376 70
= 19291 19292
all 19293
all 19294
spec 425 168 2165
spec 19295 583 19296
spec 19290 11117 19297
spec 19286 18763 19298
subst 18897 18900 18729 19282 19299
refl 18784
law 19301
subst 18896 18784 18729 19300 19302
refl 18778
law 19304
subst 18895 18729 18784 19303 19305
subst 18783 18786 18769 18893 19306
+ 18775 1
= 18776 19308
refl 18774
law 19310
subst 19309 18727 18730 2165 19311
subst 18777 18778 18769 19307 19312
+ 18756 1
* 14480 19314
+ 18775 18871
= 19315 19316
* 18744 8
+ 18745 18877
= 19318 19319
all 19320
spec 74 12952 2165
spec 19321 18764 19322
spec 19317 1 19323
subst 18772 18774 18769 19313 19324
mp 18770 18771 19325
intro 19326
mp 18762 18766 19327
intro 19328
mp 18753 2165 19329
intro 19330
gen 19331
mp 18733 18742 19332
intro 19333
dne 19334
mp 18726 2165 19335
intro 19336
gen 19337
mp 18626 18717 19338
intro 19339
dne 19340
mp 18623 2165 19341
intro 19342
gen 19343
mp 449 2165 19344
intro 19345
dne 19346
intro 19347
intro 19348
intro 19349
intro 19350
gen 19351
gen 19352
gen 19353
gen 19354
mp 472 18613 19355
intro 19356
* 2340 69
= 19358 1
* 112 83
* 112 69
* 127 19361
= 19362 1
* 112 3416
* 146 148
= 1 19365
spec 18974 70 18975
refl 421
law 19368
subst 19366 421 19364 19367 19369
= 19362 3442
= 19361 1
* 17 148
= 1 19373
= 19373 1
= 19373 70
refl 3416
law 19377
subst 19376 70 3424 18180 19378
subst 19375 18557 18420 18577 19379
subst 19374 3416 18420 19380 19378
* 17 64
= 18944 1
* 1 69
= 18953 59
refl 19384
law 19386
subst 19385 69 3414 6400 19387
* 3424 5
spec 18174 5 18175
= 18965 3424
refl 2483
law 19392
subst 19391 70 3424 18180 19393
= 1 18965
spec 3434 5 18185
subst 19395 2483 19382 19396 19393
subst 19383 2483 19389 19394 19397
subst 19383 19389 19384 19390 19398
subst 19383 19384 18420 19388 19399
= 19361 324
refl 83
law 19402
subst 19401 59 64 3427 19403
subst 19372 19382 18420 19400 19404
subst 19372 18420 3416 19381 19405
refl 19360
law 19407
subst 19371 83 3416 19406 19408
subst 19363 19364 421 19370 19409
spec 17473 59 17474
subst 19359 19360 421 19410 19411
gen 19412
gen 19413
gen 19414
gen 19415
mp 426 19357 19416
intro 19417
spec 408 1 2165
mp 315 19419 2165
* 17 18069
s 19421
= 1403 19422
imp 19423 89
all 19424
imp 19425 89
s 59
* 6 19427
= 19428 412
spec 19424 19427 2165
s 64
* 193 19431
* 1 1
* 1 19433
s 19434
= 19432 19435
subst 3540 5 193 2165 3577
* 6 5
s 19438
* 13188 19439
= 19440 1
+ 19433 19434
+ 19433 19442
+ 19433 19443
+ 1 19444
+ 1 19445
+ 1 19446
+ 51 19447
+ 51 19448
* 193 193
* 193 19450
s 19451
* 6 6
* 6 19453
s 19454
= 1 19455
= 19455 1
+ 19448 51
+ 410 411
+ 410 19459
+ 410 19460
+ 5 19461
+ 5 19462
+ 5 19463
+ 51 19464
+ 19465 51
= 19466 1
+ 19447 51
+ 51 19468
+ 19464 51
+ 51 19470
= 19471 302
= 19470 1
+ 51 19446
+ 1 19474
spec 17588 19446 17590
+ 19446 51
+ 1 19477
+ 19463 51
+ 5 19479
= 19480 8
= 19479 1
+ 51 19445
+ 1 19483
spec 17588 19445 17590
+ 19445 51
+ 1 19486
+ 19462 51
+ 5 19488
= 19489 8
= 19488 1
+ 51 19444
+ 1 19492
spec 17588 19444 17590
+ 19444 51
+ 1 19495
+ 19461 51
+ 5 19497
= 19498 8
= 19497 1
+ 51 19443
+ 19433 19501
+ 410 302
+ 410 1
+ 51 19504
= 19503 19505
+ 18069 8
+ 18069 1
+ 5 19508
= 19507 19509
all 19510
spec 34 19433 2165
spec 19511 51 19512
spec 19506 19443 19513
+ 19443 51
+ 19433 19515
+ 19460 51
+ 410 19517
= 19518 19504
= 19517 1
+ 51 19442
+ 19433 19521
spec 19506 19442 19513
+ 19442 51
+ 19433 19524
+ 19459 51
+ 410 19526
= 19527 19504
= 19526 1
+ 51 19434
+ 19433 19530
spec 19506 19434 19513
+ 19434 51
+ 19433 19533
+ 411 51
+ 410 19535
= 19536 19504
+ 411 1
+ 1 411
= 19538 19539
spec 15 19434 2165
spec 19540 51 19541
refl 19534
law 19543
subst 19537 19533 19530 19542 19544
+ 19459 1
+ 410 19538
= 19546 19547
+ 18069 5
+ 19549 1
= 19550 19507
all 19551
spec 23 19433 2165
spec 19552 19434 19553
spec 19548 51 19554
subst 19529 19534 19531 19545 19555
subst 19529 19531 19521 19532 19556
refl 19525
law 19558
subst 19528 19524 19521 19557 19559
+ 19460 1
+ 410 19546
= 19561 19562
spec 19552 19442 19553
spec 19563 51 19564
subst 19520 19525 19522 19560 19565
subst 19520 19522 19501 19523 19566
refl 19516
law 19568
subst 19519 19515 19501 19567 19569
+ 19461 1
+ 410 19561
= 19571 19572
spec 19552 19443 19553
spec 19573 51 19574
subst 19500 19516 19502 19570 19575
subst 19500 19502 19492 19514 19576
refl 19496
law 19578
subst 19499 19495 19492 19577 19579
+ 19462 1
+ 5 19571
= 19581 19582
spec 22 19444 16162
spec 19583 51 19584
subst 19491 19496 19493 19580 19585
subst 19491 19493 19483 19494 19586
refl 19487
law 19588
subst 19490 19486 19483 19587 19589
+ 19463 1
+ 5 19581
= 19591 19592
spec 22 19445 16162
spec 19593 51 19594
subst 19482 19487 19484 19590 19595
subst 19482 19484 19474 19485 19596
refl 19478
law 19598
subst 19481 19477 19474 19597 19599
+ 19464 1
+ 5 19591
= 19601 19602
spec 22 19446 16162
spec 19603 51 19604
subst 19473 19478 19475 19600 19605
subst 19473 19475 19448 19476 19606
refl 19469
law 19608
subst 19472 19468 19448 19607 19609
+ 19465 1
+ 51 19601
= 19611 19612
spec 8189 19447 8190
spec 19613 51 19614
subst 19467 19469 19449 19610 19615
s 19448
= 1 19466
+ 19448 0
s 19619
+ 19465 0
s 19621
= 19622 193
add0 19448
law 19624
refl 19620
law 19626
subst 19623 19619 19448 19625 19627
addS 19448 0
law 19629
subst 19467 19620 19617 19628 19630
refl 19458
law 19632
subst 19618 19458 19617 19631 19633
= 19455 193
= 19454 1
+ 1 19433
+ 1 19637
+ 51 19638
* 302 19639
+ 5 410
+ 5 19641
+ 51 19642
* 8185 19643
= 19644 1
+ 1 19443
+ 19639 19646
+ 5 19460
+ 19643 19648
= 19649 1
+ 19638 19646
+ 51 19651
+ 19642 19648
+ 51 19653
= 19654 302
= 19653 1
+ 19637 19646
+ 1 19657
+ 19641 19648
+ 5 19659
= 19660 8
= 19659 1
+ 19433 19646
+ 1 19663
+ 410 19648
+ 5 19665
= 19666 8
+ 410 8
+ 5 19504
= 19668 19669
spec 19511 1 19512
spec 19670 19443 19671
refl 19664
law 19673
subst 19667 19663 19445 19672 19674
+ 19641 1
= 19676 19669
spec 22 19433 16162
spec 19677 19646 19678
subst 19662 19664 19446 19675 19679
refl 19658
law 19681
subst 19661 19657 19446 19680 19682
+ 19642 1
+ 5 19676
= 19684 19685
spec 22 19637 16162
spec 19686 19646 19687
subst 19656 19658 19447 19683 19688
refl 19652
law 19690
subst 19655 19651 19447 19689 19691
+ 19643 1
+ 51 19684
= 19693 19694
spec 8189 19638 8190
spec 19695 19646 19696
subst 19650 19652 19448 19692 19697
* 51 19639
* 1 19639
+ 19699 19700
* 51 19643
* 5 19643
+ 19702 19703
= 19704 1
+ 19639 19700
+ 19643 19703
= 19707 19693
= 19703 1
* 1 19638
+ 52 19710
* 5 19642
+ 6238 19712
= 19713 1
+ 1 19710
+ 5 19712
= 19716 8
= 19712 1
* 1 19637
+ 19433 19719
* 5 19641
+ 410 19721
= 19722 19504
* 5 8
+ 410 59
= 19724 19725
spec 73 1 16261
spec 19726 19433 19727
refl 19720
law 19729
subst 19723 19719 19442 19728 19730
spec 19726 19637 19727
subst 19718 19720 19443 19731 19732
refl 19715
law 19734
subst 19717 19710 19443 19733 19735
+ 1 19712
= 19713 19737
refl 19711
law 19739
subst 19738 52 1 6241 19740
subst 19714 19715 19646 19736 19741
spec 16275 19638 16276
subst 19709 19711 19646 19742 19743
refl 19706
law 19745
subst 19708 19700 19646 19744 19746
+ 1 19703
= 19704 19748
= 19702 1
* 51 19638
+ 18225 19751
* 51 19642
+ 18225 19753
= 19754 1
+ 51 19751
+ 51 19753
= 19757 302
= 19753 1
* 51 19637
+ 55 19760
* 51 19641
+ 233 19762
= 19763 1
+ 1 19760
+ 5 19762
= 19766 8
= 19762 1
* 51 19433
+ 55 19769
* 51 410
+ 233 19771
= 19772 1
+ 1 19769
+ 5 19771
= 19775 8
spec 56 19433 2165
refl 19774
law 19778
subst 19776 19769 19433 19777 19779
+ 1 19771
= 19772 19781
refl 19770
law 19783
subst 19782 55 1 10211 19784
subst 19773 19774 19637 19780 19785
spec 9677 1 9678
spec 9676 19433 19787
subst 19768 19770 19637 19786 19788
refl 19765
law 19790
subst 19767 19760 19637 19789 19791
+ 1 19762
= 19763 19793
refl 19761
law 19795
subst 19794 55 1 10211 19796
subst 19764 19765 19638 19792 19797
spec 9676 19637 19787
subst 19759 19761 19638 19798 19799
refl 19756
law 19801
subst 19758 19751 19638 19800 19802
+ 1 19753
= 19754 19804
refl 19752
law 19806
subst 19805 18225 51 18240 19807
subst 19755 19756 19639 19803 19808
spec 18247 19638 18248
subst 19750 19752 19639 19809 19810
refl 19701
law 19812
subst 19749 19699 19639 19811 19813
subst 19705 19706 19647 19747 19814
spec 8527 1 8528
spec 8526 19639 19816
subst 19645 19701 19647 19815 19817
subst 19645 19647 19448 19698 19818
* 302 19450
* 8185 19453
= 19821 8524
= 19453 1
* 302 302
* 8185 8185
= 19825 1
+ 302 19637
spec 8188 19637 18683
* 1 302
+ 18245 19829
* 51 8185
* 5 8185
+ 19831 19832
= 19833 1
+ 302 19829
+ 8185 19832
= 19836 8186
= 19832 1
+ 52 19433
+ 6238 410
+ 1 410
= 19840 19841
refl 19839
law 19843
subst 19842 52 1 6241 19844
spec 16275 1 16276
subst 19838 19839 19637 19845 19846
refl 19835
law 19848
subst 19837 19829 19637 19847 19849
+ 1 19832
= 19833 19851
= 19831 1
+ 18225 233
= 19854 1
+ 51 55
+ 51 233
= 19857 302
refl 19856
law 19859
subst 19858 55 1 10211 19860
+ 1 233
= 19854 19862
refl 18246
law 19864
subst 19863 18225 51 18240 19865
subst 19855 19856 302 19861 19866
spec 18247 1 18248
subst 19853 18246 302 19867 19868
refl 19830
law 19870
subst 19852 18245 302 19869 19871
subst 19834 19835 19827 19850 19872
spec 8526 302 19816
subst 19826 19830 19827 19873 19874
subst 19826 19827 19639 19828 19875
* 302 193
* 8185 6
= 19878 8524
refl 19877
law 19880
subst 19879 193 302 18706 19881
* 1 6
= 19453 19883
refl 19450
law 19885
subst 19884 193 302 18706 19886
subst 19823 19877 19824 19882 19887
subst 19823 19824 19639 19876 19888
refl 19820
law 19890
subst 19822 19450 19639 19889 19891
* 1 19453
= 19454 19893
refl 19451
law 19895
subst 19894 193 302 18706 19896
subst 19636 19820 19640 19892 19897
subst 19636 19640 19448 19819 19898
refl 19452
law 19900
subst 19635 19451 19448 19899 19901
subst 19457 19617 19458 19634 19902
subst 19457 19458 19449 19616 19903
subst 19456 19452 19449 19904 19901
+ 51 302
+ 51 19637
* 19906 19907
+ 51 8185
+ 51 19641
* 19909 19910
= 19911 1
+ 1 19646
+ 51 19913
+ 19907 19914
+ 5 19648
+ 51 19916
+ 19910 19917
= 19918 1
+ 19637 19914
+ 51 19920
+ 19641 19917
+ 51 19922
= 19923 302
= 19922 1
+ 19433 19914
+ 1 19926
+ 410 19917
+ 5 19928
= 19929 8
= 19928 1
+ 19433 19913
+ 51 19932
+ 410 19916
+ 51 19934
= 19935 302
= 19934 1
spec 19670 19646 19671
subst 19937 19664 19446 19675 19938
refl 19933
law 19940
subst 19936 19932 19446 19939 19941
spec 19506 19913 19513
subst 19931 19933 19474 19942 19943
refl 19927
law 19945
subst 19930 19926 19474 19944 19946
spec 19677 19914 19678
subst 19925 19927 19475 19947 19948
subst 19925 19475 19448 19476 19949
refl 19921
law 19951
subst 19924 19920 19448 19950 19952
+ 19910 1
+ 51 19676
= 19954 19955
spec 8189 19637 8190
spec 19956 19914 19957
subst 19919 19921 19449 19953 19958
* 51 19907
* 302 19907
+ 19960 19961
* 51 19910
* 8185 19910
+ 19963 19964
= 19965 1
+ 19907 19961
+ 19910 19964
= 19968 19954
= 19964 1
+ 1 19442
+ 19907 19971
+ 5 19459
+ 19910 19973
= 19974 1
+ 19637 19971
+ 51 19976
+ 19641 19973
+ 51 19978
= 19979 302
= 19978 1
+ 19433 19971
+ 1 19982
+ 410 19973
+ 5 19984
= 19985 8
spec 19670 19442 19671
refl 19983
law 19988
subst 19986 19982 19646 19987 19989
spec 19677 19971 19678
subst 19981 19983 19913 19990 19991
refl 19977
law 19993
subst 19980 19976 19913 19992 19994
spec 19956 19971 19957
subst 19975 19977 19914 19995 19996
* 1 19907
+ 19960 19998
* 5 19910
+ 19963 20000
= 20001 1
+ 19907 19998
+ 19910 20000
= 20004 19954
= 20000 1
+ 52 19719
+ 6238 19721
= 20008 1
+ 1 19719
+ 5 19721
= 20011 8
refl 20010
law 20013
subst 20012 19719 19442 19728 20014
+ 1 19721
= 20008 20016
refl 20007
law 20018
subst 20017 52 1 6241 20019
subst 20009 20010 19971 20015 20020
spec 16275 19637 16276
subst 20006 20007 19971 20021 20022
refl 20003
law 20024
subst 20005 19998 19971 20023 20025
+ 1 20000
= 20001 20027
= 19963 1
+ 18225 19760
+ 18225 19762
= 20031 1
+ 51 19760
+ 51 19762
= 20034 302
refl 20033
law 20036
subst 20035 19760 19637 19789 20037
= 20031 19793
refl 20030
law 20040
subst 20039 18225 51 18240 20041
subst 20032 20033 19907 20038 20042
spec 18247 19637 18248
subst 20029 20030 19907 20043 20044
refl 19999
law 20046
subst 20028 19960 19907 20045 20047
subst 20002 20003 19972 20026 20048
spec 8526 19907 19816
subst 19970 19999 19972 20049 20050
subst 19970 19972 19914 19997 20051
refl 19967
law 20053
subst 19969 19961 19914 20052 20054
+ 1 19964
= 19965 20056
refl 19962
law 20058
subst 20057 19960 19907 20045 20059
subst 19966 19967 19915 20055 20060
* 19909 1
+ 55 8524
= 20062 20063
spec 8527 302 8528
spec 20064 19907 20065
subst 19912 19962 19915 20061 20066
subst 19912 19915 19449 19959 20067
* 193 1
s 20069
* 19906 20070
* 19909 19439
= 20072 20062
= 19439 1
+ 19637 51
+ 19641 51
= 20076 1
+ 51 19433
+ 1 20078
spec 17588 19433 17590
+ 19433 51
+ 1 20081
+ 410 51
+ 5 20083
= 20084 8
= 19504 19841
spec 15 19433 2165
spec 20086 51 20087
refl 20082
law 20089
subst 20085 20081 20078 20088 20090
spec 19677 51 19678
subst 20077 20082 20079 20091 20092
subst 20077 20079 19907 20080 20093
s 19637
= 1 20076
+ 19637 0
s 20097
+ 19641 0
s 20099
= 20100 193
add0 19637
law 20102
refl 20098
law 20104
subst 20101 20097 19637 20103 20105
addS 19637 0
law 20107
subst 20077 20098 20095 20106 20108
refl 20075
law 20110
subst 20096 20075 20095 20109 20111
= 19439 193
= 19438 1
* 302 1
* 8185 5
= 20116 1
+ 55 19433
+ 233 410
= 20119 19841
refl 20118
law 20121
subst 20120 55 1 10211 20122
spec 8526 1 19816
subst 20117 20118 19637 20123 20124
= 19438 64
refl 20069
law 20127
subst 20126 193 302 18706 20128
subst 20114 20115 19637 20125 20129
refl 20070
law 20131
subst 20113 20069 19637 20130 20132
subst 20074 20095 20075 20112 20133
subst 20074 20075 19907 20094 20134
refl 20071
law 20136
subst 20073 20070 19907 20135 20137
* 1 19439
= 19440 20139
s 193
= 13188 1
+ 302 51
+ 8185 51
= 20144 1
+ 51 18687
+ 51 18659
= 20147 302
refl 20146
law 20149
subst 20148 18687 302 18689 20150
spec 8188 51 18683
subst 20145 20146 19906 20151 20152
s 302
= 1 20144
+ 302 0
s 20156
+ 8185 0
s 20158
= 20159 193
add0 302
law 20161
refl 20157
law 20163
subst 20160 20156 302 20162 20164
addS 302 0
law 20166
subst 20145 20157 20154 20165 20167
refl 20143
law 20169
subst 20155 20143 20154 20168 20170
= 13188 193
refl 20141
law 20173
subst 20172 193 302 18706 20174
subst 20142 20154 20143 20171 20175
subst 20142 20143 19906 20153 20176
* 20141 20070
refl 20178
law 20179
subst 20140 20141 19906 20177 20180
subst 19441 20071 19908 20138 20181
subst 19441 19908 19449 20068 20182
subst 19441 19449 19452 19905 20183
subst 19436 193 5 19437 20184
mp 19429 19430 20185
intro 20186
mp 19426 2165 20187
intro 20188
gen 20189
mp 196 19420 20190
intro 20191
dne 20192
intro 20193
gen 20194
mp 418 19418 20195
intro 20196
spec 6269 1 6270
mp 315 20198 2165
mp 3912 20199 3954
intro 20200
mp 192 3966 20201
intro 20202
gen 20203
mp 409 20197 20204
intro 20205
imp 396 89
all 20207
= 14866 17
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
imp 687 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
* 193 5
spec 386 20219 2165
spec 20218 17 20220
imp 695 89
all 20222
imp 20223 89
spec 20222 1 2165
imp 14873 695
* 452 1
+ 20227 5
= 20228 583
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
imp 12681 20233
imp 20234 89
imp 20235 12690
all 20236
= 389 590
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
imp 257 20242
imp 20243 89
= 590 259
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 257 20249
imp 20250 89
imp 20244 20251
all 20252
all 20253
spec 400 112 2165
spec 20254 17 20255
spec 20237 5 20256
spec 20226 1 20257
mp 396 20258 2165
mp 266 20225 20259
intro 20260
mp 20224 2165 20261
intro 20262
gen 20263
mp 20208 20221 20264
intro 20265
dne 20266
gen 20267
gen 20268
gen 20269
mp 407 20206 20270
intro 20271
mp 395 2165 15012
intro 20273
dne 20274
mp 257 2165 20275
mp 393 2165 2165
intro 20277
intro 20278
mp 395 2165 20279
intro 20280
dne 20281
spec 535 1 2165
= 1 15025
subst 20284 389 127 2165 15033
subst 3538 389 259 15034 20285
mp 260 20283 20286
intro 20287
mp 537 2165 20288
intro 20289
gen 20290
mp 392 20282 20291
intro 20292
dne 20293
mp 263 20276 20294
intro 20295
intro 20296
gen 20297
gen 20298
gen 20299
gen 20300
mp 401 20272 20301
intro 20302
= 375 168
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 373 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 385 20313
all 20314
= 7 168
imp 20316 89
all 20317
imp 20318 89
+ 1403 5
= 20320 0
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
imp 20319 20325
imp 20326 89
imp 20327 89
all 20328
imp 20329 89
ind 385
+ 58 0
= 20332 0
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
imp 306 20337
imp 20338 89
spec 20328 0 2165
mp 306 2165 18628
* 193 0
+ 20342 0
= 20343 0
spec 20334 0 2165
* 6 0
+ 20346 0
= 20347 1
mul0 193
law 20349
add0 20342
law 20351
subst 20348 20342 0 20350 20352
mp 20344 20345 20353
intro 20354
mp 20336 20341 20355
intro 20356
mp 20339 20340 20357
intro 20358
mp 20330 20331 20359
+ 642 5
= 20361 369
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
imp 5814 20366
imp 20367 89
imp 20368 89
all 20369
imp 20370 89
mp 379 2165 2165
intro 20372
intro 20373
mp 381 2165 20374
intro 20375
dne 20376
+ 7303 5
= 20378 632
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
imp 17829 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
= 6 369
imp 20389 89
= 4809 632
imp 20391 89
all 20392
imp 20393 89
+ 642 168
= 20395 369
imp 20396 89
all 20397
imp 20398 89
imp 20399 89
imp 20394 20400
imp 20401 89
spec 20386 6 2165
imp 18658 89
imp 20404 4879
imp 11708 20405
spec 210 6 2165
spec 20406 369 20407
mp 14215 20408 2165
mp 20390 20409 2165
mp 20394 2165 20410
+ 374 6
= 20412 168
spec 20397 1 2165
+ 639 168
= 20415 1
s 375
s 15055
= 20418 193
refl 20417
law 20420
subst 20419 375 17 2165 20421
addS 374 5
law 20423
subst 20416 20417 168 20422 20424
mp 20413 20414 20425
intro 20426
mp 20399 20411 20427
intro 20428
mp 20402 20403 20429
intro 20430
mp 20388 2165 20431
intro 20432
+ 642 0
= 20434 369
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 7167 20439
imp 20440 89
spec 20386 0 2165
spec 306 112 2165
mp 7167 2165 20443
* 369 193
+ 20445 0
= 20446 168
spec 20436 193 2165
+ 15458 0
= 20449 1
+ 374 369
= 15303 1
+ 64 1
+ 64 168
= 20453 20454
= 1 632
= 1 168
refl 6
law 20458
subst 20457 6 369 2165 20459
refl 369
law 20461
subst 20456 369 6 20460 20462
+ 58 6
refl 20464
law 20465
subst 20455 6 369 20463 20466
subst 20452 20412 168 20425 20467
mulS 369 1
law 20469
add0 20445
law 20471
subst 20450 20445 20451 20470 20472
subst 20450 20451 168 20468 20473
mp 20447 20448 20474
intro 20475
mp 20438 20444 20476
intro 20477
mp 20441 20442 20478
intro 20479
mp 20388 2165 20480
intro 20481
mp 20390 20433 20482
intro 20483
dne 20484
mp 20388 2165 20485
intro 20486
gen 20487
mp 378 20377 20488
intro 20489
dne 20490
intro 20491
mp 381 2165 15194
intro 20493
dne 20494
mp 373 20492 20495
mp 20371 2165 20496
intro 20497
gen 20498
mp 384 2165 20499
intro 20500
dne 20501
intro 20502
gen 20503
mp 20315 20360 20504
gen 20505
mp 387 20303 20506
intro 20507
imp 4884 354
imp 315 20509
all 20510
imp 20511 358
imp 20512 89
imp 20513 89
imp 315 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 366 20519
all 20520
imp 3885 354
imp 315 20522
all 20523
imp 20524 200
imp 20525 89
imp 20526 89
imp 315 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
ind 366
= 59 168
imp 20534 89
all 20535
imp 20536 89
imp 3885 20537
imp 315 20538
all 20539
imp 102 89
imp 20540 20541
imp 20542 89
imp 20543 89
imp 306 20544
imp 20545 89
spec 20530 193 2165
= 302 0
imp 20548 89
all 20549
imp 20550 89
spec 181 0 2165
imp 108 315
imp 311 20553
all 20554
spec 125 51 2165
spec 20555 1 20556
spec 20554 0 20557
mp 315 20558 2165
mp 3885 20559 2165
mp 20551 20552 20560
intro 20561
dne 20562
intro 20563
intro 20564
gen 20565
mp 20540 2165 20566
mp 102 20567 14848
intro 20568
mp 20543 20341 20569
intro 20570
mp 20546 20547 20571
intro 20572
mp 20532 20533 20573
= 8 632
imp 20575 89
all 20576
imp 20577 89
imp 20578 354
imp 315 20579
all 20580
imp 706 89
imp 20581 20582
imp 20583 89
imp 20584 89
imp 315 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
* 5 168
= 302 20591
imp 20592 89
all 20593
imp 20594 89
* 17 369
= 59 20596
imp 20597 89
all 20598
imp 20599 89
imp 4884 20600
imp 315 20601
all 20602
= 113 20591
imp 20604 89
all 20605
imp 20606 89
imp 20607 89
imp 20603 20608
imp 20609 89
imp 20610 89
imp 20595 20611
imp 20612 89
spec 20588 19883 2165
= 302 168
imp 20615 89
all 20616
imp 20617 89
spec 322 1 2165
spec 321 6 20619
mp 315 20620 2165
spec 306 5 2165
mp 20618 20621 20622
mp 20595 2165 20623
imp 20457 89
= 70 112
imp 20626 89
all 20627
imp 20628 89
= 70 148
imp 20630 89
all 20631
imp 20632 89
imp 20629 20633
spec 335 1 2165
spec 334 5 20635
spec 20634 168 20636
imp 434 487
imp 315 20638
spec 20639 1 2165
mp 315 20640 2165
spec 337 17 17951
spec 209 168 15546
mp 4884 20643 2165
mp 20625 20644 2165
mp 373 20642 20645
mp 350 20641 20646
mp 354 20637 20647
mp 20600 2165 20648
intro 20649
= 64 20591
spec 20598 5 2165
= 3424 20596
subst 3580 1 168 2165 3700
* 1 369
= 374 20655
spec 66 168 2165
spec 20656 5 20657
subst 20653 168 1 20654 20658
mp 20651 20652 20659
intro 20660
mp 20600 2165 20661
intro 20662
mp 20625 20650 20663
intro 20664
dne 20665
intro 20666
intro 20667
gen 20668
mp 20603 2165 20669
= 8 20591
imp 20671 89
all 20672
imp 20673 89
spec 14005 1 14006
spec 15701 19883 20675
mp 121 20676 2165
spec 345 1 2165
spec 344 6 20678
mp 20618 20679 20622
mp 20674 20677 20680
mp 20607 20670 20681
intro 20682
mp 20610 20624 20683
intro 20684
mp 20613 20614 20685
intro 20686
intro 20687
mp 121 2165 2165
intro 20689
intro 20690
mp 359 2165 20691
intro 20692
dne 20693
mp 121 20688 20694
intro 20695
mp 357 2165 2165
intro 20697
intro 20698
mp 359 2165 20699
intro 20700
dne 20701
mp 357 20696 20702
intro 20703
mp 360 2165 2165
intro 20705
intro 20706
mp 362 2165 20707
intro 20708
dne 20709
mp 360 20704 20710
intro 20711
mp 362 2165 14176
intro 20713
dne 20714
mp 315 20712 20715
intro 20716
mp 363 20717 2165
mp 20590 2165 20718
intro 20719
gen 20720
mp 365 2165 20721
intro 20722
dne 20723
intro 20724
gen 20725
mp 20521 20574 20726
gen 20727
mp 368 20508 20728
intro 20729
+ 16215 1
= 20731 69
imp 20732 89
all 20733
imp 20734 89
= 25 16215
imp 20736 89
all 20737
imp 20738 89
= 113 16978
imp 20740 89
all 20741
imp 20742 89
+ 16978 1
= 20744 5
imp 20745 89
all 20746
imp 20747 89
imp 20748 121
imp 20743 20749
spec 15702 6238 15703
spec 20750 59 20751
= 5 6238
spec 15553 6238 15554
= 1 16215
refl 6238
law 20756
subst 20755 6238 5 16233 20757
mp 20753 20754 20758
mp 20739 20752 20759
= 20744 148
imp 20761 89
all 20762
imp 20763 89
imp 315 20764
imp 5550 20765
= 147 3466
imp 20767 89
all 20768
imp 20769 89
imp 108 20770
imp 5606 20771
all 20772
= 4203 112
imp 20774 89
all 20775
imp 20776 89
+ 3468 1
= 20778 148
imp 20779 89
all 20780
imp 20781 89
imp 108 20782
imp 20777 20783
all 20784
all 20785
spec 157 5 2165
spec 20786 5 20787
spec 20773 51 20788
spec 20766 1 20789
mp 5970 20790 14209
mp 315 20791 2165
mp 20735 20760 20792
intro 20793
gen 20794
gen 20795
mp 346 20730 20796
intro 20797
+ 18661 1
= 20799 18659
imp 20800 89
all 20801
imp 20802 89
= 8599 18
imp 20804 89
all 20805
imp 20806 89
imp 20807 15699
all 20808
spec 166 5 2165
spec 20809 1 20810
spec 164 51 20811
= 169 18659
imp 20813 89
all 20814
imp 20815 89
= 20799 168
imp 20817 89
all 20818
imp 20819 89
+ 17120 1
= 20821 369
imp 20822 89
all 20823
imp 20824 89
= 20821 5
imp 20826 89
all 20827
imp 20828 89
imp 11708 20829
imp 20825 20830
+ 16370 1
= 20832 17
imp 20833 89
all 20834
imp 20835 89
= 20832 5
imp 20837 89
all 20838
imp 20839 89
imp 108 20840
imp 20836 20841
all 20842
spec 125 18659 2165
spec 20843 6 20844
spec 20831 18687 20845
= 18659 6
imp 18663 20829
spec 110 18659 2165
spec 20848 6 20849
subst 20457 6 8185 18676 20459
subst 18663 8185 6 20851 18660
mp 20847 20850 20852
mp 20820 20846 20853
= 7 18659
imp 20855 89
all 20856
imp 20857 89
= 736 168
imp 20859 89
all 20860
imp 20861 89
imp 186 11708
imp 20862 20863
spec 11713 193 11714
spec 20864 18687 20865
mp 173 20866 2165
= 193 18687
imp 18686 186
spec 110 193 2165
spec 20869 18687 20870
subst 18690 18687 302 18689 18704
subst 18686 302 18687 20872 18706
mp 20868 20871 20873
mp 20858 20867 20874
mp 20816 20854 20875
mp 20803 20812 20876
intro 20877
gen 20878
gen 20879
mp 339 20798 20880
intro 20881
= 3442 419
imp 20883 89
all 20884
imp 20885 89
* 112 64
= 20887 69
spec 20884 64 2165
* 127 3414
= 20890 1
* 324 5
* 3466 17
= 20893 3424
refl 20892
law 20895
subst 20894 324 17 2165 20896
= 1 20893
spec 9515 1 9516
spec 17022 5 20899
subst 20898 20892 20887 20900 20896
subst 20891 20892 69 20897 20901
mp 20888 20889 20902
intro 20903
mp 20886 2165 20904
intro 20905
gen 20906
mp 327 2165 20907
intro 20908
dne 20909
intro 20910
gen 20911
gen 20912
gen 20913
mp 336 20882 20914
intro 20915
+ 18225 1
= 20917 69
imp 20918 89
all 20919
imp 20920 89
= 302 18225
imp 20922 89
all 20923
imp 20924 89
= 20917 5
imp 20926 89
all 20927
imp 20928 89
imp 20929 315
imp 20925 20930
spec 20555 18225 20556
spec 20931 59 20932
= 51 18225
= 51 1
imp 20935 315
spec 110 51 2165
spec 20936 18225 20937
= 1 18225
refl 18225
law 20940
subst 20939 18225 51 18240 20941
mp 20934 20938 20942
mp 20925 20933 20943
= 20917 148
imp 20945 89
all 20946
imp 20947 89
imp 315 20948
imp 564 20949
= 15759 3466
imp 20951 89
all 20952
imp 20953 89
imp 108 20954
imp 430 20955
all 20956
spec 15774 5 15775
spec 20957 51 20958
spec 20950 1 20959
mp 311 20960 2165
mp 315 20961 2165
mp 20921 20944 20962
intro 20963
intro 20964
gen 20965
gen 20966
mp 323 20916 20967
intro 20968
imp 97 306
spec 175 0 2165
spec 20970 1 20971
mp 97 20972 3918
gen 20973
mp 307 20969 20974
intro 20975
= 51 240
imp 20977 89
all 20978
imp 20979 89
imp 20980 89
imp 238 20981
imp 20982 89
= 51 259
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
imp 257 20988
imp 20989 89
= 51 278
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 276 20995
imp 20996 89
imp 20990 20997
imp 251 20998
all 20999
all 21000
imp 20983 89
imp 21001 21002
imp 21003 89
imp 21004 89
imp 20983 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
spec 299 51 2165
s 18225
= 232 21012
imp 21013 89
all 21014
imp 21015 89
* 1 21012
+ 21017 51
= 51 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 21016 21023
imp 21024 89
* 168 51
s 21026
= 7 21027
imp 21028 89
all 21029
imp 21030 89
* 1 21027
+ 21032 5
= 51 21033
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
imp 21031 21038
imp 21039 89
* 270 51
s 21041
= 269 21042
imp 21043 89
all 21044
imp 21045 89
* 1 21042
+ 21047 267
= 51 21048
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 21046 21053
imp 21054 89
imp 21040 21055
imp 251 21056
all 21057
all 21058
imp 21025 89
imp 21059 21060
imp 21061 89
imp 21062 89
imp 21025 21063
imp 21064 89
spec 21008 51 2165
+ 231 0
= 21067 21012
spec 21014 0 2165
= 21067 1
+ 51 51
= 1 21012
= 21012 1
= 1 21071
= 21071 1
+ 51 0
s 21076
= 21077 193
refl 21077
law 21079
subst 21078 21076 51 5822 21080
addS 51 0
law 21082
subst 21075 21077 231 21081 21083
refl 21071
law 21085
subst 21074 21071 231 21084 21086
= 21012 193
refl 21012
law 21089
subst 21088 18225 51 18240 21090
subst 21073 231 21071 21087 21091
subst 21072 21012 21071 21092 21090
+ 21071 0
add0 21071
law 21095
= 21067 18692
refl 21067
law 21098
subst 21097 231 21071 21087 21099
subst 21070 21094 21071 21096 21100
subst 21070 21071 21012 21093 21101
mp 21068 21069 21102
intro 21103
mp 21016 2165 21104
* 0 21012
+ 21106 51
= 51 21107
spec 21020 0 2165
= 1 21107
= 21107 1
+ 0 51
spec 3 51 2165
= 21107 18687
= 21106 1
* 0 21071
spec 49 21071 2165
= 21106 48
refl 21106
law 21119
subst 21118 21012 21071 21092 21120
subst 21115 21116 0 21117 21121
refl 21107
law 21123
subst 21114 21106 0 21122 21124
subst 21111 21112 51 21113 21125
subst 21110 21107 51 21126 21124
mp 21108 21109 21127
intro 21128
mp 21022 21105 21129
intro 21130
mp 21025 2165 21131
mp 21059 2165 14258
mp 21025 21133 21131
intro 21134
mp 21062 21132 21135
intro 21136
mp 21065 21066 21137
intro 21138
mp 21010 21011 21139
intro 21140
mp 301 20976 21141
intro 21142
imp 117 89
= 221 220
* 112 193
= 220 21146
imp 21147 4925
imp 1770 21148
= 21146 221
= 112 5
imp 21150 21151
imp 15699 21152
all 21153
spec 226 5 2165
spec 21154 17 21155
spec 21149 1 21156
imp 20582 434
spec 206 17 2165
spec 21158 5 21159
mp 21144 21160 2165
mp 446 21157 21161
* 112 6
= 1 21163
refl 220
law 21165
subst 21164 220 221 2165 21166
mp 21145 21162 21167
subst 3540 5 17 21168 3577
mp 37 2165 21169
intro 21170
= 21146 220
imp 21172 4923
imp 132 21173
* 127 193
= 21175 221
= 127 5
imp 21176 21177
imp 14002 21178
all 21179
spec 226 17 2165
spec 21180 5 21181
spec 21174 1 21182
mp 117 21183 2165
mp 222 21184 2165
mp 37 2165 21185
intro 21186
mp 21144 21171 21187
intro 21188
dne 21189
intro 21190
gen 21191
gen 21192
gen 21193
mp 230 21143 21194
intro 21195
= 19883 0
= 127 128
= 1 6065
refl 6008
law 21200
subst 21199 6008 112 17127 21201
subst 21198 0 1 3954 21202
subst 6346 113 17 2165 21203
intro 21204
= 20453 0
= 9771 0
imp 21207 191
spec 218 64 2165
spec 21208 1 21209
+ 3414 5
= 21211 1
= 1 20591
mulS 1 5
law 21214
refl 19883
law 21216
subst 21213 19883 20453 21215 21217
subst 21212 19883 0 2165 21218
mp 21206 21210 21219
mp 191 21205 21220
intro 21221
+ 21163 19883
+ 21163 0
= 21223 21224
+ 1 20591
= 21226 18692
= 20591 0
imp 21227 21228
+ 1 20596
= 21230 13
= 20596 5
imp 21231 21232
all 21233
spec 46 19883 2165
spec 21234 0 21235
spec 21229 21163 21236
* 127 168
+ 21238 20591
= 21239 1
* 113 6
* 8598 168
= 21242 1
* 17 6
* 112 168
= 21245 1
+ 21238 0
= 1 21247
add0 21163
law 21249
refl 21224
law 21251
subst 21248 21224 21163 21250 21252
= 1 21238
refl 21163
law 21255
subst 21254 21163 21244 2165 21256
subst 21246 21163 21224 21253 21257
* 1 168
= 21242 21259
refl 21241
law 21261
subst 21260 113 17 2165 21262
subst 21243 21244 21224 21258 21263
+ 9022 112
+ 64 21265
+ 1 21266
= 1 21242
* 14012 8185
+ 5 127
* 21270 18643
= 21271 1
+ 1 64
+ 21273 21265
+ 18918 1
+ 5 9771
= 21275 21276
spec 22 64 16162
spec 21277 21265 21278
* 1 8185
* 112 8185
+ 21280 21281
* 5 18643
* 127 18643
+ 21283 21284
= 21285 1
+ 21273 21281
+ 18918 21284
= 21288 21275
= 21284 1
+ 112 9022
spec 16588 9022 16589
+ 16978 148
* 127 51
+ 21294 146
= 21295 1
+ 112 148
+ 127 146
= 21298 128
refl 21297
law 21300
subst 21299 148 9022 17495 21301
= 21295 19228
spec 53 112 2165
refl 21293
law 21305
subst 21303 16978 112 21304 21306
subst 21296 21297 21291 21302 21307
* 127 302
+ 21294 3442
= 21309 21310
spec 18996 51 18997
spec 21311 5 21312
subst 21290 21293 21291 21308 21313
subst 21290 21291 21265 21292 21314
refl 21287
law 21316
subst 21289 21281 21265 21315 21317
+ 1 21284
= 21285 21319
= 21283 1
+ 52 64
+ 6238 3414
+ 1 3414
= 21323 21324
refl 21322
law 21326
subst 21325 52 1 6241 21327
spec 16275 5 16276
subst 21321 21322 21273 21328 21329
refl 21282
law 21331
subst 21320 21280 21273 21330 21332
subst 21286 21287 21274 21318 21333
* 21270 1
+ 59 3442
= 21335 21336
spec 79 112 16286
spec 21337 8185 21338
subst 21272 21282 21274 21334 21339
subst 21272 21274 21267 21279 21340
* 14012 6
* 21270 168
= 21343 21335
refl 21342
law 21345
subst 21344 6 8185 18676 21346
spec 16588 1 16589
subst 21260 113 14012 21348 21262
subst 21243 21342 21269 21347 21349
subst 21243 21269 21267 21341 21350
subst 21268 21241 21267 21351 21262
+ 21265 21273
+ 9066 127
+ 21354 18918
= 21355 1
+ 64 112
+ 1 21357
+ 9022 21358
+ 3414 127
+ 5 21360
+ 9066 21361
= 21362 1
+ 9022 21357
+ 1 21364
+ 9066 21360
+ 5 21366
= 21367 8
+ 9066 9771
+ 3414 18103
= 21369 21370
spec 19120 64 19121
spec 21371 112 21372
refl 21365
law 21374
subst 21368 21364 21266 21373 21375
spec 19120 1 19121
spec 18105 21357 21377
subst 21363 21365 21267 21376 21378
+ 112 21273
+ 9022 21380
+ 127 18918
+ 9066 21382
= 21383 18103
= 21382 1
+ 112 64
+ 1 21386
+ 127 3414
+ 5 21388
= 21389 8
spec 16588 64 16589
refl 21387
law 21392
subst 21390 21386 21357 21391 21393
spec 16609 64 16610
subst 21385 21387 21358 21394 21395
refl 21381
law 21397
subst 21384 21380 21358 21396 21398
+ 21354 1
+ 9066 128
= 21400 21401
+ 9024 5
+ 21403 1
= 21404 19116
all 21405
spec 23 9022 2165
spec 21406 112 21407
spec 21402 21273 21408
subst 21356 21381 21359 21399 21409
subst 21356 21359 21267 21379 21410
+ 21265 19883
+ 21354 20591
= 21413 21400
= 20591 1
= 20591 59
subst 21416 6 8185 18676 21217
subst 21415 21280 21273 21330 21417
refl 21412
law 21419
subst 21414 19883 21273 21418 21420
= 21239 21226
= 21238 1
= 21238 3442
subst 21424 6 8185 18676 21256
subst 21423 21281 21265 21315 21425
refl 21223
law 21427
subst 21422 21163 21265 21426 21428
subst 21240 21412 21353 21421 21429
subst 21240 21353 21267 21411 21430
subst 21240 21267 21241 21352 21431
subst 21240 21241 21224 21264 21432
mp 21225 21237 21433
mp 21197 21222 21434
mp 4923 2165 21435
intro 21436
gen 21437
mp 116 2165 21438
intro 21439
dne 21440
intro 21441
intro 21442
gen 21443
gen 21444
gen 21445
mp 227 21196 21446
intro 21447
+ 5 193
= 21449 0
= 193 0
imp 21450 21451
imp 217 21452
all 21453
= 18692 0
imp 21455 890
ind 217
mp 21456 21457 12543
= 9 0
nz 8
law 21460
s 18
= 21462 1
+ 17 6
= 1 21464
addS 5 1
law 21466
refl 21449
law 21468
subst 21465 21449 9 21467 21469
subst 21463 21449 0 2165 21470
mp 21459 21461 21471
intro 21472
dne 21473
intro 21474
intro 21475
gen 21476
mp 21454 21458 21477
gen 21478
mp 219 21448 21479
intro 21480
spec 13169 1 13170
mp 108 21482 2165
mp 187 21483 2165
mp 186 12549 21484
mp 204 21485 2165
mp 5965 12545 21486
intro 21487
dne 21488
intro 21489
intro 21490
gen 21491
gen 21492
mp 215 21481 21493
intro 21494
spec 1763 1 2165
= 5030 1
= 1 133
refl 135
law 21499
subst 21498 135 17 2165 21500
subst 4951 17 135 21501 4953
= 5030 128
+ 51 14012
+ 112 193
+ 127 6
= 1 21506
= 21506 1
+ 112 302
+ 127 8185
= 21510 1
+ 51 113
+ 51 8598
= 21513 302
refl 21512
law 21515
subst 21514 113 14012 21348 21516
+ 127 302
+ 51 128
= 21518 21519
spec 16600 51 16601
spec 21520 1 21521
subst 21511 21512 21504 21517 21522
= 21506 128
refl 21505
law 21525
subst 21524 193 302 18706 21526
subst 21508 21509 21504 21523 21527
subst 21507 21505 21504 21528 21526
+ 16933 1
+ 16348 5
= 21531 1
+ 16348 1
= 21533 21519
spec 8189 112 8190
spec 21534 1 21535
subst 21532 21512 21504 21517 21536
= 5030 13
refl 736
law 21539
subst 21538 369 16933 17137 21540
subst 21497 21530 21504 21537 21541
subst 21497 21504 21505 21529 21542
subst 21503 193 5 19437 21543
subst 21497 135 17 21502 21544
mp 1728 21496 21545
intro 21546
mp 1765 2165 21547
intro 21548
gen 21549
mp 196 3967 21550
intro 21551
dne 21552
mp 1731 2165 21553
intro 21554
= 112 113
= 1 6008
refl 6000
law 21558
subst 21557 6000 17 19066 21559
subst 21556 0 1 3954 21560
subst 4927 25 5 2165 21561
mp 37 2165 21562
intro 21563
dne 21564
mp 1731 2165 21565
intro 21566
mp 192 21555 21567
intro 21568
dne 21569
mp 1731 2165 21570
intro 21571
gen 21572
mp 107 2165 21573
intro 21574
dne 21575
intro 21576
intro 21577
gen 21578
gen 21579
mp 211 21495 21580
intro 21581
imp 1314 4818
all 21583
imp 206 21584
all 21585
imp 97 89
imp 21587 3885
all 21588
ind 206
mp 97 2165 3918
intro 21591
dne 21592
intro 21593
gen 21594
mp 21589 21590 21595
spec 175 1 2165
spec 174 17 21597
spec 21158 1 2165
= 633 6
imp 21600 89
all 21601
imp 21602 89
imp 706 21603
spec 175 17 2165
spec 21604 1 21605
mp 121 21606 2165
subst 4932 193 5 19437 21607
mp 1731 2165 21608
intro 21609
mp 358 21599 21610
mp 350 21598 21611
subst 20578 193 5 19437 21612
mp 3773 2165 21613
intro 21614
gen 21615
mp 196 3967 21616
intro 21617
dne 21618
mp 4818 2165 21619
intro 21620
spec 97 6 2165
subst 4884 0 1 3954 21622
mp 4818 2165 21623
intro 21624
mp 192 21621 21625
intro 21626
dne 21627
intro 21628
gen 21629
intro 21630
gen 21631
mp 21586 21596 21632
mp 207 21582 21633
intro 21634
imp 21451 89
= 6 193
imp 21637 89
all 21638
imp 21639 89
imp 21636 21640
imp 198 21641
all 21642
imp 890 89
= 0 193
imp 21645 89
all 21646
imp 21647 89
imp 21644 21648
ind 198
mp 890 2165 3921
intro 21651
dne 21652
intro 21653
mp 21649 21650 21654
= 193 193
spec 21638 1 2165
refl 193
law 21658
mp 21656 21657 21659
intro 21660
intro 21661
intro 21662
gen 21663
mp 21643 21655 21664
mp 199 21635 21665
intro 21666
spec 110 1 2165
spec 109 5 21668
subst 3540 5 1 2165 3577
mp 3580 21669 21670
mp 204 12550 21671
mp 5965 12545 21672
intro 21673
intro 21674
gen 21675
gen 21676
mp 190 21667 21677
intro 21678
nz 1
law 21680
= 21449 5998
+ 1 6
= 21683 18692
= 6 0
imp 21684 21685
+ 1 168
= 21687 13
= 168 5
imp 21688 21689
all 21690
spec 46 193 2165
spec 21691 0 21692
spec 21686 5 21693
= 21464 1
= 1 6000
refl 5998
law 21697
subst 21696 5998 5 6233 21698
subst 18642 5 5998 21699 2165
+ 17 8185
= 21701 1
+ 17 302
= 21703 18652
spec 16443 51 16444
spec 21704 1 21705
subst 21702 8187 18639 18650 21706
= 21464 25
subst 21708 193 302 18706 21469
subst 21695 17587 18639 21707 21709
subst 21695 18639 7 18681 21710
subst 21695 7 5998 21700 21711
mp 21682 21694 21712
mp 21451 21681 21713
mp 89 2165 21714
intro 21715
gen 21716
mp 179 2165 21717
intro 21718
dne 21719
intro 21720
gen 21721
mp 182 21679 21722
intro 21723
spec 20860 1 2165
+ 369 5
= 21726 193
= 1 135
refl 25
law 21729
subst 21728 25 5 2165 21730
subst 3540 5 25 21731 3577
= 21726 1
+ 51 42
s 25
s 135
= 1 21736
= 21736 1
+ 42 51
+ 5 112
+ 21740 51
= 21741 1
+ 1 18643
spec 17588 17 17590
+ 1 18661
+ 5 17120
= 21746 8
refl 21745
law 21748
subst 21747 18661 18643 19061 21749
+ 21740 1
= 21751 16441
spec 22 17 16162
spec 21752 51 21753
subst 21742 21745 21743 21750 21754
subst 21742 21743 21734 21744 21755
s 42
= 1 21741
+ 42 0
s 21759
+ 21740 0
s 21761
= 21762 193
add0 42
law 21764
refl 21760
law 21766
subst 21763 21759 42 21765 21767
addS 42 0
law 21769
subst 21742 21760 21757 21768 21770
refl 21739
law 21772
subst 21758 21739 21757 21771 21773
= 21736 193
spec 14013 1 14014
refl 21735
law 21777
subst 21775 25 42 21776 21778
subst 21738 21757 21739 21774 21779
subst 21738 21739 21734 21756 21780
subst 21737 21735 21734 21781 21778
+ 16933 5
= 21783 1
+ 51 135
= 21785 302
refl 18652
law 21787
subst 21786 25 42 21776 21788
= 21530 21512
spec 8189 17 8190
spec 21790 1 21791
subst 21784 18652 21734 21789 21792
= 21726 13
refl 169
law 21795
subst 21794 168 18643 19076 21796
subst 21733 18651 21734 21793 21797
subst 21733 21734 21735 21782 21798
subst 21727 25 5 21732 21799
mp 170 21725 21800
intro 21801
mp 20862 2165 21802
intro 21803
gen 21804
mp 107 2165 21805
intro 21806
dne 21807
intro 21808
gen 21809
gen 21810
mp 176 21724 21811
intro 21812
spec 130 1 2165
+ 113 5
= 21815 18
= 8599 113
= 8598 112
imp 21817 21818
= 13708 8
= 13707 5
imp 21820 21821
all 21822
spec 40 113 2165
spec 21823 17 21824
spec 21819 5 21825
+ 8598 17
= 21827 1
+ 1 21740
+ 133 5
= 1 21830
= 21830 1
+ 17 127
+ 21833 5
= 21834 1
+ 5 14012
spec 32 112 16459
+ 17 8598
= 21838 25
refl 16441
law 21840
subst 21839 113 14012 21348 21841
+ 21833 1
+ 17 128
= 21843 21844
spec 16121 112 16122
spec 21845 1 21846
subst 21835 16441 21836 21842 21847
subst 21835 21836 21829 21837 21848
= 21830 13
spec 16588 5 16589
refl 159
law 21852
subst 21850 135 21740 21851 21853
subst 21832 21751 21829 21849 21854
subst 21831 159 21829 21855 21853
+ 14012 5
+ 21270 17
= 21858 1
+ 1 135
+ 5 133
= 21861 8
refl 21860
law 21863
subst 21862 135 21740 21851 21864
+ 21270 1
= 21866 16608
spec 22 112 16162
spec 21867 5 21868
subst 21859 21860 21829 21865 21869
= 21827 42
refl 21815
law 21872
subst 21871 113 14012 21348 21873
subst 21828 21857 21829 21870 21874
subst 21828 21829 159 21856 21875
subst 21828 159 18 2165 21876
mp 21816 21826 21877
mp 114 21814 21878
intro 21879
mp 132 2165 21880
intro 21881
gen 21882
mp 162 2165 21883
intro 21884
dne 21885
intro 21886
gen 21887
gen 21888
gen 21889
mp 167 21813 21890
intro 21891
+ 9519 1
= 21893 146
imp 21894 89
all 21895
imp 21896 89
+ 9521 1
= 21898 9519
imp 21899 89
all 21900
imp 21901 89
+ 9022 3442
+ 9519 21903
= 21904 146
spec 21900 21903 2165
+ 9066 64
+ 9521 21907
= 21908 6375
= 1 16019
refl 546
law 21911
subst 21910 546 127 2165 21912
subst 11032 127 546 21913 11170
* 16019 5
+ 9066 21915
+ 9521 21916
* 16019 1
= 21917 21918
= 1 8598
refl 113
law 21921
subst 21920 113 17 2165 21922
subst 4951 17 113 21923 4953
= 21917 1
+ 9022 9024
+ 3422 21926
+ 64 21927
* 546 113
* 16019 8598
= 1 21930
= 21930 1
+ 5 435
* 21933 14012
+ 17 583
* 21935 21270
= 21936 1
+ 64 9022
+ 3422 9024
+ 21938 21939
+ 3414 9066
+ 6993 9039
+ 21941 21942
= 21943 1
+ 9022 21939
+ 64 21945
+ 9066 21942
+ 3414 21947
= 21948 9771
+ 9066 16093
+ 6993 18103
= 21950 21951
spec 19120 3422 19121
spec 21952 9024 21953
refl 21946
law 21955
subst 21949 21945 21927 21954 21956
+ 21941 1
= 21958 21370
spec 10674 9022 10675
spec 21959 21939 21960
subst 21944 21946 21928 21957 21961
* 5 14012
* 435 14012
+ 21963 21964
* 17 21270
* 583 21270
+ 21966 21967
= 21968 1
+ 21938 21964
+ 21941 21967
= 21971 21958
= 21967 1
+ 3129 9519
+ 3491 9521
= 21975 1
+ 3422 9519
+ 6993 9521
= 21978 16093
refl 21977
law 21980
subst 21979 9519 9024 9524 21981
+ 1 9521
= 21975 21983
refl 21974
law 21985
subst 21984 3129 3422 9568 21986
subst 21976 21977 21939 21982 21987
* 583 8
+ 3491 6339
= 21989 21990
spec 9639 1 9640
spec 21991 112 21992
subst 21973 21974 21939 21988 21993
refl 21970
law 21995
subst 21972 21964 21939 21994 21996
+ 1 21967
= 21968 21998
= 21966 1
+ 59 9022
+ 69 9066
= 22002 18940
refl 22001
law 22004
subst 22003 59 64 3427 22005
spec 72 112 10195
subst 22000 22001 21938 22006 22007
refl 21965
law 22009
subst 21999 21963 21938 22008 22010
subst 21969 21970 21940 21997 22011
* 21935 1
+ 70 6339
= 22013 22014
spec 9814 435 9815
spec 22015 14012 22016
subst 21937 21965 21940 22012 22017
subst 21937 21940 21928 21962 22018
* 21933 113
* 21935 8598
= 22021 22013
refl 22020
law 22023
subst 22022 113 14012 21348 22024
* 1 8598
= 21930 22026
spec 8290 5 8291
refl 21929
law 22029
subst 22027 546 21933 22028 22030
subst 21932 22020 21934 22025 22031
subst 21932 21934 21928 22019 22032
subst 21931 21929 21928 22033 22030
+ 3422 9022
+ 64 22035
+ 9024 22036
+ 6993 9066
+ 3414 22038
+ 9039 22039
= 22040 1
+ 9024 22035
+ 64 22042
+ 9039 22038
+ 3414 22044
= 22045 9771
= 22044 1
+ 9024 9022
+ 3422 22048
+ 9039 9066
+ 6993 22050
= 22051 16093
+ 9039 1
+ 1 9039
= 22053 22054
spec 15 9024 2165
spec 22055 9022 22056
refl 22049
law 22058
subst 22052 22048 21926 22057 22059
+ 9039 16093
+ 6993 22053
= 22061 22062
+ 9060 8
+ 9060 1
+ 5 22065
= 22064 22066
all 22067
spec 34 9024 2165
spec 22068 3422 22069
spec 22063 9022 22070
subst 22047 22049 21927 22060 22071
refl 22043
law 22073
subst 22046 22042 21927 22072 22074
+ 9039 9771
+ 3414 22053
= 22076 22077
spec 22068 64 22069
spec 22078 22035 22079
subst 22041 22043 21928 22075 22080
* 546 1
+ 9022 22082
+ 9024 22083
+ 9039 21916
= 22085 22053
= 21916 1
+ 64 3422
+ 9022 22088
+ 3414 6993
+ 9066 22090
= 22091 1
+ 9022 3422
+ 64 22093
+ 9066 6993
+ 3414 22095
= 22096 9771
spec 18941 3422 18942
refl 22094
law 22099
subst 22097 22093 22035 22098 22100
spec 21371 3422 21372
subst 22092 22094 22036 22101 22102
= 21916 18103
= 21915 1
* 21933 1
* 21935 5
= 22107 1
+ 59 3129
+ 69 3491
= 22110 1
+ 64 3129
+ 3414 3491
= 22113 9771
refl 22112
law 22115
subst 22114 3129 3422 9568 22116
= 22110 10209
refl 22109
law 22119
subst 22118 59 64 3427 22120
subst 22111 22112 22088 22117 22121
spec 22015 1 22016
subst 22108 22109 22088 22122 22123
= 21915 64
refl 22082
law 22126
subst 22125 546 21933 22028 22127
subst 22105 22106 22088 22124 22128
refl 22083
law 22130
subst 22104 22082 22088 22129 22131
subst 22087 22089 22036 22103 22132
refl 22084
law 22134
subst 22086 22083 22036 22133 22135
+ 1 21916
= 21917 22137
+ 9519 22083
refl 22139
law 22140
subst 22138 9519 9024 9524 22141
subst 21925 22084 22037 22136 22142
subst 21925 22037 21928 22081 22143
subst 21925 21928 21929 22034 22144
subst 21919 113 17 21924 22145
subst 21909 546 127 21914 22146
mp 21905 21906 22147
intro 22148
mp 21902 2165 22149
intro 22150
gen 22151
mp 116 2165 22152
intro 22153
dne 22154
mp 21897 2165 22155
intro 22156
gen 22157
mp 131 2165 22158
intro 22159
dne 22160
intro 22161
intro 22162
gen 22163
gen 22164
gen 22165
gen 22166
mp 158 21892 22167
intro 22168
+ 1033 1
= 22170 133
imp 22171 89
all 22172
imp 22173 89
+ 4446 1
= 22175 1033
imp 22176 89
all 22177
imp 22178 89
+ 1033 8
= 22180 133
spec 22177 8 2165
+ 4446 18
= 22183 14012
+ 16019 1
= 22183 22185
= 22183 1
+ 112 435
+ 5 22188
+ 1 22189
+ 546 113
+ 16019 8598
= 1 22192
= 22192 1
+ 21933 14012
+ 21935 21270
= 22196 1
+ 1 22188
+ 5 22198
spec 32 22188 16459
+ 435 14012
+ 5 22201
+ 583 21270
+ 17 22203
= 22204 25
= 22203 1
+ 1 1033
+ 5 4446
= 22208 8
spec 8290 112 8291
refl 22207
law 22211
subst 22209 1033 22188 22210 22212
+ 583 8
+ 5 1104
= 22214 22215
spec 8151 1 8152
spec 22216 112 22217
subst 22206 22207 22198 22213 22218
refl 22202
law 22220
subst 22205 22201 22198 22219 22221
+ 21935 1
+ 17 1104
= 22223 22224
spec 16121 435 16122
spec 22225 14012 22226
subst 22197 22202 22199 22222 22227
subst 22197 22199 22190 22200 22228
+ 21933 113
+ 21935 8598
= 22231 22223
refl 22230
law 22233
subst 22232 113 14012 21348 22234
+ 1 8598
= 22192 22236
refl 22191
law 22238
subst 22237 546 21933 22028 22239
subst 22194 22230 22195 22235 22240
subst 22194 22195 22190 22229 22241
subst 22193 22191 22190 22242 22239
+ 22188 13
+ 127 583
+ 22245 16171
= 22246 1
+ 1 21933
+ 112 22248
+ 5 21935
+ 127 22250
= 22251 1
+ 112 21933
+ 1 22253
+ 127 21935
+ 5 22255
= 22256 8
+ 127 25
= 22258 21844
spec 16600 5 16601
spec 22259 435 22260
refl 22254
law 22262
subst 22257 22253 22189 22261 22263
spec 16609 21933 16610
subst 22252 22254 22190 22264 22265
+ 435 13
+ 112 22267
+ 583 16171
+ 127 22269
= 22270 128
= 22269 1
+ 1 546
+ 5 16019
= 22274 8
refl 22273
law 22276
subst 22275 546 21933 22028 22277
spec 22216 5 22217
subst 22272 22273 22248 22278 22279
refl 22268
law 22281
subst 22271 22267 22248 22280 22282
+ 22245 1
+ 127 1104
= 22284 22285
+ 546 1
= 22287 16597
all 22288
spec 23 112 2165
spec 22289 435 22290
spec 22286 13 22291
subst 22247 22268 22249 22283 22292
subst 22247 22249 22190 22266 22293
+ 22188 8
+ 22245 18
= 22296 22284
refl 22295
law 22298
subst 22297 8 13 16401 22299
+ 1 18
= 22183 22301
refl 22180
law 22303
subst 22302 1033 22188 22210 22304
subst 22187 22295 22244 22300 22305
subst 22187 22244 22190 22294 22306
subst 22187 22190 22191 22243 22307
subst 22186 113 17 21924 22308
subst 22184 546 127 21914 22309
mp 22181 22182 22310
intro 22311
mp 22179 2165 22312
intro 22313
gen 22314
mp 116 2165 22315
intro 22316
dne 22317
mp 22174 2165 22318
intro 22319
gen 22320
mp 131 2165 22321
intro 22322
dne 22323
intro 22324
intro 22325
gen 22326
gen 22327
gen 22328
gen 22329
mp 145 22169 22330
intro 22331
= 8600 17
spec 20775 8 2165
+ 435 18
= 22335 1
= 22335 13
= 1 13707
subst 22338 8598 112 2165 13836
subst 3133 112 8598 22339 3401
+ 1 21270
+ 13707 5
= 1 22342
= 22342 1
+ 14009 5
= 22345 1
+ 5 11146
spec 32 127 16459
+ 17 546
= 22349 25
spec 10654 1 10655
refl 16608
law 22352
subst 22350 128 11146 22351 22353
+ 14009 1
+ 17 4203
= 22355 22356
spec 16121 127 16122
spec 22357 1 22358
subst 22346 16608 22347 22354 22359
subst 22346 22347 22341 22348 22360
= 22342 13
spec 10654 5 10655
refl 8599
law 22364
subst 22362 8598 21270 22363 22365
subst 22344 21866 22341 22361 22366
subst 22343 8599 22341 22367 22365
+ 127 13
+ 435 16171
= 22370 1
+ 5 13707
= 22372 8
refl 22236
law 22374
subst 22373 8598 21270 22363 22375
all 22216
spec 34 127 2165
spec 22377 1 22378
spec 16599 5 22379
subst 22371 22236 22341 22376 22380
= 22335 4203
refl 8600
law 22383
subst 22382 8 13 16401 22384
subst 22336 22369 22341 22381 22385
subst 22336 22341 8599 22368 22386
subst 22337 8598 112 22340 22387
subst 22336 113 17 21924 22388
mp 22333 22334 22389
intro 22390
mp 20777 2165 22391
intro 22392
gen 22393
mp 116 2165 22394
intro 22395
dne 22396
mp 15699 2165 22397
intro 22398
gen 22399
mp 116 2165 22400
intro 22401
dne 22402
intro 22403
intro 22404
gen 22405
gen 22406
gen 22407
mp 126 22332 22408
intro 22409
= 5998 1
spec 106 0 2165
= 6000 1
subst 22413 5 1 2165 6233
mp 22411 22412 22414
intro 22415
intro 22416
gen 22417
gen 22418
mp 111 22410 22419
intro 22420
= 18687 193
spec 100 51 2165
= 1 6
subst 22424 193 302 18706 21659
subst 18691 302 193 22425 18689
mp 22422 22423 22426
intro 22427
gen 22428
mp 103 22421 22429
intro 22430
spec 95 1 2165
spec 3 1 2165
mp 3 22432 22433
intro 22434
gen 22435
mp 98 22431 22436
intro 22437
= 18692 1
spec 90 0 2165
mp 22439 22440 18696
intro 22441
gen 22442
mp 93 22438 22443
intro 22444
* 69 193
* 17 221
= 22446 22447
imp 84 22448
all 22449
* 1 0
* 5 22451
= 1000 22452
ind 84
* 69 0
= 22455 1
* 5 0
* 17 0
= 22458 70
= 1 22457
mul0 1
law 22461
refl 22451
law 22463
subst 22460 22451 0 22462 22464
refl 22457
law 22466
subst 22459 0 22451 22465 22467
= 1 22458
mul0 5
law 22470
subst 22469 22457 0 22471 22467
subst 3912 22457 22452 22468 22472
mul0 59
law 22474
subst 22456 0 22452 22473 22475
mp 22453 22454 22476
* 419 6
= 22478 1
+ 82 69
* 419 5
+ 22481 419
= 22482 1
+ 83 69
+ 19361 419
= 22485 1
+ 59 5
* 17 22487
+ 69 17
* 112 22489
= 22490 324
= 1 21244
mulS 5 1
law 22493
refl 221
law 22495
subst 22492 221 22487 22494 22496
refl 22488
law 22498
subst 22491 22487 221 22497 22499
= 1 22490
+ 69 1
* 112 22502
+ 19361 324
= 22503 22504
spec 16991 59 16992
spec 22505 5 22506
subst 22501 22488 22484 22507 22499
subst 22486 22488 22447 22500 22508
= 22482 18449
refl 22480
law 22511
subst 22510 82 83 2165 22512
subst 22483 22484 22447 22509 22513
mulS 69 1
law 22515
subst 22479 22480 22447 22514 22516
intro 22517
gen 22518
mp 22450 22477 22519
gen 22520
gen 22521
mp 87 22445 22522
intro 22523
* 7239 5
= 22525 1
* 1 18
* 5 7239
= 22528 1
+ 3424 64
+ 9022 3414
= 22531 1
+ 70 64
+ 148 3414
+ 148 1
= 22534 22535
spec 66 1 2165
spec 65 5 22537
refl 22533
law 22539
subst 22536 64 59 22538 22540
= 22531 21324
spec 65 17 22537
refl 22530
law 22544
subst 22542 3424 70 22543 22545
subst 22532 22533 77 22541 22546
* 5 113
+ 9022 59
= 22548 22549
spec 73 17 16261
spec 22550 5 22551
subst 22529 22530 77 22547 22552
* 7239 1
* 1 7239
= 22554 22555
spec 66 18 2165
spec 22556 1 22557
subst 22526 22527 77 22553 22558
gen 22559
gen 22560
gen 22561
mp 81 22524 22562
intro 22563
* 17 21449
+ 69 220
= 22565 22566
imp 72 22567
all 22568
* 5 18692
+ 59 22457
= 22570 22571
ind 72
* 17 5998
= 22574 1
= 69 1
+ 59 0
+ 69 0
= 22578 22502
refl 22577
law 22580
subst 22579 0 22457 22472 22581
= 1 22578
add0 59
law 22584
subst 22583 22577 59 22585 22581
subst 22576 22577 22571 22582 22586
= 22574 70
refl 22570
law 22589
subst 22588 18692 1 18696 22590
subst 22575 59 22571 22587 22591
mp 22572 22573 22592
* 112 21464
= 22594 1
* 17 9
* 112 21462
= 22597 1
+ 68 17
* 112 18
+ 22600 112
= 22601 1
+ 71 17
+ 419 148
+ 22604 112
= 22605 1
+ 70 17
+ 69 22607
+ 148 112
+ 419 22609
+ 419 1
= 22610 22611
mulS 17 1
law 22613
subst 21164 220 22607 22614 21166
refl 22608
law 22616
subst 22612 22607 220 22615 22617
+ 22604 1
+ 419 22535
= 22619 22620
+ 2340 5
+ 22622 1
+ 2340 8
= 22623 22624
all 22625
spec 23 69 2165
spec 22626 70 22627
spec 22621 17 22628
subst 22606 22608 22566 22618 22629
= 22601 14012
refl 22599
law 22632
subst 22631 68 71 2165 22633
subst 22602 22603 22566 22630 22634
mulS 17 8
law 22636
subst 22598 22599 22566 22635 22637
= 22594 324
refl 22565
law 22640
subst 22639 21449 9 21467 22641
subst 22595 22596 22566 22638 22642
intro 22643
gen 22644
mp 22569 22593 22645
gen 22646
gen 22647
mp 75 22564 22648
intro 22649
= 221 20219
imp 65 22651
all 22652
= 22451 48
ind 65
= 22457 1
* 0 5
= 1 22657
spec 49 1 2165
refl 48
law 22660
subst 22658 48 0 22659 22661
subst 22656 0 48 22662 22462
mp 22654 22655 22663
= 21244 1
= 22489 1
+ 64 5
= 1 13185
spec 62 1 2165
spec 61 5 22669
refl 20219
law 22671
subst 22668 20219 22667 22670 22672
= 22489 42
refl 22487
law 22675
subst 22674 59 64 2165 22676
subst 22666 22667 20219 22673 22677
subst 22665 22487 20219 22678 22494
intro 22679
gen 22680
mp 22653 22664 22681
gen 22682
mp 67 22650 22683
intro 22684
* 6 193
+ 221 193
= 22686 22687
imp 61 22688
all 22689
+ 22451 0
= 20342 22691
ind 61
= 20346 1
+ 22457 0
= 1 22695
add0 22451
law 22697
refl 22691
law 22699
subst 22696 22691 22451 22698 22700
subst 3912 22451 22691 22701 22465
subst 22694 0 22691 22702 20350
mp 22692 22693 22703
* 168 6
= 22705 1
+ 267 168
= 22707 1
+ 60 6
+ 69 5
+ 22710 168
= 22711 1
+ 60 5
s 22713
+ 22710 17
s 22715
= 22716 1
+ 22487 1
s 22718
+ 22489 5
s 22720
= 22721 1
+ 22487 193
+ 22489 6
= 22724 21683
refl 22723
law 22726
subst 22725 22487 221 22497 22727
= 1 22724
addS 22487 1
law 22730
subst 22729 22723 22719 22731 22727
subst 22722 22723 22687 22728 22732
= 22716 193
+ 22710 1
+ 22502 5
= 22735 22736
+ 516 1
+ 22611 5
= 22738 22739
all 22740
spec 29 59 2165
spec 22741 1 22742
spec 22737 5 22743
refl 22714
law 22745
subst 22734 22713 22718 22744 22746
subst 22717 22719 22687 22733 22747
addS 60 5
law 22749
subst 22712 22714 22687 22748 22750
= 22707 21687
subst 22752 58 60 2165 20466
subst 22708 22709 22687 22751 22753
mulS 6 1
law 22755
subst 22706 20464 22687 22754 22756
intro 22757
gen 22758
mp 22690 22704 22759
gen 22760
mp 63 22685 22761
intro 22762
* 51 193
= 22764 193
imp 56 22765
all 22766
* 51 0
= 22768 0
ind 56
mul0 51
law 22771
mp 22769 22770 22772
* 51 6
= 22774 1
+ 55 51
+ 233 51
= 22777 1
+ 55 0
s 22779
+ 233 0
s 22781
= 22782 1
s 55
= 234 193
refl 22784
law 22786
subst 22785 55 1 2165 22787
= 22782 193
add0 55
law 22790
refl 22780
law 22792
subst 22789 22779 55 22791 22793
subst 22783 22784 193 22788 22794
addS 55 0
law 22796
subst 22778 22780 193 22795 22797
mulS 51 1
law 22799
subst 22775 22776 193 22798 22800
intro 22801
gen 22802
mp 22767 22773 22803
mp 57 22763 22804
intro 22805
= 6238 1
+ 22451 1
+ 22457 5
= 22809 1
= 22809 13
refl 22808
law 22812
subst 22811 22451 0 22462 22813
subst 22810 2 1 22433 22814
mulS 1 0
law 22816
subst 22807 22808 1 22815 22817
gen 22818
mp 54 22806 22819
intro 22820
* 0 193
= 22822 0
imp 49 22823
all 22824
* 0 0
= 22826 0
ind 49
mul0 0
law 22829
mp 22827 22828 22830
* 0 6
= 22832 1
+ 48 0
+ 22657 0
= 22835 1
add0 48
law 22837
subst 22836 48 0 2165 22838
mulS 0 1
law 22840
subst 22833 22834 0 22839 22841
intro 22842
gen 22843
mp 22825 22831 22844
mp 50 22821 22845
intro 22846
= 113 25
imp 22848 4923
= 128 8
imp 22850 21177
all 22851
spec 40 17 2165
spec 22852 5 22853
spec 22849 1 22854
= 135 1
= 21740 1
spec 14 5 18688
subst 22857 13 8 22858 2165
subst 22856 42 8 22859 21776
mp 36 22855 22860
intro 22861
gen 22862
gen 22863
gen 22864
mp 47 22847 22865
intro 22866
+ 17 193
= 22868 21449
imp 22869 37
imp 38 22870
all 22871
= 5998 18692
imp 22873 104
ind 38
subst 22413 18692 1 18696 2165
subst 3565 5998 1 22876 21699
intro 22877
mp 22874 22875 22878
= 21735 9
inj 25 8
law 22881
+ 112 6
= 22883 1
subst 22884 21449 9 21467 2165
= 1 22883
addS 17 1
law 22887
refl 22868
law 22889
subst 22886 22868 21735 22888 22890
subst 21738 22868 9 22885 22891
mp 22880 22882 22892
mp 36 2165 22893
intro 22894
intro 22895
gen 22896
mp 22872 22879 22897
gen 22898
gen 22899
mp 41 22867 22900
intro 22901
+ 112 18
= 22903 1
+ 7239 5
= 22905 1
+ 16171 1
+ 17 112
+ 22908 1
= 22909 16852
spec 16121 17 16122
spec 22910 1 22911
= 22905 13
spec 14013 5 14014
refl 19
law 22915
subst 22913 18 16171 22914 22916
subst 22906 22907 31 22912 22917
= 1 22905
+ 7239 1
= 22920 16851
spec 8602 5 8603
spec 22921 1 22922
subst 22919 19 20 22923 22916
subst 22904 19 31 22918 22924
gen 22925
gen 22926
gen 22927
mp 35 22902 22928
intro 22929
+ 17 13
+ 135 17
= 1 22932
spec 8602 1 8603
spec 16120 5 22934
refl 26
law 22936
subst 22933 26 22931 22935 22937
= 22903 113
refl 20
law 22940
subst 22939 8 13 16401 22941
subst 22904 22931 26 22938 22942
subst 22906 20 26 22943 22923
gen 22944
gen 22945
gen 22946
mp 30 22930 22947
intro 22948
+ 18 193
+ 17 21449
= 22950 22951
imp 21 22952
all 22953
+ 8 0
+ 5 18692
= 22955 22956
ind 21
+ 18 0
= 22959 1
= 18 25
= 1 5998
refl 18692
law 22963
subst 22962 18692 1 18696 22964
subst 22961 1 18692 22965 5826
add0 8
law 22967
subst 22960 8 22956 22966 22968
mp 22957 22958 22969
+ 7239 6
= 22971 1
s 19
s 22905
= 22974 1
s 20
s 22903
= 22977 1
+ 17 9
+ 112 21462
= 22980 113
refl 22979
law 22982
subst 22981 9 21449 21470 22983
= 1 22980
addS 17 8
law 22986
subst 22985 22979 22976 22987 22983
subst 22978 22979 22951 22984 22988
= 22974 193
refl 22973
law 22991
subst 22990 19 20 2165 22992
subst 22975 22976 22951 22989 22993
addS 18 1
law 22995
subst 22972 22973 22951 22994 22996
intro 22997
gen 22998
mp 22954 22970 22999
gen 23000
gen 23001
mp 24 22949 23002
intro 23003
= 21449 18634
imp 14 23005
all 23006
= 18692 2
ind 14
= 1 12141
refl 2
law 23011
subst 23010 2 1 22433 23012
subst 22411 1 2 23013 18696
mp 23008 23009 23014
s 13
= 1 18637
spec 11 1 2165
spec 10 5 23018
subst 23017 18634 23016 23019 18708
= 21462 193
refl 9
law 23022
subst 23021 8 13 2165 23023
subst 21463 23016 18634 23020 23024
subst 21695 9 18634 23025 21467
intro 23026
gen 23027
mp 23007 23015 23028
gen 23029
mp 16 23004 23030
intro 23031
+ 6 193
s 21449
= 23033 23034
imp 10 23035
all 23036
+ 193 0
= 23038 18693
ind 10
+ 6 0
= 23041 1
subst 21637 1 18692 22965 21659
add0 193
law 23044
subst 23042 193 18693 23043 23045
mp 23039 23040 23046
+ 168 6
= 23048 1
s 7
s 18640
= 23051 1
s 9
s 21462
= 23054 193
refl 23053
law 23056
subst 23055 9 21449 21470 23057
= 23051 193
refl 23050
law 23060
subst 23059 7 9 2165 23061
subst 23052 23053 23034 23058 23062
addS 6 1
law 23064
subst 23049 23050 23034 23063 23065
intro 23066
gen 23067
mp 23037 23047 23068
gen 23069
mp 12 23032 23070
intro 23071
+ 0 193
= 23073 193
imp 3 23074
all 23075
+ 0 0
= 23077 0
ind 3
mp 23078 23079 5900
+ 0 6
= 23081 1
s 2
s 12141
= 23084 193
refl 23083
law 23086
subst 23085 2 1 2165 23087
addS 0 1
law 23089
subst 23082 23083 193 23088 23090
intro 23091
gen 23092
mp 23076 23080 23093
mp 4 23072 23094"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n4) = n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n1 + n6) = n0)) → ((((∃ n6 : Nat, ((n1 + n6) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n1)) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n4 = (n6 * n7)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((n3 * n4) = n5)))))))))))) :=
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
