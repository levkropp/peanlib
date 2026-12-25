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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
* 2 16
+ 21 11
= 4 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 20 27
imp 28 6
s 4
+ 30 2
v n8
= 31 32
imp 33 6
all 34
imp 35 6
s 14
+ 37 2
* 30 0
s 39
= 38 40
imp 41 6
all 42
imp 43 6
v n4
* 2 40
+ 46 14
= 45 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 44 52
imp 53 6
* 30 14
s 55
+ 56 2
s 30
* 58 0
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 45 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 54 73
imp 36 74
all 75
all 76
s 45
+ 78 2
v n6
s 80
* 81 14
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 45
= 4 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 77 97
imp 98 6
imp 99 6
imp 29 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
v n5
s 109
+ 110 2
= 111 45
imp 112 6
all 113
imp 114 6
= 2 10
imp 115 116
+ 45 2
= 118 109
imp 119 6
all 120
imp 121 6
v n7
+ 123 0
= 124 32
v n13
= 31 126
imp 127 6
all 128
imp 129 6
imp 130 74
all 131
all 132
v n11
s 134
* 135 14
s 136
= 111 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 109
= 4 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
imp 150 6
imp 133 151
imp 152 6
imp 153 6
imp 29 154
imp 155 6
imp 156 6
all 157
imp 158 6
imp 159 6
all 160
imp 161 6
v n12
= 31 163
imp 164 6
all 165
imp 166 6
imp 167 74
all 168
all 169
v n10
s 171
* 172 14
s 173
= 79 174
imp 175 6
all 176
imp 177 6
* 2 174
+ 179 45
= 4 180
imp 181 6
all 182
imp 183 6
imp 184 6
imp 178 185
imp 186 6
imp 187 6
imp 170 188
imp 189 6
imp 190 6
imp 29 191
imp 192 6
imp 193 6
all 194
imp 195 6
imp 196 6
all 197
imp 198 6
= 3 83
imp 200 6
all 201
imp 202 6
+ 88 0
= 4 204
imp 205 6
all 206
imp 207 6
imp 208 6
imp 203 209
imp 210 6
imp 211 6
imp 77 212
imp 213 6
imp 214 6
imp 29 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 220 6
all 221
imp 222 6
* 14 2
* 224 45
= 225 4
imp 226 6
imp 223 227
imp 228 6
imp 229 6
imp 199 230
imp 231 6
imp 232 6
imp 162 233
imp 234 6
imp 235 6
imp 125 236
imp 237 6
imp 238 6
all 239
imp 240 6
imp 241 6
all 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
imp 122 250
imp 251 6
imp 117 252
imp 253 6
= 4 224
imp 255 6
imp 254 256
imp 257 6
imp 258 6
imp 108 259
imp 260 6
imp 261 6
all 262
imp 263 6
imp 264 6
all 265
imp 266 6
imp 267 116
imp 9 268
all 269
all 270
all 271"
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
= 736 234
imp 890 89
all 891
imp 892 89
+ 239 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 289 902
imp 903 89
imp 904 89
imp 247 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 736 857
imp 917 89
all 918
imp 919 89
+ 862 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 851 929
imp 930 89
imp 931 89
imp 247 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 590
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
* 634 5
s 948
= 736 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 112
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 247 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
* 168 1
= 5 975
imp 976 89
imp 974 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 940 982
all 983
all 984
= 633 949
imp 986 89
all 987
imp 988 89
+ 954 127
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 997 89
imp 947 998
imp 999 89
imp 1000 89
imp 247 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 974 104
imp 1009 1010
all 1011
all 1012
all 1013
imp 186 89
imp 1015 204
all 1016
all 1017
imp 843 315
all 1019
all 1020
s 590
+ 1022 1
= 1023 583
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 583 1
= 1030 590
imp 1031 89
all 1032
imp 1033 89
+ 794 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 286
all 1043
all 1044
+ 634 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 435
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 247 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 286
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 633 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 247 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 761
imp 1113 89
all 1114
imp 1115 89
imp 1116 286
all 1117
all 1118
* 844 5
s 1120
= 736 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 247 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 761
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 435 112
= 1177 583
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 286
all 1184
all 1185
s 794
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 435
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 247 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 286
all 1219
all 1220
s 761
* 1222 5
s 1223
= 633 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 247 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 736 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 446 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 633 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 583 112
= 1312 590
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 286
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 435
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 247 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 633 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 247 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 435
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 633 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 247 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 435
imp 1501 89
all 1502
imp 1503 89
+ 590 112
= 1505 761
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 286
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 435
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 247 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 633 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 247 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
= 0 0
imp 186 1599
+ 127 112
= 1601 435
= 1046 1224
imp 1603 89
all 1604
imp 1605 89
+ 1229 435
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1221 1615
imp 1616 89
imp 1617 89
imp 247 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 169 794
imp 1627 89
all 1628
imp 1629 89
imp 1630 286
all 1631
all 1632
* 1022 5
s 1634
= 633 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 247 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
* 59 0
= 1661 17
imp 1662 89
imp 1146 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1626 1669
imp 1670 89
imp 1671 89
imp 1602 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 204 1686
imp 1687 89
imp 1600 1688
imp 1689 89
imp 186 1690
all 1691
all 1692
imp 974 89
all 1694
hyp
spec 888 5 1696
= 17 1
* 1 0
mul0 1
law 1700
imp 1305 1599
imp 1372 1666
imp 1703 89
imp 1704 89
imp 1348 1705
imp 1706 89
imp 1707 89
imp 1313 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1311 1722
imp 1723 89
imp 1702 1724
imp 1725 89
+ 844 1
= 1727 435
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
+ 435 1
= 1733 583
imp 1734 89
all 1735
imp 1736 89
+ 761 112
= 1738 794
= 1046 1087
imp 1740 89
all 1741
imp 1742 89
+ 1092 435
= 17 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 1751 89
imp 1083 1752
imp 1753 89
imp 1754 89
imp 247 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
= 633 1516
imp 1764 89
all 1765
imp 1766 89
+ 1521 127
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1767 1773
imp 1774 89
imp 1775 89
imp 1513 1776
imp 1777 89
imp 1778 89
imp 247 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 1272
imp 1788 89
imp 1789 89
imp 1763 1790
imp 1791 89
imp 1792 89
imp 1739 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1737 1807
imp 1808 89
imp 1732 1809
imp 1810 89
= 112 59
imp 1812 89
imp 1811 1813
imp 1814 89
imp 1815 89
imp 1660 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
+ 1222 1
= 1825 590
imp 1826 89
all 1827
imp 1828 89
imp 1829 191
+ 590 1
= 1831 761
imp 1832 89
all 1833
imp 1834 89
+ 1036 112
= 1836 1179
v n16
= 169 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 286
all 1843
all 1844
s 1076
* 1846 5
s 1847
= 1046 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 435
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1861 89
imp 1845 1862
imp 1863 89
imp 1864 89
imp 247 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
= 633 1050
imp 1874 89
all 1875
imp 1876 89
+ 1055 127
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
imp 1045 1886
imp 1887 89
imp 1888 89
imp 247 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 1272
imp 1898 89
imp 1899 89
imp 1873 1900
imp 1901 89
imp 1902 89
imp 1837 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1835 1917
imp 1918 89
imp 1830 1919
imp 1920 89
= 435 59
imp 1922 89
imp 1921 1923
imp 1924 89
imp 1925 89
imp 1372 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1811 1812
imp 1660 1935
imp 1934 1936
all 1937
+ 1187 1
= 1939 761
imp 1940 89
all 1941
imp 1942 89
imp 1943 191
+ 761 1
= 1945 794
imp 1946 89
all 1947
imp 1948 89
+ 1179 112
= 1950 1084
v n17
= 169 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 286
all 1957
all 1958
s 1038
* 1960 5
s 1961
= 1046 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 435
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
imp 1975 89
imp 1959 1976
imp 1977 89
imp 1978 89
imp 247 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
= 633 1848
imp 1988 89
all 1989
imp 1990 89
+ 1853 127
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1845 2000
imp 2001 89
imp 2002 89
imp 247 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 1272
imp 2012 89
imp 2013 89
imp 1987 2014
imp 2015 89
imp 2016 89
imp 1951 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 1949 2031
imp 2032 89
imp 1944 2033
imp 2034 89
imp 2035 1460
imp 2036 89
imp 2037 89
imp 1565 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 1458 1590
imp 1249 2047
imp 2046 2048
all 2049
all 2050
+ 1321 1
= 2052 583
imp 2053 89
all 2054
imp 2055 89
imp 2056 191
= 1030 1036
imp 2058 89
all 2059
imp 2060 89
= 1035 1047
v n18
= 169 2063
imp 2064 89
all 2065
imp 2066 89
imp 2067 286
all 2068
all 2069
s 1838
* 2071 5
s 2072
= 1046 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 435
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 89
imp 2070 2087
imp 2088 89
imp 2089 89
imp 247 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 1437
imp 2099 89
imp 2100 89
imp 2062 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2061 2115
imp 2116 89
imp 2057 2117
imp 2118 89
imp 2119 1460
imp 2120 89
imp 2121 89
imp 1249 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
= 1825 127
imp 2131 89
all 2132
imp 2133 89
imp 2134 191
= 128 761
imp 2136 89
all 2137
imp 2138 89
= 1505 1179
imp 1873 1568
imp 2141 89
imp 2142 89
imp 2140 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2139 2157
imp 2158 89
imp 2135 2159
imp 2160 89
imp 2161 1590
imp 1495 2162
imp 2130 2163
all 2164
all 2165
all 2166
spec 1597 112 1696
spec 2167 17 2168
spec 2051 5 2169
spec 1938 1 2170
spec 1593 0 2171
mp 1824 2172 1696
mp 974 2173 1696
= 1046 5
imp 2175 89
all 2176
imp 2177 89
imp 2178 1599
= 8 435
imp 2180 89
all 2181
imp 2182 89
= 1601 761
imp 1541 1669
imp 2185 89
imp 2186 89
imp 2184 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2183 2201
imp 2202 89
imp 2179 2203
imp 2204 89
imp 2178 2205
spec 1692 112 1696
spec 2206 17 2207
mp 1305 2208 1696
mp 1726 2174 2209
subst 1698 1699 0 1701 2210
mp 1306 1696 2211
intro 2212
gen 2213
mp 1695 1697 2214
intro 2215
dne 2216
intro 2217
intro 2218
gen 2219
gen 2220
gen 2221
intro 2222
refl 0
law 2224
intro 2225
mp 1600 1696 2226
= 169 17
imp 2228 89
all 2229
imp 2230 89
spec 181 5 1696
= 736 5
imp 2233 89
all 2234
imp 2235 89
imp 108 2236
imp 1267 2237
= 633 17
imp 2239 89
all 2240
imp 2241 89
= 633 5
imp 2243 89
all 2244
imp 2245 89
imp 108 2246
imp 2242 2247
all 2248
spec 125 6 1696
spec 2249 1 2250
spec 2238 5 2251
mp 186 2252 1696
mp 204 2253 1696
mp 2231 2232 2254
intro 2255
dne 2256
intro 2257
mp 1687 2227 2258
intro 2259
intro 2260
gen 2261
gen 2262
mp 1693 2223 2263
intro 2264
= 112 69
= 127 419
= 435 1
* 127 112
= 64 2269
= 1 17
= 1727 1224
imp 2272 89
all 2273
imp 2274 89
+ 1229 583
= 17 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
imp 2283 89
imp 1221 2284
imp 2285 89
imp 2286 89
imp 247 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
= 736 1189
imp 2296 89
all 2297
imp 2298 89
+ 1194 112
= 17 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
imp 2307 89
imp 1186 2308
imp 2309 89
imp 2310 89
imp 247 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 1698
imp 1214 2320
= 736 1323
imp 2322 89
all 2323
imp 2324 89
+ 1328 112
= 17 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2325 2331
imp 2332 89
imp 2333 89
imp 1320 2334
imp 2335 89
imp 2336 89
imp 247 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 104
imp 1565 2346
all 2347
spec 1013 435 1696
spec 2348 5 2349
spec 2321 112 2350
mp 1249 2351 1696
mp 2295 2352 1696
refl 5
law 2354
subst 2271 5 112 2353 2355
* 127 1
= 2357 2269
= 1 5
= 17 0
imp 1027 2360
* 59 583
= 2362 17
imp 2363 89
imp 1146 2364
imp 2365 89
imp 2366 89
imp 1112 2367
imp 2368 89
imp 2369 89
imp 1075 2370
imp 2371 89
imp 2372 89
imp 1037 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 1034 2387
imp 2388 89
imp 2361 2389
imp 2390 89
imp 1829 1306
imp 1897 1378
imp 2393 89
imp 2394 89
imp 1873 2395
imp 2396 89
imp 2397 89
imp 1837 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 1835 2412
imp 2413 89
imp 2392 2414
imp 2415 89
imp 1921 104
imp 2416 2417
imp 1943 1306
imp 2011 1378
imp 2420 89
imp 2421 89
imp 1987 2422
imp 2423 89
imp 2424 89
imp 1951 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 1949 2439
imp 2440 89
imp 2419 2441
imp 2442 89
imp 2035 104
imp 2443 2444
all 2445
= 2052 112
imp 2447 89
all 2448
imp 2449 89
imp 2450 1306
= 113 1036
imp 2452 89
all 2453
imp 2454 89
= 1312 1047
imp 2098 1381
imp 2457 89
imp 2458 89
imp 2456 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2455 2473
imp 2474 89
imp 2451 2475
imp 2476 89
imp 2450 191
imp 2098 1406
imp 2479 89
imp 2480 89
imp 2456 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2455 2495
imp 2496 89
imp 2478 2497
imp 2498 89
imp 2499 104
imp 2477 2500
all 2501
all 2502
spec 1432 583 1696
spec 2503 435 2504
spec 2446 1 2505
spec 2418 17 2506
mp 1458 2507 1696
mp 2391 2508 1696
refl 1
law 2510
subst 2359 1 17 2509 2511
refl 419
law 2513
subst 2358 17 1 2512 2514
subst 2270 112 5 2356 2515
subst 2268 59 419 2516 1696
intro 2517
mp 1459 1696 1696
intro 2519
intro 2520
mp 1461 1696 2521
intro 2522
dne 2523
mp 1459 2518 2524
intro 2525
mp 1458 1696 1696
intro 2527
intro 2528
mp 1461 1696 2529
intro 2530
dne 2531
mp 1458 2526 2532
intro 2533
mp 1462 1696 1696
intro 2535
intro 2536
mp 1464 1696 2537
intro 2538
dne 2539
mp 1462 2534 2540
intro 2541
mp 1249 1696 1696
intro 2543
intro 2544
mp 1464 1696 2545
intro 2546
dne 2547
mp 1249 2542 2548
intro 2549
mp 1465 2550 1696
mp 2267 1696 2551
intro 2552
gen 2553
mp 1467 1696 2554
intro 2555
dne 2556
mp 2266 1696 2557
intro 2558
gen 2559
mp 1470 1696 2560
intro 2561
dne 2562
intro 2563
intro 2564
intro 2565
gen 2566
gen 2567
gen 2568
gen 2569
gen 2570
mp 1598 2265 2571
intro 2572
imp 1305 89
imp 2178 89
imp 2575 2183
spec 1017 112 1696
spec 2576 17 2577
mp 2574 2578 1696
= 736 1224
imp 2580 89
all 2581
imp 2582 89
+ 1229 112
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 1221 2592
imp 2593 89
imp 2594 89
imp 247 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
spec 888 127 1696
= 112 17
= 127 112
imp 1146 89
all 2609
spec 888 17 1696
= 435 127
= 69 193
imp 2613 89
all 2614
= 59 0
imp 2616 89
spec 198 59 1696
= 0 59
= 0 1
imp 2620 89
imp 315 2621
spec 189 0 1696
spec 2622 59 2623
= 302 148
imp 2625 89
all 2626
imp 2627 89
imp 315 2628
imp 564 2629
spec 322 5 1696
spec 2630 1 2631
imp 2345 315
spec 1020 583 1696
spec 2633 5 2634
mp 1372 2635 1696
mp 311 2632 2636
= 736 1635
imp 2638 89
all 2639
imp 2640 89
+ 1640 112
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 1633 2650
imp 2651 89
imp 2652 89
imp 247 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 315
spec 1020 112 1696
spec 2662 1 2663
mp 1146 2664 1696
mp 315 2637 2665
mp 319 2624 2666
= 1 69
refl 59
law 2669
subst 2668 59 0 1696 2670
mp 2619 2667 2671
intro 2672
mp 2617 2618 2673
= 583 435
* 583 193
* 435 193
= 2676 2677
* 590 193
= 2679 2676
= 590 583
imp 2680 2681
* 761 193
= 2683 221
= 761 5
imp 2684 2685
all 2686
spec 229 583 1696
spec 2687 435 2688
spec 2682 1 2689
* 590 1
* 583 1
= 2691 2692
* 590 419
= 2694 1
* 69 583
* 435 69
* 419 590
= 2698 1
= 127 1
* 69 435
* 419 583
= 2702 1
* 17 435
* 5 2704
* 583 419
= 1 2706
= 2706 1
* 5 17
* 435 2709
* 17 112
* 583 2711
= 2712 1
* 435 17
* 5 2714
* 583 112
* 17 2716
= 2717 70
* 1 583
= 2692 2719
spec 66 435 1696
spec 2720 17 2721
refl 2715
law 2723
subst 2718 2714 2704 2722 2724
* 5 435
* 2726 17
* 17 583
* 2728 1
* 17 2692
= 2729 2730
* 148 1
* 112 59
= 2732 2733
all 2734
spec 86 5 1696
spec 2735 435 2736
spec 2731 17 2737
* 435 5
* 2739 17
* 583 17
* 2741 112
* 1 112
= 2742 2743
spec 2720 5 2721
refl 2740
law 2746
subst 2744 2739 2726 2745 2747
= 1 2742
* 2741 1
* 583 70
= 2750 2751
* 590 5
* 2753 1
* 590 59
= 2754 2755
all 2756
spec 86 435 1696
spec 2757 5 2758
spec 2752 17 2759
subst 2749 2740 2710 2760 2747
subst 2713 2740 2727 2748 2761
subst 2713 2727 2715 2738 2762
subst 2713 2715 2705 2725 2763
= 2706 2692
= 324 2743
spec 66 17 1696
spec 2766 5 2767
refl 2697
law 2769
subst 2765 69 2709 2768 2770
subst 2708 2710 2705 2764 2771
subst 2707 2697 2705 2772 2770
* 2709 435
* 2711 1
* 17 324
= 2775 2776
spec 2735 17 2736
spec 2777 435 2778
= 2702 2719
refl 2701
law 2781
subst 2780 69 2709 2768 2782
subst 2703 2774 2705 2779 2783
subst 2703 2705 2697 2773 2784
= 1 2702
= 1727 1516
imp 2787 89
all 2788
imp 2789 89
+ 1521 583
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2790 2796
imp 2797 89
imp 2798 89
imp 1513 2799
imp 2800 89
imp 2801 89
imp 247 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
+ 590 127
= 2811 761
= 435 0
imp 1943 2813
* 59 794
= 2815 17
imp 2816 89
imp 1146 2817
imp 2818 89
imp 2819 89
imp 2011 2820
imp 2821 89
imp 2822 89
imp 1987 2823
imp 2824 89
imp 2825 89
imp 1951 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 1949 2840
imp 2841 89
imp 2814 2842
imp 2843 89
= 2052 794
imp 2845 89
all 2846
imp 2847 89
= 583 0
imp 2848 2849
+ 794 1
= 2851 1036
imp 2852 89
all 2853
imp 2854 89
+ 1084 112
= 2856 1047
= 633 1962
imp 2858 89
all 2859
imp 2860 89
+ 1967 127
= 17 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2861 2867
imp 2868 89
imp 2869 89
imp 1959 2870
imp 2871 89
imp 2872 89
imp 247 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
* 59 1036
= 2882 17
imp 2883 89
imp 1146 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 89
imp 2098 2890
imp 2891 89
imp 2892 89
imp 2857 2893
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
imp 2855 2907
imp 2908 89
imp 2850 2909
imp 2910 89
+ 761 435
= 2912 794
= 1023 1087
imp 2914 89
all 2915
imp 2916 89
+ 1092 590
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 2925 89
imp 1083 2926
imp 2927 89
imp 2928 89
imp 247 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
* 324 583
= 2938 127
imp 2603 2939
imp 2810 2940
imp 2937 2941
imp 2913 2942
imp 2911 2943
+ 1514 1
= 2945 1036
imp 2946 89
all 2947
imp 2948 89
= 590 0
imp 2949 2950
+ 1036 1
= 2952 1179
imp 2953 89
all 2954
imp 2955 89
+ 1047 112
= 2957 1076
v n19
= 169 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 286
all 2964
all 2965
s 1952
* 2967 5
s 2968
= 1046 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 435
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
imp 2982 89
imp 2966 2983
imp 2984 89
imp 2985 89
imp 247 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 633 2073
imp 2995 89
all 2996
imp 2997 89
+ 2078 127
= 17 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
imp 3006 89
imp 2070 3007
imp 3008 89
imp 3009 89
imp 247 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
* 59 1179
= 3019 17
imp 3020 89
imp 1146 3021
imp 3022 89
imp 3023 89
imp 3018 3024
imp 3025 89
imp 3026 89
imp 2994 3027
imp 3028 89
imp 3029 89
imp 2958 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 2956 3044
imp 3045 89
imp 2951 3046
imp 3047 89
+ 794 583
= 3049 1036
= 1825 1050
imp 3051 89
all 3052
imp 3053 89
+ 1055 761
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 1045 3063
imp 3064 89
imp 3065 89
imp 247 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
* 59 590
= 3075 435
imp 2319 3076
imp 1112 3077
imp 3074 3078
imp 3050 3079
imp 3048 3080
all 3081
+ 1085 1
= 3083 1179
imp 3084 89
all 3085
imp 3086 89
= 761 0
imp 3087 3088
+ 1179 1
= 3090 1084
imp 3091 89
all 3092
imp 3093 89
+ 1076 112
= 3095 1038
v n20
= 169 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 286
all 3102
all 3103
s 2063
* 3105 5
s 3106
= 1046 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 435
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
imp 3120 89
imp 3104 3121
imp 3122 89
imp 3123 89
imp 247 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
= 633 2969
imp 3133 89
all 3134
imp 3135 89
+ 2974 127
= 17 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3136 3142
imp 3143 89
imp 3144 89
imp 2966 3145
imp 3146 89
imp 3147 89
imp 247 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
* 59 1084
= 3157 17
imp 3158 89
imp 1146 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 3164 89
imp 3132 3165
imp 3166 89
imp 3167 89
imp 3096 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3094 3182
imp 3183 89
imp 3089 3184
imp 3185 89
+ 1036 590
= 3187 1179
imp 2345 1148
imp 1897 3189
imp 1873 3190
imp 3188 3191
imp 3186 3192
all 3193
all 3194
+ 1048 1
= 3196 1084
imp 3197 89
all 3198
imp 3199 89
= 794 0
imp 3200 3201
+ 1084 1
= 3203 1047
imp 3204 89
all 3205
imp 3206 89
+ 1038 112
= 3208 1838
v n21
= 169 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 286
all 3215
all 3216
s 2959
* 3218 5
s 3219
= 1046 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 435
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
imp 3233 89
imp 3217 3234
imp 3235 89
imp 3236 89
imp 247 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
= 633 3107
imp 3246 89
all 3247
imp 3248 89
+ 3112 127
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3249 3255
imp 3256 89
imp 3257 89
imp 3104 3258
imp 3259 89
imp 3260 89
imp 247 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
* 59 1047
= 3270 17
imp 3271 89
imp 1146 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3276 89
imp 3277 89
imp 3245 3278
imp 3279 89
imp 3280 89
imp 3209 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3207 3295
imp 3296 89
imp 3202 3297
imp 3298 89
imp 1146 2816
imp 2011 3300
imp 1987 3301
imp 1951 3302
imp 3299 3303
all 3304
all 3305
all 3306
+ 1846 1
= 3308 1047
imp 3309 89
all 3310
imp 3311 89
imp 3312 1028
+ 1047 1
= 3314 1076
imp 3315 89
all 3316
imp 3317 89
+ 1838 112
= 3319 1952
v n22
= 169 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 286
all 3326
all 3327
s 3097
* 3329 5
s 3330
= 1046 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 435
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
imp 3344 89
imp 3328 3345
imp 3346 89
imp 3347 89
imp 247 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
= 633 3220
imp 3357 89
all 3358
imp 3359 89
+ 3225 127
= 17 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3360 3366
imp 3367 89
imp 3368 89
imp 3217 3369
imp 3370 89
imp 3371 89
imp 247 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 1152
imp 3381 89
imp 3382 89
imp 3356 3383
imp 3384 89
imp 3385 89
imp 3320 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3318 3400
imp 3401 89
imp 3313 3402
imp 3403 89
imp 2881 1252
imp 2098 3405
imp 2857 3406
imp 3404 3407
all 3408
all 3409
all 3410
all 3411
+ 1960 1
= 3413 583
imp 3414 89
all 3415
imp 3416 89
imp 3417 1028
= 1030 1038
imp 3419 89
all 3420
imp 3421 89
= 1035 2063
v n23
= 169 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 286
all 3429
all 3430
s 3210
* 3432 5
s 3433
= 1046 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 435
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 247 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 1155
imp 3460 89
imp 3461 89
imp 3423 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3422 3476
imp 3477 89
imp 3418 3478
imp 3479 89
= 1177 1076
imp 2994 1253
imp 3481 3482
imp 3480 3483
all 3484
all 3485
all 3486
all 3487
all 3488
spec 1262 761 1696
spec 3489 590 3490
spec 3412 435 3491
spec 3307 127 3492
spec 3195 112 3493
spec 3082 17 3494
spec 2944 5 3495
mp 2844 3496 1696
mp 2812 3497 1696
mp 2810 3498 1696
mp 1348 3499 1696
mp 1660 3500 1696
subst 2786 2701 112 3501 2782
subst 2700 2701 2697 2785 3502
imp 1943 2849
imp 2011 2887
imp 3505 89
imp 3506 89
imp 1987 3507
imp 3508 89
imp 3509 89
imp 1951 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 1949 3524
imp 3525 89
imp 3504 3526
imp 3527 89
imp 2848 2950
imp 2881 3024
imp 3530 89
imp 3531 89
imp 2098 3532
imp 3533 89
imp 3534 89
imp 2857 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 2855 3549
imp 3550 89
imp 3529 3551
imp 3552 89
* 324 590
= 3554 127
imp 2603 3555
imp 2810 3556
imp 2937 3557
imp 2913 3558
imp 3553 3559
imp 2949 3088
imp 3018 3162
imp 3562 89
imp 3563 89
imp 2994 3564
imp 3565 89
imp 3566 89
imp 2958 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 2956 3581
imp 3582 89
imp 3561 3583
imp 3584 89
= 1147 435
imp 2319 3586
imp 1112 3587
imp 3074 3588
imp 3050 3589
imp 3585 3590
all 3591
imp 3087 3201
imp 3156 3275
imp 3594 89
imp 3595 89
imp 3132 3596
imp 3597 89
imp 3598 89
imp 3096 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3094 3613
imp 3614 89
imp 3593 3615
imp 3616 89
imp 2345 2816
imp 1897 3618
imp 1873 3619
imp 3188 3620
imp 3617 3621
all 3622
all 3623
= 1036 0
imp 3200 3625
* 59 1076
= 3627 17
imp 3628 89
imp 1146 3629
imp 3630 89
imp 3631 89
imp 3269 3632
imp 3633 89
imp 3634 89
imp 3245 3635
imp 3636 89
imp 3637 89
imp 3209 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3207 3652
imp 3653 89
imp 3626 3654
imp 3655 89
imp 1146 2883
imp 2011 3657
imp 1987 3658
imp 1951 3659
imp 3656 3660
all 3661
all 3662
all 3663
spec 3412 583 3491
spec 3664 127 3665
spec 3624 112 3666
spec 3592 17 3667
spec 3560 5 3668
mp 3528 3669 1696
mp 2812 3670 1696
mp 2810 3671 1696
mp 1348 3672 1696
mp 1660 3673 1696
subst 2699 112 2697 3503 3674
* 5 2728
= 1 2698
* 2709 583
spec 2777 583 2778
* 1 590
= 2698 3680
refl 2696
law 3682
subst 3681 69 2709 2768 3683
subst 2699 3678 3676 3679 3684
subst 3677 2696 3676 3685 3683
* 583 2709
* 590 2711
= 3688 1
* 5 2741
* 590 112
* 17 3691
= 3692 70
= 2691 3680
spec 66 583 1696
spec 3694 17 3695
refl 3690
law 3697
subst 3693 2741 2728 3696 3698
* 5 583
* 3700 17
* 17 590
* 3702 1
* 17 2691
= 3703 3704
spec 2735 583 2736
spec 3705 17 3706
* 583 5
* 3708 17
* 590 17
* 3710 112
= 3711 2743
spec 3694 5 3695
refl 3709
law 3714
subst 3712 3708 3700 3713 3715
= 1 3711
* 3710 1
* 590 70
= 3718 3719
* 761 5
* 3721 1
* 761 59
= 3722 3723
all 3724
spec 86 583 1696
spec 3725 5 3726
spec 3720 17 3727
subst 3717 3709 3687 3728 3715
subst 3689 3709 3701 3716 3729
subst 3689 3701 3690 3707 3730
subst 3689 3690 3676 3699 3731
= 2694 2691
* 583 69
refl 3734
law 3735
subst 3733 69 2709 2768 3736
subst 2695 3687 3676 3732 3737
subst 2695 3676 2696 3686 3738
subst 2695 2696 2697 3675 3739
subst 2693 69 193 1696 3740
mp 2678 2690 3741
mp 2675 1696 3742
intro 3743
gen 3744
mp 2615 2674 3745
intro 3746
dne 3747
mp 2612 1696 3748
intro 3749
gen 3750
mp 2610 2611 3751
intro 3752
dne 3753
mp 2608 1696 3754
intro 3755
gen 3756
mp 2605 2606 3757
intro 3758
dne 3759
mp 2607 1696 3760
intro 3761
gen 3762
mp 2605 2606 3763
intro 3764
dne 3765
mp 37 1696 3766
intro 3767
gen 3768
mp 1310 2579 3769
intro 3770
dne 3771
mp 104 1696 3772
intro 3773
imp 1589 191
imp 1499 3775
= 1727 17
imp 3777 89
all 3778
imp 3779 89
imp 3780 191
= 25 583
imp 3782 89
all 3783
imp 3784 89
= 1177 794
imp 1763 1275
imp 3787 89
imp 3788 89
imp 3786 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3785 3803
imp 3804 89
imp 3781 3805
imp 3806 89
imp 3807 191
imp 3780 3808
all 3809
spec 1300 112 1696
spec 3810 17 3811
spec 3776 1 3812
mp 1305 3813 1696
mp 1427 3814 1696
subst 2359 1 0 3815 2511
spec 3776 5 3812
mp 1305 3817 1696
mp 1402 3818 1696
subst 1698 0 1 3816 3819
mp 104 1696 3820
intro 3821
mp 2574 3774 3822
intro 3823
dne 3824
intro 3825
intro 3826
gen 3827
gen 3828
gen 3829
gen 3830
mp 1433 2573 3831
intro 3832
mp 1268 1696 1696
intro 3834
intro 3835
mp 1295 1696 3836
intro 3837
dne 3838
mp 1267 3839 1696
intro 3840
intro 3841
gen 3842
gen 3843
gen 3844
mp 1301 3833 3845
intro 3846
mp 1173 1696 1696
intro 3848
intro 3849
mp 1175 1696 3850
intro 3851
dne 3852
spec 1032 112 1696
mp 1178 3854 1696
intro 3855
mp 1034 3853 3856
= 2701 112
= 2702 127
* 2269 590
= 3860 435
* 435 127
* 3862 761
= 3863 583
* 583 435
* 3865 794
= 3866 1
= 1 590
= 1939 1050
imp 3869 89
all 3870
imp 3871 89
+ 1055 794
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3872 3878
imp 3879 89
imp 3880 89
imp 1045 3881
imp 3882 89
imp 3883 89
imp 247 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
= 2052 1848
imp 3893 89
all 3894
imp 3895 89
+ 1853 1036
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
imp 1845 3905
imp 3906 89
imp 3907 89
imp 247 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
= 736 1848
imp 3917 89
all 3918
imp 3919 89
+ 1853 112
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 3928 89
imp 1845 3929
imp 3930 89
imp 3931 89
imp 247 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
= 590 1
imp 3940 3941
imp 3916 3942
= 736 1962
imp 3944 89
all 3945
imp 3946 89
+ 1967 112
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 89
imp 1959 3956
imp 3957 89
imp 3958 89
imp 247 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 104
imp 2881 3968
all 3969
spec 1013 1036 1696
spec 3970 583 3971
spec 3943 17 3972
mp 3892 3973 1696
mp 1075 3974 1696
refl 583
law 3976
subst 3868 583 17 3975 3977
* 1 435
* 3979 794
= 3980 112
= 1 583
= 1825 1087
imp 3983 89
all 3984
imp 3985 89
+ 1092 761
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3993 89
imp 3994 89
imp 1083 3995
imp 3996 89
imp 3997 89
imp 247 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
= 736 1050
imp 4007 89
all 4008
imp 4009 89
+ 1055 112
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
imp 1045 4019
imp 4020 89
imp 4021 89
imp 247 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
= 583 1
imp 4030 4031
imp 3892 4032
imp 3940 104
imp 2011 4034
all 4035
spec 1013 794 1696
spec 4036 435 4037
spec 4033 5 4038
mp 4006 4039 1696
mp 1112 4040 1696
refl 435
law 4042
subst 3982 435 5 4041 4043
* 70 794
= 4045 112
= 1 435
= 1023 1323
imp 4048 89
all 4049
imp 4050 89
+ 1328 590
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 89
imp 1320 4060
imp 4061 89
imp 4062 89
imp 247 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 1825 1516
imp 4072 89
all 4073
imp 4074 89
+ 1521 761
= 17 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 89
imp 1513 4084
imp 4085 89
imp 4086 89
imp 247 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
= 736 1516
imp 4096 89
all 4097
imp 4098 89
+ 1521 112
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4099 4105
imp 4106 89
imp 4107 89
imp 1513 4108
imp 4109 89
imp 4110 89
imp 247 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 2268
imp 4095 4120
= 736 1087
imp 4122 89
all 4123
imp 4124 89
+ 1092 112
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
imp 4133 89
imp 1083 4134
imp 4135 89
imp 4136 89
imp 247 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 104
imp 1112 4146
all 4147
spec 1013 590 1696
spec 4148 127 4149
spec 4121 1 4150
mp 4071 4151 1696
imp 582 286
all 4153
all 4154
* 369 5
s 4156
= 633 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 127
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
imp 4170 89
imp 4155 4171
imp 4172 89
imp 4173 89
imp 247 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
+ 794 590
= 1035 4183
+ 1 127
+ 1 761
= 4185 4186
= 127 761
imp 4187 4188
+ 1 435
= 4190 13
= 435 5
imp 4191 4192
all 4193
spec 46 112 1696
spec 4194 590 4195
spec 4189 794 4196
+ 1036 127
= 4198 1
+ 1036 761
= 1 4200
refl 4183
law 4202
subst 4201 4183 1036 1696 4203
subst 4199 1036 4183 4204 1696
mp 4184 4197 4205
subst 4182 112 590 4206 1696
mp 2345 4152 4207
refl 127
law 4209
subst 4047 127 1 4208 4210
subst 4046 1 127 4211 1696
subst 3981 5 435 4044 4212
subst 3867 17 583 3978 4213
intro 4214
mp 1148 1696 1696
intro 4216
intro 4217
mp 1150 1696 4218
intro 4219
dne 4220
mp 1148 4215 4221
intro 4222
mp 1146 1696 1696
intro 4224
intro 4225
mp 1150 1696 4226
intro 4227
dne 4228
mp 1146 4223 4229
intro 4230
mp 1151 1696 1696
intro 4232
intro 4233
mp 1153 1696 4234
intro 4235
dne 4236
mp 1151 4231 4237
intro 4238
mp 1112 1696 1696
intro 4240
intro 4241
mp 1153 1696 4242
intro 4243
dne 4244
mp 1112 4239 4245
intro 4246
mp 1154 1696 1696
intro 4248
intro 4249
mp 1156 1696 4250
intro 4251
dne 4252
mp 1154 4247 4253
intro 4254
mp 1075 1696 1696
intro 4256
intro 4257
mp 1156 1696 4258
intro 4259
dne 4260
mp 1075 4255 4261
intro 4262
mp 1157 1696 1696
intro 4264
intro 4265
mp 1159 1696 4266
intro 4267
dne 4268
mp 1157 4263 4269
intro 4270
mp 1037 1696 1696
intro 4272
intro 4273
mp 1159 1696 4274
intro 4275
dne 4276
mp 1037 4271 4277
intro 4278
mp 1160 4279 1696
mp 3864 1696 4280
intro 4281
gen 4282
mp 1162 1696 4283
intro 4284
dne 4285
mp 3861 1696 4286
intro 4287
gen 4288
mp 1165 1696 4289
intro 4290
dne 4291
mp 3859 1696 4292
intro 4293
gen 4294
mp 1168 1696 4295
intro 4296
dne 4297
mp 3858 1696 4298
intro 4299
gen 4300
mp 1171 3857 4301
intro 4302
dne 4303
intro 4304
intro 4305
intro 4306
intro 4307
intro 4308
gen 4309
gen 4310
gen 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 1263 3847 4316
intro 4317
imp 940 315
all 4319
imp 1020 4320
all 4321
imp 913 315
all 4323
ind 1020
spec 915 1 1696
mp 913 4326 1696
subst 2359 1 51 4327 2511
spec 306 0 1696
subst 315 51 1 4328 4329
intro 4330
gen 4331
mp 4324 4325 4332
= 169 1022
imp 4334 89
all 4335
imp 4336 89
imp 4337 286
all 4338
all 4339
s 634
* 4341 5
s 4342
= 736 4343
imp 4344 89
all 4345
imp 4346 89
* 1 4343
+ 4348 112
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4347 4354
imp 4355 89
imp 4356 89
imp 4340 4357
imp 4358 89
imp 4359 89
imp 247 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
= 5 374
imp 4369 89
imp 1146 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4368 4375
spec 984 5 1696
spec 4376 1 4377
mp 940 4378 1696
subst 2271 5 975 1696 2355
= 302 369
imp 4381 89
all 4382
imp 4383 89
= 302 632
imp 4385 89
all 4386
imp 4387 89
= 302 639
imp 4389 89
all 4390
imp 4391 89
imp 315 4392
imp 4388 4393
spec 322 168 1696
spec 4394 1 4395
spec 306 17 1696
mp 4384 4396 4397
imp 1146 315
spec 4399 1 1696
mp 974 4400 1696
mp 315 4398 4401
subst 315 975 5 4380 4402
intro 4403
mp 976 1696 1696
intro 4405
intro 4406
mp 978 1696 4407
intro 4408
dne 4409
mp 976 4404 4410
intro 4411
mp 974 1696 1696
intro 4413
intro 4414
mp 978 1696 4415
intro 4416
dne 4417
mp 974 4412 4418
intro 4419
mp 979 4420 1696
mp 311 1696 4421
intro 4422
gen 4423
mp 981 4379 4424
intro 4425
dne 4426
intro 4427
gen 4428
intro 4429
gen 4430
mp 4322 4333 4431
mp 1021 4318 4432
intro 4433
imp 204 89
spec 630 1 1696
spec 629 5 4436
mp 4435 4437 1696
mp 186 1696 4438
intro 4439
dne 4440
intro 4441
gen 4442
gen 4443
mp 1018 4434 4444
intro 4445
= 633 4343
imp 4447 89
all 4448
imp 4449 89
+ 4348 127
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 89
imp 4340 4459
imp 4460 89
imp 4461 89
imp 247 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4368 104
imp 4470 4471
all 4472
all 4473
imp 1013 4474
all 4475
= 633 234
imp 4477 89
all 4478
imp 4479 89
+ 239 127
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 289 4489
imp 4490 89
imp 4491 89
imp 247 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 913 104
imp 4500 4501
all 4502
all 4503
ind 1013
spec 915 5 1696
mp 4500 4506 1696
subst 1698 51 1 4328 4507
intro 4508
intro 4509
gen 4510
gen 4511
mp 4504 4505 4512
= 17 374
imp 4514 89
imp 1146 4515
imp 4516 89
imp 4517 89
all 4518
= 169 1222
imp 4520 89
all 4521
imp 4522 89
imp 4523 286
all 4524
all 4525
s 844
* 4527 5
s 4528
= 736 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 112
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 4542 89
imp 4526 4543
imp 4544 89
imp 4545 89
imp 247 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
= 5 642
imp 4555 89
imp 2661 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4554 4561
spec 984 17 1696
spec 4562 5 4563
mp 4470 4564 1696
= 17 642
imp 4566 89
imp 2661 4567
imp 4568 89
imp 4569 89
all 4570
= 633 4529
imp 4572 89
all 4573
imp 4574 89
+ 4534 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 4526 4584
imp 4585 89
imp 4586 89
imp 247 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
= 169 1187
imp 4596 89
all 4597
imp 4598 89
imp 4599 286
all 4600
all 4601
s 1022
* 4603 5
s 4604
= 736 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 112
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 4602 4619
imp 4620 89
imp 4621 89
imp 247 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
* 634 1
= 5 4631
imp 4632 89
imp 2603 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4630 4638
spec 984 112 1696
spec 4639 5 4640
mp 4595 4641 1696
* 634 17
= 4643 1
= 1 112
mp 4566 1696 1696
intro 4646
intro 4647
mp 4568 1696 4648
intro 4649
dne 4650
refl 17
law 4652
subst 4645 17 642 4651 4653
= 4643 4631
imp 2603 1698
imp 1626 4656
imp 2319 104
imp 1372 4658
all 4659
spec 4660 5 1696
spec 4657 1 4661
= 112 639
imp 4663 89
imp 1660 4664
mp 1660 1696 1696
intro 4666
intro 4667
mp 4665 1696 4668
intro 4669
dne 4670
mp 1660 4662 4671
mp 2661 1696 1696
intro 4673
intro 4674
mp 4568 1696 4675
intro 4676
dne 4677
mp 2661 4672 4678
refl 639
law 4680
subst 4655 5 1 4679 4681
subst 4644 642 17 4654 4682
mp 4663 1696 1696
intro 4684
intro 4685
mp 4665 1696 4686
intro 4687
dne 4688
subst 2700 639 17 4683 4689
mp 2607 1696 4690
intro 4691
gen 4692
mp 4571 4642 4693
intro 4694
dne 4695
mp 37 1696 4696
intro 4697
gen 4698
mp 4519 4565 4699
intro 4700
dne 4701
intro 4702
intro 4703
gen 4704
gen 4705
intro 4706
gen 4707
mp 4476 4513 4708
mp 1014 4446 4709
intro 4710
imp 4519 89
= 112 642
imp 4713 89
imp 2661 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
s 4643
= 7 4720
imp 4721 89
all 4722
imp 4723 89
* 1 4720
+ 4725 5
= 112 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4724 4731
imp 4732 89
imp 4733 89
all 4734
= 435 259
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 257 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
all 4745
spec 406 5 1696
spec 4746 1 4747
spec 404 112 4748
= 127 4631
imp 4750 89
imp 2603 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
spec 4754 1 1696
= 127 240
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 238 4762
imp 4763 89
= 583 259
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 257 4769
imp 4770 89
= 583 278
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 276 4776
imp 4777 89
imp 4771 4778
imp 1116 4779
all 4780
all 4781
= 169 1121
imp 4783 89
all 4784
imp 4785 89
+ 1126 17
= 127 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
imp 4794 89
imp 4782 4795
imp 4796 89
imp 4797 89
imp 4764 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
spec 2659 17 1696
* 51 17
s 4805
= 232 4806
imp 4807 89
all 4808
imp 4809 89
* 1 4806
+ 4811 51
= 112 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4810 4817
imp 4818 89
* 270 127
s 4820
= 269 4821
imp 4822 89
all 4823
imp 4824 89
* 1 4821
+ 4826 267
= 435 4827
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 4825 4832
imp 4833 89
imp 818 4834
imp 944 4835
all 4836
all 4837
imp 4838 4734
imp 4839 89
imp 4840 89
imp 4819 4841
imp 4842 89
spec 4801 5 1696
mp 4819 1696 1696
= 736 1222
imp 4846 89
all 4847
imp 4848 89
= 7 455
imp 4850 89
all 4851
imp 4852 89
* 1 455
+ 4854 5
= 583 4855
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 4853 4860
imp 4861 89
+ 4157 1
s 369
* 4864 435
s 4865
= 4863 4866
imp 4867 89
all 4868
imp 4869 89
* 1 4866
+ 4871 4156
= 583 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4870 4877
imp 4878 89
imp 4862 4879
imp 4849 4880
* 270 583
s 4882
= 269 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 267
= 590 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 599 4896
imp 4599 4897
all 4898
spec 4899 5 1696
spec 4881 1 4900
= 1831 1022
imp 4902 89
all 4903
imp 4904 89
= 736 761
imp 4906 89
all 4907
imp 4908 89
= 1945 5
imp 4910 89
all 4911
imp 4912 89
imp 4913 2236
imp 4909 4914
spec 2249 583 2250
spec 4915 844 4916
mp 944 4917 1696
spec 102 583 1696
mp 4905 4918 4919
mp 4337 4901 4920
mp 818 4921 1696
intro 4922
intro 4923
gen 4924
gen 4925
mp 4838 1696 4926
mp 4733 4927 1696
intro 4928
mp 4840 4845 4929
intro 4930
mp 4843 4844 4931
intro 4932
mp 4803 4804 4933
intro 4934
mp 2661 1696 4935
+ 949 1
* 4341 17
s 4938
= 4937 4939
imp 4940 89
all 4941
imp 4942 89
* 1 4939
+ 4944 948
= 112 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4943 4950
imp 4951 89
= 633 4939
imp 4953 89
all 4954
imp 4955 89
+ 4944 127
= 112 4957
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 4956 4962
imp 4963 89
* 4527 112
s 4965
= 1046 4966
imp 4967 89
all 4968
imp 4969 89
* 1 4966
+ 4971 435
= 127 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4970 4977
imp 4978 89
= 7 4966
imp 4980 89
all 4981
imp 4982 89
+ 4971 5
= 127 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 2700
imp 4979 4992
* 4603 127
s 4994
= 169 4995
imp 4996 89
all 4997
imp 4998 89
* 1 4995
+ 5000 17
= 435 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 4999 5006
imp 5007 89
= 7 4995
imp 5009 89
all 5010
imp 5011 89
+ 5000 5
= 435 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 104
imp 5008 5021
all 5022
= 169 455
imp 5024 89
all 5025
imp 5026 89
+ 4854 17
= 583 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
imp 4862 104
imp 5035 5036
all 5037
all 5038
= 590 533
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 531 5044
imp 5045 89
= 590 688
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 687 5051
imp 5052 89
imp 5053 104
imp 5046 5054
all 5055
all 5056
all 5057
spec 701 17 1696
spec 5058 5 5059
spec 5039 632 5060
spec 5023 112 5061
spec 4993 642 5062
mp 4964 5063 1696
= 1046 634
imp 5065 89
all 5066
imp 5067 89
= 1727 844
imp 5069 89
all 5070
imp 5071 89
* 844 112
s 5073
= 7 5074
imp 5075 89
all 5076
imp 5077 89
* 1 5074
+ 5079 5
= 127 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5078 5085
imp 5086 89
+ 1121 1
= 5088 4966
imp 5089 89
all 5090
imp 5091 89
+ 4971 1120
= 127 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
imp 5087 5100
imp 5072 5101
imp 4337 4835
all 5103
spec 5104 127 1696
spec 5102 1 5105
spec 92 632 1696
mp 5068 5106 5107
mp 4733 5108 1696
mp 4952 5064 5109
mp 4713 4936 5110
intro 5111
mp 4716 4757 5112
intro 5113
mp 4756 1696 5114
intro 5115
gen 5116
mp 4735 4749 5117
intro 5118
dne 5119
intro 5120
mp 928 1696 1696
intro 5122
intro 5123
mp 930 1696 5124
intro 5125
dne 5126
mp 928 5121 5127
intro 5128
mp 851 1696 1696
intro 5130
intro 5131
mp 930 1696 5132
intro 5133
dne 5134
mp 851 5129 5135
intro 5136
mp 931 1696 1696
intro 5138
intro 5139
mp 933 1696 5140
intro 5141
dne 5142
mp 931 5137 5143
intro 5144
mp 247 1696 1696
intro 5146
intro 5147
mp 933 1696 5148
intro 5149
dne 5150
mp 247 5145 5151
intro 5152
mp 934 5153 1696
mp 4719 1696 5154
intro 5155
gen 5156
mp 936 1696 5157
intro 5158
dne 5159
mp 4712 1696 5160
intro 5161
gen 5162
mp 939 1696 5163
intro 5164
dne 5165
intro 5166
gen 5167
gen 5168
mp 985 4711 5169
intro 5170
= 5 51
= 17 51
= 633 4806
imp 5174 89
all 5175
imp 5176 89
+ 4811 127
= 112 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
= 7 4806
imp 5186 89
all 5187
imp 5188 89
+ 4811 5
= 112 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
= 112 1
imp 5197 5198
imp 5185 5199
* 51 112
s 5201
= 169 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 17
= 127 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
= 7 5202
imp 5216 89
all 5217
imp 5218 89
+ 5207 5
= 127 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 104
imp 5215 5228
all 5229
= 583 533
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 531 5235
imp 5236 89
= 583 688
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 687 5242
imp 5243 89
imp 5244 104
imp 5237 5245
all 5246
all 5247
all 5248
spec 701 5 1696
spec 5249 1 5250
spec 699 0 5251
spec 5230 17 5252
spec 5200 51 5253
mp 901 5254 1696
mp 247 5255 1696
intro 5256
mp 901 1696 1696
intro 5258
intro 5259
mp 903 1696 5260
intro 5261
dne 5262
mp 901 5257 5263
intro 5264
mp 289 1696 1696
intro 5266
intro 5267
mp 903 1696 5268
intro 5269
dne 5270
mp 289 5265 5271
intro 5272
mp 904 1696 1696
intro 5274
intro 5275
mp 906 1696 5276
intro 5277
dne 5278
mp 904 5273 5279
intro 5280
mp 906 1696 5148
intro 5282
dne 5283
mp 247 5281 5284
intro 5285
mp 907 5286 1696
mp 5173 1696 5287
intro 5288
gen 5289
mp 909 1696 5290
intro 5291
dne 5292
mp 5172 1696 5293
intro 5294
gen 5295
mp 912 1696 5296
intro 5297
dne 5298
intro 5299
gen 5300
mp 916 5171 5301
intro 5302
imp 940 89
all 5304
imp 5305 89
imp 888 5306
all 5307
imp 913 89
all 5309
imp 5310 89
ind 888
spec 5309 51 1696
mp 301 5313 1696
intro 5314
mp 5311 5312 5315
imp 4368 89
all 5317
imp 5318 89
spec 5317 58 1696
* 634 112
s 5321
+ 5322 1
= 5323 4343
imp 5324 89
all 5325
imp 5326 89
+ 4348 5321
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 4340 5336
imp 5337 89
imp 5338 89
imp 247 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 974 5347
spec 884 5 1696
spec 5348 1 5349
mp 843 5350 1696
mp 882 5320 5351
intro 5352
mp 5319 1696 5353
intro 5354
gen 5355
mp 887 1696 5356
intro 5357
dne 5358
intro 5359
gen 5360
mp 5308 5316 5361
mp 889 5303 5362
intro 5363
* 634 127
s 5365
+ 5366 1
= 5367 4343
imp 5368 89
all 5369
imp 5370 89
+ 4348 5365
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 89
imp 4340 5380
imp 5381 89
imp 5382 89
imp 247 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
* 844 435
s 5392
+ 5393 1
= 5394 4529
imp 5395 89
all 5396
imp 5397 89
+ 4534 5392
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5398 5404
imp 5405 89
imp 5406 89
imp 4526 5407
imp 5408 89
imp 5409 89
imp 247 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
= 7 452
imp 5419 89
all 5420
imp 5421 89
* 1 452
+ 5423 5
= 583 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
imp 5431 266
imp 4523 5432
all 5433
all 5434
imp 5435 89
imp 5406 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 599 266
imp 4599 5444
all 5445
all 5446
imp 5447 89
imp 4618 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
* 369 17
= 794 763
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 760 5462
imp 5463 89
imp 5464 266
imp 754 5465
all 5466
all 5467
imp 5468 89
imp 750 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
all 5477
all 5478
spec 786 5 1696
spec 5479 1 5480
spec 784 369 5481
spec 5456 5457 5482
* 1022 583
s 5484
+ 5485 1
= 5486 4605
imp 5487 89
all 5488
imp 5489 89
+ 4610 5484
= 17 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
imp 5498 89
imp 4602 5499
imp 5500 89
imp 5501 89
imp 247 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
= 169 1321
imp 5511 89
all 5512
imp 5513 89
imp 5514 286
all 5515
all 5516
* 1222 590
s 5518
+ 5519 1
s 1222
* 5521 5
s 5522
= 5520 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 5518
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
imp 5536 89
imp 5517 5537
imp 5538 89
imp 5539 89
imp 247 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
= 112 240
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 238 5553
imp 5554 89
= 435 278
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 276 5560
imp 5561 89
imp 4742 5562
imp 4599 5563
all 5564
all 5565
= 112 5491
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5490 5571
imp 5572 89
imp 5573 89
imp 5566 5574
imp 5575 89
imp 5576 89
imp 5555 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
spec 5546 5 1696
spec 5580 1 1696
= 232 5202
imp 5585 89
all 5586
imp 5587 89
+ 5207 51
= 127 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
= 302 844
imp 5597 89
all 5598
imp 5599 89
= 302 1022
imp 5601 89
all 5602
imp 5603 89
* 51 127
s 5605
= 7 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 5
= 435 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 5197
imp 5604 5620
spec 5434 0 1696
spec 5621 51 5622
spec 306 435 1696
mp 5600 5623 5624
mp 5596 5625 1696
mp 247 1696 5626
= 5 590
imp 5628 89
* 270 435
s 5630
= 269 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 267
= 583 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
+ 270 1
= 5645 1222
imp 5646 89
all 5647
imp 5648 89
+ 4864 1
= 5650 1187
imp 5651 89
all 5652
imp 5653 89
* 4864 583
s 5655
= 7 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 5
= 590 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
* 4864 127
s 5670
= 7 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 5
= 435 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
imp 5669 5684
imp 5654 5685
imp 770 5431
imp 5514 5687
all 5688
spec 5689 6 1696
spec 5686 58 5690
= 5650 6
imp 5692 89
all 5693
imp 5694 89
imp 2236 5695
spec 175 6 1696
spec 5696 590 5697
mp 1116 5698 1696
mp 5649 5691 5699
= 736 794
imp 5701 89
all 5702
imp 5703 89
* 369 583
s 5705
= 7 5706
imp 5707 89
all 5708
imp 5709 89
* 1 5706
+ 5711 5
= 590 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5710 5717
imp 5718 89
= 4863 5656
imp 5720 89
all 5721
imp 5722 89
+ 5661 4156
= 590 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
imp 5719 5731
imp 5704 5732
* 270 590
s 5734
= 269 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 267
= 761 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 770 5748
imp 1218 5749
all 5750
spec 5751 5 1696
spec 5733 1 5752
mp 1116 5753 1696
all 5689
= 169 1514
imp 5756 89
all 5757
imp 5758 89
imp 5759 804
all 5760
all 5761
= 736 1187
imp 5763 89
all 5764
imp 5765 89
imp 695 5719
imp 5766 5767
imp 5762 5768
= 169 1085
imp 5770 89
all 5771
imp 5772 89
* 168 794
s 5774
= 7 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 5
= 1036 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 5788 770
imp 5773 5789
all 5790
all 5791
imp 5431 770
imp 5514 5793
imp 5792 5794
all 5795
* 168 1036
s 5797
= 7 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 5
= 1179 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
imp 5811 803
imp 582 5812
all 5813
all 5814
imp 599 803
imp 811 5816
imp 5815 5817
all 5818
all 5819
* 168 1179
s 5821
= 7 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 5
= 1084 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
= 1036 592
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 589 5840
imp 5841 89
imp 5835 5842
imp 582 5843
all 5844
all 5845
= 761 714
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 712 5851
imp 5852 89
imp 5853 5788
imp 811 5854
imp 5846 5855
all 5856
all 5857
all 5858
* 168 1084
s 5860
= 7 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 5
= 1047 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 5874 599
imp 582 5875
all 5876
all 5877
imp 818 5811
imp 811 5879
imp 5878 5880
all 5881
all 5882
all 5883
all 5884
= 1076 796
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 793 5890
imp 5891 89
imp 5892 599
imp 582 5893
all 5894
all 5895
= 1084 592
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 589 5901
imp 5902 89
imp 818 5903
imp 811 5904
imp 5896 5905
all 5906
all 5907
all 5908
all 5909
all 5910
spec 827 435 1696
spec 5911 127 5912
spec 5885 112 5913
spec 5859 17 5914
spec 5820 1022 5915
spec 5796 5 5916
spec 5769 1 5917
mp 5755 5918 1696
mp 4523 5919 1696
mp 266 5920 1696
mp 5431 5754 5921
mp 5644 5700 5922
intro 5923
= 25 761
imp 5925 89
all 5926
imp 5927 89
imp 1698 89
imp 5929 2236
imp 121 5930
spec 210 5 1696
spec 5931 590 5932
= 736 6
imp 5934 89
all 5935
imp 5936 89
imp 5937 121
spec 338 5 1696
spec 5938 590 5939
mp 4523 5940 1696
mp 5928 5933 5941
mp 5629 5942 1696
mp 1116 5924 5943
mp 285 1696 5944
intro 5945
* 6 17
s 5947
+ 5948 1
s 6
* 5950 127
s 5951
= 5949 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 5947
= 435 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
subst 2271 5 590 1696 2355
+ 1189 1
s 1187
* 5968 127
s 5969
= 5967 5970
imp 5971 89
all 5972
imp 5973 89
* 1 5970
+ 5975 1188
= 435 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5974 5981
imp 5982 89
* 1222 112
s 5984
= 7 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 5
= 127 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
= 1023 5985
imp 5999 89
all 6000
imp 6001 89
+ 5990 590
= 127 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
* 1187 127
s 6011
= 1825 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 761
= 435 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
= 7 6012
imp 6026 89
all 6027
imp 6028 89
+ 6017 5
= 435 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6029 6035
imp 6036 89
imp 6037 3941
imp 6025 6038
* 1321 435
s 6040
= 169 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 17
= 583 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
= 7 6041
imp 6055 89
all 6056
imp 6057 89
+ 6046 5
= 583 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6058 6064
imp 6065 89
imp 6066 104
imp 6054 6067
all 6068
= 169 5706
imp 6070 89
all 6071
imp 6072 89
+ 5711 17
= 590 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 5719 104
imp 6081 6082
all 6083
all 6084
= 761 533
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 531 6090
imp 6091 89
= 761 688
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 687 6097
imp 6098 89
imp 6099 104
imp 6092 6100
all 6101
all 6102
all 6103
spec 701 112 1696
spec 6104 17 6105
spec 6085 590 6106
spec 6069 583 6107
spec 6039 1 6108
* 1222 435
s 6110
= 1023 6111
imp 6112 89
all 6113
imp 6114 89
* 1 6111
+ 6116 590
= 583 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
= 1825 1222
imp 6125 89
all 6126
imp 6127 89
= 1939 1187
imp 6129 89
all 6130
imp 6131 89
* 1187 583
s 6133
= 7 6134
imp 6135 89
all 6136
imp 6137 89
* 1 6134
+ 6139 5
= 590 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6138 6145
imp 6146 89
imp 6147 6037
imp 6132 6148
spec 5689 590 1696
spec 6149 583 6150
spec 92 1022 1696
mp 6128 6151 6152
mp 6124 6153 1696
mp 6010 6109 6154
= 169 496
imp 6156 89
all 6157
imp 6158 89
* 1 496
+ 6160 17
= 435 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6159 6166
imp 6167 89
subst 6168 5 590 1696 1696
mp 5998 6155 6169
subst 5983 583 1 6170 1696
subst 5965 590 5 5966 6171
mp 285 1696 6172
intro 6173
mp 5629 5946 6174
intro 6175
dne 6176
intro 6177
intro 6178
gen 6179
gen 6180
mp 4526 1696 6181
mp 5406 6182 1696
intro 6183
mp 5409 5627 6184
intro 6185
mp 5412 5584 6186
intro 6187
mp 5582 5583 6188
intro 6189
intro 6190
mp 5435 1696 1696
intro 6192
intro 6193
mp 5437 1696 6194
intro 6195
dne 6196
mp 5435 6191 6197
intro 6198
mp 5406 1696 1696
intro 6200
intro 6201
mp 5437 1696 6202
intro 6203
dne 6204
mp 5406 6199 6205
intro 6206
mp 5438 6207 1696
mp 5548 1696 6208
intro 6209
gen 6210
mp 5440 1696 6211
intro 6212
dne 6213
mp 5510 1696 6214
intro 6215
gen 6216
mp 5443 5483 6217
intro 6218
dne 6219
intro 6220
mp 750 1696 1696
intro 6222
intro 6223
mp 833 1696 6224
intro 6225
dne 6226
mp 750 6221 6227
intro 6228
mp 831 1696 1696
intro 6230
intro 6231
mp 833 1696 6232
intro 6233
dne 6234
mp 831 6229 6235
intro 6236
mp 834 1696 1696
intro 6238
intro 6239
mp 836 1696 6240
intro 6241
dne 6242
mp 834 6237 6243
intro 6244
mp 836 1696 5148
intro 6246
dne 6247
mp 247 6245 6248
intro 6249
mp 837 6250 1696
mp 5418 1696 6251
intro 6252
gen 6253
mp 839 1696 6254
intro 6255
dne 6256
mp 5391 1696 6257
intro 6258
gen 6259
mp 842 1696 6260
intro 6261
dne 6262
intro 6263
gen 6264
gen 6265
mp 885 5364 6266
intro 6267
* 369 590
s 6269
= 7 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 5
= 761 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
imp 6283 89
all 6284
imp 803 89
all 6286
imp 6287 89
= 1036 259
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 257 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
all 6298
spec 406 583 1696
spec 6299 435 6300
spec 6288 5 6301
= 169 6270
imp 6303 89
all 6304
imp 6305 89
+ 6275 17
= 761 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
* 632 761
s 6315
= 7 6316
imp 6317 89
all 6318
imp 6319 89
* 1 6316
+ 6321 5
= 794 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6320 6327
imp 6328 89
* 632 583
s 6330
= 169 6331
imp 6332 89
all 6333
imp 6334 89
* 1 6331
+ 6336 17
= 590 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6335 6342
imp 6343 89
= 7 6331
imp 6345 89
all 6346
imp 6347 89
+ 6336 5
= 590 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6348 6354
imp 6355 89
imp 6356 104
imp 6344 6357
* 634 590
s 6359
= 169 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 17
= 761 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
= 7 6360
imp 6374 89
all 6375
imp 6376 89
+ 6365 5
= 761 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6385 104
imp 6373 6386
all 6387
* 369 761
s 6389
= 169 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 17
= 794 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
= 7 6390
imp 6404 89
all 6405
imp 6406 89
+ 6395 5
= 794 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 6415 104
imp 6403 6416
all 6417
all 6418
= 1036 533
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 531 6424
imp 6425 89
= 1036 688
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 687 6431
imp 6432 89
imp 6433 104
imp 6426 6434
all 6435
all 6436
all 6437
spec 701 435 1696
spec 6438 127 6439
spec 6419 17 6440
spec 6388 1 6441
spec 6358 5 6442
= 736 127
imp 6444 89
all 6445
imp 6446 89
= 633 435
imp 6448 89
all 6449
imp 6450 89
imp 6329 6356
imp 6451 6452
imp 754 5789
all 6454
spec 6455 17 1696
spec 6453 1 6456
mp 6447 6457 1696
mp 6283 6458 1696
mp 4862 6443 6459
mp 5035 6460 1696
subst 6329 1 5 6461 1696
mp 6314 1696 6462
intro 6463
gen 6464
mp 6285 6302 6465
intro 6466
dne 6467
intro 6468
intro 6469
intro 6470
gen 6471
gen 6472
gen 6473
gen 6474
gen 6475
gen 6476
gen 6477
mp 828 6268 6478
intro 6479
imp 434 354
imp 315 6481
all 6482
+ 435 17
+ 6484 1
= 6485 5
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 89
imp 315 6493
imp 6494 89
imp 6495 89
all 6496
+ 1312 1
= 6498 5
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 357 6503
imp 6504 89
imp 6505 89
imp 315 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
spec 367 113 1696
spec 6511 5 6512
imp 803 266
imp 944 6514
all 6515
all 6516
imp 6517 89
imp 997 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 770 721
imp 754 6527
all 6528
all 6529
imp 6530 89
all 6531
= 1733 5
imp 6533 89
all 6534
imp 6535 89
imp 2183 354
imp 315 6537
all 6538
= 1030 5
imp 6540 89
all 6541
imp 6542 89
imp 803 721
imp 944 6544
all 6545
all 6546
imp 6547 89
all 6548
imp 6549 89
imp 6543 6550
imp 6539 6551
imp 315 6552
= 1831 5
imp 6554 89
all 6555
imp 6556 89
imp 5788 721
imp 582 6558
all 6559
all 6560
imp 6561 89
all 6562
imp 6563 89
imp 6557 6564
imp 357 6565
imp 315 6566
all 6567
= 1179 592
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 589 6573
imp 6574 89
imp 6575 721
imp 582 6576
all 6577
all 6578
imp 6579 89
all 6580
imp 6581 89
imp 4913 6582
imp 357 6583
imp 315 6584
all 6585
all 6586
spec 734 127 1696
spec 6587 112 6588
spec 6568 17 6589
spec 6553 1 6590
mp 315 6591 1696
mp 6483 6592 1696
= 1733 6484
imp 6594 89
all 6595
imp 6596 89
= 1030 1312
imp 6598 89
all 6599
imp 6600 89
imp 6502 6543
imp 6601 6602
= 1831 17
imp 6604 89
all 6605
imp 6606 89
imp 108 6557
imp 6607 6608
all 6609
+ 127 5
spec 125 127 1696
spec 6610 6611 6612
spec 6603 1 6613
= 6611 6611
spec 6595 5 1696
refl 6611
law 6617
mp 6615 6616 6618
intro 6619
mp 6597 6614 6620
mp 6489 6621 1696
mp 6536 6593 6622
= 1046 1121
imp 6624 89
all 6625
imp 6626 89
+ 1126 435
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
imp 5788 266
imp 1116 6636
all 6637
all 6638
imp 6639 89
imp 6635 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
= 633 5322
imp 6649 89
all 6650
imp 6651 89
* 1 5322
+ 6653 127
= 5 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6652 6659
imp 6660 89
= 127 5424
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 5422 6666
imp 6667 89
= 112 5424
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 5422 6673
imp 6674 89
imp 6668 6675
imp 944 6676
all 6677
all 6678
imp 6679 89
imp 6661 6680
imp 6681 89
imp 6682 89
all 6683
imp 2183 487
imp 315 6685
all 6686
= 8 583
imp 6688 89
all 6689
imp 6690 89
imp 6691 568
imp 315 6692
all 6693
* 844 127
s 6695
= 169 6696
imp 6697 89
all 6698
imp 6699 89
* 1 6696
+ 6701 17
= 5 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6700 6707
imp 6708 89
= 435 592
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 589 6714
imp 6715 89
imp 6716 606
imp 1116 6717
all 6718
all 6719
imp 6720 89
imp 6709 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 350 6726
imp 6694 6727
imp 564 6728
imp 350 439
imp 315 6730
all 6731
= 5 5028
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 5027 6737
imp 6738 89
= 583 763
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 760 6744
imp 6745 89
= 112 763
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 760 6751
imp 6752 89
imp 6746 6753
imp 582 6754
all 6755
all 6756
imp 6757 89
imp 6739 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 434 6763
imp 6732 6764
imp 430 6765
all 6766
spec 622 1 1696
spec 621 5 6768
spec 6767 112 6769
spec 6729 17 6770
mp 311 6771 1696
mp 6687 6772 1696
= 6498 17
imp 6774 89
all 6775
imp 6776 89
= 113 1312
imp 6778 89
all 6779
imp 6780 89
= 128 2811
imp 6782 89
all 6783
imp 6784 89
+ 2811 1
= 6786 5
imp 6787 89
all 6788
imp 6789 89
imp 6790 706
imp 6785 6791
= 1733 17
imp 6793 89
all 6794
imp 6795 89
imp 108 6536
imp 6796 6797
all 6798
spec 125 17 1696
spec 6799 6484 6800
spec 6792 5 6801
+ 17 435
= 6803 6484
spec 6779 435 1696
+ 1 112
= 113 6806
spec 15 17 1696
spec 6807 435 6808
mp 6804 6805 6809
intro 6810
mp 6781 6802 6811
mp 6777 6812 1696
mp 117 6773 6813
= 1727 1635
imp 6815 89
all 6816
imp 6817 89
+ 1640 583
= 17 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6818 6824
imp 6825 89
imp 5811 266
imp 1630 6827
all 6828
all 6829
imp 6830 89
imp 6826 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
spec 6837 1 1696
imp 803 6675
imp 944 6841
all 6842
all 6843
imp 6844 89
imp 6661 6845
imp 6846 89
spec 6643 17 1696
mp 6661 1696 1696
= 435 5712
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 5710 6854
imp 6855 89
= 127 5712
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 5710 6861
imp 6862 89
imp 6856 6863
imp 4909 6864
= 435 763
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 760 6870
imp 6871 89
imp 6746 6872
imp 1630 6873
all 6874
spec 6875 5 1696
spec 6865 1 6876
mp 944 6877 1696
* 369 794
s 6879
= 7 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 5
= 1036 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
imp 6893 6856
imp 4909 6894
imp 5811 6746
imp 1630 6896
all 6897
spec 6898 5 1696
spec 6895 1 6899
mp 944 6900 1696
mp 803 6901 1696
mp 6668 6878 6902
intro 6903
intro 6904
gen 6905
gen 6906
mp 6844 6849 6907
intro 6908
mp 6847 6848 6909
intro 6910
mp 6645 6840 6911
intro 6912
intro 6913
mp 6679 1696 1696
intro 6915
intro 6916
mp 6681 1696 6917
intro 6918
dne 6919
mp 6679 6914 6920
intro 6921
intro 6849
intro 6923
mp 6681 1696 6924
intro 6925
dne 6926
mp 6661 6922 6927
intro 6928
mp 6682 6929 1696
mp 6839 1696 6930
intro 6931
gen 6932
mp 6684 6814 6933
intro 6934
dne 6935
mp 6648 1696 6936
intro 6937
gen 6938
mp 6532 6623 6939
intro 6940
dne 6941
intro 6942
mp 6489 1696 1696
intro 6944
intro 6945
mp 6491 1696 6946
intro 6947
dne 6948
mp 6489 6943 6949
intro 6950
mp 6483 1696 1696
intro 6952
intro 6953
mp 6491 1696 6954
intro 6955
dne 6956
mp 6483 6951 6957
intro 6958
mp 6492 1696 1696
intro 6960
intro 6961
mp 6494 1696 6962
intro 6963
dne 6964
mp 6492 6959 6965
intro 6966
mp 315 1696 1696
intro 6968
intro 6969
mp 6494 1696 6970
intro 6971
dne 6972
mp 315 6967 6973
intro 6974
mp 6495 6975 1696
mp 6526 1696 6976
intro 6977
gen 6978
mp 6497 6513 6979
intro 6980
dne 6981
gen 6982
gen 6983
gen 6984
gen 6985
mp 787 6480 6986
intro 6987
= 169 127
imp 6989 89
all 6990
imp 6991 89
imp 770 6675
imp 6992 6993
all 6994
all 6995
imp 6996 89
all 6997
imp 6998 89
imp 350 6999
all 7000
= 25 17
imp 7002 89
all 7003
imp 7004 89
spec 7000 5 1696
spec 92 5 1696
mp 7005 7006 7007
intro 7008
= 169 632
imp 7010 89
all 7011
imp 7012 89
imp 7013 6993
all 7014
all 7015
imp 7016 89
all 7017
imp 7018 89
imp 494 7019
imp 7000 7020
all 7021
= 2 17
imp 7023 89
all 7024
imp 7025 89
imp 251 722
all 7027
all 7028
imp 7029 89
all 7030
imp 7031 89
imp 7026 7032
ind 7000
= 0 259
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 257 7039
imp 7040 89
imp 5431 7041
imp 251 7042
all 7043
all 7044
spec 7030 0 1696
= 736 0
imp 7047 89
all 7048
imp 7049 89
imp 97 2236
imp 7050 7051
spec 2249 0 2250
spec 7052 5 7053
mp 251 7054 1696
spec 97 5 1696
mp 7026 7055 7056
mp 2231 2232 7057
intro 7058
dne 7059
intro 7060
intro 7061
gen 7062
gen 7063
mp 7045 7046 7064
intro 7065
intro 7066
mp 7033 7034 7067
mp 350 1696 1696
= 169 634
imp 7070 89
all 7071
imp 7072 89
imp 803 606
imp 7073 7074
all 7075
all 7076
imp 7077 89
all 7078
imp 7079 89
imp 5719 89
all 7081
imp 770 89
all 7083
imp 7084 89
= 794 259
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 257 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
all 7095
spec 406 435 1696
spec 7096 127 7097
spec 7085 5 7098
imp 5788 6753
imp 848 7100
all 7101
all 7102
imp 7103 89
all 7104
imp 7105 89
* 632 435
s 7107
= 169 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 17
= 5 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
imp 6872 6753
imp 754 7122
all 7123
all 7124
imp 7125 89
imp 7121 7126
imp 7127 89
imp 7128 89
all 7129
= 302 435
imp 7131 89
all 7132
imp 7133 89
= 59 583
imp 7135 89
all 7136
imp 7137 89
imp 2183 7138
imp 315 7139
all 7140
* 634 583
s 7142
= 169 7143
imp 7144 89
all 7145
imp 7146 89
* 1 7143
+ 7148 17
= 5 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7147 7154
imp 7155 89
= 583 796
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 793 7161
imp 7162 89
= 112 796
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 793 7168
imp 7169 89
imp 7163 7170
imp 944 7171
all 7172
all 7173
imp 7174 89
imp 7156 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 2183 7180
imp 7141 7181
imp 7134 7182
= 302 583
imp 7184 89
all 7185
imp 7186 89
= 59 590
imp 7188 89
all 7189
imp 7190 89
imp 350 7191
imp 315 7192
all 7193
= 5 6307
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 6306 7199
imp 7200 89
= 590 5781
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 5779 7206
imp 7207 89
= 112 5781
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 5779 7213
imp 7214 89
imp 7208 7215
imp 582 7216
all 7217
all 7218
imp 7219 89
imp 7201 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 6691 7225
imp 7194 7226
imp 7187 7227
all 7228
= 761 592
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 589 7234
imp 7235 89
imp 7236 606
imp 582 7237
all 7238
all 7239
imp 7240 89
imp 578 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 350 7246
imp 571 7247
imp 564 7248
all 7249
all 7250
spec 622 5 1696
spec 7251 112 7252
spec 7229 17 7253
spec 7183 1 7254
mp 430 7255 1696
= 8 590
imp 7257 89
all 7258
imp 7259 89
imp 7260 7138
imp 315 7261
spec 7262 1 1696
mp 315 7263 1696
= 128 583
imp 7265 89
all 7266
imp 7267 89
= 25 435
imp 7269 89
all 7270
imp 7271 89
imp 6536 108
imp 7272 7273
spec 125 1 1696
spec 124 112 7275
spec 7274 435 7276
mp 434 7277 1696
mp 7268 7278 1696
mp 6691 7264 7279
intro 7280
intro 7281
gen 7282
mp 442 7256 7283
= 1831 127
imp 7285 89
all 7286
imp 7287 89
imp 4913 108
imp 5928 7289
spec 124 583 7275
spec 7290 112 7291
* 632 590
s 7293
= 7 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 5
= 761 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
= 8 761
imp 7308 89
all 7309
imp 7310 89
imp 7307 7311
= 8 794
imp 7313 89
all 7314
imp 7315 89
imp 803 7316
all 7317
= 8 1036
imp 7319 89
all 7320
imp 7321 89
imp 6295 7322
all 7323
all 7324
spec 627 583 1696
spec 7325 435 7326
spec 7318 17 7327
spec 7312 1 7328
mp 5719 7329 1696
mp 7260 7292 7330
mp 7288 7331 1696
mp 434 7284 7332
imp 5811 7170
imp 4337 7334
all 7335
all 7336
imp 7337 89
all 7338
imp 7339 89
spec 7338 1 1696
= 5 435
imp 7342 89
= 736 590
imp 7344 89
all 7345
imp 7346 89
= 583 6408
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 6407 7352
imp 7353 89
= 127 6408
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 6407 7359
imp 7360 89
imp 7354 7361
imp 7347 7362
= 435 5781
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 5779 7368
imp 7369 89
imp 7208 7370
imp 1116 7371
all 7372
spec 7373 5 1696
spec 7363 1 7374
mp 754 7375 1696
* 369 1036
s 7377
= 7 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 5
= 1179 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
imp 7391 7354
imp 7347 7392
imp 5835 7208
imp 1116 7394
all 7395
spec 7396 5 1696
spec 7393 1 7397
mp 754 7398 1696
mp 5788 7399 1696
mp 6872 7376 7400
intro 7401
spec 5931 435 5932
spec 5938 435 5939
mp 848 7404 1696
mp 3785 7403 7405
mp 7343 7406 1696
mp 754 7402 7407
mp 6753 1696 7408
intro 7409
* 6 761
s 7411
= 169 7412
imp 7413 89
all 7414
imp 7415 89
* 1 7412
+ 7417 17
= 127 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
subst 2271 5 435 1696 2355
* 844 794
s 7427
= 7 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 5
= 1036 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
* 1022 761
s 7442
= 7 7443
imp 7444 89
all 7445
imp 7446 89
* 1 7443
+ 7448 5
= 127 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7447 7454
imp 7455 89
= 633 7428
imp 7457 89
all 7458
imp 7459 89
+ 7433 127
= 1036 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7460 7466
imp 7467 89
* 1022 1036
s 7469
= 1046 7470
imp 7471 89
all 7472
imp 7473 89
* 1 7470
+ 7475 435
= 1179 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
= 7 7470
imp 7484 89
all 7485
imp 7486 89
+ 7475 5
= 1179 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 2700
imp 7483 7496
* 1222 1179
s 7498
= 169 7499
imp 7500 89
all 7501
imp 7502 89
* 1 7499
+ 7504 17
= 1084 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 7503 7510
imp 7511 89
= 7 7499
imp 7513 89
all 7514
imp 7515 89
+ 7504 5
= 1084 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
imp 7524 104
imp 7512 7525
all 7526
* 369 1084
s 7528
= 169 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 17
= 1047 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
= 7 7529
imp 7543 89
all 7544
imp 7545 89
+ 7534 5
= 1047 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
imp 7554 104
imp 7542 7555
all 7556
all 7557
= 1076 533
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 531 7563
imp 7564 89
= 1076 688
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 687 7570
imp 7571 89
imp 7572 104
imp 7565 7573
all 7574
all 7575
all 7576
spec 701 794 1696
spec 7577 761 7578
spec 7558 435 7579
spec 7527 112 7580
spec 7497 1 7581
mp 7468 7582 1696
mp 7441 7583 1696
subst 7456 112 1 7584 1696
intro 7585
* 6 1036
s 7587
= 169 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 17
= 1179 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
subst 3982 435 5 7426 4043
subst 7601 5 435 7602 1696
mp 7441 7586 7603
subst 7425 435 5 7426 7604
mp 6753 1696 7605
intro 7606
mp 7343 7410 7607
intro 7608
dne 7609
intro 7610
intro 7611
gen 7612
gen 7613
mp 7103 7341 7614
intro 7615
intro 7616
mp 7125 1696 1696
intro 7618
intro 7619
mp 7127 1696 7620
intro 7621
dne 7622
mp 7125 7617 7623
intro 7624
mp 7121 1696 1696
intro 7626
intro 7627
mp 7127 1696 7628
intro 7629
dne 7630
mp 7121 7625 7631
intro 7632
mp 7128 7633 1696
mp 7340 1696 7634
intro 7635
gen 7636
mp 7130 7333 7637
intro 7638
dne 7639
mp 7106 1696 7640
intro 7641
gen 7642
mp 7082 7099 7643
intro 7644
dne 7645
mp 7080 1696 7646
intro 7647
gen 7648
mp 6998 7069 7649
intro 7650
dne 7651
intro 7652
= 25 168
imp 7654 89
all 7655
imp 7656 89
imp 186 108
imp 7657 7658
spec 124 193 7275
spec 7659 17 7660
spec 102 1 1696
mp 102 7661 7662
mp 494 7663 1696
mp 350 7653 7664
intro 7665
intro 7666
gen 7667
mp 7022 7068 7668
mp 7001 7009 7669
intro 7670
intro 7671
intro 7672
gen 7673
gen 7674
gen 7675
gen 7676
mp 735 6988 7677
intro 7678
+ 541 5
= 7680 435
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 687 7685
imp 7686 89
+ 541 17
= 7688 435
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 531 7693
imp 7694 89
= 736 7108
imp 7696 89
all 7697
imp 7698 89
* 7108 1
+ 7700 112
= 7701 583
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
= 7 7108
imp 7709 89
all 7710
imp 7711 89
+ 7700 5
= 7713 583
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7712 7718
imp 7719 89
imp 7720 1698
imp 7708 7721
* 7143 1
+ 7723 17
= 7724 590
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7147 7729
imp 7730 89
= 7 7143
imp 7732 89
all 7733
imp 7734 89
+ 7723 5
= 7736 590
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 104
imp 7731 7744
all 7745
= 658 761
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 657 7751
imp 7752 89
= 375 761
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 373 7758
imp 7759 89
imp 7760 104
imp 7753 7761
all 7762
all 7763
spec 677 127 1696
spec 7764 252 7765
spec 7746 5 7766
spec 7722 1 7767
+ 7113 5
= 583 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7712 7774
imp 7775 89
imp 7776 7720
* 585 1
+ 7778 5
= 7779 590
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 589 7784
imp 7785 89
imp 599 7786
all 7787
= 761 259
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 257 7793
imp 7794 89
= 389 761
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 257 7800
imp 7801 89
imp 7795 7802
all 7803
all 7804
spec 682 127 1696
spec 7805 112 7806
spec 7788 17 7807
spec 7777 5 7808
mp 540 7809 1696
mp 7695 7768 7810
spec 7777 1 7808
mp 695 7812 1696
mp 7687 7811 7813
intro 7814
intro 7815
gen 7816
gen 7817
gen 7818
gen 7819
gen 7820
mp 702 7679 7821
intro 7822
mp 257 1696 1696
intro 7824
intro 7825
mp 265 1696 7826
intro 7827
dne 7828
mp 257 1696 7829
mp 263 1696 1696
intro 7831
intro 7832
mp 265 1696 7833
intro 7834
dne 7835
spec 7690 1 1696
* 499 5
+ 7838 17
= 7839 1
subst 4047 127 259 1696 4210
= 7839 42
= 541 532
spec 66 253 1696
spec 7843 1 7844
refl 389
law 7846
subst 7842 388 258 7845 7847
subst 7840 259 127 7841 7848
mp 390 7837 7849
intro 7850
mp 7692 1696 7851
intro 7852
gen 7853
mp 262 7836 7854
intro 7855
dne 7856
mp 393 7830 7857
intro 7858
intro 7859
gen 7860
gen 7861
gen 7862
gen 7863
mp 683 7823 7864
intro 7865
imp 644 89
all 7867
+ 639 17
= 640 7869
= 4185 6806
imp 7871 2608
spec 4194 17 4195
spec 7872 639 7873
+ 4643 127
= 7875 1
+ 4631 112
+ 4643 112
= 7877 7878
imp 350 1698
imp 121 7880
spec 214 5 1696
spec 7881 1 7882
= 736 634
imp 7884 89
all 7885
imp 7886 89
= 633 844
imp 7888 89
all 7889
imp 7890 89
+ 948 112
= 7892 583
+ 4631 127
= 7894 583
imp 7895 204
imp 7893 7896
imp 7891 7897
= 1046 1022
imp 7899 89
all 7900
imp 7901 89
+ 1120 127
= 7903 590
* 844 1
+ 7905 435
= 7906 590
imp 7907 204
imp 7904 7908
imp 7902 7909
all 7910
= 1727 1222
imp 7912 89
all 7913
imp 7914 89
+ 1634 435
= 7916 761
* 1022 1
+ 7918 17
= 7919 761
imp 7920 204
imp 7917 7921
imp 7915 7922
all 7923
all 7924
= 633 1187
imp 7926 89
all 7927
imp 7928 89
+ 1223 112
= 7930 794
* 1222 1
+ 7932 17
= 7933 794
imp 7934 204
imp 7931 7935
imp 7929 7936
all 7937
all 7938
all 7939
= 640 1036
= 643 1036
imp 7942 204
imp 7941 7943
imp 638 7944
all 7945
all 7946
all 7947
all 7948
spec 652 435 1696
spec 7949 127 7950
spec 7940 17 7951
spec 7925 112 7952
spec 7911 1 7953
spec 7898 5 7954
mp 7887 7955 1696
mp 644 7956 1696
mp 641 7957 1696
mp 108 7883 7958
= 1046 844
imp 7960 89
all 7961
imp 7962 89
= 7875 583
= 7877 583
imp 7965 350
imp 7964 7966
imp 7963 7967
= 1727 1022
imp 7969 89
all 7970
imp 7971 89
+ 1120 435
= 7973 590
+ 7905 127
= 7975 590
imp 7976 204
imp 7974 7977
imp 7972 7978
all 7979
= 1023 1222
imp 7981 89
all 7982
imp 7983 89
+ 1634 583
= 7985 761
imp 7986 7921
imp 7984 7987
all 7988
all 7989
spec 7940 112 7951
spec 7990 17 7991
spec 7980 5 7992
spec 7968 1 7993
mp 638 7994 1696
mp 641 7995 1696
mp 644 7996 1696
mp 204 7959 7997
subst 2271 5 1 7998 2355
subst 2359 1 5 7999 2511
refl 7869
law 8001
subst 7879 5 1 8000 8002
= 1 7892
refl 643
law 8005
subst 8004 643 435 1696 8006
subst 4031 643 7869 8003 8007
subst 7876 435 7869 8008 1696
mp 7870 7874 8009
mp 2607 1696 8010
intro 8011
gen 8012
mp 7868 1696 8013
intro 8014
dne 8015
mp 37 1696 8016
intro 8017
gen 8018
mp 661 1696 8019
intro 8020
dne 8021
intro 8022
mp 669 1696 1696
intro 8024
intro 8025
mp 671 1696 8026
intro 8027
dne 8028
mp 669 8023 8029
intro 8030
mp 373 1696 1696
intro 8032
intro 8033
mp 671 1696 8034
intro 8035
dne 8036
mp 373 8031 8037
intro 8038
mp 672 8039 1696
intro 8040
mp 662 1696 1696
intro 8042
intro 8043
mp 664 1696 8044
intro 8045
dne 8046
mp 662 8041 8047
intro 8048
mp 657 1696 1696
intro 8050
intro 8051
mp 664 1696 8052
intro 8053
dne 8054
mp 657 8049 8055
intro 8056
mp 665 8057 1696
intro 8058
intro 8059
gen 8060
gen 8061
gen 8062
gen 8063
mp 678 7866 8064
intro 8065
s 7875
+ 8067 1
= 8068 7875
imp 8069 89
all 8070
imp 8071 89
spec 181 640 1696
+ 7892 1
= 8074 7875
imp 8075 89
all 8076
imp 8077 89
= 8068 7892
imp 8079 89
all 8080
imp 8081 89
+ 5073 435
s 8083
+ 8084 1
* 844 17
+ 8086 127
= 8085 8087
imp 8088 89
all 8089
imp 8090 89
+ 8087 1
= 8092 5
imp 8093 89
all 8094
imp 8095 89
= 8085 5
imp 8097 89
all 8098
imp 8099 89
imp 8096 8100
imp 8091 8101
* 1022 127
+ 8103 583
s 8104
+ 8105 1
= 8106 17
imp 8107 89
all 8108
imp 8109 89
= 8106 5
imp 8111 89
all 8112
imp 8113 89
imp 108 8114
imp 8110 8115
all 8116
s 640
spec 125 8118 1696
spec 8117 643 8119
spec 8102 640 8120
+ 4643 634
+ 8122 1
= 8123 7892
imp 8124 89
all 8125
imp 8126 89
= 8068 8122
imp 8128 89
all 8129
imp 8130 89
+ 5073 844
= 8085 8132
imp 8133 89
all 8134
imp 8135 89
+ 8132 1
= 8137 5
imp 8138 89
all 8139
imp 8140 89
imp 8141 8100
imp 8136 8142
+ 639 632
spec 8117 8144 8119
spec 8143 643 8145
+ 4643 632
+ 8147 1
= 8148 8122
imp 8149 89
all 8150
imp 8151 89
= 8068 8147
imp 8153 89
all 8154
imp 8155 89
+ 5073 634
= 8085 8157
imp 8158 89
all 8159
imp 8160 89
+ 8157 1
= 8162 5
imp 8163 89
all 8164
imp 8165 89
imp 8166 8100
imp 8161 8167
+ 639 369
spec 8117 8169 8119
spec 8168 8144 8170
= 8118 8169
= 8067 1
imp 8173 8100
spec 110 8118 1696
spec 8174 8169 8175
= 1 8147
addS 639 112
law 8178
refl 8169
law 8180
subst 8177 8169 8118 8179 8181
mp 8172 8176 8182
mp 8156 8171 8183
+ 4643 1
= 8185 4643
imp 8186 89
all 8187
imp 8188 89
+ 5073 1
= 8190 5073
imp 8191 89
all 8192
imp 8193 89
+ 5073 5
= 8162 8195
imp 8196 89
all 8197
imp 8198 89
imp 2178 8199
imp 8194 8200
+ 8103 1
= 8202 8103
imp 8203 89
all 8204
imp 8205 89
+ 8103 17
+ 8207 1
+ 8103 5
= 8208 8209
imp 8210 89
all 8211
imp 8212 89
imp 108 8213
imp 8206 8214
all 8215
+ 6110 1
= 8217 112
imp 8218 89
all 8219
imp 8220 89
+ 6110 17
+ 8222 1
= 8223 135
imp 8224 89
all 8225
imp 8226 89
imp 108 8227
imp 8221 8228
all 8229
all 8230
spec 144 639 1696
spec 8231 639 8232
spec 8216 369 8233
spec 8201 632 8234
spec 92 639 1696
mp 8189 8235 8236
mp 638 8237 1696
mp 8152 8184 8238
mp 8131 8146 8239
+ 948 1
= 8241 7892
imp 8242 89
all 8243
imp 8244 89
= 8123 948
imp 8246 89
all 8247
imp 8248 89
= 8137 8086
imp 8250 89
all 8251
imp 8252 89
+ 8086 1
= 8254 5
imp 8255 89
all 8256
imp 8257 89
imp 8258 8141
imp 8253 8259
+ 8103 1022
+ 8261 1
= 8262 17
imp 8263 89
all 8264
imp 8265 89
= 8262 5
imp 8267 89
all 8268
imp 8269 89
imp 108 8270
imp 8266 8271
all 8272
spec 125 8144 1696
spec 8273 642 8274
spec 8260 643 8275
* 634 168
+ 8277 1
= 8278 948
imp 8279 89
all 8280
imp 8281 89
= 8123 8277
imp 8283 89
all 8284
imp 8285 89
* 844 369
= 8137 8287
imp 8288 89
all 8289
imp 8290 89
+ 8287 1
= 8292 5
imp 8293 89
all 8294
imp 8295 89
imp 8296 8141
imp 8291 8297
* 632 6
spec 8273 8299 8274
spec 8298 642 8300
= 8144 8299
= 8122 1
imp 8303 8141
spec 110 8144 1696
spec 8304 8299 8305
= 1 8277
mulS 632 5
law 8308
refl 8299
law 8310
subst 8307 8299 8144 8309 8311
mp 8302 8306 8312
mp 8286 8301 8313
= 8292 1120
imp 8315 89
all 8316
imp 8317 89
imp 2236 8318
imp 5072 8319
= 1023 1022
imp 8321 89
all 8322
imp 8323 89
* 1022 17
+ 8325 1
= 8326 1634
imp 8327 89
all 8328
imp 8329 89
imp 108 8330
imp 8324 8331
all 8332
= 1825 112
imp 8334 89
all 8335
imp 8336 89
* 1222 17
+ 8338 1
= 8339 148
imp 8340 89
all 8341
imp 8342 89
imp 108 8343
imp 8337 8344
all 8345
all 8346
spec 157 632 1696
spec 8347 632 8348
spec 8333 6 8349
spec 8320 1 8350
mp 5068 8351 5107
mp 186 8352 1696
mp 8282 8314 8353
mp 8249 8276 8354
= 643 643
spec 8243 17 1696
mp 8356 8357 8006
intro 8358
mp 8245 8355 8359
mp 8127 8240 8360
mp 8082 8121 8361
= 643 640
= 7892 1
imp 8364 8096
spec 110 643 1696
spec 8365 640 8366
= 1 7875
refl 640
law 8369
subst 8368 640 435 1696 8370
subst 8364 435 640 8371 1696
mp 8363 8367 8372
mp 8078 8362 8373
mp 8072 8073 8374
intro 8375
mp 186 8376 4438
intro 8377
dne 8378
intro 8379
intro 8380
intro 8381
gen 8382
gen 8383
gen 8384
gen 8385
gen 8386
gen 8387
mp 653 8066 8388
intro 8389
imp 2359 89
spec 210 1 1696
spec 209 5 8392
imp 358 350
spec 206 5 1696
spec 8394 1 8395
mp 200 8396 1696
mp 204 8393 8397
imp 1698 121
spec 110 5 1696
spec 8399 1 8400
subst 2359 1 5 1696 2511
mp 104 8401 8402
mp 108 1696 8403
intro 8404
mp 8391 8398 8405
intro 8406
gen 8407
gen 8408
mp 631 8390 8409
intro 8410
+ 5 258
= 8412 127
spec 7270 258 1696
* 5 499
+ 17 8415
= 8416 1
= 25 42
spec 15 5 1696
spec 8418 258 8419
subst 8417 259 127 7841 8420
mp 8413 8414 8421
intro 8422
mp 7272 1696 8423
intro 8424
gen 8425
mp 262 7836 8426
intro 8427
dne 8428
intro 8429
gen 8430
gen 8431
gen 8432
gen 8433
mp 628 8411 8434
intro 8435
= 7 127
imp 8437 89
all 8438
imp 8439 89
* 6 435
s 8441
* 8442 1
* 7108 17
s 8444
= 8443 8445
imp 8446 89
all 8447
imp 8448 89
imp 8440 8449
all 8450
imp 8451 89
all 8452
imp 204 439
imp 315 8454
all 8455
* 6 583
s 8457
* 8458 1
* 5706 17
s 8460
= 8459 8461
imp 8462 89
all 8463
imp 8464 89
imp 494 8465
all 8466
imp 8467 89
all 8468
imp 8469 89
imp 8456 8470
imp 430 8471
spec 513 17 1696
spec 8472 5 8473
mp 564 8474 1696
mp 571 8475 1696
+ 7113 112
= 5 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 7699 8482
imp 8483 89
imp 770 6753
imp 754 8485
all 8486
all 8487
imp 8488 89
imp 8484 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
s 7838
* 498 435
+ 8496 17
* 8495 8497
+ 435 8498
= 8499 533
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 531 8504
imp 8505 89
* 7143 112
s 8507
* 7142 590
+ 8509 127
* 8508 8510
+ 590 8511
= 8512 592
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 589 8517
imp 8518 89
imp 599 8519
imp 582 8520
all 8521
all 8522
imp 8523 89
imp 8506 8524
imp 8525 89
s 388
* 252 127
+ 8528 5
* 8527 8529
+ 127 8530
spec 8492 8531 1696
= 25 498
imp 8533 89
all 8534
imp 8535 89
imp 121 5937
spec 175 5 1696
spec 8537 252 8538
= 128 498
imp 8540 89
all 8541
imp 8542 89
= 25 127
imp 8544 89
all 8545
imp 8546 89
= 113 435
imp 8548 89
all 8549
imp 8550 89
imp 6536 121
imp 8551 8552
= 128 17
imp 8554 89
all 8555
imp 8556 89
imp 108 706
imp 8557 8558
all 8559
spec 125 5 1696
spec 8560 112 8561
spec 8553 252 8562
mp 8547 8563 1696
+ 5605 1
= 8565 498
imp 8566 89
all 8567
imp 8568 89
= 128 5605
imp 8570 89
all 8571
imp 8572 89
* 51 435
= 1733 8574
imp 8575 89
all 8576
imp 8577 89
+ 8574 1
= 8579 5
imp 8580 89
all 8581
imp 8582 89
imp 8583 6536
imp 8578 8584
= 1030 17
imp 8586 89
all 8587
imp 8588 89
imp 108 6543
imp 8589 8590
all 8591
spec 125 112 1696
spec 8592 5201 8593
spec 8585 252 8594
= 112 5201
imp 2700 6536
spec 110 112 1696
spec 8597 5201 8598
= 1 5605
spec 56 112 1696
refl 5201
law 8602
subst 8600 5201 112 8601 8603
mp 8596 8599 8604
mp 8573 8595 8605
= 128 127
imp 8607 89
all 8608
imp 8609 89
= 8579 639
imp 8611 89
all 8612
imp 8613 89
imp 6536 8614
imp 4388 8615
= 302 634
imp 8617 89
all 8618
imp 8619 89
+ 4805 1
= 8621 948
imp 8622 89
all 8623
imp 8624 89
imp 108 8625
imp 8620 8626
all 8627
= 8621 148
imp 8629 89
all 8630
imp 8631 89
imp 108 8632
imp 564 8633
all 8634
all 8635
spec 157 51 1696
spec 8636 168 8637
spec 8628 112 8638
spec 8616 112 8639
mp 4384 8640 4397
spec 92 112 1696
mp 8610 8641 8642
mp 8569 8606 8643
mp 8543 8564 8644
mp 8536 8539 8645
mp 531 1696 8646
* 1 8529
+ 8648 127
* 8649 253
+ 8650 5
= 8531 8651
spec 8501 8649 1696
s 541
* 8654 8497
+ 435 8655
* 1 8497
+ 8657 435
* 8658 499
+ 8659 17
= 8656 8660
s 7700
* 7107 583
+ 8663 5
* 8662 8664
+ 583 8665
* 1 8664
+ 8667 583
* 8668 7108
+ 8669 5
= 8666 8670
all 8671
s 7723
* 7142 17
+ 8674 5
* 8673 8675
+ 17 8676
* 1 8675
+ 8678 17
* 8679 7143
+ 8680 5
= 8677 8681
all 8682
all 8683
spec 526 252 1696
spec 8684 127 8685
spec 8672 5 8686
spec 8661 1 8687
mp 8652 8653 8688
intro 8689
mp 8503 8647 8690
intro 8691
mp 8506 1696 8692
= 7778 8511
imp 8694 89
all 8695
imp 8696 89
* 6270 1
= 8698 5
imp 8699 89
all 8700
imp 8701 89
+ 761 5
= 8703 6307
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 6306 8708
imp 8709 89
imp 8702 8710
imp 6314 8711
+ 8663 112
* 8445 8713
= 169 6316
imp 8715 89
all 8716
imp 8717 89
+ 6321 17
= 794 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
* 6316 1
= 8727 5
imp 8728 89
all 8729
imp 8730 89
+ 794 5
= 8732 8719
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8718 8737
imp 8738 89
imp 8731 8739
imp 8726 8740
all 8741
= 169 6880
imp 8743 89
all 8744
imp 8745 89
+ 6885 17
= 1036 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8746 8752
imp 8753 89
* 6880 1
= 8755 5
imp 8756 89
all 8757
imp 8758 89
+ 1036 5
= 8760 8747
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8746 8765
imp 8766 89
imp 8759 8767
imp 8754 8768
all 8769
all 8770
= 1179 533
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 531 8776
imp 8777 89
+ 1179 5
= 8779 533
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 531 8784
imp 8785 89
imp 545 8786
imp 8778 8787
all 8788
all 8789
all 8790
spec 559 583 1696
spec 8791 435 8792
spec 8771 5 8793
spec 8742 1 8794
spec 8712 8714 8795
mp 599 8796 1696
= 7778 8508
imp 8798 89
all 8799
imp 8800 89
* 844 590
s 8802
* 8803 127
s 8804
= 8698 8805
imp 8806 89
all 8807
imp 8808 89
* 8805 5
= 8698 8810
imp 8811 89
all 8812
imp 8813 89
imp 8809 8814
= 8727 17
imp 8816 89
all 8817
imp 8818 89
= 8727 69
imp 8820 89
all 8821
imp 8822 89
imp 8819 8823
all 8824
spec 335 8442 1696
spec 8825 8445 8826
spec 8815 8713 8827
= 7 583
imp 8829 89
all 8830
imp 8831 89
* 6 590
s 8833
* 8834 1
= 8835 8805
imp 8836 89
all 8837
imp 8838 89
imp 8832 8839
spec 8840 5 1696
mp 582 8841 1696
mp 8801 8828 8842
mp 8697 8797 8843
intro 8844
intro 8845
gen 8846
gen 8847
mp 8523 8693 8848
intro 8849
mp 8526 8532 8850
intro 8851
mp 8494 1696 8852
intro 8853
gen 8854
mp 8453 8476 8855
intro 8856
dne 8857
intro 8858
intro 8859
intro 8860
gen 8861
gen 8862
gen 8863
gen 8864
mp 623 8436 8865
intro 8866
mp 531 1696 1696
intro 8868
intro 8869
mp 539 1696 8870
intro 8871
dne 8872
mp 531 1696 8873
mp 537 1696 1696
intro 8875
intro 8876
mp 539 1696 8877
intro 8878
dne 8879
+ 583 17
= 8881 8477
imp 8882 89
all 8883
imp 8884 89
= 7700 17
imp 8886 89
all 8887
+ 7148 127
= 1505 8889
imp 8890 89
all 8891
imp 8892 89
* 8 7108
+ 8894 112
= 8881 8895
spec 8891 8 1696
* 18 7143
+ 8898 127
= 6806 8899
* 5 7108
+ 8901 112
subst 3868 583 8902 1696 3977
* 17 7143
+ 8904 127
+ 8905 1
= 8906 8899
* 7143 5
= 1 8908
refl 7700
law 8910
subst 8909 7700 17 1696 8911
subst 4645 17 7700 8912 4653
+ 8905 8908
= 8914 1
* 127 435
* 1 8916
* 5 8916
+ 2726 112
+ 8918 8919
+ 5 8920
+ 3979 8921
+ 8917 8922
+ 1 8923
= 1 8899
= 8899 1
+ 8918 2726
+ 5 8927
+ 3979 8928
+ 8917 8929
+ 1 8930
+ 8931 112
* 435 583
* 5 8933
* 17 8933
+ 8935 2728
+ 17 8936
+ 3700 8937
+ 8934 8938
+ 5 8939
+ 8940 127
= 8941 1
+ 8930 112
+ 1 8943
+ 8939 127
+ 5 8945
= 8946 8
= 8945 1
+ 8929 112
+ 8917 8949
+ 8938 127
+ 8934 8951
+ 8934 1
= 8952 8953
= 8951 1
+ 8928 112
+ 3979 8956
+ 8937 127
+ 3700 8958
+ 3700 1
= 8959 8960
= 8958 1
+ 8927 112
+ 5 8963
+ 8936 127
+ 17 8965
= 8966 25
+ 8936 1
+ 2728 1
+ 8935 8969
= 8968 8970
* 583 590
* 112 8972
+ 8973 5
+ 8974 1
+ 8973 8
= 8975 8976
all 8977
spec 23 8918 1696
spec 8978 2726 8979
spec 8971 112 8980
refl 8964
law 8982
subst 8967 8963 8920 8981 8983
+ 8937 1
+ 17 8968
= 8985 8986
+ 112 8
= 159 8988
all 8989
spec 23 5 1696
spec 8990 8927 8991
spec 8987 112 8992
subst 8962 8964 8921 8984 8993
refl 8957
law 8995
subst 8961 8956 8921 8994 8996
+ 8938 1
+ 3700 8985
= 8998 8999
+ 3702 5
+ 9001 1
+ 3702 8
= 9002 9003
all 9004
spec 23 3979 1696
spec 9005 8928 9006
spec 9000 112 9007
subst 8955 8957 8922 8997 9008
refl 8950
law 9010
subst 8954 8949 8922 9009 9011
+ 8939 1
+ 8934 8998
= 9013 9014
* 17 8972
+ 9016 5
+ 9017 1
+ 9016 8
= 9018 9019
all 9020
spec 23 8917 1696
spec 9021 8929 9022
spec 9015 112 9023
subst 8948 8950 8923 9012 9024
refl 8944
law 9026
subst 8947 8943 8923 9025 9027
+ 8940 1
+ 5 9013
= 9029 9030
spec 23 1 1696
spec 22 8930 9032
spec 9031 112 9033
subst 8942 8944 8924 9028 9034
= 8899 4185
= 8898 1
+ 8916 435
+ 51 9038
* 13 9039
+ 5 17
+ 8933 583
+ 51 9042
* 9041 9043
= 9044 1
+ 8917 3979
+ 1 9046
+ 9047 8928
+ 8934 3700
+ 5 9049
+ 9050 8937
= 9051 1
+ 9046 8928
+ 1 9053
+ 9049 8937
+ 5 9055
= 9056 8
+ 9049 1
+ 8934 8960
= 9058 9059
spec 9021 3979 9022
spec 9060 8928 9061
refl 9054
law 9063
subst 9057 9053 8930 9062 9064
+ 9050 1
+ 5 9058
= 9066 9067
spec 22 9046 9032
spec 9068 8928 9069
subst 9052 9054 8931 9065 9070
* 1 9039
* 5 9039
+ 9072 9073
* 5 9043
* 17 9043
+ 9075 9076
= 9077 1
+ 9047 9073
+ 9050 9076
= 9080 9066
= 9076 1
* 5 51
* 5 9038
+ 9083 9084
* 17 51
* 17 9042
+ 9086 9087
= 9088 1
+ 5 9084
+ 17 9087
= 9091 25
+ 8933 1
* 17 9093
+ 8935 70
= 9094 9095
* 112 8
+ 148 324
= 9097 9098
all 9099
spec 74 5 1696
spec 9100 8916 9101
spec 9096 435 9102
refl 9090
law 9104
subst 9092 9084 8927 9103 9105
+ 1 9087
= 9088 9107
spec 53 5 1696
refl 9085
law 9110
subst 9108 9083 5 9109 9111
subst 9089 9090 8928 9106 9112
* 17 302
+ 9086 70
= 9114 9115
spec 9100 51 9101
spec 9116 9038 9117
subst 9082 9085 8928 9113 9118
refl 9079
law 9120
subst 9081 9073 8928 9119 9121
+ 1 9076
= 9077 9123
= 9075 1
* 1 9038
+ 52 9126
* 5 9042
+ 9083 9128
= 9129 1
+ 1 9126
+ 5 9128
= 9132 8
* 5 9093
+ 8934 59
= 9134 9135
spec 74 1 1696
spec 73 8916 9137
spec 9136 435 9138
refl 9131
law 9140
subst 9133 9126 9046 9139 9141
+ 1 9128
= 9129 9143
spec 53 1 1696
refl 9127
law 9146
subst 9144 52 1 9145 9147
subst 9130 9131 9047 9142 9148
* 5 302
+ 9083 59
= 9150 9151
spec 73 51 9137
spec 9152 9038 9153
subst 9125 9127 9047 9149 9154
refl 9074
law 9156
subst 9124 9072 9047 9155 9157
subst 9078 9079 9048 9122 9158
* 9041 1
+ 59 70
= 9160 9161
spec 80 1 1696
spec 79 5 9163
spec 9162 9039 9164
subst 9045 9074 9048 9159 9165
subst 9045 9048 8931 9071 9166
* 13 7108
* 9041 7143
= 9169 9160
= 7143 1
+ 9038 51
+ 9042 51
= 9173 1
+ 51 435
+ 8916 9175
+ 8933 302
+ 51 9093
= 9177 9178
+ 8972 8
+ 8972 1
+ 5 9181
= 9180 9182
all 9183
spec 34 8916 1696
spec 9184 51 9185
spec 9179 435 9186
+ 435 51
+ 8916 9188
+ 583 51
+ 8933 9190
= 9191 9093
+ 1 583
= 1030 9193
spec 15 435 1696
spec 9194 51 9195
refl 9189
law 9197
subst 9192 9188 9175 9196 9198
+ 9042 1
+ 8933 1030
= 9200 9201
+ 8972 5
+ 9203 1
= 9204 9180
all 9205
spec 23 8916 1696
spec 9206 435 9207
spec 9202 51 9208
subst 9174 9189 9176 9199 9209
subst 9174 9176 9039 9187 9210
s 9038
= 1 9173
+ 9038 0
s 9214
+ 9042 0
s 9216
= 9217 193
add0 9038
law 9219
refl 9215
law 9221
subst 9218 9214 9038 9220 9222
addS 9038 0
law 9224
subst 9174 9215 9212 9223 9225
refl 9172
law 9227
subst 9213 9172 9212 9226 9228
= 7143 193
= 7142 1
+ 51 127
* 9232 435
* 9175 583
= 9234 1
+ 435 8916
spec 9194 8916 9195
+ 8574 8916
* 51 583
+ 9239 8933
+ 1 8933
= 9240 9241
spec 56 435 1696
refl 9238
law 9244
subst 9242 8574 435 9243 9245
* 9175 1
* 435 1
+ 55 9248
= 9247 9249
+ 51 5
* 9251 1
+ 55 59
= 9252 9253
all 9254
spec 80 51 1696
spec 9255 127 9256
spec 9250 435 9257
subst 9235 9238 9236 9246 9258
subst 9235 9236 9038 9237 9259
= 7142 2719
= 634 1
+ 127 51
= 1733 4190
spec 15 127 1696
spec 9264 51 9265
= 1 9188
= 9188 1
+ 127 0
s 9269
+ 435 0
s 9271
= 9272 193
add0 127
law 9274
refl 9270
law 9276
subst 9273 9269 127 9275 9277
addS 127 0
law 9279
subst 9268 9270 632 9278 9280
refl 9263
law 9282
subst 9267 9263 632 9281 9283
subst 9262 9263 9232 9266 9284
refl 7107
law 9286
subst 9261 632 9232 9285 9287
subst 9231 9233 9038 9260 9288
refl 7108
law 9290
subst 9230 7107 9038 9289 9291
subst 9171 9212 9172 9229 9292
subst 9171 9172 9039 9211 9293
refl 9168
law 9295
subst 9170 7108 9039 9294 9296
= 8898 7148
spec 8418 1 8419
refl 8894
law 9300
subst 9298 8 13 9299 9301
subst 9037 9168 9040 9297 9302
subst 9037 9040 8931 9167 9303
refl 8895
law 9305
subst 9036 8894 8931 9304 9306
subst 8926 8932 8924 9035 9307
subst 8925 8895 8924 9308 9306
+ 8921 9047
+ 2728 127
+ 8935 9311
+ 17 9312
+ 9313 9050
= 9314 1
+ 3979 8920
+ 8917 9316
+ 1 9317
+ 5 9318
+ 3700 9312
+ 8934 9320
+ 5 9321
+ 17 9322
= 9323 1
+ 5 9317
+ 1 9325
+ 17 9321
+ 5 9327
= 9328 8
= 9327 1
+ 5 9316
+ 8917 9331
+ 17 9320
+ 8934 9333
= 9334 8953
+ 17 8960
+ 3700 25
= 9336 9337
+ 5 113
= 8988 9339
all 9340
spec 34 5 1696
spec 9341 3979 9342
spec 9338 8920 9343
refl 9332
law 9345
subst 9335 9331 8922 9344 9346
+ 17 8953
+ 8934 25
= 9348 9349
spec 9341 8917 9342
spec 9350 9316 9351
subst 9330 9332 8923 9347 9352
refl 9326
law 9354
subst 9329 9325 8923 9353 9355
spec 9341 1 9342
spec 32 9317 9357
subst 9324 9326 8924 9356 9358
+ 8920 9047
+ 5 9360
+ 9312 9050
+ 17 9362
= 9363 25
= 9362 1
+ 3979 8919
+ 8917 9366
+ 1 9367
+ 8918 9368
+ 3700 9311
+ 8934 9370
+ 5 9371
+ 8935 9372
= 9373 1
+ 8918 9367
+ 1 9375
+ 8935 9371
+ 5 9377
= 9378 8
= 9377 1
+ 8918 9366
+ 8917 9381
+ 8935 9370
+ 8934 9383
= 9384 8953
+ 8935 8960
+ 8935 1
+ 3700 9387
= 9386 9388
+ 8973 1
+ 5 9390
= 8976 9391
all 9392
spec 34 8918 1696
spec 9393 3979 9394
spec 9389 8919 9395
refl 9382
law 9397
subst 9385 9381 9316 9396 9398
+ 8935 8953
+ 8934 9387
= 9400 9401
spec 9393 8917 9394
spec 9402 9366 9403
subst 9380 9382 9317 9399 9404
refl 9376
law 9406
subst 9379 9375 9317 9405 9407
+ 8935 8
+ 5 9387
= 9409 9410
spec 9393 1 9394
spec 9411 9367 9412
subst 9374 9376 9318 9408 9413
+ 8919 9047
+ 8918 9415
+ 9311 9050
+ 8935 9417
= 9418 9387
= 9417 1
+ 3979 112
+ 8917 9421
+ 1 9422
+ 2726 9423
+ 3700 127
+ 8934 9425
+ 5 9426
+ 2728 9427
= 9428 1
+ 2726 9422
+ 1 9430
+ 2728 9426
+ 5 9432
= 9433 8
= 9432 1
+ 2726 9421
+ 8917 9436
+ 2728 9425
+ 8934 9438
= 9439 8953
+ 2728 8960
+ 3700 8969
= 9441 9442
* 112 590
+ 9444 8
+ 9444 1
+ 5 9446
= 9445 9447
all 9448
spec 34 2726 1696
spec 9449 3979 9450
spec 9443 112 9451
refl 9437
law 9453
subst 9440 9436 9366 9452 9454
+ 2728 8953
+ 8934 8969
= 9456 9457
spec 9449 8917 9450
spec 9458 9421 9459
subst 9435 9437 9367 9455 9460
refl 9431
law 9462
subst 9434 9430 9367 9461 9463
+ 2728 8
+ 5 8969
= 9465 9466
spec 9449 1 9450
spec 9467 9422 9468
subst 9429 9431 9368 9464 9469
+ 112 9047
+ 2726 9471
+ 127 9050
+ 2728 9473
= 9474 8969
= 9473 1
+ 112 9046
+ 1 9477
+ 127 9049
+ 5 9479
= 9480 8
= 9479 1
+ 112 3979
+ 8917 9483
+ 127 3700
+ 8934 9485
= 9486 8953
= 128 4185
spec 15 112 1696
spec 9488 3979 9489
refl 9484
law 9491
subst 9487 9483 9421 9490 9492
+ 127 8953
+ 8934 128
= 9494 9495
+ 435 8
+ 5 1733
= 9497 9498
all 9499
spec 34 112 1696
spec 9500 8917 9501
spec 9496 3979 9502
subst 9482 9484 9422 9493 9503
refl 9478
law 9505
subst 9481 9477 9422 9504 9506
+ 127 8
+ 5 128
= 9508 9509
spec 9500 1 9501
spec 9510 9046 9511
subst 9476 9478 9423 9507 9512
refl 9472
law 9514
subst 9475 9471 9423 9513 9515
+ 9311 1
+ 2728 128
= 9517 9518
+ 9444 5
+ 9520 1
= 9521 9445
all 9522
spec 23 2726 1696
spec 9523 112 9524
spec 9519 9047 9525
subst 9420 9472 9424 9516 9526
subst 9420 9424 9368 9470 9527
refl 9416
law 9529
subst 9419 9415 9368 9528 9530
+ 9312 1
+ 8935 9517
= 9532 9533
spec 8978 8919 8979
spec 9534 9047 9535
subst 9365 9416 9369 9531 9536
subst 9365 9369 9318 9414 9537
refl 9361
law 9539
subst 9364 9360 9318 9538 9540
+ 9313 1
+ 17 9532
= 9542 9543
spec 8990 8920 8991
spec 9544 9047 9545
subst 9315 9361 9319 9541 9546
subst 9315 9319 8924 9359 9547
+ 8921 7700
+ 9313 8908
= 9550 9542
= 8908 1
* 9039 1
* 9043 5
= 9554 1
* 9038 1
+ 55 9556
* 9042 5
+ 233 9558
= 9559 1
+ 1 9556
+ 5 9558
= 9562 8
= 9558 1
* 8916 1
+ 9565 9248
* 8933 5
+ 9567 3708
= 9568 1
+ 8917 9248
+ 8934 3708
= 9571 8953
spec 2720 1 2721
refl 9570
law 9574
subst 9572 9248 3979 9573 9575
+ 1 3708
= 9568 9577
= 9567 1
* 127 3979
* 435 3700
= 9581 1
* 1 127
* 9583 435
* 2726 1
* 5 9248
= 9585 9586
spec 86 1 1696
spec 85 127 9588
spec 9587 435 9589
* 2357 435
* 2739 583
= 9592 2719
= 9248 3979
spec 66 127 1696
spec 9594 1 9595
refl 9591
law 9597
subst 9593 2357 9583 9596 9598
= 1 9592
* 2739 1
* 435 59
= 9601 9602
* 3708 1
* 583 59
= 9604 9605
all 9606
spec 86 127 1696
spec 9607 1 9608
spec 9603 435 9609
subst 9600 9591 9580 9610 9598
subst 9582 9591 9584 9599 9611
subst 9582 9584 8917 9590 9612
* 127 9248
* 435 3708
= 9615 9248
refl 9614
law 9617
subst 9616 9248 3979 9573 9618
* 8933 1
* 435 2692
= 9620 9621
spec 9607 435 9608
spec 9622 1 9623
subst 9579 9614 9580 9619 9624
subst 9579 9580 8917 9613 9625
refl 9566
law 9627
subst 9578 9565 8917 9626 9628
subst 9569 9570 9046 9576 9629
* 9042 1
+ 9620 2692
= 9631 9632
* 9203 1
* 8972 1
+ 9635 59
= 9634 9636
all 9637
spec 80 8916 1696
spec 9638 435 9639
spec 9633 1 9640
subst 9564 9566 9046 9630 9641
refl 9561
law 9643
subst 9563 9556 9046 9642 9644
+ 1 9558
= 9559 9646
spec 56 1 1696
refl 9557
law 9649
subst 9647 55 1 9648 9650
subst 9560 9561 9047 9645 9651
* 9043 1
+ 55 9631
= 9653 9654
spec 9255 9038 9256
spec 9655 1 9656
subst 9555 9557 9047 9652 9657
= 8908 64
subst 9659 7108 9039 9294 8911
subst 9552 9553 9047 9658 9660
refl 9549
law 9662
subst 9551 7700 9047 9661 9663
+ 1 8908
= 8914 9665
= 8905 1
= 8905 4185
= 8904 1
= 8904 70
refl 8901
law 9671
subst 9670 7108 9039 9294 9672
subst 9669 9073 8928 9119 9673
refl 8902
law 9675
subst 9668 8901 8928 9674 9676
subst 9667 8956 8921 8994 9677
+ 8902 7700
refl 9679
law 9680
subst 9666 8902 8921 9678 9681
subst 8915 9549 9310 9664 9682
subst 8915 9310 8924 9548 9683
subst 8915 8924 8895 9309 9684
subst 8907 7700 17 8913 9685
subst 8900 8902 583 8903 9686
mp 8896 8897 9687
intro 9688
mp 8893 1696 9689
intro 9690
gen 9691
mp 8888 1696 9692
intro 9693
dne 9694
mp 8885 1696 9695
intro 9696
gen 9697
mp 536 8880 9698
intro 9699
dne 9700
mp 550 8874 9701
intro 9702
intro 9703
intro 9704
gen 9705
gen 9706
gen 9707
gen 9708
gen 9709
mp 560 8867 9710
intro 9711
+ 2269 17
* 737 9713
+ 112 9714
= 9715 1
* 5 112
* 1 9717
* 1 2711
* 112 112
* 17 9720
* 1 9721
+ 17 2711
+ 5 9723
+ 9722 9724
+ 9719 9725
+ 9718 9726
+ 64 9727
* 5 9713
+ 9729 112
* 9730 632
+ 9731 17
= 1 9732
= 9732 1
+ 9722 9723
+ 9719 9735
+ 9718 9736
+ 64 9737
+ 9738 5
* 17 127
* 5 9740
* 112 127
* 5 9742
* 127 127
* 112 9744
* 5 9745
+ 112 9742
+ 9746 9747
+ 9743 9748
+ 9741 9749
+ 2709 9750
+ 9751 17
= 9752 1
+ 9737 5
+ 64 9754
+ 9750 17
+ 2709 9756
+ 2709 1
= 9757 9758
= 9756 1
+ 9736 5
+ 9718 9761
+ 9749 17
+ 9741 9763
+ 9741 1
= 9764 9765
= 9763 1
+ 9735 5
+ 9719 9768
+ 9748 17
+ 9743 9770
+ 9743 1
= 9771 9772
= 9770 1
+ 9723 5
+ 9722 9775
+ 9747 17
+ 9746 9777
+ 9746 1
= 9778 9779
= 9777 1
+ 5 2711
+ 17 9782
+ 112 25
+ 17 113
= 9784 9785
all 9510
spec 34 17 1696
spec 9787 5 9788
spec 9786 2711 9789
+ 2711 5
+ 17 9791
+ 9742 17
+ 112 9793
= 9794 113
+ 9742 1
+ 1 9742
= 9796 9797
spec 15 2711 1696
spec 9798 5 9799
refl 9792
law 9801
subst 9795 9791 9782 9800 9802
+ 9747 1
+ 112 9796
= 9804 9805
+ 6611 1
= 9807 9508
all 9808
spec 23 17 1696
spec 9809 2711 9810
spec 9806 5 9811
subst 9781 9792 9783 9803 9812
subst 9781 9783 9724 9790 9813
refl 9776
law 9815
subst 9780 9775 9724 9814 9816
+ 9748 1
+ 9746 9804
= 9818 9819
* 435 435
* 127 9821
* 17 9822
+ 9823 5
+ 9824 1
+ 9823 8
= 9825 9826
all 9827
spec 23 9722 1696
spec 9828 9723 9829
spec 9820 5 9830
subst 9774 9776 9725 9817 9831
refl 9769
law 9833
subst 9773 9768 9725 9832 9834
+ 9749 1
+ 9743 9818
= 9836 9837
* 17 8916
+ 9839 5
+ 9840 1
+ 9839 8
= 9841 9842
all 9843
spec 23 9719 1696
spec 9844 9735 9845
spec 9838 5 9846
subst 9767 9769 9726 9835 9847
refl 9762
law 9849
subst 9766 9761 9726 9848 9850
+ 9750 1
+ 9741 9836
= 9852 9853
* 112 435
* 17 9855
+ 9856 5
+ 9857 1
+ 9856 8
= 9858 9859
all 9860
spec 23 9718 1696
spec 9861 9736 9862
spec 9854 5 9863
subst 9760 9762 9727 9851 9864
refl 9755
law 9866
subst 9759 9754 9727 9865 9867
+ 9751 1
+ 2709 9852
= 9869 9870
+ 9791 1
+ 2711 8
= 9872 9873
all 9874
spec 23 64 1696
spec 9875 9737 9876
spec 9871 5 9877
subst 9753 9755 9728 9868 9878
= 9732 42
= 9731 1
+ 9719 17
+ 64 9882
+ 51 112
* 9883 9884
+ 9743 112
+ 2709 9886
* 9887 9232
= 9888 1
+ 64 9718
+ 9890 9736
+ 2709 9741
+ 9892 1
+ 2709 9765
= 9893 9894
spec 9875 9718 9876
spec 9895 9736 9896
* 64 9884
* 9882 9884
+ 9898 9899
* 2709 9232
* 9886 9232
+ 9901 9902
= 9903 1
+ 9890 9899
+ 9892 9902
= 9906 9893
= 9902 1
+ 9719 9722
+ 9909 9723
+ 9743 9746
+ 9911 1
+ 9743 9779
= 9912 9913
spec 9844 9722 9845
spec 9914 9723 9915
* 9719 9884
* 17 9884
+ 9917 9918
* 9743 9232
* 112 9232
+ 9920 9921
= 9922 1
+ 9909 9918
+ 9911 9921
= 9925 9912
= 9921 1
+ 9086 2711
* 112 51
+ 9929 9742
= 9930 9797
spec 53 17 1696
refl 9928
law 9933
subst 9931 9086 17 9932 9934
* 112 302
+ 9929 324
= 9936 9937
* 127 8
* 127 5
+ 9940 2357
= 9939 9941
all 9942
spec 74 17 1696
spec 9943 51 9944
spec 9938 112 9945
subst 9927 9928 9723 9935 9946
refl 9924
law 9948
subst 9926 9918 9723 9947 9949
+ 1 9921
= 9922 9951
= 9920 1
* 9719 51
* 9719 112
+ 9954 9955
* 9743 51
* 9743 127
+ 9957 9958
= 9959 1
+ 9719 9955
+ 9743 9958
= 9962 9772
= 9958 1
* 2711 112
* 1 9965
* 9742 127
* 5 9967
= 9968 59
* 9742 1
* 112 2357
= 9970 9971
* 9940 1
* 127 59
= 9973 9974
all 9975
spec 86 17 1696
spec 9976 112 9977
spec 9972 112 9978
refl 9966
law 9980
subst 9969 9965 9721 9979 9981
* 9743 1
* 5 9970
= 9983 9984
spec 85 2711 9588
spec 9985 112 9986
subst 9964 9966 9722 9982 9987
refl 9961
law 9989
subst 9963 9955 9722 9988 9990
+ 1 9958
= 9959 9992
spec 53 9719 1696
refl 9956
law 9995
subst 9993 9954 9719 9994 9996
subst 9960 9961 9909 9991 9997
* 9743 302
+ 9957 9983
= 9999 10000
* 9839 8
* 9839 5
* 9839 1
+ 10003 10004
= 10002 10005
all 10006
spec 74 9719 1696
spec 10007 51 10008
spec 10001 112 10009
subst 9953 9956 9909 9998 10010
refl 9919
law 10012
subst 9952 9917 9909 10011 10013
subst 9923 9924 9910 9950 10014
* 9886 1
+ 9983 324
= 10016 10017
* 9840 1
+ 10004 59
= 10019 10020
all 10021
spec 80 9719 1696
spec 10022 17 10023
spec 10018 9884 10024
subst 9908 9919 9910 10015 10025
subst 9908 9910 9736 9916 10026
refl 9905
law 10028
subst 9907 9899 9736 10027 10029
+ 1 9902
= 9903 10031
= 9901 1
* 64 51
* 64 112
+ 10034 10035
* 2709 51
* 2709 127
+ 10037 10038
= 10039 1
+ 64 10035
+ 2709 10038
= 10042 9758
* 2709 1
* 5 70
= 10044 10045
spec 85 5 9588
spec 10046 112 10047
refl 10041
law 10049
subst 10043 10035 9718 10048 10050
+ 1 10038
= 10039 10052
spec 53 64 1696
refl 10036
law 10055
subst 10053 10034 64 10054 10056
subst 10040 10041 9890 10051 10057
* 2709 302
+ 10037 10044
= 10059 10060
* 2711 8
* 2711 5
+ 10063 2775
= 10062 10064
all 10065
spec 74 64 1696
spec 10066 51 10067
spec 10061 112 10068
subst 10033 10036 9890 10058 10069
refl 9900
law 10071
subst 10032 9898 9890 10070 10072
subst 9904 9905 9891 10030 10073
* 9887 1
+ 10044 10016
= 10075 10076
* 9791 1
+ 2775 59
= 10078 10079
all 10080
spec 80 64 1696
spec 10081 9882 10082
spec 10077 9884 10083
subst 9889 9900 9891 10074 10084
subst 9889 9891 9738 9897 10085
* 9883 369
* 9887 632
= 10088 10075
= 632 1
+ 112 51
spec 9488 51 9489
= 1 9263
= 9263 1
+ 112 0
s 10095
= 9270 193
add0 112
law 10098
refl 10096
law 10100
subst 10097 10095 112 10099 10101
addS 112 0
law 10103
subst 10094 10096 369 10102 10104
refl 10091
law 10106
subst 10093 10091 369 10105 10107
subst 10090 10091 9884 10092 10108
refl 10087
law 10110
subst 10089 369 9884 10109 10111
* 1 632
= 9731 10113
= 9730 1
+ 64 9719
+ 10116 17
+ 2709 9743
+ 10118 1
+ 2709 9772
= 10119 10120
spec 9875 9719 9876
spec 10121 17 10122
= 9730 6806
= 9729 1
* 1 9782
* 5 25
+ 2709 59
= 10127 10128
spec 73 5 9137
spec 10129 2711 10130
= 9729 59
= 9713 1
= 9713 42
= 2357 9583
spec 66 112 1696
spec 10135 17 10136
refl 516
law 10138
subst 10134 419 2711 10137 10139
subst 10133 9791 9782 9800 10140
refl 519
law 10142
subst 10132 516 9782 10141 10143
subst 10125 10126 10116 10131 10144
refl 520
law 10146
subst 10124 519 10116 10145 10147
subst 10115 10117 9883 10123 10148
refl 521
law 10150
subst 10114 520 9883 10149 10151
subst 9881 10087 9885 10112 10152
subst 9881 9885 9738 10086 10153
refl 522
law 10155
subst 9880 521 9738 10154 10156
subst 9734 9739 9728 9879 10157
subst 9733 522 9728 10158 10156
+ 9722 9782
+ 9719 10160
+ 9718 10161
+ 64 10162
+ 17 10163
+ 17 9742
+ 9746 10165
+ 9743 10166
+ 9741 10167
+ 2709 10168
+ 112 10169
= 10170 1
+ 17 10162
+ 64 10172
+ 112 10168
+ 2709 10174
= 10175 9758
= 10174 1
+ 17 10161
+ 9718 10178
+ 112 10167
+ 9741 10180
= 10181 9765
= 10180 1
+ 17 10160
+ 9719 10184
+ 112 10166
+ 9743 10186
= 10187 9772
= 10186 1
+ 9722 9783
+ 112 10165
+ 9746 10191
= 10192 9779
refl 10190
law 10194
subst 10193 9783 9724 9790 10195
+ 112 9779
+ 9746 113
= 10197 10198
spec 9787 9722 9788
spec 10199 9782 10200
subst 10189 10190 9725 10196 10201
refl 10185
law 10203
subst 10188 10184 9725 10202 10204
+ 112 9772
+ 9743 113
= 10206 10207
spec 9787 9719 9788
spec 10208 10160 10209
subst 10183 10185 9726 10205 10210
refl 10179
law 10212
subst 10182 10178 9726 10211 10213
+ 112 9765
+ 9741 113
= 10215 10216
spec 9787 9718 9788
spec 10217 10161 10218
subst 10177 10179 9727 10214 10219
refl 10173
law 10221
subst 10176 10172 9727 10220 10222
+ 112 9758
+ 2709 113
= 10224 10225
spec 9787 64 9788
spec 10226 10162 10227
subst 10171 10173 9728 10223 10228
= 9715 113
= 9714 1
+ 1 2743
+ 51 10232
* 10233 9782
* 5 127
+ 5 10235
+ 51 10236
* 10237 10165
= 10238 1
+ 9718 9909
+ 64 10240
+ 9782 10241
+ 9741 9911
+ 2709 10243
+ 10165 10244
= 10245 1
+ 9722 2711
+ 9719 10247
+ 9718 10248
+ 64 10249
+ 5 10250
+ 9746 9742
+ 9743 10252
+ 9741 10253
+ 2709 10254
+ 17 10255
= 10256 1
+ 5 10249
+ 64 10258
+ 17 10254
+ 2709 10260
= 10261 9758
= 10260 1
+ 5 10248
+ 9718 10264
+ 17 10253
+ 9741 10266
= 10267 9765
= 10266 1
+ 5 10247
+ 9719 10270
+ 17 10252
+ 9743 10272
= 10273 9772
+ 17 9779
+ 9746 25
= 10275 10276
spec 9341 9722 9342
spec 10277 2711 10278
refl 10271
law 10280
subst 10274 10270 10160 10279 10281
+ 17 9772
+ 9743 25
= 10283 10284
spec 9341 9719 9342
spec 10285 10247 10286
subst 10269 10271 10161 10282 10287
refl 10265
law 10289
subst 10268 10264 10161 10288 10290
+ 17 9765
+ 9741 25
= 10292 10293
spec 9341 9718 9342
spec 10294 10248 10295
subst 10263 10265 10162 10291 10296
refl 10259
law 10298
subst 10262 10258 10162 10297 10299
+ 17 9758
+ 2709 25
= 10301 10302
spec 9341 64 9342
spec 10303 10249 10304
subst 10257 10259 10163 10300 10305
+ 2711 10241
+ 5 10307
+ 9742 10244
+ 17 10309
= 10310 25
= 10309 1
+ 2711 10240
+ 64 10313
+ 9742 10243
+ 2709 10315
= 10316 9758
= 10315 1
+ 2711 9909
+ 9718 10319
+ 9742 9911
+ 9741 10321
= 10322 9765
= 10321 1
+ 2711 9722
+ 9719 10325
+ 9742 9746
+ 9743 10327
= 10328 9772
spec 9798 9722 9799
refl 10326
law 10331
subst 10329 10325 10247 10330 10332
+ 9742 9772
+ 9743 9796
= 10334 10335
+ 8916 8
+ 8916 1
+ 5 10338
= 10337 10339
all 10340
spec 34 2711 1696
spec 10341 9719 10342
spec 10336 9722 10343
subst 10324 10326 10248 10333 10344
refl 10320
law 10346
subst 10323 10319 10248 10345 10347
+ 9742 9765
+ 9741 9796
= 10349 10350
spec 10341 9718 10342
spec 10351 9909 10352
subst 10318 10320 10249 10348 10353
refl 10314
law 10355
subst 10317 10313 10249 10354 10356
+ 9742 9758
+ 2709 9796
= 10358 10359
spec 10341 64 10342
spec 10360 10240 10361
subst 10312 10314 10250 10357 10362
refl 10308
law 10364
subst 10311 10307 10250 10363 10365
+ 10165 1
+ 17 9796
= 10367 10368
spec 8990 2711 8991
spec 10369 10241 10370
subst 10246 10308 10251 10366 10371
subst 10246 10251 10163 10306 10372
* 51 9782
* 10232 9782
+ 10374 10375
* 51 10165
* 10236 10165
+ 10377 10378
= 10379 1
+ 9782 10375
+ 10165 10378
= 10382 10367
= 10378 1
+ 9718 9722
+ 10116 10385
+ 9741 9746
+ 10118 10387
= 10388 1
+ 9719 10385
+ 64 10390
+ 9743 10387
+ 2709 10392
= 10393 9758
+ 9743 9765
+ 9741 9772
= 10395 10396
+ 9839 1
+ 5 10398
= 9842 10399
all 10400
spec 34 9719 1696
spec 10401 9718 10402
spec 10397 9722 10403
refl 10391
law 10405
subst 10394 10390 10240 10404 10406
spec 10121 10385 10122
subst 10389 10391 10241 10407 10408
* 2743 9782
+ 10126 10410
* 5 10165
* 10235 10165
+ 10412 10413
= 10414 1
+ 10116 10410
+ 10118 10413
= 10417 10119
= 10413 1
* 2743 5
* 2743 2711
+ 10420 10421
* 10235 17
* 10235 9742
+ 10423 10424
= 10425 1
+ 9718 10421
+ 9741 10424
= 10428 9765
= 10424 1
* 112 2711
* 1 10431
* 127 9742
* 5 10433
= 10434 59
= 10433 1
* 419 112
* 2269 127
= 10438 9583
refl 10437
law 10440
subst 10439 419 2711 10137 10441
= 1 10438
* 2269 1
* 127 324
= 10444 10445
all 9603
spec 86 112 1696
spec 10447 17 10448
spec 10446 112 10449
subst 10443 10437 10431 10450 10441
subst 10436 10437 9965 10442 10451
subst 10436 9965 9721 9979 10452
refl 10432
law 10454
subst 10435 10431 9721 10453 10455
* 10235 1
* 5 2357
= 10457 10458
spec 85 112 9588
spec 10459 2711 10460
subst 10430 10432 9722 10456 10461
refl 10427
law 10463
subst 10429 10421 9722 10462 10464
+ 1 10424
= 10425 10466
= 10423 1
* 1 148
* 5 146
= 10470 59
spec 10135 5 10136
refl 10469
law 10473
subst 10471 148 9717 10472 10474
spec 10459 5 10460
subst 10468 10469 9718 10475 10476
refl 10422
law 10478
subst 10467 10420 9718 10477 10479
subst 10426 10427 10385 10465 10480
* 10235 25
+ 10423 10457
= 10482 10483
* 2704 8
* 2704 5
* 2704 1
+ 10486 10487
= 10485 10488
all 10489
spec 74 2743 1696
spec 10490 5 10491
spec 10484 2711 10492
subst 10419 10422 10385 10481 10493
refl 10416
law 10495
subst 10418 10410 10385 10494 10496
+ 1 10413
= 10414 10498
refl 10411
law 10500
subst 10499 10126 10116 10131 10501
subst 10415 10416 10386 10497 10502
* 10236 1
+ 59 10457
= 10504 10505
spec 79 2743 9163
spec 10506 9782 10507
subst 10384 10411 10386 10503 10508
subst 10384 10386 10241 10409 10509
refl 10381
law 10511
subst 10383 10375 10241 10510 10512
+ 1 10378
= 10379 10514
= 10377 1
* 51 2711
+ 233 10517
* 51 9742
+ 4805 10519
= 10520 1
+ 5 10517
+ 17 10519
= 10523 25
spec 56 2711 1696
refl 10522
law 10526
subst 10524 10517 2711 10525 10527
+ 1 10519
= 10520 10529
spec 56 5 1696
refl 10518
law 10532
subst 10530 233 5 10531 10533
subst 10521 10522 9782 10528 10534
* 51 25
+ 4805 55
= 10536 10537
* 51 8
+ 233 55
= 10539 10540
all 10541
spec 74 51 1696
spec 10542 5 10543
spec 10538 2711 10544
subst 10516 10518 9782 10535 10545
refl 10376
law 10547
subst 10515 10374 9782 10546 10548
subst 10380 10381 10242 10513 10549
* 10237 1
+ 55 10504
= 10551 10552
spec 9255 10232 9256
spec 10553 9782 10554
subst 10239 10376 10242 10550 10555
subst 10239 10242 10163 10373 10556
* 10233 516
* 10237 9713
= 10559 10551
refl 10558
law 10561
subst 10560 516 9782 10141 10562
* 1 9713
= 9714 10564
= 737 1
+ 10232 51
+ 10236 51
= 10568 1
+ 51 2743
+ 1 10570
+ 5 302
+ 51 8
= 10572 10573
spec 34 1 1696
spec 33 51 10575
spec 10574 2743 10576
+ 2743 51
+ 1 10578
+ 10235 51
+ 5 10580
= 10581 8
+ 10235 1
+ 1 10235
= 10583 10584
spec 15 2743 1696
spec 10585 51 10586
refl 10579
law 10588
subst 10582 10578 10570 10587 10589
+ 10236 1
+ 5 10583
= 10591 10592
spec 22 2743 9032
spec 10593 51 10594
subst 10569 10579 10571 10590 10595
subst 10569 10571 10233 10577 10596
s 10232
= 1 10568
+ 10232 0
s 10600
+ 10236 0
s 10602
= 10603 193
add0 10232
law 10605
refl 10601
law 10607
subst 10604 10600 10232 10606 10608
addS 10232 0
law 10610
subst 10569 10601 10598 10609 10611
refl 10567
law 10613
subst 10599 10567 10598 10612 10614
= 737 193
= 639 1
* 9884 1
* 9232 5
= 10619 1
+ 55 324
+ 233 9940
= 10622 1
+ 1 324
+ 5 9940
= 10625 8
spec 10135 1 10136
refl 10624
law 10628
subst 10626 324 2743 10627 10629
+ 1 9940
= 10622 10631
refl 10621
law 10633
subst 10632 55 1 9648 10634
subst 10623 10624 10232 10630 10635
* 9232 1
+ 55 2357
= 10637 10638
spec 9255 112 9256
spec 10639 1 10640
subst 10620 10621 10232 10636 10641
= 639 64
refl 374
law 10644
subst 10643 369 9884 10109 10645
subst 10617 10618 10232 10642 10646
refl 515
law 10648
subst 10616 374 10232 10647 10649
subst 10566 10598 10567 10615 10650
subst 10566 10567 10233 10597 10651
refl 517
law 10653
subst 10565 515 10233 10652 10654
subst 10231 10558 10234 10563 10655
subst 10231 10234 10163 10557 10656
refl 518
law 10658
subst 10230 517 10163 10657 10659
subst 9716 10164 9728 10229 10660
subst 9716 9728 522 10159 10661
gen 10662
gen 10663
gen 10664
gen 10665
mp 527 9712 10666
intro 10667
imp 494 8449
all 10669
imp 10670 89
all 10671
imp 10672 89
imp 204 10673
all 10674
spec 10674 1 1696
spec 92 1 1696
mp 92 10676 10677
intro 10678
imp 373 8449
all 10680
imp 10681 89
all 10682
imp 10683 89
imp 450 10684
imp 10674 10685
all 10686
= 7 0
imp 10688 89
all 10689
imp 10690 89
imp 10691 505
all 10692
imp 10693 89
all 10694
imp 10695 89
imp 97 10696
ind 10674
* 6 112
s 10699
* 10700 1
* 253 0
s 10702
= 10701 10703
imp 10704 89
all 10705
imp 10706 89
imp 10691 10707
all 10708
spec 10694 0 1696
spec 181 1 1696
imp 97 186
imp 251 10712
all 2238
spec 125 193 1696
spec 10714 0 10715
spec 10713 1 10716
mp 10691 10717 1696
spec 97 1 1696
mp 97 10718 10719
mp 180 10711 10720
intro 10721
dne 10722
intro 10723
gen 10724
mp 10709 10710 10725
intro 10726
intro 10727
mp 10697 10698 10728
spec 7659 5 7660
mp 102 10730 7662
mp 450 10731 1696
mp 204 1696 10732
= 7 632
imp 10734 89
all 10735
imp 10736 89
* 7143 17
s 10738
= 8459 10739
imp 10740 89
all 10741
imp 10742 89
imp 10737 10743
all 10744
imp 10745 89
all 10746
imp 10747 89
* 455 5
= 10749 8662
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
= 113 112
imp 10756 89
all 10757
imp 10758 89
* 585 5
= 10760 8673
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 8440 10767
imp 8610 10768
imp 7141 10769
imp 7134 10770
imp 6691 7191
imp 315 10772
all 10773
* 756 5
s 8698
= 10775 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 450 10783
imp 7272 10784
imp 10774 10785
imp 7187 10786
all 10787
= 302 590
imp 10789 89
all 10790
imp 10791 89
= 59 761
imp 10793 89
all 10794
imp 10795 89
imp 434 10796
imp 315 10797
all 10798
* 789 5
* 6390 1
s 10801
= 10800 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 450 10809
imp 446 10810
imp 10799 10811
imp 10792 10812
all 10813
all 10814
spec 471 112 1696
spec 10815 17 10816
spec 10788 17 10817
spec 10771 5 10818
mp 430 10819 1696
mp 442 10820 1696
spec 92 17 1696
mp 10759 10821 10822
mp 811 10823 1696
= 7 634
imp 10825 89
all 10826
imp 10827 89
* 8803 17
s 10829
= 8835 10830
imp 10831 89
all 10832
imp 10833 89
imp 10828 10834
all 10835
imp 10836 89
all 10837
imp 10838 89
= 7 844
imp 10840 89
all 10841
imp 10842 89
* 7412 1
* 7443 17
s 10845
= 10844 10846
imp 10847 89
all 10848
imp 10849 89
imp 10843 10850
all 10851
imp 10852 89
all 10853
imp 10854 89
* 127 10830
+ 10856 17
* 8803 10857
s 10858
= 8835 10859
imp 10860 89
all 10861
imp 10862 89
imp 10828 10863
all 10864
* 17 8662
+ 10866 1
spec 10853 10867 1696
* 789 1
= 10869 5
imp 10870 89
all 10871
imp 10872 89
s 8908
* 8508 10874
* 112 10874
+ 10876 5
* 7143 10877
s 10878
= 1 10859
* 8803 1
s 10881
* 127 10882
+ 10883 1
* 8803 10884
s 10885
* 8805 10882
= 10886 10887
* 7443 1
s 10889
* 5 10890
+ 10891 1
* 7443 10892
s 10893
* 7443 5
s 10895
* 10896 10890
= 10894 10897
all 10898
spec 482 7143 1696
spec 10899 112 10900
spec 10888 5 10901
refl 10879
law 10903
subst 10880 10879 10875 10902 10904
= 1 127
imp 10906 89
* 8805 10830
= 8835 10908
imp 10909 89
all 10910
imp 10911 89
* 7443 435
s 10913
= 10869 10914
imp 10915 89
all 10916
imp 10917 89
* 10914 5
= 10869 10919
imp 10920 89
all 10921
imp 10922 89
imp 10918 10923
= 8755 17
imp 10925 89
all 10926
imp 10927 89
= 8755 69
imp 10929 89
all 10930
imp 10931 89
imp 10928 10932
all 10933
* 193 583
s 10935
spec 335 10936 1696
spec 10934 8508 10937
spec 10924 10874 10938
= 7 435
imp 10940 89
all 10941
imp 10942 89
= 10844 10914
imp 10944 89
all 10945
imp 10946 89
imp 8832 10947
spec 10948 1 1696
spec 209 127 8392
spec 338 1 1696
spec 337 127 10951
mp 10828 10952 1696
mp 2183 10950 10953
mp 10907 10954 1696
mp 10943 10949 10955
mp 8839 10939 10956
mp 10912 1696 10957
intro 10958
* 7443 112
s 10960
* 10914 10961
= 10844 10962
imp 10963 89
all 10964
imp 10965 89
subst 2359 1 127 1696 2511
* 844 761
s 10968
* 10969 1
= 10970 5
imp 10971 89
all 10972
imp 10973 89
* 10874 8508
= 1 10908
* 8805 1
* 1 8805
= 10977 10978
spec 66 8508 1696
spec 10979 10874 10980
refl 10875
law 10982
subst 10976 10875 10975 10981 10983
* 6360 1
= 10985 10830
imp 10986 89
all 10987
imp 10988 89
= 10970 10961
imp 10990 89
all 10991
imp 10992 89
* 10961 5
= 10970 10994
imp 10995 89
all 10996
imp 10997 89
imp 10993 10998
* 1022 794
s 11000
* 11001 1
= 11002 17
imp 11003 89
all 11004
imp 11005 89
= 11002 69
imp 11007 89
all 11008
imp 11009 89
imp 11006 11010
all 11011
spec 335 6331 1696
spec 11012 10874 11013
spec 10999 8508 11014
* 6331 17
= 11016 10874
spec 10987 17 1696
mp 11017 11018 1696
intro 11019
mp 10989 11015 11020
subst 10974 10975 10875 10984 11021
subst 10966 127 1 10967 11022
mp 10912 1696 11023
intro 11024
mp 10907 10959 11025
intro 11026
dne 11027
subst 10873 10875 10879 10905 11028
intro 11029
gen 11030
mp 10865 10868 11031
intro 11032
mp 10855 1696 11033
intro 11034
gen 11035
mp 10752 1696 11036
intro 11037
dne 11038
mp 10839 1696 11039
intro 11040
gen 11041
mp 10755 10824 11042
intro 11043
dne 11044
mp 10748 1696 11045
intro 11046
gen 11047
mp 10672 10733 11048
intro 11049
dne 11050
intro 11051
intro 11052
gen 11053
mp 10687 10729 11054
mp 10675 10679 11055
intro 11056
intro 11057
gen 11058
gen 11059
mp 514 10668 11060
intro 11061
s 148
* 17 11063
+ 11064 5
* 112 11065
s 11066
= 11067 1
* 17 17
* 5 11069
* 1 11070
* 1 17
+ 11072 2709
+ 11071 11073
+ 51 11074
s 419
* 11076 11063
= 1 11077
= 11077 1
+ 51 2709
+ 51 11072
* 11080 11081
+ 51 2711
+ 51 9717
* 11083 11084
= 11085 1
+ 11071 2709
+ 11081 11087
* 5 9721
+ 11089 2711
+ 11084 11090
= 11091 1
+ 11072 11087
+ 51 11093
+ 9717 11090
+ 51 11095
= 11096 302
+ 11089 1
+ 9717 11098
+ 9717 1
+ 11089 11100
= 11099 11101
+ 9740 8
+ 9740 1
+ 5 11104
= 11103 11105
all 11106
spec 34 11072 1696
spec 11107 11071 11108
spec 11102 2709 11109
refl 11094
law 11111
subst 11097 11093 11074 11110 11112
+ 11084 1
+ 51 11100
= 11114 11115
+ 9251 1
= 11117 10573
all 11118
spec 23 51 1696
spec 11119 11072 11120
spec 11116 11087 11121
subst 11092 11094 11075 11113 11122
* 51 11081
* 2709 11081
+ 11124 11125
* 51 11084
* 2711 11084
+ 11127 11128
= 11129 1
+ 11081 11125
+ 11084 11128
= 11132 11114
= 11128 1
+ 2709 11071
+ 2711 1
+ 1 2711
= 11136 11137
spec 15 2709 1696
spec 11138 11071 11139
* 2709 11072
+ 10037 11141
* 2711 51
* 2711 9717
+ 11143 11144
= 11145 1
+ 2709 11141
+ 2711 11144
= 11148 11136
= 11144 1
* 1 11069
* 5 11151
* 5 9720
* 17 11153
= 11154 1
* 64 11069
spec 10046 11069 10047
* 59 11069
* 69 9720
* 1 9720
= 11159 11160
= 70 11072
spec 66 5 1696
spec 11162 1 11163
refl 11158
law 11165
subst 11161 59 64 11164 11166
= 1 11159
spec 2735 1 2736
spec 84 11069 11169
subst 11168 11158 11152 11170 11166
subst 11155 11158 11156 11167 11171
subst 11155 11156 11071 11157 11172
* 17 11072
* 5 11174
* 112 9717
* 17 11176
= 11177 70
= 11176 1
* 11072 17
* 9717 1
* 5 324
= 11181 11182
spec 85 17 9588
spec 11183 17 11184
* 70 17
* 148 112
= 11187 2743
spec 2766 1 2767
refl 11186
law 11190
subst 11188 70 11072 11189 11191
= 1 11187
spec 9976 1 9977
spec 2734 17 11194
subst 11193 11186 11174 11195 11191
subst 11179 11186 11180 11192 11196
subst 11179 11180 11151 11185 11197
refl 11175
law 11199
subst 11178 11174 11151 11198 11200
spec 2777 11072 2778
subst 11150 11175 11152 11201 11202
subst 11150 11152 11071 11173 11203
refl 11147
law 11205
subst 11149 11141 11071 11204 11206
+ 1 11144
= 11145 11208
spec 53 2709 1696
refl 11142
law 11211
subst 11209 10037 2709 11210 11212
subst 11146 11147 11135 11207 11213
* 2711 302
+ 11143 2775
= 11215 11216
* 9742 8
* 9742 5
+ 11219 9970
= 11218 11220
all 11221
spec 74 2709 1696
spec 11222 51 11223
spec 11217 11072 11224
subst 11134 11142 11135 11214 11225
subst 11134 11135 11087 11140 11226
refl 11131
law 11228
subst 11133 11125 11087 11227 11229
+ 1 11128
= 11129 11231
= 11127 1
* 51 51
* 51 11072
+ 11234 11235
* 51 9717
+ 11234 11237
= 11238 1
+ 51 11235
+ 51 11237
= 11241 302
spec 56 11072 1696
refl 11240
law 11244
subst 11242 11235 11072 11243 11245
+ 1 11237
= 11238 11247
spec 56 51 1696
refl 11236
law 11250
subst 11248 11234 51 11249 11251
subst 11239 11240 11081 11246 11252
* 51 302
+ 11234 55
= 11254 11255
spec 10542 51 10543
spec 11256 11072 11257
subst 11233 11236 11081 11253 11258
refl 11126
law 11260
subst 11232 11124 11081 11259 11261
subst 11130 11131 11088 11230 11262
* 11083 1
+ 55 2775
= 11264 11265
spec 9255 2709 9256
spec 11266 11081 11267
subst 11086 11126 11088 11263 11268
subst 11086 11088 11075 11123 11269
* 11080 473
* 11083 11063
= 11272 11264
= 11063 1
+ 11072 51
+ 1 9717
= 11100 11276
spec 15 11072 1696
spec 11277 51 11278
s 11072
+ 9717 51
= 1 11281
= 11281 1
+ 11072 0
s 11284
+ 9717 0
s 11286
= 11287 193
add0 11072
law 11289
refl 11285
law 11291
subst 11288 11284 11072 11290 11292
addS 11072 0
law 11294
subst 11283 11285 11280 11293 11295
refl 11275
law 11297
subst 11282 11275 11280 11296 11298
= 11063 193
refl 473
law 11301
subst 11300 70 11072 11189 11302
subst 11274 11280 11275 11299 11303
subst 11274 11275 11081 11279 11304
refl 11271
law 11306
subst 11273 473 11081 11305 11307
* 1 11063
= 11077 11309
= 11076 1
+ 2709 51
spec 11138 51 11139
s 2709
+ 2711 51
= 1 11315
= 11315 1
+ 2709 0
s 11318
+ 2711 0
s 11320
= 11321 193
add0 2709
law 11323
refl 11319
law 11325
subst 11322 11318 2709 11324 11326
addS 2709 0
law 11328
subst 11317 11319 11314 11327 11329
refl 11312
law 11331
subst 11316 11312 11314 11330 11332
= 11076 193
refl 478
law 11335
subst 11334 69 2709 2768 11336
subst 11311 11314 11312 11333 11337
subst 11311 11312 11080 11313 11338
refl 479
law 11340
subst 11310 478 11080 11339 11341
subst 11079 11271 11082 11308 11342
subst 11079 11082 11075 11270 11343
subst 11078 479 11075 11344 11341
+ 11074 51
+ 9717 2711
+ 11089 11347
+ 11348 51
= 11349 1
+ 51 11073
+ 11071 11351
+ 11089 302
+ 51 11098
= 11353 11354
* 17 9745
+ 11356 8
+ 11356 1
+ 5 11358
= 11357 11359
all 11360
spec 34 11071 1696
spec 11361 51 11362
spec 11355 11073 11363
+ 11073 51
+ 11071 11365
+ 11347 51
+ 11089 11367
= 11368 11098
= 11367 1
+ 11072 11080
+ 9717 302
= 11372 11115
spec 11107 51 11108
spec 11373 2709 11374
+ 11072 11312
+ 9717 11315
= 11377 11100
refl 11376
law 11379
subst 11378 11312 11080 11313 11380
+ 11347 1
+ 9717 11136
= 11382 11383
+ 9740 5
+ 11385 1
= 11386 11103
all 11387
spec 23 11072 1696
spec 11388 2709 11389
spec 11384 51 11390
subst 11370 11376 11371 11381 11391
subst 11370 11371 11351 11375 11392
refl 11366
law 11394
subst 11369 11365 11351 11393 11395
+ 11348 1
+ 11089 11382
= 11397 11398
+ 11356 5
+ 11400 1
= 11401 11357
all 11402
spec 23 11071 1696
spec 11403 11073 11404
spec 11399 51 11405
subst 11350 11366 11352 11396 11406
subst 11350 11352 11075 11364 11407
s 11074
= 1 11349
+ 11074 0
s 11411
+ 11348 0
s 11413
= 11414 193
add0 11074
law 11416
refl 11412
law 11418
subst 11415 11411 11074 11417 11419
addS 11074 0
law 11421
subst 11350 11412 11409 11420 11422
refl 11346
law 11424
subst 11410 11346 11409 11423 11425
= 11067 193
= 11066 1
* 1 2709
+ 11429 5
+ 1 11430
* 17 11431
* 5 2711
+ 11433 17
+ 5 11434
* 112 11435
= 11436 1
* 17 11430
+ 70 11438
* 112 11434
+ 148 11440
= 11441 1
+ 11072 11438
+ 9717 11440
= 11444 11100
= 11440 1
* 17 11429
+ 11447 69
* 112 11433
+ 11449 419
= 11450 1
+ 11071 69
+ 11089 419
= 11453 11098
refl 11452
law 11455
subst 11454 69 2709 2768 11456
+ 1 419
= 11450 11458
= 11449 1
* 17 2709
* 1 11461
* 5 10431
= 11463 59
= 10431 1
* 2709 17
spec 2777 17 2778
* 69 17
= 10437 2743
refl 11468
law 11470
subst 11469 69 2709 2768 11471
= 1 10437
* 419 1
* 112 70
= 11474 11475
spec 9976 5 9977
spec 11476 17 11477
subst 11473 11468 11461 11478 11471
subst 11465 11468 11466 11472 11479
subst 11465 11466 11070 11467 11480
refl 11462
law 11482
subst 11464 11461 11070 11481 11483
* 11072 2709
spec 11183 2709 11184
* 70 2709
* 148 2711
= 11488 9719
refl 11487
law 11490
subst 11489 70 11072 11189 11491
= 1 11488
spec 2734 2709 11194
subst 11493 11487 11447 11494 11491
subst 11460 11487 11485 11492 11495
subst 11460 11485 11462 11486 11496
subst 11460 11462 11071 11484 11497
refl 11448
law 11499
subst 11459 11447 11071 11498 11500
subst 11451 11452 11087 11457 11501
+ 11433 1
* 112 11503
+ 11449 324
= 11504 11505
spec 9943 11429 9944
spec 11506 5 11507
subst 11446 11448 11087 11502 11508
refl 11443
law 11510
subst 11445 11438 11087 11509 11511
+ 1 11440
= 11441 11513
refl 11439
law 11515
subst 11514 70 11072 11189 11516
subst 11442 11443 11093 11512 11517
spec 9943 1 9944
spec 9099 11430 11519
subst 11437 11439 11093 11518 11520
subst 11437 11093 11074 11110 11521
= 11066 324
= 11065 1
+ 11430 1
+ 11434 5
= 11526 1
+ 11429 13
+ 11433 8
+ 5 11503
= 11529 11530
* 17 9742
+ 11532 8
+ 11532 1
+ 5 11534
= 11533 11535
all 11536
spec 34 11429 1696
spec 11537 1 11538
spec 11531 5 11539
+ 11429 8
+ 11433 18
= 11542 11503
refl 11541
law 11544
subst 11543 8 13 9299 11545
+ 11434 1
+ 11433 25
= 11547 11548
+ 11532 5
+ 11550 1
= 11551 11533
all 11552
spec 23 11429 1696
spec 11553 5 11554
spec 11549 1 11555
subst 11527 11541 11528 11546 11556
subst 11527 11528 11431 11540 11557
= 11065 13
= 11064 1
* 5 11081
* 17 11084
= 11562 1
+ 5 11429
spec 8418 11429 8419
* 5 11072
+ 9083 11566
* 17 9717
+ 9086 11568
= 11569 1
+ 5 11566
+ 17 11568
= 11572 25
= 11568 1
* 64 17
spec 10046 17 10047
* 59 17
* 69 112
= 11578 2743
refl 11577
law 11580
subst 11579 59 64 11164 11581
= 1 11578
spec 84 17 11169
subst 11583 11577 11566 11584 11581
subst 11574 11577 11575 11582 11585
subst 11574 11575 11429 11576 11586
refl 11571
law 11588
subst 11573 11566 11429 11587 11589
+ 1 11568
= 11569 11591
refl 11567
law 11593
subst 11592 9083 5 9109 11594
subst 11570 11571 11564 11590 11595
spec 9116 11072 9117
subst 11563 11567 11564 11596 11597
subst 11563 11564 11430 11565 11598
= 11064 70
refl 474
law 11601
subst 11600 473 11081 11305 11602
subst 11560 11561 11430 11599 11603
refl 475
law 11605
subst 11559 474 11430 11604 11606
subst 11524 11525 11431 11558 11607
refl 476
law 11609
subst 11523 475 11431 11608 11610
subst 11428 11432 11074 11522 11611
refl 477
law 11613
subst 11427 476 11074 11612 11614
subst 11068 11409 11346 11426 11615
subst 11068 11346 11075 11408 11616
subst 11068 11075 479 11345 11617
gen 11618
gen 11619
gen 11620
mp 483 11062 11621
intro 11622
* 5706 5
* 6331 1
s 11625
= 11624 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
= 58 435
imp 11634 89
all 11635
spec 7140 193 1696
spec 306 1 1696
mp 306 11637 11638
imp 706 186
imp 6992 11640
spec 10714 17 10715
spec 11641 112 11642
+ 193 5
= 11644 17
spec 492 5 1696
+ 6 17
= 11647 1
+ 51 13
+ 168 5
= 1 11650
= 11650 1
+ 51 17
+ 11653 5
= 11654 1
+ 51 18
= 11656 302
refl 10573
law 11658
subst 11657 8 13 9299 11659
+ 11653 1
+ 51 25
= 11661 11662
spec 11119 5 11120
spec 11663 1 11664
subst 11655 10573 11649 11660 11665
= 11650 13
= 168 1
+ 5 51
spec 8418 51 8419
+ 17 51
= 1 11671
= 11671 1
+ 5 0
s 11674
+ 17 0
s 11676
= 11677 193
add0 5
law 11679
refl 11675
law 11681
subst 11678 11674 5 11680 11682
addS 5 0
law 11684
subst 11673 11675 6 11683 11685
refl 11669
law 11687
subst 11672 11669 6 11686 11688
subst 11668 11669 9251 11670 11689
refl 7
law 11691
subst 11667 6 9251 11690 11692
subst 11652 11117 11649 11666 11693
subst 11651 7 11649 11694 11692
+ 302 5
spec 11119 1 11120
spec 11118 5 11697
= 11647 42
= 6 1
+ 1 51
spec 15 1 1696
spec 14 51 11702
= 1 11669
= 11669 1
+ 1 0
s 11706
= 11675 193
add0 1
law 11709
refl 11707
law 11711
subst 11708 11706 1 11710 11712
addS 1 0
law 11714
subst 11705 11707 193 11713 11715
refl 11701
law 11717
subst 11704 11701 193 11716 11718
subst 11700 11701 302 11703 11719
refl 11644
law 11721
subst 11699 193 302 11720 11722
subst 11648 11696 11649 11698 11723
subst 11648 11649 7 11695 11724
subst 11648 7 17 1696 11725
mp 11645 11646 11726
intro 11727
mp 494 11643 11728
mp 1311 11729 1696
mp 8440 11639 11730
* 7294 5
s 10985
= 11732 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
* 5706 1
* 5705 5705
* 5705 11742
s 11743
= 11741 11744
imp 11745 89
all 11746
= 302 5705
imp 11748 89
all 11749
imp 11750 89
spec 417 451 1696
spec 4394 435 4395
mp 4384 11753 4397
mp 7187 11754 1696
mp 11751 11752 11755
* 634 761
s 11757
* 11758 5
s 10970
= 11759 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
* 632 17
* 632 7293
* 11768 11769
+ 11770 5
* 7294 11771
= 11772 11733
imp 11773 89
all 11774
imp 11775 89
* 369 5705
* 4156 11777
+ 11778 1
spec 11765 11779 1696
* 5706 11779
* 6331 11778
s 11782
= 11781 11783
spec 11774 11778 1696
= 11772 1
* 5706 11778
+ 11787 11741
* 7294 11770
+ 11789 11732
= 11790 1
+ 11787 11744
* 7293 7293
* 7293 11793
s 11794
+ 11789 11795
= 11796 1
* 584 11778
s 11798
+ 11787 11799
* 6269 11770
s 11801
+ 11789 11802
= 11803 1
+ 5706 584
* 11805 11778
s 11806
+ 7294 6269
* 11808 11770
s 11809
* 1 11770
s 11811
= 11810 11812
= 1 6360
= 6360 1
+ 369 168
* 11816 583
s 11817
+ 632 369
* 11819 590
s 11820
= 11821 1
+ 5705 584
s 11823
= 1 11808
+ 7294 1
+ 7293 1
s 11827
= 11826 11828
spec 11 5705 1696
spec 11829 584 11830
refl 11805
law 11832
subst 11825 11805 11824 11831 11833
= 11821 193
* 11819 1
+ 642 374
= 11836 11837
+ 634 5
* 11839 1
+ 4631 59
= 11840 11841
all 11842
spec 80 369 1696
spec 11843 168 11844
spec 11838 583 11845
refl 11818
law 11847
subst 11835 11817 11823 11846 11848
subst 11822 11824 11805 11834 11849
s 3680
= 6360 11851
+ 369 17
s 11853
= 1 11819
addS 369 17
law 11856
refl 11816
law 11858
subst 11855 11816 11854 11857 11859
= 634 193
+ 632 112
= 1 11862
refl 11853
law 11864
subst 11863 11853 127 1696 11865
refl 632
law 11867
subst 11861 127 11853 11866 11868
subst 9262 11854 11816 11860 11869
refl 6331
law 11871
subst 11852 632 11816 11870 11872
subst 11815 11818 11805 11850 11873
subst 11814 6331 11805 11874 11872
refl 11807
law 11876
subst 11813 11805 6331 11875 11877
+ 11787 11798
s 11879
+ 11789 11801
s 11881
= 11882 193
= 1 11809
* 11808 1
* 7294 1
* 6269 1
+ 11886 11887
= 11885 11888
+ 11758 5
* 11890 1
* 11758 1
+ 11892 59
= 11891 11893
all 11894
spec 80 5706 1696
spec 11895 584 11896
spec 11889 11778 11897
refl 11806
law 11899
subst 11884 11806 11879 11898 11900
refl 11880
law 11902
subst 11883 11879 11806 11901 11903
addS 11787 11798
law 11905
subst 11804 11880 11807 11904 11906
subst 11804 11807 11783 11878 11907
+ 11789 193
= 11796 11909
= 1 11801
= 11801 1
* 168 4156
* 583 11777
* 11913 11914
* 590 11769
* 1 11916
= 11917 11794
* 369 11768
= 1 11919
= 11919 1
* 369 267
* 632 5457
= 11923 642
refl 11922
law 11925
subst 11924 267 583 1696 11926
+ 11433 9717
+ 2709 11928
+ 5 11929
= 1 11923
= 11923 1
+ 5 2709
* 9884 11933
* 9232 9723
= 11935 1
+ 11933 11928
+ 9723 1
+ 17 11136
= 11938 11939
spec 8990 2709 8991
spec 11940 11928 11941
* 51 11933
* 112 11933
+ 11943 11944
* 51 9723
* 127 9723
+ 11946 11947
= 11948 1
+ 11933 11944
+ 9723 11947
= 11951 11938
= 11947 1
+ 9717 11433
+ 1 9740
= 11104 11955
spec 15 9717 1696
spec 11956 11433 11957
* 112 2709
+ 148 11959
* 127 2711
+ 146 11961
= 11962 1
+ 9717 11959
+ 9740 11961
= 11965 11104
= 11961 1
* 5 419
* 17 2269
= 11969 70
refl 11968
law 11971
subst 11970 419 2711 10137 11972
* 9717 17
* 9740 1
* 17 2357
= 11975 11976
spec 2735 112 2736
spec 11977 17 11978
* 148 17
* 146 112
= 11981 2743
refl 11980
law 11983
subst 11982 148 9717 10472 11984
= 1 11981
* 146 1
* 127 70
= 11987 11988
spec 10447 5 10448
spec 11989 17 11990
subst 11986 11980 11959 11991 11984
subst 11967 11980 11974 11985 11992
subst 11967 11974 11968 11979 11993
subst 11967 11968 11433 11973 11994
refl 11964
law 11996
subst 11966 11959 11433 11995 11997
+ 1 11961
= 11962 11999
refl 11960
law 12001
subst 12000 148 9717 10472 12002
subst 11963 11964 11954 11998 12003
* 127 25
+ 146 2357
= 12005 12006
* 435 8
+ 2739 9248
= 12008 12009
all 12010
spec 74 112 1696
spec 12011 5 12012
spec 12007 2709 12013
subst 11953 11960 11954 12004 12014
subst 11953 11954 11928 11958 12015
refl 11950
law 12017
subst 11952 11944 11928 12016 12018
+ 1 11947
= 11948 12020
= 11946 1
* 51 2709
+ 233 12023
+ 4805 10517
= 12025 1
+ 5 12023
+ 17 10517
= 12028 25
spec 56 2709 1696
refl 12027
law 12031
subst 12029 12023 2709 12030 12032
+ 1 10517
= 12025 12034
refl 12024
law 12036
subst 12035 233 5 10531 12037
subst 12026 12027 11933 12033 12038
spec 10538 2709 10544
subst 12022 12024 11933 12039 12040
refl 11945
law 12042
subst 12021 11943 11933 12041 12043
subst 11949 11950 11937 12019 12044
spec 10639 11933 10640
subst 11936 11945 11937 12045 12046
subst 11936 11937 11930 11942 12047
* 9884 267
* 9232 5457
= 12050 10637
= 5457 1
* 11653 5
* 9884 17
= 12054 1
+ 233 69
+ 4805 419
= 12057 1
+ 5 69
+ 17 419
= 12060 25
refl 12059
law 12062
subst 12061 69 2709 2768 12063
= 12057 11458
refl 12056
law 12066
subst 12065 233 5 10531 12067
subst 12058 12059 11933 12064 12068
= 10618 10621
spec 9255 17 9256
spec 12070 5 12071
subst 12055 12056 11933 12069 12072
= 5457 11072
= 369 1
spec 6807 51 6808
= 1 10091
= 10091 1
= 10096 193
add0 17
law 12080
refl 11677
law 12082
subst 12079 11676 17 12081 12083
addS 17 0
law 12085
subst 12078 11677 168 12084 12086
refl 11671
law 12088
subst 12077 11671 168 12087 12089
subst 12075 11671 11653 12076 12090
refl 267
law 12092
subst 12074 168 11653 12091 12093
subst 12052 12053 11933 12073 12094
refl 12049
law 12096
subst 12051 267 11933 12095 12097
* 1 5457
= 11923 12099
subst 12100 369 9884 10109 11926
subst 11932 12049 11934 12098 12101
subst 11932 11934 11930 12048 12102
subst 11931 11922 11930 12103 11926
+ 5 9717
* 11653 12105
+ 17 9740
* 9884 12107
= 12108 1
+ 2709 11433
+ 12105 12110
+ 2711 11532
+ 12107 12112
= 12113 1
+ 9717 12110
+ 5 12115
+ 9740 12112
+ 17 12117
= 12118 25
= 12117 1
+ 2709 11954
+ 9740 11532
+ 2711 12122
= 12123 11136
refl 12121
law 12125
subst 12124 11954 11928 11958 12126
+ 9740 11136
+ 2711 11104
= 12128 12129
+ 9855 8
+ 9855 1
+ 5 12132
= 12131 12133
all 12134
spec 34 9717 1696
spec 12135 2709 12136
spec 12130 11433 12137
subst 12120 12121 11929 12127 12138
refl 12116
law 12140
subst 12119 12115 11929 12139 12141
+ 12107 1
+ 17 11104
= 12143 12144
spec 8990 9717 8991
spec 12145 12110 12146
subst 12114 12116 11930 12142 12147
* 51 12105
* 17 12105
+ 12149 12150
* 51 12107
* 112 12107
+ 12152 12153
= 12154 1
+ 12105 12150
+ 12107 12153
= 12157 12143
= 12153 1
+ 69 11568
* 112 9740
+ 419 12161
= 12162 1
+ 2709 11568
+ 2711 12161
= 12165 11136
= 12161 1
* 2709 112
spec 2777 112 2778
* 419 127
= 12170 9583
refl 11578
law 12172
subst 12171 69 2709 2768 12173
= 1 12170
spec 11476 112 11477
subst 12175 11578 11568 12176 12173
subst 12167 11578 12168 12174 12177
subst 12167 12168 11433 12169 12178
refl 12164
law 12180
subst 12166 11568 11433 12179 12181
+ 1 12161
= 12162 12183
refl 12160
law 12185
subst 12184 69 2709 2768 12186
subst 12163 12164 12110 12182 12187
* 112 25
+ 419 324
= 12189 12190
spec 9943 5 9944
spec 12191 9717 12192
subst 12159 12160 12110 12188 12193
refl 12156
law 12195
subst 12158 12150 12110 12194 12196
+ 1 12153
= 12154 12198
= 12152 1
+ 233 11237
* 51 9740
+ 4805 12202
= 12203 1
+ 5 11237
+ 17 12202
= 12206 25
spec 56 9717 1696
refl 12205
law 12209
subst 12207 11237 9717 12208 12210
+ 1 12202
= 12203 12212
refl 12201
law 12214
subst 12213 233 5 10531 12215
subst 12204 12205 12105 12211 12216
spec 10538 9717 10544
subst 12200 12201 12105 12217 12218
refl 12151
law 12220
subst 12199 12149 12105 12219 12221
subst 12155 12156 12111 12197 12222
spec 12070 12105 12071
subst 12109 12151 12111 12223 12224
subst 12109 12111 11930 12148 12225
* 11653 4156
* 9884 11768
= 12228 10618
= 11768 1
* 9884 5
* 9232 17
= 12232 1
+ 233 148
+ 4805 146
= 12235 1
+ 5 148
+ 17 146
= 12238 25
refl 12237
law 12240
subst 12239 148 9717 10472 12241
+ 1 146
= 12235 12243
refl 12234
law 12245
subst 12244 233 5 10531 12246
subst 12236 12237 12105 12242 12247
spec 10639 5 10640
subst 12233 12234 12105 12248 12249
= 11768 11072
refl 4156
law 12252
subst 12251 369 9884 10109 12253
subst 12230 12231 12105 12250 12254
refl 12227
law 12256
subst 12229 4156 12105 12255 12257
* 1 11768
= 11919 12259
refl 11913
law 12261
subst 12260 168 11653 12091 12262
subst 11921 12227 12106 12258 12263
subst 11921 12106 11930 12226 12264
subst 11921 11930 11922 12104 12265
subst 11921 11922 5705 11927 12266
subst 11920 11913 5705 12267 12262
* 7293 1
= 12269 11794
= 1 11916
= 11916 1
* 583 369
* 12273 5705
* 590 632
* 12275 7293
* 1 7293
= 12276 12277
spec 3694 369 3695
refl 12274
law 12280
subst 12278 12273 5705 12279 12281
= 1 12276
* 12275 1
* 590 642
= 12284 12285
spec 3725 369 3726
spec 12286 5705 12287
subst 12283 12274 11914 12288 12281
subst 12272 12274 11742 12282 12289
refl 11914
law 12291
subst 12271 11914 11742 12290 12292
refl 11743
law 12294
subst 12270 11742 11914 12293 12295
subst 11918 5705 11913 12268 12296
* 11768 1
* 6269 12298
* 11919 2691
= 12299 12300
* 6315 59
* 761 1
* 639 12303
= 12302 12304
all 12305
* 4643 59
* 948 70
= 12307 12308
all 12309
all 12310
spec 425 168 1696
spec 12311 583 12312
spec 12306 4156 12313
spec 12301 11777 12314
subst 11912 11915 11743 12297 12315
refl 11798
law 12317
subst 11911 11798 11743 12316 12318
refl 11792
law 12320
subst 11910 11743 11798 12319 12321
subst 11797 11800 11783 11908 12322
+ 11789 1
= 11790 12324
refl 11788
law 12326
subst 12325 11741 11744 1696 12327
subst 11791 11792 11783 12323 12328
+ 11770 1
* 7294 12330
+ 11789 11886
= 12331 12332
* 11758 8
+ 11759 11892
= 12334 12335
all 12336
spec 74 5706 1696
spec 12337 11778 12338
spec 12333 1 12339
subst 11786 11788 11783 12329 12340
mp 11784 11785 12341
intro 12342
mp 11776 11780 12343
intro 12344
mp 11767 1696 12345
intro 12346
gen 12347
mp 11747 11756 12348
intro 12349
dne 12350
mp 11740 1696 12351
intro 12352
gen 12353
mp 11636 11731 12354
intro 12355
dne 12356
mp 11633 1696 12357
intro 12358
gen 12359
mp 449 1696 12360
intro 12361
dne 12362
intro 12363
intro 12364
intro 12365
intro 12366
gen 12367
gen 12368
gen 12369
gen 12370
mp 472 11623 12371
intro 12372
* 2269 69
= 12374 1
* 112 83
* 112 69
* 127 12377
= 12378 1
* 112 10045
* 146 148
= 1 12381
spec 11989 70 11990
refl 421
law 12384
subst 12382 421 12380 12383 12385
= 12378 2357
= 12377 1
* 17 148
= 1 12389
= 12389 1
= 12389 70
refl 10045
law 12393
subst 12392 70 11072 11189 12394
subst 12391 11566 11429 11587 12395
subst 12390 10045 11429 12396 12394
* 17 64
= 11959 1
* 1 69
= 11968 59
refl 12400
law 12402
subst 12401 69 2709 2768 12403
* 11072 5
spec 11183 5 11184
* 70 5
= 11980 11072
refl 12407
law 12409
subst 12408 70 11072 11189 12410
= 1 11980
spec 2734 5 11194
subst 12412 12407 12398 12413 12410
subst 12399 12407 12405 12411 12414
subst 12399 12405 12400 12406 12415
subst 12399 12400 11429 12404 12416
= 12377 324
refl 83
law 12419
subst 12418 59 64 11164 12420
subst 12388 12398 11429 12417 12421
subst 12388 11429 10045 12397 12422
refl 12376
law 12424
subst 12387 83 10045 12423 12425
subst 12379 12380 421 12386 12426
spec 10446 59 10449
subst 12375 12376 421 12427 12428
gen 12429
gen 12430
gen 12431
gen 12432
mp 426 12373 12433
intro 12434
spec 408 1 1696
mp 315 12436 1696
* 17 11069
s 12438
= 975 12439
imp 12440 89
all 12441
imp 12442 89
s 59
* 6 12444
= 12445 412
spec 12441 12444 1696
s 64
* 193 12448
* 1 1
* 1 12450
s 12451
= 12449 12452
subst 2271 5 193 1696 2355
* 6 5
s 12455
* 5950 12456
= 12457 1
+ 12450 12451
+ 12450 12459
+ 12450 12460
+ 1 12461
+ 1 12462
+ 1 12463
+ 51 12464
+ 51 12465
* 193 193
* 193 12467
s 12468
* 6 6
* 6 12470
s 12471
= 1 12472
= 12472 1
+ 12465 51
+ 410 411
+ 410 12476
+ 410 12477
+ 5 12478
+ 5 12479
+ 5 12480
+ 51 12481
+ 12482 51
= 12483 1
+ 12464 51
+ 51 12485
+ 12481 51
+ 51 12487
= 12488 302
= 12487 1
+ 51 12463
+ 1 12491
spec 10574 12463 10576
+ 12463 51
+ 1 12494
+ 12480 51
+ 5 12496
= 12497 8
= 12496 1
+ 51 12462
+ 1 12500
spec 10574 12462 10576
+ 12462 51
+ 1 12503
+ 12479 51
+ 5 12505
= 12506 8
= 12505 1
+ 51 12461
+ 1 12509
spec 10574 12461 10576
+ 12461 51
+ 1 12512
+ 12478 51
+ 5 12514
= 12515 8
= 12514 1
+ 51 12460
+ 12450 12518
+ 410 302
+ 410 1
+ 51 12521
= 12520 12522
+ 11069 8
+ 11069 1
+ 5 12525
= 12524 12526
all 12527
spec 34 12450 1696
spec 12528 51 12529
spec 12523 12460 12530
+ 12460 51
+ 12450 12532
+ 12477 51
+ 410 12534
= 12535 12521
= 12534 1
+ 51 12459
+ 12450 12538
spec 12523 12459 12530
+ 12459 51
+ 12450 12541
+ 12476 51
+ 410 12543
= 12544 12521
= 12543 1
+ 51 12451
+ 12450 12547
spec 12523 12451 12530
+ 12451 51
+ 12450 12550
+ 411 51
+ 410 12552
= 12553 12521
+ 411 1
+ 1 411
= 12555 12556
spec 15 12451 1696
spec 12557 51 12558
refl 12551
law 12560
subst 12554 12550 12547 12559 12561
+ 12476 1
+ 410 12555
= 12563 12564
+ 11069 5
+ 12566 1
= 12567 12524
all 12568
spec 23 12450 1696
spec 12569 12451 12570
spec 12565 51 12571
subst 12546 12551 12548 12562 12572
subst 12546 12548 12538 12549 12573
refl 12542
law 12575
subst 12545 12541 12538 12574 12576
+ 12477 1
+ 410 12563
= 12578 12579
spec 12569 12459 12570
spec 12580 51 12581
subst 12537 12542 12539 12577 12582
subst 12537 12539 12518 12540 12583
refl 12533
law 12585
subst 12536 12532 12518 12584 12586
+ 12478 1
+ 410 12578
= 12588 12589
spec 12569 12460 12570
spec 12590 51 12591
subst 12517 12533 12519 12587 12592
subst 12517 12519 12509 12531 12593
refl 12513
law 12595
subst 12516 12512 12509 12594 12596
+ 12479 1
+ 5 12588
= 12598 12599
spec 22 12461 9032
spec 12600 51 12601
subst 12508 12513 12510 12597 12602
subst 12508 12510 12500 12511 12603
refl 12504
law 12605
subst 12507 12503 12500 12604 12606
+ 12480 1
+ 5 12598
= 12608 12609
spec 22 12462 9032
spec 12610 51 12611
subst 12499 12504 12501 12607 12612
subst 12499 12501 12491 12502 12613
refl 12495
law 12615
subst 12498 12494 12491 12614 12616
+ 12481 1
+ 5 12608
= 12618 12619
spec 22 12463 9032
spec 12620 51 12621
subst 12490 12495 12492 12617 12622
subst 12490 12492 12465 12493 12623
refl 12486
law 12625
subst 12489 12485 12465 12624 12626
+ 12482 1
+ 51 12618
= 12628 12629
spec 11119 12464 11120
spec 12630 51 12631
subst 12484 12486 12466 12627 12632
s 12465
= 1 12483
+ 12465 0
s 12636
+ 12482 0
s 12638
= 12639 193
add0 12465
law 12641
refl 12637
law 12643
subst 12640 12636 12465 12642 12644
addS 12465 0
law 12646
subst 12484 12637 12634 12645 12647
refl 12475
law 12649
subst 12635 12475 12634 12648 12650
= 12472 193
= 12471 1
+ 1 12450
+ 1 12654
+ 51 12655
* 302 12656
+ 5 410
+ 5 12658
+ 51 12659
* 9251 12660
= 12661 1
+ 1 12460
+ 12656 12663
+ 5 12477
+ 12660 12665
= 12666 1
+ 12655 12663
+ 51 12668
+ 12659 12665
+ 51 12670
= 12671 302
= 12670 1
+ 12654 12663
+ 1 12674
+ 12658 12665
+ 5 12676
= 12677 8
= 12676 1
+ 12450 12663
+ 1 12680
+ 410 12665
+ 5 12682
= 12683 8
+ 410 8
+ 5 12521
= 12685 12686
spec 12528 1 12529
spec 12687 12460 12688
refl 12681
law 12690
subst 12684 12680 12462 12689 12691
+ 12658 1
= 12693 12686
spec 22 12450 9032
spec 12694 12663 12695
subst 12679 12681 12463 12692 12696
refl 12675
law 12698
subst 12678 12674 12463 12697 12699
+ 12659 1
+ 5 12693
= 12701 12702
spec 22 12654 9032
spec 12703 12663 12704
subst 12673 12675 12464 12700 12705
refl 12669
law 12707
subst 12672 12668 12464 12706 12708
+ 12660 1
+ 51 12701
= 12710 12711
spec 11119 12655 11120
spec 12712 12663 12713
subst 12667 12669 12465 12709 12714
* 51 12656
* 1 12656
+ 12716 12717
* 51 12660
* 5 12660
+ 12719 12720
= 12721 1
+ 12656 12717
+ 12660 12720
= 12724 12710
= 12720 1
* 1 12655
+ 52 12727
* 5 12659
+ 9083 12729
= 12730 1
+ 1 12727
+ 5 12729
= 12733 8
= 12729 1
* 1 12654
+ 12450 12736
* 5 12658
+ 410 12738
= 12739 12521
* 5 8
+ 410 59
= 12741 12742
spec 73 1 9137
spec 12743 12450 12744
refl 12737
law 12746
subst 12740 12736 12459 12745 12747
spec 12743 12654 12744
subst 12735 12737 12460 12748 12749
refl 12732
law 12751
subst 12734 12727 12460 12750 12752
+ 1 12729
= 12730 12754
refl 12728
law 12756
subst 12755 52 1 9145 12757
subst 12731 12732 12663 12753 12758
spec 9152 12655 9153
subst 12726 12728 12663 12759 12760
refl 12723
law 12762
subst 12725 12717 12663 12761 12763
+ 1 12720
= 12721 12765
= 12719 1
* 51 12655
+ 11234 12768
* 51 12659
+ 11234 12770
= 12771 1
+ 51 12768
+ 51 12770
= 12774 302
= 12770 1
* 51 12654
+ 55 12777
* 51 12658
+ 233 12779
= 12780 1
+ 1 12777
+ 5 12779
= 12783 8
= 12779 1
* 51 12450
+ 55 12786
* 51 410
+ 233 12788
= 12789 1
+ 1 12786
+ 5 12788
= 12792 8
spec 56 12450 1696
refl 12791
law 12795
subst 12793 12786 12450 12794 12796
+ 1 12788
= 12789 12798
refl 12787
law 12800
subst 12799 55 1 9648 12801
subst 12790 12791 12654 12797 12802
spec 10542 1 10543
spec 10541 12450 12804
subst 12785 12787 12654 12803 12805
refl 12782
law 12807
subst 12784 12777 12654 12806 12808
+ 1 12779
= 12780 12810
refl 12778
law 12812
subst 12811 55 1 9648 12813
subst 12781 12782 12655 12809 12814
spec 10541 12654 12804
subst 12776 12778 12655 12815 12816
refl 12773
law 12818
subst 12775 12768 12655 12817 12819
+ 1 12770
= 12771 12821
refl 12769
law 12823
subst 12822 11234 51 11249 12824
subst 12772 12773 12656 12820 12825
spec 11256 12655 11257
subst 12767 12769 12656 12826 12827
refl 12718
law 12829
subst 12766 12716 12656 12828 12830
subst 12722 12723 12664 12764 12831
spec 9255 1 9256
spec 9254 12656 12833
subst 12662 12718 12664 12832 12834
subst 12662 12664 12465 12715 12835
* 302 12467
* 9251 12470
= 12838 9252
= 12470 1
* 302 302
* 9251 9251
= 12842 1
+ 302 12654
spec 11118 12654 11697
* 1 302
+ 11254 12846
* 51 9251
* 5 9251
+ 12848 12849
= 12850 1
+ 302 12846
+ 9251 12849
= 12853 11117
= 12849 1
+ 52 12450
+ 9083 410
+ 1 410
= 12857 12858
refl 12856
law 12860
subst 12859 52 1 9145 12861
spec 9152 1 9153
subst 12855 12856 12654 12862 12863
refl 12852
law 12865
subst 12854 12846 12654 12864 12866
+ 1 12849
= 12850 12868
= 12848 1
+ 11234 233
= 12871 1
+ 51 55
+ 51 233
= 12874 302
refl 12873
law 12876
subst 12875 55 1 9648 12877
+ 1 233
= 12871 12879
refl 11255
law 12881
subst 12880 11234 51 11249 12882
subst 12872 12873 302 12878 12883
spec 11256 1 11257
subst 12870 11255 302 12884 12885
refl 12847
law 12887
subst 12869 11254 302 12886 12888
subst 12851 12852 12844 12867 12889
spec 9254 302 12833
subst 12843 12847 12844 12890 12891
subst 12843 12844 12656 12845 12892
* 302 193
* 9251 6
= 12895 9252
refl 12894
law 12897
subst 12896 193 302 11720 12898
* 1 6
= 12470 12900
refl 12467
law 12902
subst 12901 193 302 11720 12903
subst 12840 12894 12841 12899 12904
subst 12840 12841 12656 12893 12905
refl 12837
law 12907
subst 12839 12467 12656 12906 12908
* 1 12470
= 12471 12910
refl 12468
law 12912
subst 12911 193 302 11720 12913
subst 12653 12837 12657 12909 12914
subst 12653 12657 12465 12836 12915
refl 12469
law 12917
subst 12652 12468 12465 12916 12918
subst 12474 12634 12475 12651 12919
subst 12474 12475 12466 12633 12920
subst 12473 12469 12466 12921 12918
+ 51 302
+ 51 12654
* 12923 12924
+ 51 9251
+ 51 12658
* 12926 12927
= 12928 1
+ 1 12663
+ 51 12930
+ 12924 12931
+ 5 12665
+ 51 12933
+ 12927 12934
= 12935 1
+ 12654 12931
+ 51 12937
+ 12658 12934
+ 51 12939
= 12940 302
= 12939 1
+ 12450 12931
+ 1 12943
+ 410 12934
+ 5 12945
= 12946 8
= 12945 1
+ 12450 12930
+ 51 12949
+ 410 12933
+ 51 12951
= 12952 302
= 12951 1
spec 12687 12663 12688
subst 12954 12681 12463 12692 12955
refl 12950
law 12957
subst 12953 12949 12463 12956 12958
spec 12523 12930 12530
subst 12948 12950 12491 12959 12960
refl 12944
law 12962
subst 12947 12943 12491 12961 12963
spec 12694 12931 12695
subst 12942 12944 12492 12964 12965
subst 12942 12492 12465 12493 12966
refl 12938
law 12968
subst 12941 12937 12465 12967 12969
+ 12927 1
+ 51 12693
= 12971 12972
spec 11119 12654 11120
spec 12973 12931 12974
subst 12936 12938 12466 12970 12975
* 51 12924
* 302 12924
+ 12977 12978
* 51 12927
* 9251 12927
+ 12980 12981
= 12982 1
+ 12924 12978
+ 12927 12981
= 12985 12971
= 12981 1
+ 1 12459
+ 12924 12988
+ 5 12476
+ 12927 12990
= 12991 1
+ 12654 12988
+ 51 12993
+ 12658 12990
+ 51 12995
= 12996 302
= 12995 1
+ 12450 12988
+ 1 12999
+ 410 12990
+ 5 13001
= 13002 8
spec 12687 12459 12688
refl 13000
law 13005
subst 13003 12999 12663 13004 13006
spec 12694 12988 12695
subst 12998 13000 12930 13007 13008
refl 12994
law 13010
subst 12997 12993 12930 13009 13011
spec 12973 12988 12974
subst 12992 12994 12931 13012 13013
* 1 12924
+ 12977 13015
* 5 12927
+ 12980 13017
= 13018 1
+ 12924 13015
+ 12927 13017
= 13021 12971
= 13017 1
+ 52 12736
+ 9083 12738
= 13025 1
+ 1 12736
+ 5 12738
= 13028 8
refl 13027
law 13030
subst 13029 12736 12459 12745 13031
+ 1 12738
= 13025 13033
refl 13024
law 13035
subst 13034 52 1 9145 13036
subst 13026 13027 12988 13032 13037
spec 9152 12654 9153
subst 13023 13024 12988 13038 13039
refl 13020
law 13041
subst 13022 13015 12988 13040 13042
+ 1 13017
= 13018 13044
= 12980 1
+ 11234 12777
+ 11234 12779
= 13048 1
+ 51 12777
+ 51 12779
= 13051 302
refl 13050
law 13053
subst 13052 12777 12654 12806 13054
= 13048 12810
refl 13047
law 13057
subst 13056 11234 51 11249 13058
subst 13049 13050 12924 13055 13059
spec 11256 12654 11257
subst 13046 13047 12924 13060 13061
refl 13016
law 13063
subst 13045 12977 12924 13062 13064
subst 13019 13020 12989 13043 13065
spec 9254 12924 12833
subst 12987 13016 12989 13066 13067
subst 12987 12989 12931 13014 13068
refl 12984
law 13070
subst 12986 12978 12931 13069 13071
+ 1 12981
= 12982 13073
refl 12979
law 13075
subst 13074 12977 12924 13062 13076
subst 12983 12984 12932 13072 13077
* 12926 1
+ 55 9252
= 13079 13080
spec 9255 302 9256
spec 13081 12924 13082
subst 12929 12979 12932 13078 13083
subst 12929 12932 12466 12976 13084
* 193 1
s 13086
* 12923 13087
* 12926 12456
= 13089 13079
= 12456 1
+ 12654 51
+ 12658 51
= 13093 1
+ 51 12450
+ 1 13095
spec 10574 12450 10576
+ 12450 51
+ 1 13098
+ 410 51
+ 5 13100
= 13101 8
= 12521 12858
spec 15 12450 1696
spec 13103 51 13104
refl 13099
law 13106
subst 13102 13098 13095 13105 13107
spec 12694 51 12695
subst 13094 13099 13096 13108 13109
subst 13094 13096 12924 13097 13110
s 12654
= 1 13093
+ 12654 0
s 13114
+ 12658 0
s 13116
= 13117 193
add0 12654
law 13119
refl 13115
law 13121
subst 13118 13114 12654 13120 13122
addS 12654 0
law 13124
subst 13094 13115 13112 13123 13125
refl 13092
law 13127
subst 13113 13092 13112 13126 13128
= 12456 193
= 12455 1
* 302 1
* 9251 5
= 13133 1
+ 55 12450
+ 233 410
= 13136 12858
refl 13135
law 13138
subst 13137 55 1 9648 13139
spec 9254 1 12833
subst 13134 13135 12654 13140 13141
= 12455 64
refl 13086
law 13144
subst 13143 193 302 11720 13145
subst 13131 13132 12654 13142 13146
refl 13087
law 13148
subst 13130 13086 12654 13147 13149
subst 13091 13112 13092 13129 13150
subst 13091 13092 12924 13111 13151
refl 13088
law 13153
subst 13090 13087 12924 13152 13154
* 1 12456
= 12457 13156
s 193
= 5950 1
+ 302 51
+ 9251 51
= 13161 1
+ 51 11701
+ 51 11669
= 13164 302
refl 13163
law 13166
subst 13165 11701 302 11703 13167
spec 11118 51 11697
subst 13162 13163 12923 13168 13169
s 302
= 1 13161
+ 302 0
s 13173
+ 9251 0
s 13175
= 13176 193
add0 302
law 13178
refl 13174
law 13180
subst 13177 13173 302 13179 13181
addS 302 0
law 13183
subst 13162 13174 13171 13182 13184
refl 13160
law 13186
subst 13172 13160 13171 13185 13187
= 5950 193
refl 13158
law 13190
subst 13189 193 302 11720 13191
subst 13159 13171 13160 13188 13192
subst 13159 13160 12923 13170 13193
* 13158 13087
refl 13195
law 13196
subst 13157 13158 12923 13194 13197
subst 12458 13088 12925 13155 13198
subst 12458 12925 12466 13085 13199
subst 12458 12466 12469 12922 13200
subst 12453 193 5 12454 13201
mp 12446 12447 13202
intro 13203
mp 12443 1696 13204
intro 13205
gen 13206
mp 196 12437 13207
intro 13208
dne 13209
intro 13210
gen 13211
mp 418 12435 13212
intro 13213
spec 198 1 1696
spec 2622 1 2623
mp 315 13216 1696
subst 2359 1 0 1696 2511
mp 2620 13217 13218
intro 13219
mp 192 13215 13220
intro 13221
gen 13222
mp 409 13214 13223
intro 13224
imp 396 89
all 13226
= 7680 17
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 687 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
* 193 5
spec 386 13238 1696
spec 13237 17 13239
imp 695 89
all 13241
imp 13242 89
spec 13241 1 1696
imp 7687 695
* 452 1
+ 13246 5
= 13247 583
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 5422 13252
imp 13253 89
imp 13254 5431
all 13255
= 389 590
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 257 13261
imp 13262 89
= 590 259
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 257 13268
imp 13269 89
imp 13263 13270
all 13271
all 13272
spec 400 112 1696
spec 13273 17 13274
spec 13256 5 13275
spec 13245 1 13276
mp 396 13277 1696
mp 266 13244 13278
intro 13279
mp 13243 1696 13280
intro 13281
gen 13282
mp 13227 13240 13283
intro 13284
dne 13285
gen 13286
gen 13287
gen 13288
mp 407 13225 13289
intro 13290
mp 395 1696 7826
intro 13292
dne 13293
mp 257 1696 13294
mp 393 1696 1696
intro 13296
intro 13297
mp 395 1696 13298
intro 13299
dne 13300
spec 535 1 1696
= 1 7839
subst 13303 389 127 1696 7847
subst 2268 389 259 7848 13304
mp 260 13302 13305
intro 13306
mp 537 1696 13307
intro 13308
gen 13309
mp 392 13301 13310
intro 13311
dne 13312
mp 263 13295 13313
intro 13314
intro 13315
gen 13316
gen 13317
gen 13318
gen 13319
mp 401 13291 13320
intro 13321
= 375 168
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 373 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 385 13332
all 13333
= 7 168
imp 13335 89
all 13336
imp 13337 89
+ 975 5
= 13339 0
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13338 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
ind 385
+ 58 0
= 13351 0
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 306 13356
imp 13357 89
spec 13347 0 1696
mp 306 1696 11638
* 193 0
+ 13361 0
= 13362 0
spec 13353 0 1696
* 6 0
+ 13365 0
= 13366 1
mul0 193
law 13368
add0 13361
law 13370
subst 13367 13361 0 13369 13371
mp 13363 13364 13372
intro 13373
mp 13355 13360 13374
intro 13375
mp 13358 13359 13376
intro 13377
mp 13349 13350 13378
+ 642 5
= 13380 369
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 10737 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
mp 379 1696 1696
intro 13391
intro 13392
mp 381 1696 13393
intro 13394
dne 13395
+ 4631 5
= 13397 632
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 10828 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
= 6 369
imp 13408 89
= 5645 632
imp 13410 89
all 13411
imp 13412 89
+ 642 168
= 13414 369
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13413 13419
imp 13420 89
spec 13405 6 1696
imp 11668 89
= 5650 5
imp 13424 89
all 13425
imp 13426 89
imp 13423 13427
imp 2236 13428
spec 210 6 1696
spec 13429 369 13430
mp 7013 13431 1696
mp 13409 13432 1696
mp 13413 1696 13433
+ 374 6
= 13435 168
spec 13416 1 1696
+ 639 168
= 13438 1
s 375
s 7869
= 13441 193
refl 13440
law 13443
subst 13442 375 17 1696 13444
addS 374 5
law 13446
subst 13439 13440 168 13445 13447
mp 13436 13437 13448
intro 13449
mp 13418 13434 13450
intro 13451
mp 13421 13422 13452
intro 13453
mp 13407 1696 13454
intro 13455
+ 642 0
= 13457 369
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 4388 13462
imp 13463 89
spec 13405 0 1696
spec 306 112 1696
mp 4388 1696 13466
* 369 193
+ 13468 0
= 13469 168
spec 13459 193 1696
+ 8299 0
= 13472 1
+ 374 369
= 8144 1
+ 64 1
+ 64 168
= 13476 13477
= 1 632
= 1 168
refl 6
law 13481
subst 13480 6 369 1696 13482
refl 369
law 13484
subst 13479 369 6 13483 13485
+ 58 6
refl 13487
law 13488
subst 13478 6 369 13486 13489
subst 13475 13435 168 13448 13490
mulS 369 1
law 13492
add0 13468
law 13494
subst 13473 13468 13474 13493 13495
subst 13473 13474 168 13491 13496
mp 13470 13471 13497
intro 13498
mp 13461 13467 13499
intro 13500
mp 13464 13465 13501
intro 13502
mp 13407 1696 13503
intro 13504
mp 13409 13456 13505
intro 13506
dne 13507
mp 13407 1696 13508
intro 13509
gen 13510
mp 378 13396 13511
intro 13512
dne 13513
intro 13514
mp 381 1696 8034
intro 13516
dne 13517
mp 373 13515 13518
mp 13390 1696 13519
intro 13520
gen 13521
mp 384 1696 13522
intro 13523
dne 13524
intro 13525
gen 13526
mp 13334 13379 13527
gen 13528
mp 387 13322 13529
intro 13530
= 8 369
imp 13532 89
all 13533
imp 13534 89
imp 13535 354
imp 315 13536
all 13537
imp 13538 358
imp 13539 89
imp 13540 89
imp 315 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 366 13546
all 13547
imp 216 89
all 13549
imp 13550 89
imp 13551 354
imp 315 13552
all 13553
imp 13554 200
imp 13555 89
imp 13556 89
imp 315 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
ind 366
= 59 168
imp 13564 89
all 13565
imp 13566 89
imp 13551 13567
imp 315 13568
all 13569
imp 102 89
imp 13570 13571
imp 13572 89
imp 13573 89
imp 306 13574
imp 13575 89
spec 13560 193 1696
= 302 0
imp 13578 89
all 13579
imp 13580 89
spec 181 0 1696
imp 108 315
imp 311 13583
all 13584
spec 125 51 1696
spec 13585 1 13586
spec 13584 0 13587
mp 315 13588 1696
mp 13551 13589 1696
mp 13581 13582 13590
intro 13591
dne 13592
intro 13593
intro 13594
gen 13595
mp 13570 1696 13596
mp 102 13597 7662
intro 13598
mp 13573 13360 13599
intro 13600
mp 13576 13577 13601
intro 13602
mp 13562 13563 13603
= 8 632
imp 13605 89
all 13606
imp 13607 89
imp 13608 354
imp 315 13609
all 13610
imp 706 89
imp 13611 13612
imp 13613 89
imp 13614 89
imp 315 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
* 5 168
= 302 13621
imp 13622 89
all 13623
imp 13624 89
* 17 369
= 59 13626
imp 13627 89
all 13628
imp 13629 89
imp 13535 13630
imp 315 13631
all 13632
= 113 13621
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13633 13638
imp 13639 89
imp 13640 89
imp 13625 13641
imp 13642 89
spec 13618 12900 1696
= 302 168
imp 13645 89
all 13646
imp 13647 89
spec 322 1 1696
spec 321 6 13649
mp 315 13650 1696
spec 306 5 1696
mp 13648 13651 13652
mp 13625 1696 13653
imp 13480 89
= 70 112
imp 13656 89
all 13657
imp 13658 89
= 70 148
imp 13660 89
all 13661
imp 13662 89
imp 13659 13663
spec 335 1 1696
spec 334 5 13665
spec 13664 168 13666
imp 434 487
imp 315 13668
spec 13669 1 1696
mp 315 13670 1696
spec 337 17 10951
spec 209 168 8392
mp 13535 13673 1696
mp 13655 13674 1696
mp 373 13672 13675
mp 350 13671 13676
mp 354 13667 13677
mp 13630 1696 13678
intro 13679
= 64 13621
spec 13628 5 1696
= 11072 13626
subst 2359 1 168 1696 2511
* 1 369
= 374 13685
spec 66 168 1696
spec 13686 5 13687
subst 13683 168 1 13684 13688
mp 13681 13682 13689
intro 13690
mp 13630 1696 13691
intro 13692
mp 13655 13680 13693
intro 13694
dne 13695
intro 13696
intro 13697
gen 13698
mp 13633 1696 13699
= 8 13621
imp 13701 89
all 13702
imp 13703 89
spec 6799 1 6800
spec 8559 12900 13705
mp 121 13706 1696
spec 345 1 1696
spec 344 6 13708
mp 13648 13709 13652
mp 13704 13707 13710
mp 13637 13700 13711
intro 13712
mp 13640 13654 13713
intro 13714
mp 13643 13644 13715
intro 13716
intro 13717
mp 121 1696 1696
intro 13719
intro 13720
mp 359 1696 13721
intro 13722
dne 13723
mp 121 13718 13724
intro 13725
mp 357 1696 1696
intro 13727
intro 13728
mp 359 1696 13729
intro 13730
dne 13731
mp 357 13726 13732
intro 13733
mp 360 1696 1696
intro 13735
intro 13736
mp 362 1696 13737
intro 13738
dne 13739
mp 360 13734 13740
intro 13741
mp 362 1696 6970
intro 13743
dne 13744
mp 315 13742 13745
intro 13746
mp 363 13747 1696
mp 13620 1696 13748
intro 13749
gen 13750
mp 365 1696 13751
intro 13752
dne 13753
intro 13754
gen 13755
mp 13548 13604 13756
gen 13757
mp 368 13531 13758
intro 13759
+ 9086 1
= 13761 69
imp 13762 89
all 13763
imp 13764 89
= 25 9086
imp 13766 89
all 13767
imp 13768 89
= 113 9929
imp 13770 89
all 13771
imp 13772 89
+ 9929 1
= 13774 5
imp 13775 89
all 13776
imp 13777 89
imp 13778 121
imp 13773 13779
spec 8560 9083 8561
spec 13780 59 13781
= 5 9083
spec 8399 9083 8400
= 1 9086
refl 9083
law 13786
subst 13785 9083 5 9109 13787
mp 13783 13784 13788
mp 13769 13782 13789
= 13774 148
imp 13791 89
all 13792
imp 13793 89
imp 315 13794
imp 10759 13795
= 147 9940
imp 13797 89
all 13798
imp 13799 89
imp 108 13800
imp 8610 13801
all 13802
= 1733 112
imp 13804 89
all 13805
imp 13806 89
+ 2714 1
= 13808 148
imp 13809 89
all 13810
imp 13811 89
imp 108 13812
imp 13807 13813
all 13814
all 13815
spec 157 5 1696
spec 13816 5 13817
spec 13803 51 13818
spec 13796 1 13819
mp 7005 13820 7007
mp 315 13821 1696
mp 13765 13790 13822
intro 13823
gen 13824
gen 13825
mp 346 13760 13826
intro 13827
+ 11671 1
= 13829 11669
imp 13830 89
all 13831
imp 13832 89
= 9807 18
imp 13834 89
all 13835
imp 13836 89
imp 13837 8557
all 13838
spec 166 5 1696
spec 13839 1 13840
spec 164 51 13841
= 169 11669
imp 13843 89
all 13844
imp 13845 89
= 13829 168
imp 13847 89
all 13848
imp 13849 89
+ 10091 1
= 13851 369
imp 13852 89
all 13853
imp 13854 89
= 13851 5
imp 13856 89
all 13857
imp 13858 89
imp 2236 13859
imp 13855 13860
+ 9263 1
= 13862 17
imp 13863 89
all 13864
imp 13865 89
= 13862 5
imp 13867 89
all 13868
imp 13869 89
imp 108 13870
imp 13866 13871
all 13872
spec 125 11669 1696
spec 13873 6 13874
spec 13861 11701 13875
= 11669 6
imp 11673 13859
spec 110 11669 1696
spec 13878 6 13879
subst 13480 6 9251 11690 13482
subst 11673 9251 6 13881 11670
mp 13877 13880 13882
mp 13850 13876 13883
= 7 11669
imp 13885 89
all 13886
imp 13887 89
= 736 168
imp 13889 89
all 13890
imp 13891 89
imp 186 2236
imp 13892 13893
spec 2249 193 2250
spec 13894 11701 13895
mp 173 13896 1696
= 193 11701
imp 11700 186
spec 110 193 1696
spec 13899 11701 13900
subst 11704 11701 302 11703 11718
subst 11700 302 11701 13902 11720
mp 13898 13901 13903
mp 13888 13897 13904
mp 13846 13884 13905
mp 13833 13842 13906
intro 13907
gen 13908
gen 13909
mp 339 13828 13910
intro 13911
= 2357 419
imp 13913 89
all 13914
imp 13915 89
* 112 64
= 13917 69
spec 13914 64 1696
* 127 2709
= 13920 1
* 324 5
* 9940 17
= 13923 11072
refl 13922
law 13925
subst 13924 324 17 1696 13926
= 1 13923
spec 10447 1 10448
spec 9975 5 13929
subst 13928 13922 13917 13930 13926
subst 13921 13922 69 13927 13931
mp 13918 13919 13932
intro 13933
mp 13916 1696 13934
intro 13935
gen 13936
mp 327 1696 13937
intro 13938
dne 13939
intro 13940
gen 13941
gen 13942
gen 13943
mp 336 13912 13944
intro 13945
+ 11234 1
= 13947 69
imp 13948 89
all 13949
imp 13950 89
= 302 11234
imp 13952 89
all 13953
imp 13954 89
= 13947 5
imp 13956 89
all 13957
imp 13958 89
imp 13959 315
imp 13955 13960
spec 13585 11234 13586
spec 13961 59 13962
= 51 11234
= 51 1
imp 13965 315
spec 110 51 1696
spec 13966 11234 13967
= 1 11234
refl 11234
law 13970
subst 13969 11234 51 11249 13971
mp 13964 13968 13972
mp 13955 13963 13973
= 13947 148
imp 13975 89
all 13976
imp 13977 89
imp 315 13978
imp 564 13979
= 8621 9940
imp 13981 89
all 13982
imp 13983 89
imp 108 13984
imp 430 13985
all 13986
spec 8636 5 8637
spec 13987 51 13988
spec 13980 1 13989
mp 311 13990 1696
mp 315 13991 1696
mp 13951 13974 13992
intro 13993
intro 13994
gen 13995
gen 13996
mp 323 13946 13997
intro 13998
imp 97 306
spec 175 0 1696
spec 14000 1 14001
mp 97 14002 10719
gen 14003
mp 307 13999 14004
intro 14005
= 51 240
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
imp 238 14011
imp 14012 89
= 51 259
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 257 14018
imp 14019 89
= 51 278
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 276 14025
imp 14026 89
imp 14020 14027
imp 251 14028
all 14029
all 14030
imp 14013 89
imp 14031 14032
imp 14033 89
imp 14034 89
imp 14013 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
spec 299 51 1696
s 11234
= 232 14042
imp 14043 89
all 14044
imp 14045 89
* 1 14042
+ 14047 51
= 51 14048
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14046 14053
imp 14054 89
* 168 51
s 14056
= 7 14057
imp 14058 89
all 14059
imp 14060 89
* 1 14057
+ 14062 5
= 51 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14061 14068
imp 14069 89
* 270 51
s 14071
= 269 14072
imp 14073 89
all 14074
imp 14075 89
* 1 14072
+ 14077 267
= 51 14078
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
imp 14076 14083
imp 14084 89
imp 14070 14085
imp 251 14086
all 14087
all 14088
imp 14055 89
imp 14089 14090
imp 14091 89
imp 14092 89
imp 14055 14093
imp 14094 89
spec 14038 51 1696
+ 231 0
= 14097 14042
spec 14044 0 1696
= 14097 1
+ 51 51
= 1 14042
= 14042 1
= 1 14101
= 14101 1
+ 51 0
s 14106
= 14107 193
add0 51
law 14109
refl 14107
law 14111
subst 14108 14106 51 14110 14112
addS 51 0
law 14114
subst 14105 14107 231 14113 14115
refl 14101
law 14117
subst 14104 14101 231 14116 14118
= 14042 193
refl 14042
law 14121
subst 14120 11234 51 11249 14122
subst 14103 231 14101 14119 14123
subst 14102 14042 14101 14124 14122
+ 14101 0
add0 14101
law 14127
= 14097 11706
refl 14097
law 14130
subst 14129 231 14101 14119 14131
subst 14100 14126 14101 14128 14132
subst 14100 14101 14042 14125 14133
mp 14098 14099 14134
intro 14135
mp 14046 1696 14136
* 0 14042
+ 14138 51
= 51 14139
spec 14050 0 1696
= 1 14139
= 14139 1
+ 0 51
spec 3 51 1696
= 14139 11701
= 14138 1
* 0 14101
spec 49 14101 1696
= 14138 48
refl 14138
law 14151
subst 14150 14042 14101 14124 14152
subst 14147 14148 0 14149 14153
refl 14139
law 14155
subst 14146 14138 0 14154 14156
subst 14143 14144 51 14145 14157
subst 14142 14139 51 14158 14156
mp 14140 14141 14159
intro 14160
mp 14052 14137 14161
intro 14162
mp 14055 1696 14163
mp 14089 1696 7064
mp 14055 14165 14163
intro 14166
mp 14092 14164 14167
intro 14168
mp 14095 14096 14169
intro 14170
mp 14040 14041 14171
intro 14172
mp 301 14006 14173
intro 14174
imp 117 89
= 221 220
* 112 193
= 220 14178
= 17 112
imp 14179 14180
imp 1311 14181
= 14178 221
= 112 5
imp 14183 14184
imp 8557 14185
all 14186
spec 226 5 1696
spec 14187 17 14188
spec 14182 1 14189
imp 13612 434
spec 206 17 1696
spec 14191 5 14192
mp 14176 14193 1696
mp 446 14190 14194
* 112 6
= 1 14196
refl 220
law 14198
subst 14197 220 221 1696 14199
mp 14177 14195 14200
subst 2271 5 17 14201 2355
mp 37 1696 14202
intro 14203
= 14178 220
imp 14205 2607
imp 132 14206
* 127 193
= 14208 221
= 127 5
imp 14209 14210
imp 6796 14211
all 14212
spec 226 17 1696
spec 14213 5 14214
spec 14207 1 14215
mp 117 14216 1696
mp 222 14217 1696
mp 37 1696 14218
intro 14219
mp 14176 14204 14220
intro 14221
dne 14222
intro 14223
gen 14224
gen 14225
gen 14226
mp 230 14175 14227
intro 14228
= 12900 0
= 127 128
= 1 9269
refl 10095
law 14233
subst 14232 10095 112 10099 14234
subst 14231 0 1 13218 14235
subst 2700 113 17 1696 14236
intro 14237
= 13476 0
= 9758 0
imp 14240 191
spec 218 64 1696
spec 14241 1 14242
+ 2709 5
= 14244 1
= 1 13621
mulS 1 5
law 14247
refl 12900
law 14249
subst 14246 12900 13476 14248 14250
subst 14245 12900 0 1696 14251
mp 14239 14243 14252
mp 191 14238 14253
intro 14254
+ 14196 12900
+ 14196 0
= 14256 14257
+ 1 13621
= 14259 11706
= 13621 0
imp 14260 14261
+ 1 13626
= 14263 13
= 13626 5
imp 14264 14265
all 14266
spec 46 12900 1696
spec 14267 0 14268
spec 14262 14196 14269
* 127 168
+ 14271 13621
= 14272 1
* 113 6
* 6611 168
= 14275 1
* 17 6
* 112 168
= 14278 1
+ 14271 0
= 1 14280
add0 14196
law 14282
refl 14257
law 14284
subst 14281 14257 14196 14283 14285
= 1 14271
refl 14196
law 14288
subst 14287 14196 14277 1696 14289
subst 14279 14196 14257 14286 14290
* 1 168
= 14275 14292
refl 14274
law 14294
subst 14293 113 17 1696 14295
subst 14276 14277 14257 14291 14296
+ 9717 112
+ 64 14298
+ 1 14299
= 1 14275
* 6806 9251
+ 5 127
* 14303 11653
= 14304 1
+ 1 64
+ 14306 14298
+ 11933 1
+ 5 9758
= 14308 14309
spec 22 64 9032
spec 14310 14298 14311
* 1 9251
* 112 9251
+ 14313 14314
* 5 11653
* 127 11653
+ 14316 14317
= 14318 1
+ 14306 14314
+ 11933 14317
= 14321 14308
= 14317 1
+ 112 9717
spec 9488 9717 9489
+ 9929 148
* 127 51
+ 14327 146
= 14328 1
+ 112 148
+ 127 146
= 14331 128
refl 14330
law 14333
subst 14332 148 9717 10472 14334
= 14328 12243
spec 53 112 1696
refl 14326
law 14338
subst 14336 9929 112 14337 14339
subst 14329 14330 14324 14335 14340
* 127 302
+ 14327 2357
= 14342 14343
spec 12011 51 12012
spec 14344 5 14345
subst 14323 14326 14324 14341 14346
subst 14323 14324 14298 14325 14347
refl 14320
law 14349
subst 14322 14314 14298 14348 14350
+ 1 14317
= 14318 14352
= 14316 1
+ 52 64
+ 9083 2709
+ 1 2709
= 14356 14357
refl 14355
law 14359
subst 14358 52 1 9145 14360
spec 9152 5 9153
subst 14354 14355 14306 14361 14362
refl 14315
law 14364
subst 14353 14313 14306 14363 14365
subst 14319 14320 14307 14351 14366
* 14303 1
+ 59 2357
= 14368 14369
spec 79 112 9163
spec 14370 9251 14371
subst 14305 14315 14307 14367 14372
subst 14305 14307 14300 14312 14373
* 6806 6
* 14303 168
= 14376 14368
refl 14375
law 14378
subst 14377 6 9251 11690 14379
spec 9488 1 9489
subst 14293 113 6806 14381 14295
subst 14276 14375 14302 14380 14382
subst 14276 14302 14300 14374 14383
subst 14301 14274 14300 14384 14295
+ 14298 14306
+ 9740 127
+ 14387 11933
= 14388 1
+ 64 112
+ 1 14390
+ 9717 14391
+ 2709 127
+ 5 14393
+ 9740 14394
= 14395 1
+ 9717 14390
+ 1 14397
+ 9740 14393
+ 5 14399
= 14400 8
+ 9740 9758
+ 2709 11104
= 14402 14403
spec 12135 64 12136
spec 14404 112 14405
refl 14398
law 14407
subst 14401 14397 14299 14406 14408
spec 12135 1 12136
spec 11106 14390 14410
subst 14396 14398 14300 14409 14411
+ 112 14306
+ 9717 14413
+ 127 11933
+ 9740 14415
= 14416 11104
= 14415 1
+ 112 64
+ 1 14419
+ 127 2709
+ 5 14421
= 14422 8
spec 9488 64 9489
refl 14420
law 14425
subst 14423 14419 14390 14424 14426
spec 9510 64 9511
subst 14418 14420 14391 14427 14428
refl 14414
law 14430
subst 14417 14413 14391 14429 14431
+ 14387 1
+ 9740 128
= 14433 14434
+ 9855 5
+ 14436 1
= 14437 12131
all 14438
spec 23 9717 1696
spec 14439 112 14440
spec 14435 14306 14441
subst 14389 14414 14392 14432 14442
subst 14389 14392 14300 14412 14443
+ 14298 12900
+ 14387 13621
= 14446 14433
= 13621 1
= 13621 59
subst 14449 6 9251 11690 14250
subst 14448 14313 14306 14363 14450
refl 14445
law 14452
subst 14447 12900 14306 14451 14453
= 14272 14259
= 14271 1
= 14271 2357
subst 14457 6 9251 11690 14289
subst 14456 14314 14298 14348 14458
refl 14256
law 14460
subst 14455 14196 14298 14459 14461
subst 14273 14445 14386 14454 14462
subst 14273 14386 14300 14444 14463
subst 14273 14300 14274 14385 14464
subst 14273 14274 14257 14297 14465
mp 14258 14270 14466
mp 14230 14255 14467
mp 2607 1696 14468
intro 14469
gen 14470
mp 116 1696 14471
intro 14472
dne 14473
intro 14474
intro 14475
gen 14476
gen 14477
gen 14478
mp 227 14229 14479
intro 14480
+ 5 193
= 14482 0
= 193 0
imp 14483 14484
imp 217 14485
all 14486
= 11706 0
imp 14488 1599
ind 217
mp 14489 14490 2226
= 9 0
nz 8
law 14493
s 18
= 14495 1
+ 17 6
= 1 14497
addS 5 1
law 14499
refl 14482
law 14501
subst 14498 14482 9 14500 14502
subst 14496 14482 0 1696 14503
mp 14492 14494 14504
intro 14505
dne 14506
intro 14507
intro 14508
gen 14509
mp 14487 14491 14510
gen 14511
mp 219 14481 14512
intro 14513
spec 5931 1 5932
mp 108 14515 1696
mp 187 14516 1696
mp 186 2252 14517
mp 204 14518 1696
mp 2231 2232 14519
intro 14520
dne 14521
intro 14522
intro 14523
gen 14524
gen 14525
mp 215 14514 14526
intro 14527
mp 192 13215 1696
spec 1303 1 1696
+ 632 5
= 14531 1
= 1 133
refl 135
law 14534
subst 14533 135 17 1696 14535
subst 4645 17 135 14536 4653
= 14531 128
+ 51 6806
+ 112 193
+ 127 6
= 1 14541
= 14541 1
+ 112 302
+ 127 9251
= 14545 1
+ 51 113
+ 51 6611
= 14548 302
refl 14547
law 14550
subst 14549 113 6806 14381 14551
+ 127 302
+ 51 128
= 14553 14554
spec 9500 51 9501
spec 14555 1 14556
subst 14546 14547 14539 14552 14557
= 14541 128
refl 14540
law 14560
subst 14559 193 302 11720 14561
subst 14543 14544 14539 14558 14562
subst 14542 14540 14539 14563 14561
+ 9884 1
+ 9232 5
= 14566 1
+ 9232 1
= 14568 14554
spec 11119 112 11120
spec 14569 1 14570
subst 14567 14547 14539 14552 14571
= 14531 13
refl 736
law 14574
subst 14573 369 9884 10109 14575
subst 14532 14565 14539 14572 14576
subst 14532 14539 14540 14564 14577
subst 14538 193 5 12454 14578
subst 14532 135 17 14537 14579
mp 1264 14530 14580
intro 14581
mp 1305 1696 14582
intro 14583
gen 14584
mp 196 14529 14585
intro 14586
dne 14587
mp 1267 1696 14588
intro 14589
= 112 113
= 1 10095
refl 11676
law 14593
subst 14592 11676 17 12081 14594
subst 14591 0 1 13218 14595
subst 5198 25 5 1696 14596
mp 37 1696 14597
intro 14598
dne 14599
mp 1267 1696 14600
intro 14601
mp 192 14590 14602
intro 14603
dne 14604
mp 1267 1696 14605
intro 14606
gen 14607
mp 107 1696 14608
intro 14609
dne 14610
intro 14611
intro 14612
gen 14613
gen 14614
mp 211 14528 14615
intro 14616
= 8 168
imp 14618 89
all 14619
imp 14620 89
imp 1015 14621
all 14622
imp 206 14623
all 14624
imp 97 89
imp 14626 13551
all 14627
ind 206
mp 97 1696 10719
intro 14630
dne 14631
intro 14632
gen 14633
mp 14628 14629 14634
= 25 369
imp 14636 89
all 14637
imp 14638 89
spec 175 1 1696
spec 174 17 14640
spec 14191 1 1696
= 633 6
imp 14643 89
all 14644
imp 14645 89
imp 706 14646
spec 175 17 1696
spec 14647 1 14648
mp 121 14649 1696
subst 2246 193 5 12454 14650
mp 1267 1696 14651
intro 14652
mp 358 14642 14653
mp 350 14641 14654
subst 13608 193 5 12454 14655
mp 14639 1696 14656
intro 14657
gen 14658
mp 196 14529 14659
intro 14660
dne 14661
mp 14621 1696 14662
intro 14663
spec 97 6 1696
subst 13535 0 1 13218 14665
mp 14621 1696 14666
intro 14667
mp 192 14664 14668
intro 14669
dne 14670
intro 14671
gen 14672
intro 14673
gen 14674
mp 14625 14635 14675
mp 207 14617 14676
intro 14677
imp 14484 89
= 6 193
imp 14680 89
all 14681
imp 14682 89
imp 14679 14683
imp 198 14684
all 14685
imp 1599 89
= 0 193
imp 14688 89
all 14689
imp 14690 89
imp 14687 14691
ind 198
mp 1599 1696 2225
intro 14694
dne 14695
intro 14696
mp 14692 14693 14697
= 193 193
spec 14681 1 1696
refl 193
law 14701
mp 14699 14700 14702
intro 14703
intro 14704
intro 14705
gen 14706
mp 14686 14698 14707
mp 199 14678 14708
intro 14709
spec 110 1 1696
spec 109 5 14711
subst 2271 5 1 1696 2355
mp 2359 14712 14713
mp 204 2253 14714
mp 2231 2232 14715
intro 14716
intro 14717
gen 14718
gen 14719
mp 190 14710 14720
intro 14721
nz 1
law 14723
= 14482 11674
+ 1 6
= 14726 11706
= 6 0
imp 14727 14728
+ 1 168
= 14730 13
= 168 5
imp 14731 14732
all 14733
spec 46 193 1696
spec 14734 0 14735
spec 14729 5 14736
= 14497 1
= 1 11676
refl 11674
law 14740
subst 14739 11674 5 11680 14741
subst 11652 5 11674 14742 1696
+ 17 9251
= 14744 1
+ 17 302
= 14746 11662
spec 9341 51 9342
spec 14747 1 14748
subst 14745 10573 11649 11660 14749
= 14497 25
subst 14751 193 302 11720 14502
subst 14738 10572 11649 14750 14752
subst 14738 11649 7 11695 14753
subst 14738 7 11674 14743 14754
mp 14725 14737 14755
mp 14484 14724 14756
mp 89 1696 14757
intro 14758
gen 14759
mp 179 1696 14760
intro 14761
dne 14762
intro 14763
gen 14764
mp 182 14722 14765
intro 14766
spec 13890 1 1696
+ 369 5
= 14769 193
= 1 135
refl 25
law 14772
subst 14771 25 5 1696 14773
subst 2271 5 25 14774 2355
= 14769 1
+ 51 42
s 25
s 135
= 1 14779
= 14779 1
+ 42 51
+ 5 112
+ 14783 51
= 14784 1
+ 1 11653
spec 10574 17 10576
+ 1 11671
+ 5 10091
= 14789 8
refl 14788
law 14791
subst 14790 11671 11653 12076 14792
+ 14783 1
= 14794 9339
spec 22 17 9032
spec 14795 51 14796
subst 14785 14788 14786 14793 14797
subst 14785 14786 14777 14787 14798
s 42
= 1 14784
+ 42 0
s 14802
+ 14783 0
s 14804
= 14805 193
add0 42
law 14807
refl 14803
law 14809
subst 14806 14802 42 14808 14810
addS 42 0
law 14812
subst 14785 14803 14800 14811 14813
refl 14782
law 14815
subst 14801 14782 14800 14814 14816
= 14779 193
spec 6807 1 6808
refl 14778
law 14820
subst 14818 25 42 14819 14821
subst 14781 14800 14782 14817 14822
subst 14781 14782 14777 14799 14823
subst 14780 14778 14777 14824 14821
+ 9884 5
= 14826 1
+ 51 135
= 14828 302
refl 11662
law 14830
subst 14829 25 42 14819 14831
= 14565 14547
spec 11119 17 11120
spec 14833 1 14834
subst 14827 11662 14777 14832 14835
= 14769 13
refl 169
law 14838
subst 14837 168 11653 12091 14839
subst 14776 11661 14777 14836 14840
subst 14776 14777 14778 14825 14841
subst 14770 25 5 14775 14842
mp 170 14768 14843
intro 14844
mp 13892 1696 14845
intro 14846
gen 14847
mp 107 1696 14848
intro 14849
dne 14850
intro 14851
gen 14852
gen 14853
mp 176 14767 14854
intro 14855
spec 130 1 1696
+ 113 5
= 14858 18
= 9807 113
= 6611 112
imp 14860 14861
= 6485 8
= 6484 5
imp 14863 14864
all 14865
spec 40 113 1696
spec 14866 17 14867
spec 14862 5 14868
+ 6611 17
= 14870 1
+ 1 14783
+ 133 5
= 1 14873
= 14873 1
+ 17 127
+ 14876 5
= 14877 1
+ 5 6806
spec 32 112 9357
+ 17 6611
= 14881 25
refl 9339
law 14883
subst 14882 113 6806 14381 14884
+ 14876 1
+ 17 128
= 14886 14887
spec 8990 112 8991
spec 14888 1 14889
subst 14878 9339 14879 14885 14890
subst 14878 14879 14872 14880 14891
= 14873 13
spec 9488 5 9489
refl 159
law 14895
subst 14893 135 14783 14894 14896
subst 14875 14794 14872 14892 14897
subst 14874 159 14872 14898 14896
+ 6806 5
+ 14303 17
= 14901 1
+ 1 135
+ 5 133
= 14904 8
refl 14903
law 14906
subst 14905 135 14783 14894 14907
+ 14303 1
= 14909 9509
spec 22 112 9032
spec 14910 5 14911
subst 14902 14903 14872 14908 14912
= 14870 42
refl 14858
law 14915
subst 14914 113 6806 14381 14916
subst 14871 14900 14872 14913 14917
subst 14871 14872 159 14899 14918
subst 14871 159 18 1696 14919
mp 14859 14869 14920
mp 114 14857 14921
intro 14922
mp 132 1696 14923
intro 14924
gen 14925
mp 162 1696 14926
intro 14927
dne 14928
intro 14929
gen 14930
gen 14931
gen 14932
mp 167 14856 14933
intro 14934
* 435 112
+ 14936 1
= 14937 146
imp 14938 89
all 14939
imp 14940 89
* 583 127
+ 14942 1
= 14943 14936
imp 14944 89
all 14945
imp 14946 89
+ 9717 2357
+ 14936 14948
= 14949 146
spec 14945 14948 1696
+ 9740 64
+ 14942 14952
= 14953 2743
= 1 8881
refl 546
law 14956
subst 14955 546 127 1696 14957
subst 4047 127 546 14958 4210
* 8881 5
+ 9740 14960
+ 14942 14961
* 8881 1
= 14962 14963
= 1 6611
refl 113
law 14966
subst 14965 113 17 1696 14967
subst 4645 17 113 14968 4653
= 14962 1
+ 9717 9855
+ 3979 14971
+ 64 14972
* 546 113
* 8881 6611
= 1 14975
= 14975 1
+ 5 435
* 14978 6806
+ 17 583
* 14980 14303
= 14981 1
+ 64 9717
+ 3979 9855
+ 14983 14984
+ 2709 9740
* 127 583
+ 3700 14987
+ 14986 14988
= 14989 1
+ 9717 14984
+ 64 14991
+ 9740 14988
+ 2709 14993
= 14994 9758
+ 9740 8960
+ 3700 11104
= 14996 14997
spec 12135 3979 12136
spec 14998 9855 14999
refl 14992
law 15001
subst 14995 14991 14972 15000 15002
+ 14986 1
= 15004 14403
spec 9875 9717 9876
spec 15005 14984 15006
subst 14990 14992 14973 15003 15007
* 5 6806
* 435 6806
+ 15009 15010
* 17 14303
* 583 14303
+ 15012 15013
= 15014 1
+ 14983 15010
+ 14986 15013
= 15017 15004
= 15013 1
+ 9248 14936
+ 3708 14942
= 15021 1
+ 3979 14936
+ 3700 14942
= 15024 8960
spec 2720 112 2721
refl 15023
law 15027
subst 15025 14936 9855 15026 15028
+ 1 14942
= 15021 15030
refl 15020
law 15032
subst 15031 9248 3979 9573 15033
subst 15022 15023 14984 15029 15034
* 583 8
+ 3708 2692
= 15036 15037
* 590 8
+ 2753 2691
= 15039 15040
all 15041
spec 74 435 1696
spec 15042 1 15043
spec 15038 112 15044
subst 15019 15020 14984 15035 15045
refl 15016
law 15047
subst 15018 15010 14984 15046 15048
+ 1 15013
= 15014 15050
= 15012 1
+ 59 9717
+ 69 9740
= 15054 11955
refl 15053
law 15056
subst 15055 59 64 11164 15057
spec 9100 1 9101
spec 72 112 15059
subst 15052 15053 14983 15058 15060
refl 15011
law 15062
subst 15051 15009 14983 15061 15063
subst 15015 15016 14985 15049 15064
* 14980 1
+ 70 2692
= 15066 15067
* 135 1
+ 324 59
= 15069 15070
all 15071
spec 80 5 1696
spec 15072 435 15073
spec 15068 6806 15074
subst 14982 15011 14985 15065 15075
subst 14982 14985 14973 15008 15076
* 14978 113
* 14980 6611
= 15079 15066
refl 15078
law 15081
subst 15080 113 6806 14381 15082
* 1 6611
= 14975 15084
spec 9194 5 9195
refl 14974
law 15087
subst 15085 546 14978 15086 15088
subst 14977 15078 14979 15083 15089
subst 14977 14979 14973 15077 15090
subst 14976 14974 14973 15091 15088
+ 3979 9717
+ 64 15093
+ 9855 15094
+ 3700 9740
+ 2709 15096
+ 14987 15097
= 15098 1
+ 9855 15093
+ 64 15100
+ 14987 15096
+ 2709 15102
= 15103 9758
= 15102 1
+ 9855 9717
+ 3979 15106
+ 14987 9740
+ 3700 15108
= 15109 8960
+ 14987 1
+ 1 14987
= 15111 15112
spec 15 9855 1696
spec 15113 9717 15114
refl 15107
law 15116
subst 15110 15106 14971 15115 15117
+ 14987 8960
+ 3700 15111
= 15119 15120
* 435 590
+ 15122 8
+ 15122 1
+ 5 15124
= 15123 15125
all 15126
spec 34 9855 1696
spec 15127 3979 15128
spec 15121 9717 15129
subst 15105 15107 14972 15118 15130
refl 15101
law 15132
subst 15104 15100 14972 15131 15133
+ 14987 9758
+ 2709 15111
= 15135 15136
spec 15127 64 15128
spec 15137 15093 15138
subst 15099 15101 14973 15134 15139
* 546 1
+ 9717 15141
+ 9855 15142
+ 14987 14961
= 15144 15111
= 14961 1
+ 64 3979
+ 9717 15147
+ 2709 3700
+ 9740 15149
= 15150 1
+ 9717 3979
+ 64 15152
+ 9740 3700
+ 2709 15154
= 15155 9758
spec 11956 3979 11957
refl 15153
law 15158
subst 15156 15152 15093 15157 15159
spec 14404 3979 14405
subst 15151 15153 15094 15160 15161
= 14961 11104
= 14960 1
* 14978 1
* 14980 5
= 15166 1
+ 59 9248
+ 69 3708
= 15169 1
+ 64 9248
+ 2709 3708
= 15172 9758
refl 15171
law 15174
subst 15173 9248 3979 9573 15175
= 15169 9577
refl 15168
law 15178
subst 15177 59 64 11164 15179
subst 15170 15171 15147 15176 15180
spec 15068 1 15074
subst 15167 15168 15147 15181 15182
= 14960 64
refl 15141
law 15185
subst 15184 546 14978 15086 15186
subst 15164 15165 15147 15183 15187
refl 15142
law 15189
subst 15163 15141 15147 15188 15190
subst 15146 15148 15094 15162 15191
refl 15143
law 15193
subst 15145 15142 15094 15192 15194
+ 1 14961
= 14962 15196
+ 14936 15142
refl 15198
law 15199
subst 15197 14936 9855 15026 15200
subst 14970 15143 15095 15195 15201
subst 14970 15095 14973 15140 15202
subst 14970 14973 14974 15092 15203
subst 14964 113 17 14969 15204
subst 14954 546 127 14959 15205
mp 14950 14951 15206
intro 15207
mp 14947 1696 15208
intro 15209
gen 15210
mp 116 1696 15211
intro 15212
dne 15213
mp 14941 1696 15214
intro 15215
gen 15216
mp 131 1696 15217
intro 15218
dne 15219
intro 15220
intro 15221
gen 15222
gen 15223
gen 15224
gen 15225
mp 158 14935 15226
intro 15227
+ 1177 1
= 15229 133
imp 15230 89
all 15231
imp 15232 89
+ 583 127
+ 15234 1
= 15235 1177
imp 15236 89
all 15237
imp 15238 89
+ 1177 8
= 15240 133
spec 15237 8 1696
+ 15234 18
= 15243 6806
+ 8881 1
= 15243 15245
= 15243 1
+ 112 435
+ 5 15248
+ 1 15249
+ 546 113
+ 8881 6611
= 1 15252
= 15252 1
+ 14978 6806
+ 14980 14303
= 15256 1
+ 1 15248
+ 5 15258
spec 32 15248 9357
+ 435 6806
+ 5 15261
+ 583 14303
+ 17 15263
= 15264 25
= 15263 1
+ 1 1177
+ 5 15234
= 15268 8
spec 9194 112 9195
refl 15267
law 15271
subst 15269 1177 15248 15270 15272
+ 583 8
+ 5 1030
= 15274 15275
+ 590 8
+ 5 1831
= 15277 15278
all 15279
spec 34 435 1696
spec 15280 1 15281
spec 15276 112 15282
subst 15266 15267 15258 15273 15283
refl 15262
law 15285
subst 15265 15261 15258 15284 15286
+ 14980 1
+ 17 1030
= 15288 15289
spec 8990 435 8991
spec 15290 6806 15291
subst 15257 15262 15259 15287 15292
subst 15257 15259 15250 15260 15293
+ 14978 113
+ 14980 6611
= 15296 15288
refl 15295
law 15298
subst 15297 113 6806 14381 15299
+ 1 6611
= 15252 15301
refl 15251
law 15303
subst 15302 546 14978 15086 15304
subst 15254 15295 15255 15300 15305
subst 15254 15255 15250 15294 15306
subst 15253 15251 15250 15307 15304
+ 15248 13
+ 127 583
+ 15310 9041
= 15311 1
+ 1 14978
+ 112 15313
+ 5 14980
+ 127 15315
= 15316 1
+ 112 14978
+ 1 15318
+ 127 14980
+ 5 15320
= 15321 8
+ 127 25
= 15323 14887
spec 9500 5 9501
spec 15324 435 15325
refl 15319
law 15327
subst 15322 15318 15249 15326 15328
spec 9510 14978 9511
subst 15317 15319 15250 15329 15330
+ 435 13
+ 112 15332
+ 583 9041
+ 127 15334
= 15335 128
= 15334 1
+ 1 546
+ 5 8881
= 15339 8
refl 15338
law 15341
subst 15340 546 14978 15086 15342
spec 15276 5 15282
subst 15337 15338 15313 15343 15344
refl 15333
law 15346
subst 15336 15332 15313 15345 15347
+ 15310 1
+ 127 1030
= 15349 15350
+ 546 1
= 15352 9497
all 15353
spec 23 112 1696
spec 15354 435 15355
spec 15351 13 15356
subst 15312 15333 15314 15348 15357
subst 15312 15314 15250 15331 15358
+ 15248 8
+ 15310 18
= 15361 15349
refl 15360
law 15363
subst 15362 8 13 9299 15364
+ 1 18
= 15243 15366
refl 15240
law 15368
subst 15367 1177 15248 15270 15369
subst 15247 15360 15309 15365 15370
subst 15247 15309 15250 15359 15371
subst 15247 15250 15251 15308 15372
subst 15246 113 17 14969 15373
subst 15244 546 127 14959 15374
mp 15241 15242 15375
intro 15376
mp 15239 1696 15377
intro 15378
gen 15379
mp 116 1696 15380
intro 15381
dne 15382
mp 15233 1696 15383
intro 15384
gen 15385
mp 131 1696 15386
intro 15387
dne 15388
intro 15389
intro 15390
gen 15391
gen 15392
gen 15393
gen 15394
mp 145 15228 15395
intro 15396
= 9508 17
spec 13805 8 1696
+ 435 18
= 15400 1
= 15400 13
= 1 6484
subst 15403 6611 112 1696 6618
refl 112
law 15405
subst 10906 112 6611 15404 15406
+ 1 14303
+ 6484 5
= 1 15409
= 15409 1
+ 6803 5
= 15412 1
+ 5 4185
spec 32 127 9357
+ 17 546
= 15416 25
spec 9264 1 9265
refl 9509
law 15419
subst 15417 128 4185 15418 15420
+ 6803 1
+ 17 1733
= 15422 15423
spec 8990 127 8991
spec 15424 1 15425
subst 15413 9509 15414 15421 15426
subst 15413 15414 15408 15415 15427
= 15409 13
spec 9264 5 9265
refl 9807
law 15431
subst 15429 6611 14303 15430 15432
subst 15411 14909 15408 15428 15433
subst 15410 9807 15408 15434 15432
+ 127 13
+ 435 9041
= 15437 1
+ 5 6484
= 15439 8
refl 15301
law 15441
subst 15440 6611 14303 15430 15442
all 15276
spec 34 127 1696
spec 15444 1 15445
spec 9499 5 15446
subst 15438 15301 15408 15443 15447
= 15400 1733
refl 9508
law 15450
subst 15449 8 13 9299 15451
subst 15401 15436 15408 15448 15452
subst 15401 15408 9807 15435 15453
subst 15402 6611 112 15407 15454
subst 15401 113 17 14969 15455
mp 15398 15399 15456
intro 15457
mp 13807 1696 15458
intro 15459
gen 15460
mp 116 1696 15461
intro 15462
dne 15463
mp 8557 1696 15464
intro 15465
gen 15466
mp 116 1696 15467
intro 15468
dne 15469
intro 15470
intro 15471
gen 15472
gen 15473
gen 15474
mp 126 15397 15475
intro 15476
= 11674 1
spec 106 0 1696
= 11676 1
subst 15480 5 1 1696 11680
mp 15478 15479 15481
intro 15482
intro 15483
gen 15484
gen 15485
mp 111 15477 15486
intro 15487
= 11701 193
spec 100 51 1696
= 1 6
subst 15491 193 302 11720 14702
subst 11705 302 193 15492 11703
mp 15489 15490 15493
intro 15494
gen 15495
mp 103 15488 15496
intro 15497
spec 95 1 1696
spec 3 1 1696
mp 3 15499 15500
intro 15501
gen 15502
mp 98 15498 15503
intro 15504
= 11706 1
spec 90 0 1696
mp 15506 15507 11710
intro 15508
gen 15509
mp 93 15505 15510
intro 15511
* 69 193
* 17 221
= 15513 15514
imp 84 15515
all 15516
* 5 1699
= 1661 15518
ind 84
* 69 0
= 15521 1
* 5 0
* 17 0
= 15524 70
= 1 15523
refl 1699
law 15527
subst 15526 1699 0 1701 15528
refl 15523
law 15530
subst 15525 0 1699 15529 15531
= 1 15524
mul0 5
law 15534
subst 15533 15523 0 15535 15531
subst 2620 15523 15518 15532 15536
mul0 59
law 15538
subst 15522 0 15518 15537 15539
mp 15519 15520 15540
* 419 6
= 15542 1
+ 82 69
* 419 5
+ 15545 419
= 15546 1
+ 83 69
+ 12377 419
= 15549 1
+ 59 5
* 17 15551
+ 69 17
* 112 15553
= 15554 324
= 1 14277
mulS 5 1
law 15557
refl 221
law 15559
subst 15556 221 15551 15558 15560
refl 15552
law 15562
subst 15555 15551 221 15561 15563
= 1 15554
+ 69 1
* 112 15566
+ 12377 324
= 15567 15568
spec 9943 59 9944
spec 15569 5 15570
subst 15565 15552 15548 15571 15563
subst 15550 15552 15514 15564 15572
= 15546 11458
refl 15544
law 15575
subst 15574 82 83 1696 15576
subst 15547 15548 15514 15573 15577
mulS 69 1
law 15579
subst 15543 15544 15514 15578 15580
intro 15581
gen 15582
mp 15517 15541 15583
gen 15584
gen 15585
mp 87 15512 15586
intro 15587
+ 112 17
* 15589 5
= 15590 1
* 1 18
* 5 15589
= 15593 1
+ 11072 64
+ 9717 2709
= 15596 1
+ 70 64
+ 148 2709
+ 148 1
= 15599 15600
spec 66 1 1696
spec 65 5 15602
refl 15598
law 15604
subst 15601 64 59 15603 15605
= 15596 14357
spec 65 17 15602
refl 15595
law 15609
subst 15607 11072 70 15608 15610
subst 15597 15598 77 15606 15611
* 5 113
+ 9717 59
= 15613 15614
spec 73 17 9137
spec 15615 5 15616
subst 15594 15595 77 15612 15617
* 15589 1
* 1 15589
= 15619 15620
spec 66 18 1696
spec 15621 1 15622
subst 15591 15592 77 15618 15623
gen 15624
gen 15625
gen 15626
mp 81 15588 15627
intro 15628
* 17 14482
+ 69 220
= 15630 15631
imp 72 15632
all 15633
* 5 11706
+ 59 15523
= 15635 15636
ind 72
* 17 11674
= 15639 1
= 69 1
+ 59 0
+ 69 0
= 15643 15566
refl 15642
law 15645
subst 15644 0 15523 15536 15646
= 1 15643
add0 59
law 15649
subst 15648 15642 59 15650 15646
subst 15641 15642 15636 15647 15651
= 15639 70
refl 15635
law 15654
subst 15653 11706 1 11710 15655
subst 15640 59 15636 15652 15656
mp 15637 15638 15657
* 112 14497
= 15659 1
* 17 9
* 112 14495
= 15662 1
+ 68 17
* 112 18
+ 15665 112
= 15666 1
+ 71 17
+ 419 148
+ 15669 112
= 15670 1
+ 70 17
+ 69 15672
+ 148 112
+ 419 15674
+ 419 1
= 15675 15676
mulS 17 1
law 15678
subst 14197 220 15672 15679 14199
refl 15673
law 15681
subst 15677 15672 220 15680 15682
+ 15669 1
+ 419 15600
= 15684 15685
+ 2269 5
+ 15687 1
+ 2269 8
= 15688 15689
all 15690
spec 23 69 1696
spec 15691 70 15692
spec 15686 17 15693
subst 15671 15673 15631 15683 15694
= 15666 6806
refl 15664
law 15697
subst 15696 68 71 1696 15698
subst 15667 15668 15631 15695 15699
mulS 17 8
law 15701
subst 15663 15664 15631 15700 15702
= 15659 324
refl 15630
law 15705
subst 15704 14482 9 14500 15706
subst 15660 15661 15631 15703 15707
intro 15708
gen 15709
mp 15634 15658 15710
gen 15711
gen 15712
mp 75 15629 15713
intro 15714
= 221 13238
imp 65 15716
all 15717
= 1699 48
ind 65
= 15523 1
* 0 5
= 1 15722
spec 49 1 1696
refl 48
law 15725
subst 15723 48 0 15724 15726
subst 15721 0 48 15727 1701
mp 15719 15720 15728
= 14277 1
= 15553 1
+ 64 5
= 1 5947
spec 62 1 1696
spec 61 5 15734
refl 13238
law 15736
subst 15733 13238 15732 15735 15737
= 15553 42
refl 15551
law 15740
subst 15739 59 64 1696 15741
subst 15731 15732 13238 15738 15742
subst 15730 15551 13238 15743 15558
intro 15744
gen 15745
mp 15718 15729 15746
gen 15747
mp 67 15715 15748
intro 15749
* 6 193
+ 221 193
= 15751 15752
imp 61 15753
all 15754
+ 1699 0
= 13361 15756
ind 61
= 13365 1
+ 15523 0
= 1 15760
add0 1699
law 15762
refl 15756
law 15764
subst 15761 15756 1699 15763 15765
subst 2620 1699 15756 15766 15529
subst 15759 0 15756 15767 13369
mp 15757 15758 15768
* 168 6
= 15770 1
+ 267 168
= 15772 1
+ 60 6
+ 69 5
+ 15775 168
= 15776 1
+ 60 5
s 15778
+ 15775 17
s 15780
= 15781 1
+ 15551 1
s 15783
+ 15553 5
s 15785
= 15786 1
+ 15551 193
+ 15553 6
= 15789 14726
refl 15788
law 15791
subst 15790 15551 221 15561 15792
= 1 15789
addS 15551 1
law 15795
subst 15794 15788 15784 15796 15792
subst 15787 15788 15752 15793 15797
= 15781 193
+ 15775 1
+ 15566 5
= 15800 15801
+ 516 1
+ 15676 5
= 15803 15804
all 15805
spec 29 59 1696
spec 15806 1 15807
spec 15802 5 15808
refl 15779
law 15810
subst 15799 15778 15783 15809 15811
subst 15782 15784 15752 15798 15812
addS 60 5
law 15814
subst 15777 15779 15752 15813 15815
= 15772 14730
subst 15817 58 60 1696 13489
subst 15773 15774 15752 15816 15818
mulS 6 1
law 15820
subst 15771 13487 15752 15819 15821
intro 15822
gen 15823
mp 15755 15769 15824
gen 15825
mp 63 15750 15826
intro 15827
* 51 193
= 15829 193
imp 56 15830
all 15831
* 51 0
= 15833 0
ind 56
mul0 51
law 15836
mp 15834 15835 15837
* 51 6
= 15839 1
+ 55 51
+ 233 51
= 15842 1
+ 55 0
s 15844
+ 233 0
s 15846
= 15847 1
s 55
= 234 193
refl 15849
law 15851
subst 15850 55 1 1696 15852
= 15847 193
add0 55
law 15855
refl 15845
law 15857
subst 15854 15844 55 15856 15858
subst 15848 15849 193 15853 15859
addS 55 0
law 15861
subst 15843 15845 193 15860 15862
mulS 51 1
law 15864
subst 15840 15841 193 15863 15865
intro 15866
gen 15867
mp 15832 15838 15868
mp 57 15828 15869
intro 15870
= 9083 1
+ 1699 1
+ 15523 5
= 15874 1
= 15874 13
refl 15873
law 15877
subst 15876 1699 0 1701 15878
subst 15875 2 1 15500 15879
mulS 1 0
law 15881
subst 15872 15873 1 15880 15882
gen 15883
mp 54 15871 15884
intro 15885
* 0 193
= 15887 0
imp 49 15888
all 15889
* 0 0
= 15891 0
ind 49
mul0 0
law 15894
mp 15892 15893 15895
* 0 6
= 15897 1
+ 48 0
+ 15722 0
= 15900 1
add0 48
law 15902
subst 15901 48 0 1696 15903
mulS 0 1
law 15905
subst 15898 15899 0 15904 15906
intro 15907
gen 15908
mp 15890 15896 15909
mp 50 15886 15910
intro 15911
= 113 25
imp 15913 2607
= 128 8
imp 15915 14210
all 15916
spec 40 17 1696
spec 15917 5 15918
spec 15914 1 15919
= 135 1
= 14783 1
spec 14 5 11702
subst 15922 13 8 15923 1696
subst 15921 42 8 15924 14819
mp 36 15920 15925
intro 15926
gen 15927
gen 15928
gen 15929
mp 47 15912 15930
intro 15931
+ 17 193
= 15933 14482
imp 15934 37
imp 38 15935
all 15936
= 11674 11706
imp 15938 104
ind 38
subst 15480 11706 1 11710 1696
subst 1698 11674 1 15941 14742
intro 15942
mp 15939 15940 15943
= 14778 9
inj 25 8
law 15946
+ 112 6
= 15948 1
subst 15949 14482 9 14500 1696
= 1 15948
addS 17 1
law 15952
refl 15933
law 15954
subst 15951 15933 14778 15953 15955
subst 14781 15933 9 15950 15956
mp 15945 15947 15957
mp 36 1696 15958
intro 15959
intro 15960
gen 15961
mp 15937 15944 15962
gen 15963
gen 15964
mp 41 15932 15965
intro 15966
+ 112 18
= 15968 1
+ 15589 5
= 15970 1
+ 9041 1
+ 17 112
+ 15973 1
= 15974 9785
spec 8990 17 8991
spec 15975 1 15976
= 15970 13
spec 6807 5 6808
refl 19
law 15980
subst 15978 18 9041 15979 15981
subst 15971 15972 31 15977 15982
= 1 15970
+ 15589 1
= 15985 9784
spec 9809 5 9810
spec 15986 1 15987
subst 15984 19 20 15988 15981
subst 15969 19 31 15983 15989
gen 15990
gen 15991
gen 15992
mp 35 15967 15993
intro 15994
+ 17 13
+ 135 17
= 1 15997
spec 9809 1 9810
spec 8989 5 15999
refl 26
law 16001
subst 15998 26 15996 16000 16002
= 15968 113
refl 20
law 16005
subst 16004 8 13 9299 16006
subst 15969 15996 26 16003 16007
subst 15971 20 26 16008 15988
gen 16009
gen 16010
gen 16011
mp 30 15995 16012
intro 16013
+ 18 193
+ 17 14482
= 16015 16016
imp 21 16017
all 16018
+ 8 0
+ 5 11706
= 16020 16021
ind 21
+ 18 0
= 16024 1
= 18 25
= 1 11674
refl 11706
law 16028
subst 16027 11706 1 11710 16029
refl 8
law 16031
subst 16026 1 11706 16030 16032
add0 8
law 16034
subst 16025 8 16021 16033 16035
mp 16022 16023 16036
+ 15589 6
= 16038 1
s 19
s 15970
= 16041 1
s 20
s 15968
= 16044 1
+ 17 9
+ 112 14495
= 16047 113
refl 16046
law 16049
subst 16048 9 14482 14503 16050
= 1 16047
addS 17 8
law 16053
subst 16052 16046 16043 16054 16050
subst 16045 16046 16016 16051 16055
= 16041 193
refl 16040
law 16058
subst 16057 19 20 1696 16059
subst 16042 16043 16016 16056 16060
addS 18 1
law 16062
subst 16039 16040 16016 16061 16063
intro 16064
gen 16065
mp 16019 16037 16066
gen 16067
gen 16068
mp 24 16014 16069
intro 16070
= 14482 11644
imp 14 16072
all 16073
= 11706 2
ind 14
+ 0 5
= 1 16077
refl 2
law 16079
subst 16078 2 1 15500 16080
subst 15478 1 2 16081 11710
mp 16075 16076 16082
s 13
= 1 11647
spec 11 1 1696
spec 10 5 16086
subst 16085 11644 16084 16087 11722
= 14495 193
refl 9
law 16090
subst 16089 8 13 1696 16091
subst 14496 16084 11644 16088 16092
subst 14738 9 11644 16093 14500
intro 16094
gen 16095
mp 16074 16083 16096
gen 16097
mp 16 16071 16098
intro 16099
+ 6 193
s 14482
= 16101 16102
imp 10 16103
all 16104
+ 193 0
= 16106 11707
ind 10
+ 6 0
= 16109 1
subst 14680 1 11706 16030 14702
add0 193
law 16112
subst 16110 193 11707 16111 16113
mp 16107 16108 16114
+ 168 6
= 16116 1
s 7
s 11650
= 16119 1
s 9
s 14495
= 16122 193
refl 16121
law 16124
subst 16123 9 14482 14503 16125
= 16119 193
refl 16118
law 16128
subst 16127 7 9 1696 16129
subst 16120 16121 16102 16126 16130
addS 6 1
law 16132
subst 16117 16118 16102 16131 16133
intro 16134
gen 16135
mp 16105 16115 16136
gen 16137
mp 12 16100 16138
intro 16139
+ 0 193
= 16141 193
imp 3 16142
all 16143
+ 0 0
= 16145 0
ind 3
add0 0
law 16148
mp 16146 16147 16149
+ 0 6
= 16151 1
s 2
s 16077
= 16154 193
refl 16153
law 16156
subst 16155 2 1 1696 16157
addS 0 1
law 16159
subst 16152 16153 193 16158 16160
intro 16161
gen 16162
mp 16144 16150 16163
mp 4 16140 16164"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (n2 = 0)))))) :=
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
