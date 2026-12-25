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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n5
= 11 12
imp 13 7
all 14
imp 15 7
+ 12 1
= 11 17
imp 18 7
all 19
imp 20 7
v n3
v n2
+ 22 23
+ 5 1
= 24 25
imp 21 26
+ 17 3
= 28 5
imp 29 7
all 30
imp 31 7
= 23 0
imp 32 33
imp 34 7
imp 27 35
imp 36 7
v n1
* 1 38
s 39
= 4 40
imp 41 7
all 42
imp 43 7
* 3 40
+ 45 1
= 23 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 44 51
imp 52 7
s 23
+ 54 3
v n8
= 55 56
imp 57 7
all 58
imp 59 7
s 38
+ 61 3
* 54 22
s 63
= 62 64
imp 65 7
all 66
imp 67 7
* 3 64
+ 69 38
= 5 70
imp 71 7
all 72
imp 73 7
imp 74 7
imp 68 75
imp 76 7
v n7
* 38 78
s 79
+ 80 3
s 54
* 82 22
s 83
= 81 84
imp 85 7
all 86
imp 87 7
* 3 84
+ 89 79
= 5 90
imp 91 7
all 92
imp 93 7
imp 94 7
imp 88 95
imp 96 7
imp 77 97
imp 60 98
all 99
all 100
s 5
+ 102 3
v n6
s 104
* 105 38
s 106
= 103 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 5
= 23 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 120 7
imp 101 121
imp 122 7
imp 123 7
imp 53 124
imp 125 7
imp 126 7
all 127
imp 128 7
imp 129 7
all 130
imp 131 7
v n10
= 55 133
imp 134 7
all 135
imp 136 7
* 54 38
s 138
+ 139 3
= 140 84
imp 141 7
all 142
imp 143 7
+ 89 138
= 5 145
imp 146 7
all 147
imp 148 7
imp 149 7
imp 144 150
imp 151 7
imp 77 152
imp 137 153
all 154
all 155
s 56
* 157 38
s 158
= 103 159
imp 160 7
all 161
imp 162 7
* 3 159
+ 164 5
= 23 165
imp 166 7
all 167
imp 168 7
imp 169 7
imp 163 170
imp 171 7
imp 172 7
imp 156 173
imp 174 7
imp 175 7
imp 53 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 181 7
all 182
imp 183 7
s 78
+ 185 3
= 186 104
imp 187 7
all 188
imp 189 7
= 3 0
imp 190 191
+ 104 3
= 193 78
imp 194 7
all 195
imp 196 7
v n9
+ 198 22
= 199 133
v n15
= 55 201
imp 202 7
all 203
imp 204 7
imp 205 153
all 206
all 207
s 12
+ 209 3
v n13
s 211
* 212 38
s 213
= 210 214
imp 215 7
all 216
imp 217 7
* 3 214
+ 219 12
= 23 220
imp 221 7
all 222
imp 223 7
imp 224 7
imp 218 225
imp 226 7
imp 227 7
imp 208 228
imp 229 7
imp 230 7
imp 53 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
v n14
= 55 240
imp 241 7
all 242
imp 243 7
imp 244 153
all 245
all 246
v n12
s 248
* 249 38
s 250
= 103 251
imp 252 7
all 253
imp 254 7
* 3 251
+ 256 5
= 23 257
imp 258 7
all 259
imp 260 7
imp 261 7
imp 255 262
imp 263 7
imp 264 7
imp 247 265
imp 266 7
imp 267 7
imp 53 268
imp 269 7
imp 270 7
all 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 60 153
all 277
all 278
s 22
+ 280 3
= 281 107
imp 282 7
all 283
imp 284 7
+ 112 22
= 23 286
imp 287 7
all 288
imp 289 7
imp 290 7
imp 285 291
imp 292 7
imp 293 7
imp 279 294
imp 295 7
imp 296 7
imp 53 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 302 7
all 303
imp 304 7
* 38 3
* 306 5
= 307 23
imp 308 7
imp 305 309
imp 310 7
imp 311 7
imp 276 312
imp 313 7
imp 314 7
imp 239 315
imp 316 7
imp 317 7
imp 200 318
imp 319 7
imp 320 7
all 321
imp 322 7
imp 323 7
all 324
imp 325 7
imp 326 7
all 327
imp 328 7
imp 329 7
all 330
imp 331 7
imp 197 332
imp 333 7
imp 192 334
imp 335 7
= 23 306
imp 337 7
imp 336 338
imp 339 7
imp 340 7
imp 184 341
imp 342 7
imp 343 7
all 344
imp 345 7
imp 346 7
all 347
imp 348 7
= 55 38
imp 350 7
all 351
imp 352 7
imp 349 353
imp 132 354
imp 37 355
imp 16 356
imp 10 357
all 358
all 359
all 360
all 361
all 362"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
imp 447 201
imp 117 191
imp 991 89
imp 990 992
imp 993 89
imp 994 89
all 995
imp 996 89
all 997
all 998
= 0 0
imp 186 1000
+ 127 112
= 1002 274
v n10
= 169 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 924
all 1009
all 1010
+ 635 1
s 762
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 274
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1011 1029
imp 1030 89
imp 1031 89
imp 254 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
= 169 795
imp 1041 89
all 1042
imp 1043 89
imp 1044 924
all 1045
all 1046
s 591
* 1048 5
s 1049
= 634 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 169 762
imp 1076 89
all 1077
imp 1078 89
imp 1079 924
all 1080
all 1081
* 861 5
s 1083
= 737 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 112
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 254 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 0
= 1110 17
imp 1111 89
imp 1109 1112
imp 1113 89
imp 1114 89
imp 1075 1115
imp 1116 89
imp 1117 89
imp 1040 1118
imp 1119 89
imp 1120 89
imp 1003 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 204 1135
imp 1136 89
imp 1001 1137
imp 1138 89
imp 186 1139
all 1140
all 1141
+ 274 112
= 1143 584
v n11
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 924
all 1150
all 1151
s 795
* 1153 5
s 1154
= 1012 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 274
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1152 1169
imp 1170 89
imp 1171 89
imp 254 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 634 1015
imp 1181 89
all 1182
imp 1183 89
+ 1020 127
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1011 1193
imp 1194 89
imp 1195 89
imp 254 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
* 59 127
= 1205 17
+ 1048 1
= 1207 584
imp 1208 89
all 1209
imp 1210 89
= 127 0
imp 1211 1212
+ 584 1
= 1214 591
imp 1215 89
all 1216
imp 1217 89
+ 795 112
= 1219 1004
v n15
= 169 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 924
all 1226
all 1227
v n13
s 1229
* 1230 5
s 1231
= 1012 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 274
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 254 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
v n14
= 169 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 924
all 1263
all 1264
v n12
s 1266
* 1267 5
s 1268
= 634 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1265 1283
imp 1284 89
imp 1285 89
imp 254 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 59 762
= 1295 17
imp 1296 89
imp 1109 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 89
imp 1257 1303
imp 1304 89
imp 1305 89
imp 1220 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1218 1320
imp 1321 89
imp 1213 1322
imp 1323 89
imp 1206 1324
imp 1109 1325
imp 1204 1326
imp 1180 1327
imp 1144 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
= 7 0
imp 1337 89
all 1338
imp 1339 89
= 51 0
imp 1340 1341
+ 0 112
= 1343 127
= 1012 1050
imp 1345 89
all 1346
imp 1347 89
+ 1055 274
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1047 1357
imp 1358 89
imp 1359 89
imp 254 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 634 241
imp 1369 89
all 1370
imp 1371 89
+ 246 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 927 1381
imp 1382 89
imp 1383 89
imp 254 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 59 51
= 1393 17
imp 1394 89
imp 1109 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 1368 1401
imp 1402 89
imp 1403 89
imp 1344 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 97 1418
imp 1419 89
imp 1342 1420
imp 1421 89
all 1422
imp 186 89
imp 1424 204
all 1425
all 1426
= 737 241
imp 1428 89
all 1429
imp 1430 89
+ 246 112
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 927 1440
imp 1441 89
imp 1442 89
imp 254 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 1 51
imp 1451 1452
all 1453
= 737 874
imp 1455 89
all 1456
imp 1457 89
+ 879 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 955 1467
imp 1468 89
imp 1469 89
imp 254 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 169 591
imp 1479 89
all 1480
imp 1481 89
imp 1482 924
all 1483
all 1484
* 635 5
s 1486
= 737 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 112
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1503 89
imp 254 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
* 168 1
= 5 1513
imp 1514 89
imp 1512 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1478 1520
all 1521
all 1522
= 634 1487
imp 1524 89
all 1525
imp 1526 89
+ 1492 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1485 1536
imp 1537 89
imp 1538 89
imp 254 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1512 104
imp 1547 1548
all 1549
all 1550
all 1551
imp 1109 1206
imp 1204 1553
imp 1180 1554
imp 1144 1555
imp 1324 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
+ 373 17
= 1565 127
= 1012 127
imp 1567 89
all 1568
imp 1569 89
= 5 0
imp 1570 1571
= 128 274
imp 1573 89
all 1574
imp 1575 89
+ 591 112
= 1577 762
= 169 1229
imp 1579 89
all 1580
imp 1581 89
imp 1582 924
all 1583
all 1584
s 1145
* 1586 5
s 1587
= 1012 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 274
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1585 1602
imp 1603 89
imp 1604 89
imp 254 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 169 1266
imp 1614 89
all 1615
imp 1616 89
imp 1617 924
all 1618
all 1619
s 1004
* 1621 5
s 1622
= 634 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 254 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 59 274
= 1649 17
imp 1650 89
imp 1109 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1613 1657
imp 1658 89
imp 1659 89
imp 1578 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1576 1674
imp 1675 89
imp 1572 1676
imp 1677 89
= 1012 633
imp 1679 89
all 1680
imp 1681 89
imp 1682 191
= 634 274
imp 1684 89
all 1685
imp 1686 89
+ 1048 112
= 1688 762
= 169 1267
imp 1690 89
all 1691
imp 1692 89
imp 1693 924
all 1694
all 1695
s 1621
* 1697 5
s 1698
= 634 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 127
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1696 1713
imp 1714 89
imp 1715 89
imp 254 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1206 89
imp 1109 1725
imp 1726 89
imp 1727 89
imp 1724 1728
imp 1729 89
imp 1730 89
imp 1613 1731
imp 1732 89
imp 1733 89
imp 1689 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1687 1748
imp 1749 89
imp 1683 1750
imp 1751 89
s 635
+ 1753 1
= 1754 633
imp 1755 89
all 1756
imp 1757 89
imp 1758 216
= 1688 1013
= 169 1230
imp 1761 89
all 1762
imp 1763 89
imp 1764 924
all 1765
all 1766
s 1586
* 1768 5
s 1769
= 1012 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 274
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 254 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 274 127
* 59 1796
= 1797 17
imp 1798 89
imp 1109 1799
imp 1800 89
imp 1801 89
imp 1724 1802
imp 1803 89
imp 1804 89
imp 1795 1805
imp 1806 89
imp 1807 89
imp 1760 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 639 1822
imp 1823 89
imp 1759 1824
imp 1825 89
imp 1752 1826
imp 1678 1827
imp 1566 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 952 235
all 1835
all 1836
= 737 17
imp 1838 89
all 1839
imp 1840 89
imp 1841 191
imp 1204 1728
imp 1843 89
imp 1844 89
imp 1180 1845
imp 1846 89
imp 1847 89
imp 1144 1848
imp 1849 89
imp 1850 89
all 1851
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
imp 447 1862
imp 1863 89
imp 1842 1864
imp 1865 89
imp 1866 191
imp 1841 1867
all 1868
all 1869
all 1870
= 634 112
imp 1872 89
all 1873
imp 1874 89
imp 1875 1571
= 113 127
imp 1877 89
all 1878
imp 1879 89
+ 584 112
= 1881 591
= 1012 1623
imp 1883 89
all 1884
imp 1885 89
+ 1628 274
= 17 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 89
imp 1620 1895
imp 1896 89
imp 1897 89
imp 254 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
= 634 1155
imp 1907 89
all 1908
imp 1909 89
+ 1160 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1152 1919
imp 1920 89
imp 1921 89
imp 254 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1654
imp 1931 89
imp 1932 89
imp 1906 1933
imp 1934 89
imp 1935 89
imp 1882 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1880 1950
imp 1951 89
imp 1876 1952
imp 1953 89
imp 1875 191
imp 1930 1728
imp 1956 89
imp 1957 89
imp 1906 1958
imp 1959 89
imp 1960 89
imp 1882 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1880 1975
imp 1976 89
imp 1955 1977
imp 1978 89
imp 1979 104
imp 1954 1980
all 1981
all 1982
all 1983
all 1984
imp 180 1341
= 1002 127
imp 1075 1398
imp 1988 89
imp 1989 89
imp 1368 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 92 2007
imp 2008 89
imp 1986 2009
imp 2010 89
all 2011
= 634 373
imp 2013 89
all 2014
imp 2015 89
imp 2016 191
= 737 127
imp 2018 89
all 2019
imp 2020 89
+ 861 112
= 2022 591
= 169 1586
imp 2024 89
all 2025
imp 2026 89
imp 2027 924
all 2028
all 2029
s 1153
* 2031 5
s 2032
= 634 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 254 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1728
imp 2059 89
imp 2060 89
imp 1906 2061
imp 2062 89
imp 2063 89
imp 2023 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2021 2078
imp 2079 89
imp 2017 2080
imp 2081 89
+ 872 1
= 2083 373
imp 2084 89
all 2085
imp 2086 89
imp 2087 216
= 737 633
imp 2089 89
all 2090
imp 2091 89
= 2022 1048
= 1012 1699
imp 2094 89
all 2095
imp 2096 89
+ 1704 274
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1696 2106
imp 2107 89
imp 2108 89
imp 254 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2058 1802
imp 2118 89
imp 2119 89
imp 2117 2120
imp 2121 89
imp 2122 89
imp 2093 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2092 2137
imp 2138 89
imp 2088 2139
imp 2140 89
imp 2082 2141
imp 1954 2142
all 2143
all 2144
all 2145
all 2146
imp 1866 89
all 2148
imp 2149 89
all 2150
all 2151
= 231 1002
imp 2153 89
all 2154
imp 2155 89
+ 112 17
= 231 2157
imp 2156 2158
+ 1002 1
= 2160 51
imp 2161 89
all 2162
imp 2163 89
imp 2164 191
imp 2165 89
imp 2159 2166
imp 2167 89
imp 495 1571
= 1881 127
imp 1368 1933
imp 2171 89
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 121 2187
imp 2188 89
imp 2169 2189
imp 2190 89
imp 2191 89
imp 2168 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
all 2200
all 2201
= 634 1084
imp 2203 89
all 2204
imp 2205 89
+ 1089 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1082 2215
imp 2216 89
imp 2217 89
imp 254 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 584 274
= 231 2227
imp 2228 89
all 2229
imp 2230 89
= 231 1796
imp 2231 2232
+ 2227 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 274
imp 2243 89
all 2244
imp 2245 89
imp 2246 1571
+ 274 1
= 2248 5
imp 2249 89
all 2250
imp 2251 89
+ 762 112
= 2253 127
= 634 1588
imp 2255 89
all 2256
imp 2257 89
+ 1593 127
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1585 2267
imp 2268 89
imp 2269 89
imp 254 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 1654
imp 2279 89
imp 2280 89
imp 1368 2281
imp 2282 89
imp 2283 89
imp 2254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2252 2298
imp 2299 89
imp 2247 2300
imp 2301 89
imp 2302 89
imp 2242 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 17 59
imp 2309 89
imp 2308 2310
imp 2311 89
imp 2312 89
imp 2226 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
* 5 584
s 2327
+ 2328 1
= 2329 280
imp 2330 89
all 2331
imp 2332 89
+ 285 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 273 2341
imp 258 2342
all 2343
all 2344
imp 2345 1440
imp 2346 89
imp 2347 89
imp 254 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1452
all 2357
all 2358
imp 868 1467
imp 2360 89
imp 2361 89
imp 254 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 5 762
s 2371
+ 2372 1
= 2373 280
imp 2374 89
all 2375
imp 2376 89
+ 285 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 273 2385
imp 1482 2386
all 2387
all 2388
imp 2389 1501
imp 2390 89
imp 2391 89
imp 254 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 1 112
= 5 2401
imp 2402 89
imp 2400 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2370 2408
all 2409
all 2410
all 2411
imp 2389 1536
imp 2413 89
imp 2414 89
imp 254 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2400 104
imp 2423 2424
all 2425
all 2426
all 2427
all 2428
= 169 1048
imp 2430 89
all 2431
imp 2432 89
imp 2433 2386
all 2434
all 2435
* 1753 5
s 2437
= 737 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 112
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2436 2452
imp 2453 89
imp 2454 89
imp 254 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
* 5 112
= 1 2464
imp 2463 2465
imp 2423 2466
all 2467
all 2468
all 2469
all 2470
s 146
+ 2472 1
= 2473 148
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 319 2478
imp 1875 2479
all 2480
all 2481
all 2482
all 2483
s 133
+ 2485 1
= 2486 135
imp 2487 89
all 2488
imp 2489 89
imp 108 2490
imp 1875 2491
all 2492
all 2493
all 2494
all 2495
imp 860 235
all 2497
all 2498
imp 235 2499
all 2500
imp 1211 191
imp 1294 1728
imp 2503 89
imp 2504 89
imp 1257 2505
imp 2506 89
imp 2507 89
imp 1220 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1218 2522
imp 2523 89
imp 2502 2524
imp 2525 89
= 127 59
imp 2527 89
imp 2526 2528
imp 2529 89
imp 2530 89
imp 1204 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1570 191
imp 1648 1728
imp 2541 89
imp 2542 89
imp 1613 2543
imp 2544 89
imp 2545 89
imp 1578 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 1576 2560
imp 2561 89
imp 2540 2562
imp 2563 89
imp 2564 2309
imp 2226 2565
imp 2539 2566
all 2567
all 2568
all 2569
all 2570
all 2571
= 634 0
imp 2573 89
all 2574
imp 2575 89
imp 2576 191
= 2 127
imp 2578 89
all 2579
imp 2580 89
= 1343 591
imp 1392 1728
imp 2583 89
imp 2584 89
imp 1906 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2581 2602
imp 2603 89
imp 2577 2604
imp 2605 89
imp 2606 2310
imp 2607 89
imp 2608 89
imp 1392 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 1452
all 2618
all 2619
= 18 112
imp 1880 2621
imp 132 1571
imp 2623 89
imp 2622 2624
imp 2625 89
imp 1880 444
imp 132 191
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 104
imp 2626 2632
all 2633
all 2634
all 2635
all 2636
imp 2232 89
all 2638
imp 2639 89
imp 2640 2153
+ 1796 1
= 2642 51
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
imp 2647 89
imp 2641 2648
imp 2649 89
= 7 127
imp 2651 89
all 2652
imp 2653 89
= 17 0
imp 2654 2655
= 1577 127
* 59 584
= 2658 17
imp 2659 89
imp 1109 2660
imp 2661 89
imp 2662 89
imp 1648 2663
imp 2664 89
imp 2665 89
imp 1368 2666
imp 2667 89
imp 2668 89
imp 2657 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 707 2683
imp 2684 89
imp 2656 2685
imp 2686 89
imp 2687 89
imp 2650 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2168 2191
imp 2693 2694
all 2695
all 2696
all 2697
all 2698
imp 2654 1571
imp 1368 1657
imp 2701 89
imp 2702 89
imp 2657 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 707 2717
imp 2718 89
imp 2700 2719
imp 2720 89
imp 2721 89
imp 2650 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 104
imp 2693 2728
all 2729
all 2730
all 2731
all 2732
+ 762 591
= 231 2734
imp 2735 89
all 2736
imp 2737 89
+ 591 584
= 231 2739
imp 2738 2740
+ 2734 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 191
imp 2747 89
imp 2741 2748
imp 2749 89
= 7 591
imp 2751 89
all 2752
imp 2753 89
imp 2754 1571
+ 591 1
= 2756 5
imp 2757 89
all 2758
imp 2759 89
+ 1004 112
= 2761 127
= 634 1232
imp 2763 89
all 2764
imp 2765 89
+ 1237 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 1228 2775
imp 2776 89
imp 2777 89
imp 254 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1654
imp 2787 89
imp 2788 89
imp 1368 2789
imp 2790 89
imp 2791 89
imp 2762 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2760 2806
imp 2807 89
imp 2755 2808
imp 2809 89
imp 2810 89
imp 2750 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2528
imp 2817 89
imp 2818 89
imp 1204 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2308 2309
imp 2226 2828
imp 2827 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 2740 89
all 2836
imp 2837 89
imp 2838 2228
+ 2739 1
= 2840 51
imp 2841 89
all 2842
imp 2843 89
imp 2844 191
imp 2845 89
imp 2839 2846
imp 2847 89
= 7 584
imp 2849 89
all 2850
imp 2851 89
imp 2852 1571
= 1214 5
imp 2854 89
all 2855
imp 2856 89
= 1219 127
imp 1294 1654
imp 2859 89
imp 2860 89
imp 1368 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2857 2878
imp 2879 89
imp 2853 2880
imp 2881 89
imp 2882 89
imp 2848 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 112 59
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 89
imp 1075 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 737 274
imp 2902 89
all 2903
imp 2904 89
imp 2905 191
= 2248 112
imp 2907 89
all 2908
imp 2909 89
= 2253 584
imp 2278 1728
imp 2912 89
imp 2913 89
imp 1180 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2910 2931
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 2890
imp 2936 89
imp 2937 89
imp 1075 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2168 2946
imp 2901 2947
all 2948
all 2949
all 2950
all 2951
+ 274 0
= 231 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 0
= 231 2958
imp 2957 2959
+ 2953 1
= 2961 51
imp 2962 89
all 2963
imp 2964 89
imp 2965 191
imp 2966 89
imp 2960 2967
imp 2968 89
imp 1340 1571
imp 1392 1654
imp 2971 89
imp 2972 89
imp 1368 2973
imp 2974 89
imp 2975 89
imp 1344 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 97 2990
imp 2991 89
imp 2970 2992
imp 2993 89
imp 2994 89
imp 2969 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2310
imp 3001 89
imp 3002 89
imp 1392 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1452
all 3012
all 3013
imp 2087 191
imp 2117 2061
imp 3016 89
imp 3017 89
imp 2093 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 2092 3032
imp 3033 89
imp 3015 3034
imp 3035 89
* 373 5
* 1 168
= 3037 3038
imp 3036 3039
imp 1954 3040
all 3041
all 3042
all 3043
all 3044
+ 127 51
s 3046
+ 3047 1
+ 112 51
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 191
+ 3049 1
= 3055 3046
imp 3056 89
all 3057
imp 3058 89
+ 584 51
+ 3060 112
+ 591 51
= 3061 3062
+ 1266 51
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 924
all 3069
all 3070
+ 1004 51
s 3072
* 3073 5
s 3074
= 1012 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 274
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3071 3089
imp 3090 89
imp 3091 89
imp 254 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 1145 51
= 169 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 924
all 3106
all 3107
+ 795 51
s 3109
* 3110 5
s 3111
= 634 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3108 3126
imp 3127 89
imp 3128 89
imp 254 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 1728
imp 3138 89
imp 3139 89
imp 3100 3140
imp 3141 89
imp 3142 89
imp 3063 3143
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
imp 3154 89
all 3155
imp 3156 89
imp 3059 3157
imp 3158 89
imp 3054 3159
imp 3160 89
* 3049 5
+ 17 51
* 1 3163
= 3162 3164
imp 3161 3165
imp 1954 3166
all 3167
all 3168
all 3169
all 3170
= 169 3109
imp 3172 89
all 3173
imp 3174 89
imp 3175 924
all 3176
all 3177
s 3062
* 3179 5
s 3180
= 634 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 254 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
s 3060
+ 3207 1
+ 274 51
= 3208 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 191
+ 3209 1
= 3215 3060
imp 3216 89
all 3217
imp 3218 89
+ 762 51
+ 3220 112
= 3221 3109
+ 1258 51
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 924
all 3228
all 3229
s 3064
* 3231 5
s 3232
= 1012 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 274
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 254 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
+ 1229 51
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 924
all 3264
all 3265
s 3101
* 3267 5
s 3268
= 634 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 254 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1728
imp 3295 89
imp 3296 89
imp 3258 3297
imp 3298 89
imp 3299 89
imp 3222 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3219 3314
imp 3315 89
imp 3214 3316
imp 3317 89
imp 3318 2890
imp 3319 89
imp 3320 89
imp 3206 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
+ 861 1
= 3330 274
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
= 2248 584
imp 3336 89
all 3337
imp 3338 89
= 2253 795
= 1012 1269
imp 3341 89
all 3342
imp 3343 89
+ 1274 274
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1265 3353
imp 3354 89
imp 3355 89
imp 254 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 2914
imp 3365 89
imp 3366 89
imp 3340 3367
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
imp 3339 3381
imp 3382 89
imp 3335 3383
imp 3384 89
imp 3385 2310
imp 3386 89
imp 3387 89
imp 1075 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
* 3049 1
= 5 3397
imp 3396 3398
imp 3329 3399
all 3400
all 3401
all 3402
all 3403
imp 201 994
all 3405
all 3406
all 3407
imp 2564 2310
imp 3409 89
imp 3410 89
imp 2226 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 191
imp 1841 3420
all 3421
all 3422
all 3423
= 169 1153
imp 3425 89
all 3426
imp 3427 89
imp 3428 924
all 3429
all 3430
s 1048
* 3432 5
s 3433
= 634 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 127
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
imp 254 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 591 861
= 231 3460
imp 3461 89
all 3462
imp 3463 89
+ 584 635
= 231 3465
imp 3464 3466
+ 3460 1
= 3468 51
imp 3469 89
all 3470
imp 3471 89
imp 3472 191
imp 3473 89
imp 3467 3474
imp 3475 89
= 7 861
imp 3477 89
all 3478
imp 3479 89
imp 3480 1571
= 3330 5
imp 3482 89
all 3483
imp 3484 89
+ 1153 112
= 3486 127
s 1258
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 924
all 3493
all 3494
s 1267
* 3496 5
s 3497
= 634 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 254 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 1654
imp 3524 89
imp 3525 89
imp 1368 3526
imp 3527 89
imp 3528 89
imp 3487 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3485 3543
imp 3544 89
imp 3481 3545
imp 3546 89
imp 3547 89
imp 3476 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2890
imp 3554 89
imp 3555 89
imp 3459 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 2888 2310
imp 3565 89
imp 3566 89
imp 1075 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 2157 1
= 5 3576
imp 3575 3577
imp 3564 3578
all 3579
all 3580
all 3581
all 3582
imp 3575 108
imp 2423 3584
all 3585
all 3586
all 3587
all 3588
= 634 2438
imp 3590 89
all 3591
imp 3592 89
+ 2443 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 2436 3602
imp 3603 89
imp 3604 89
imp 254 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3553 2310
imp 3614 89
imp 3615 89
imp 3459 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 186
imp 3613 3625
imp 565 3626
imp 432 3627
all 3628
all 3629
all 3630
all 3631
= 239 112
imp 3633 89
all 3634
imp 3635 89
imp 3575 186
imp 2423 3637
imp 3636 3638
imp 432 3639
all 3640
all 3641
all 3642
all 3643
imp 3385 2890
imp 3645 89
imp 3646 89
imp 1075 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3396 104
imp 3655 3656
all 3657
all 3658
all 3659
all 3660
= 113 3046
imp 3662 89
all 3663
imp 3664 89
= 18 3049
imp 3665 3666
+ 3046 1
= 3668 112
imp 3669 89
all 3670
imp 3671 89
imp 3672 1571
imp 3673 89
imp 3667 3674
imp 3675 89
+ 274 584
= 231 3677
imp 3678 89
all 3679
imp 3680 89
+ 127 274
= 231 3682
imp 3681 3683
+ 3677 1
= 3685 51
imp 3686 89
all 3687
imp 3688 89
imp 3689 191
imp 3690 89
imp 3684 3691
imp 3692 89
imp 3693 2883
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 2310
imp 3699 89
imp 3700 89
imp 1075 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3396 3709
imp 3676 3710
imp 1880 3711
all 3712
all 3713
all 3714
all 3715
+ 584 591
= 231 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 3678
+ 3717 1
= 3723 51
imp 3724 89
all 3725
imp 3726 89
imp 3727 191
imp 3728 89
imp 3722 3729
imp 3730 89
imp 3731 2811
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 2310
imp 3737 89
imp 3738 89
imp 1204 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 1079 845
all 3748
all 3749
imp 3750 2215
imp 3751 89
imp 3752 89
imp 254 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
= 239 127
imp 3762 89
all 3763
imp 3764 89
= 239 274
imp 3766 89
all 3767
imp 3768 89
imp 1044 2386
all 3770
all 3771
imp 3772 1357
imp 3773 89
imp 3774 89
imp 254 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
+ 591 762
= 231 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 3718
+ 3784 1
= 3790 51
imp 3791 89
all 3792
imp 3793 89
imp 3794 191
imp 3795 89
imp 3789 3796
imp 3797 89
= 7 762
imp 3799 89
all 3800
imp 3801 89
imp 3802 1571
+ 762 1
= 3804 5
imp 3805 89
all 3806
imp 3807 89
+ 1145 112
= 3809 127
v n16
= 169 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 924
all 3816
all 3817
* 3488 5
s 3819
= 634 3820
imp 3821 89
all 3822
imp 3823 89
* 1 3820
+ 3825 127
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3824 3831
imp 3832 89
imp 3833 89
imp 3818 3834
imp 3835 89
imp 3836 89
imp 254 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 1654
imp 3846 89
imp 3847 89
imp 1368 3848
imp 3849 89
imp 3850 89
imp 3810 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3808 3865
imp 3866 89
imp 3803 3867
imp 3868 89
imp 3869 89
imp 3798 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 2310
imp 3876 89
imp 3877 89
imp 1930 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
= 737 5
imp 3887 89
all 3888
imp 3889 89
imp 3886 3890
imp 3783 3891
imp 3769 3892
imp 432 3893
= 231 274
imp 3895 89
all 3896
imp 3897 89
= 239 584
imp 3899 89
all 3900
imp 3901 89
* 5 795
s 3903
+ 3904 1
= 3905 280
imp 3906 89
all 3907
imp 3908 89
+ 285 3903
= 127 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
imp 3909 3915
imp 3916 89
imp 273 3917
imp 1008 3918
all 3919
all 3920
imp 3921 1193
imp 3922 89
imp 3923 89
imp 254 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
+ 762 795
= 231 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 3785
+ 3933 1
= 3939 51
imp 3940 89
all 3941
imp 3942 89
imp 3943 191
imp 3944 89
imp 3938 3945
imp 3946 89
= 7 795
imp 3948 89
all 3949
imp 3950 89
imp 3951 1571
+ 795 1
= 3953 5
imp 3954 89
all 3955
imp 3956 89
+ 1266 112
= 3958 127
v n17
= 169 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 924
all 3965
all 3966
s 1221
* 3968 5
s 3969
= 634 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 127
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
imp 3983 89
imp 3967 3984
imp 3985 89
imp 3986 89
imp 254 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 1654
imp 3996 89
imp 3997 89
imp 1368 3998
imp 3999 89
imp 4000 89
imp 3959 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3957 4015
imp 4016 89
imp 3952 4017
imp 4018 89
imp 4019 89
imp 3947 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 2310
imp 4026 89
imp 4027 89
imp 1648 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 186
imp 3932 4037
imp 3902 4038
imp 3898 4039
all 4040
= 231 584
imp 4042 89
all 4043
imp 4044 89
* 5 1004
s 4046
+ 4047 1
= 4048 280
imp 4049 89
all 4050
imp 4051 89
+ 285 4046
= 127 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 273 4060
imp 1482 4061
all 4062
all 4063
imp 4064 1536
imp 4065 89
imp 4066 89
imp 254 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
+ 795 584
= 231 4076
imp 4077 89
all 4078
imp 4079 89
+ 762 274
= 231 4081
imp 4080 4082
+ 4076 1
= 4084 51
imp 4085 89
all 4086
imp 4087 89
imp 4088 191
imp 4089 89
imp 4083 4090
imp 4091 89
imp 4092 2883
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 2310
imp 4098 89
imp 4099 89
imp 1075 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 186
imp 4075 4109
imp 3636 4110
imp 4045 4111
all 4112
all 4113
hyp
spec 3643 17 4115
spec 4114 112 4116
spec 4041 5 4117
spec 3894 1 4118
= 0 17
imp 4120 89
= 2 112
imp 4122 89
all 4123
imp 4124 89
= 0 1
imp 4126 89
imp 4127 235
imp 97 4128
spec 210 0 4115
spec 4129 17 4130
spec 97 17 4115
mp 4125 4131 4132
= 1012 274
imp 4134 89
all 4135
imp 4136 89
spec 181 127 4115
imp 2252 3485
imp 3334 4139
= 1207 17
imp 4141 89
all 4142
imp 4143 89
= 1207 5
imp 4145 89
all 4146
imp 4147 89
imp 108 4148
imp 4144 4149
all 4150
spec 125 633 4115
spec 4151 112 4152
spec 4140 127 4153
= 633 112
= 635 1
imp 4156 3485
spec 110 633 4115
spec 4157 112 4158
= 3209 1
= 128 127
= 1 112
refl 17
law 4163
subst 4162 17 0 4115 4164
add0 112
law 4166
subst 4161 0 17 4165 4167
= 1 1002
= 128 3209
imp 4170 89
all 4171
imp 4172 89
= 2157 3046
imp 4173 4174
= 3215 127
imp 4176 89
all 4177
imp 4178 89
imp 4179 2655
imp 4180 89
imp 4175 4181
mp 4175 4115 4115
intro 4183
intro 4184
mp 4182 4115 4185
intro 4186
dne 4187
= 2248 3209
imp 4189 89
all 4190
imp 4191 89
imp 2857 2252
imp 3339 4193
= 1214 17
imp 4195 89
all 4196
imp 4197 89
imp 108 2857
imp 4198 4199
all 4200
spec 125 112 4115
spec 4201 127 4202
spec 4194 3046 4203
mp 1576 4204 4115
= 3046 3046
spec 4190 51 4115
refl 3046
law 4208
mp 4206 4207 4209
intro 4210
mp 4192 4205 4211
mp 4173 4188 4212
refl 2157
law 4214
subst 4169 2157 3046 4213 4215
subst 4160 2157 112 4168 4216
+ 51 127
= 1 3209
+ 1 274
= 2248 4220
spec 15 127 4115
spec 4221 51 4222
subst 4219 3046 4218 4223 4209
s 2958
s 2953
= 4226 193
add0 127
law 4228
refl 4225
law 4230
subst 4227 2958 127 4229 4231
addS 127 0
law 4233
subst 4160 4225 633 4232 4234
subst 4219 3046 633 4235 4209
subst 4156 3046 4218 4223 4236
subst 4156 4218 3046 4224 4237
subst 4156 3046 112 4217 4238
mp 4155 4159 4239
mp 1570 4154 4240
mp 1576 4241 4115
mp 4137 4138 4242
intro 4243
refl 0
law 4245
subst 191 0 17 4115 4246
mp 2655 4244 4247
intro 4248
mp 4121 4133 4249
mp 565 4119 4250
mp 3765 4251 4115
mp 3761 4252 4115
imp 2526 2310
imp 4254 89
imp 4255 89
imp 1204 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4182 89
= 2248 3060
imp 4266 89
all 4267
imp 4268 89
= 1002 3209
imp 4269 4270
+ 3060 1
= 4272 274
imp 4273 89
all 4274
imp 4275 89
= 112 0
imp 4276 4277
imp 4278 89
imp 4271 4279
imp 4280 89
+ 1013 1
= 4282 591
imp 4283 89
all 4284
imp 4285 89
imp 4286 191
= 2756 762
imp 4288 89
all 4289
imp 4290 89
= 2761 1145
= 1012 3820
imp 4293 89
all 4294
imp 4295 89
+ 3825 274
= 17 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4296 4302
imp 4303 89
imp 4304 89
imp 3818 4305
imp 4306 89
imp 4307 89
imp 254 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 2786 1728
imp 4317 89
imp 4318 89
imp 4316 4319
imp 4320 89
imp 4321 89
imp 4292 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4291 4336
imp 4337 89
imp 4287 4338
imp 4339 89
imp 4340 2310
imp 4341 89
imp 4342 89
imp 1930 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 3886
imp 4281 4352
imp 3339 4353
= 1214 3062
imp 4355 89
all 4356
imp 4357 89
= 547 3060
imp 4358 4359
+ 3062 1
= 4361 584
imp 4362 89
all 4363
imp 4364 89
imp 4365 1571
imp 4366 89
imp 4360 4367
imp 4368 89
+ 1153 1
= 4370 762
imp 4371 89
all 4372
imp 4373 89
imp 4374 191
= 3804 795
imp 4376 89
all 4377
imp 4378 89
= 3809 1266
= 1012 3970
imp 4381 89
all 4382
imp 4383 89
+ 3975 274
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4384 4390
imp 4391 89
imp 4392 89
imp 3967 4393
imp 4394 89
imp 4395 89
imp 254 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 3845 1728
imp 4405 89
imp 4406 89
imp 4404 4407
imp 4408 89
imp 4409 89
imp 4380 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4379 4424
imp 4425 89
imp 4375 4426
imp 4427 89
imp 4428 2310
imp 4429 89
imp 4430 89
imp 1648 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
+ 274 795
= 231 4440
imp 4441 89
all 4442
imp 4443 89
+ 127 762
= 231 4445
imp 4444 4446
+ 4440 1
= 4448 51
imp 4449 89
all 4450
imp 4451 89
imp 4452 191
imp 4453 89
imp 4447 4454
imp 4455 89
imp 4456 4020
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 2310
imp 4462 89
imp 4463 89
imp 1648 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4439 4472
imp 4369 4473
imp 1218 4474
all 4475
= 113 762
imp 4477 89
all 4478
imp 4479 89
= 113 3220
imp 4481 89
all 4482
imp 4483 89
= 18 3062
imp 4484 4485
+ 3220 1
= 4487 112
imp 4488 89
all 4489
imp 4490 89
imp 4491 1571
imp 4492 89
imp 4486 4493
imp 4494 89
+ 1621 1
= 4496 274
imp 4497 89
all 4498
imp 4499 89
imp 4500 191
= 2248 1004
imp 4502 89
all 4503
imp 4504 89
= 2253 1229
v n18
= 169 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 924
all 4512
all 4513
s 3811
* 4515 5
s 4516
= 1012 4517
imp 4518 89
all 4519
imp 4520 89
* 1 4517
+ 4522 274
= 17 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 4521 4528
imp 4529 89
imp 4530 89
imp 4514 4531
imp 4532 89
imp 4533 89
imp 254 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 2914
imp 4543 89
imp 4544 89
imp 4506 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4505 4559
imp 4560 89
imp 4501 4561
imp 4562 89
imp 4563 2310
imp 4564 89
imp 4565 89
imp 1075 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 3709
imp 4495 4575
imp 4480 4576
all 4577
all 4578
spec 3715 127 4115
spec 4579 112 4580
spec 4476 17 4581
spec 4354 1 4582
mp 1576 4583 4115
mp 4265 4584 4115
mp 4264 4585 4115
mp 3747 4253 4586
intro 4587
intro 4588
intro 4589
intro 4590
intro 4591
gen 4592
gen 4593
gen 4594
gen 4595
gen 4596
intro 4597
imp 3747 89
all 4599
+ 591 274
= 231 4601
imp 4602 89
all 4603
imp 4604 89
+ 584 127
= 231 4606
imp 4605 4607
+ 4601 1
= 4609 51
imp 4610 89
all 4611
imp 4612 89
imp 4613 191
imp 4614 89
imp 4608 4615
imp 4616 89
imp 4617 2303
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 2310
imp 4623 89
imp 4624 89
imp 2226 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
spec 2325 5 4115
spec 4636 17 4637
imp 3736 2890
imp 4639 89
imp 4640 89
imp 1204 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 2526 2890
imp 4650 89
imp 4651 89
imp 1204 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4340 2890
imp 4661 89
imp 4662 89
imp 1930 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4351 104
imp 4671 4672
imp 4428 2890
imp 4674 89
imp 4675 89
imp 1648 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4439 104
imp 4684 4685
all 4686
imp 4563 2890
imp 4688 89
imp 4689 89
imp 1075 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4574 104
imp 4698 4699
all 4700
all 4701
spec 3660 127 4115
spec 4702 112 4703
spec 4687 1 4704
spec 4673 5 4705
+ 112 127
= 231 4707
imp 4708 89
all 4709
imp 4710 89
+ 17 112
= 4218 4712
imp 4711 4713
+ 4707 1
= 4715 51
imp 4716 89
all 4717
imp 4718 89
imp 4719 1212
imp 4720 89
imp 4714 4721
imp 4722 89
imp 3875 2890
imp 4724 89
imp 4725 89
imp 1930 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 3683 89
all 4735
imp 4736 89
imp 4737 4708
+ 3682 1
= 4739 51
imp 4740 89
all 4741
imp 4742 89
imp 4743 191
imp 4744 89
imp 4738 4745
imp 4746 89
= 737 591
imp 4748 89
all 4749
imp 4750 89
imp 4751 191
= 2756 112
imp 4753 89
all 4754
imp 4755 89
= 2761 584
imp 1180 4319
imp 4758 89
imp 4759 89
imp 4757 4760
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
imp 4771 89
all 4772
imp 4773 89
imp 4756 4774
imp 4775 89
imp 4752 4776
imp 4777 89
imp 4778 2890
imp 4779 89
imp 4780 89
imp 1930 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4747 4789
imp 4734 4790
imp 4025 2890
imp 4792 89
imp 4793 89
imp 1648 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 737 762
imp 4803 89
all 4804
imp 4805 89
imp 4806 191
= 3804 112
imp 4808 89
all 4809
imp 4810 89
= 3809 584
imp 1180 4407
imp 4813 89
imp 4814 89
imp 4812 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4811 4829
imp 4830 89
imp 4807 4831
imp 4832 89
imp 4833 2890
imp 4834 89
imp 4835 89
imp 1648 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 3693 4844
imp 4802 4845
all 4846
imp 4097 2890
imp 4848 89
imp 4849 89
imp 1075 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 231 1881
imp 4859 89
all 4860
imp 4861 89
+ 274 17
= 231 4863
imp 4862 4864
+ 1881 1
= 4866 51
imp 4867 89
all 4868
imp 4869 89
imp 4870 191
imp 4871 89
imp 4865 4872
imp 4873 89
imp 4874 2946
imp 4858 4875
all 4876
all 4877
spec 2951 17 4115
spec 4878 112 4879
spec 4847 1 4880
spec 4791 127 4881
mp 3747 4882 4115
imp 4708 4747
= 8 3682
= 25 3677
imp 4886 89
all 4887
imp 4888 89
imp 4889 4885
= 3685 17
imp 4891 89
all 4892
imp 4893 89
imp 4894 191
imp 4895 89
imp 4890 4896
imp 4897 89
imp 4885 4898
all 4899
spec 3407 4712 4115
spec 4900 51 4901
spec 4884 127 4902
+ 51 274
= 4904 1
+ 1 127
= 128 4906
spec 15 112 4115
spec 4907 17 4908
subst 4160 2157 4712 4909 4216
subst 4905 3046 4712 4910 4224
mp 4713 4903 4911
mp 4723 4883 4912
mp 4264 4706 4913
mp 4660 4914 4115
subst 3886 1 5 4915 4115
mp 4649 4115 4916
intro 4917
gen 4918
mp 4600 4638 4919
intro 4920
dne 4921
intro 4922
intro 4923
intro 4924
gen 4925
gen 4926
gen 4927
gen 4928
mp 3716 4598 4929
intro 4930
imp 1109 89
all 4932
spec 988 17 4115
imp 3385 89
all 4935
imp 4144 191
= 25 591
imp 4938 89
all 4939
imp 4940 89
= 1143 1004
imp 1257 1845
imp 4943 89
imp 4944 89
imp 4942 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4941 4959
imp 4960 89
imp 4937 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
spec 2151 127 4115
spec 4966 112 4967
= 112 17
= 127 1
imp 4340 2528
imp 4971 89
imp 4972 89
imp 1930 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
= 274 59
imp 4982 89
imp 4428 4983
imp 4984 89
imp 4985 89
imp 1648 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
= 112 70
imp 2526 4995
imp 1040 4996
imp 4994 4997
= 4496 795
imp 4999 89
all 5000
imp 5001 89
imp 5002 191
= 3953 1004
imp 5004 89
all 5005
imp 5006 89
= 3958 1229
imp 3995 1728
imp 5009 89
imp 5010 89
imp 4542 5011
imp 5012 89
imp 5013 89
imp 5008 5014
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
imp 5025 89
all 5026
imp 5027 89
imp 5007 5028
imp 5029 89
imp 5003 5030
imp 5031 89
= 584 59
imp 5033 89
imp 5032 5034
imp 5035 89
imp 5036 89
imp 2278 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 4340 2527
imp 1930 5046
imp 5045 5047
all 5048
+ 1586 1
= 5050 1004
imp 5051 89
all 5052
imp 5053 89
imp 5054 191
+ 1004 1
= 5056 1145
imp 5057 89
all 5058
imp 5059 89
+ 1229 112
= 5061 1258
v n19
= 169 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 924
all 5068
all 5069
s 3960
* 5071 5
s 5072
= 1012 5073
imp 5074 89
all 5075
imp 5076 89
* 1 5073
+ 5078 274
= 17 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5077 5084
imp 5085 89
imp 5086 89
imp 5070 5087
imp 5088 89
imp 5089 89
imp 254 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
= 634 4517
imp 5099 89
all 5100
imp 5101 89
+ 4522 127
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 4514 5111
imp 5112 89
imp 5113 89
imp 254 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 1728
imp 5123 89
imp 5124 89
imp 5098 5125
imp 5126 89
imp 5127 89
imp 5062 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5060 5142
imp 5143 89
imp 5055 5144
imp 5145 89
imp 5146 2528
imp 5147 89
imp 5148 89
imp 1294 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 4428 2309
imp 1648 5158
imp 5157 5159
all 5160
all 5161
+ 1267 1
= 5163 584
imp 5164 89
all 5165
imp 5166 89
imp 5167 191
= 1214 1266
imp 5169 89
all 5170
imp 5171 89
= 1219 1221
v n20
= 169 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 924
all 5179
all 5180
s 4507
* 5182 5
s 5183
= 1012 5184
imp 5185 89
all 5186
imp 5187 89
* 1 5184
+ 5189 274
= 17 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5188 5195
imp 5196 89
imp 5197 89
imp 5181 5198
imp 5199 89
imp 5200 89
imp 254 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 2505
imp 5210 89
imp 5211 89
imp 5173 5212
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
imp 5223 89
all 5224
imp 5225 89
imp 5172 5226
imp 5227 89
imp 5168 5228
imp 5229 89
imp 5230 2528
imp 5231 89
imp 5232 89
imp 1204 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
= 4496 127
imp 5242 89
all 5243
imp 5244 89
imp 5245 191
= 128 1004
imp 5247 89
all 5248
imp 5249 89
= 1577 1229
imp 4542 2543
imp 5252 89
imp 5253 89
imp 5251 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5250 5268
imp 5269 89
imp 5246 5270
imp 5271 89
imp 5272 2309
imp 2226 5273
imp 5241 5274
all 5275
all 5276
all 5277
spec 2571 274 4115
spec 5278 127 5279
spec 5162 17 5280
spec 5049 5 5281
spec 4998 1 5282
mp 4981 5283 4115
mp 1075 5284 4115
mp 3385 5285 4115
subst 4162 17 59 5286 4164
imp 4340 4983
imp 5288 89
imp 5289 89
imp 1930 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 4428 5034
imp 5299 89
imp 5300 89
imp 1648 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 127 70
imp 2526 5310
imp 1040 5311
imp 5309 5312
= 591 59
imp 5314 89
imp 5032 5315
imp 5316 89
imp 5317 89
imp 2278 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 4340 4982
imp 1930 5327
imp 5326 5328
all 5329
spec 5162 112 5280
spec 5330 5 5331
spec 5313 1 5332
mp 5298 5333 4115
mp 1075 5334 4115
mp 3385 5335 4115
subst 4970 59 17 5287 5336
mp 4969 4115 5337
intro 5338
gen 5339
mp 4936 4968 5340
intro 5341
dne 5342
mp 37 4115 5343
intro 5344
gen 5345
mp 4933 4934 5346
intro 5347
dne 5348
intro 5349
intro 5350
gen 5351
gen 5352
gen 5353
gen 5354
mp 3661 4931 5355
intro 5356
= 112 193
imp 5358 89
all 5359
spec 236 17 4115
= 231 238
imp 5362 89
all 5363
imp 5364 89
= 239 5
imp 5366 89
all 5367
imp 5368 89
imp 5369 235
imp 5365 5370
imp 108 235
imp 319 5372
all 5373
spec 125 51 4115
spec 5374 238 5375
spec 5371 17 5376
spec 102 51 4115
mp 5365 5377 5378
mp 3636 5379 4115
mp 565 5361 5380
imp 2433 924
all 5382
all 5383
imp 5384 3602
imp 5385 89
imp 5386 89
imp 254 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
+ 762 633
= 231 5396
imp 5397 89
all 5398
imp 5399 89
+ 591 373
= 231 5401
imp 5400 5402
+ 5396 1
= 5404 51
imp 5405 89
all 5406
imp 5407 89
imp 5408 191
imp 5409 89
imp 5403 5410
imp 5411 89
= 7 633
imp 5413 89
all 5414
imp 5415 89
imp 5416 1571
= 634 5
imp 5418 89
all 5419
imp 5420 89
= 1688 127
imp 1724 1654
imp 5423 89
imp 5424 89
imp 1368 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5421 5442
imp 5443 89
imp 5417 5444
imp 5445 89
imp 5446 89
imp 5412 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 2890
imp 5453 89
imp 5454 89
imp 5395 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
= 169 635
imp 5464 89
all 5465
imp 5466 89
imp 5467 3918
all 5468
all 5469
s 373
* 5471 5
s 5472
= 1012 5473
imp 5474 89
all 5475
imp 5476 89
* 1 5473
+ 5478 274
= 17 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5477 5484
imp 5485 89
imp 5486 89
imp 5470 5487
imp 5488 89
imp 5489 89
imp 254 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 865 4061
all 5499
all 5500
= 3330 874
imp 5502 89
all 5503
imp 5504 89
+ 879 584
= 17 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5505 5511
imp 5512 89
imp 5513 89
imp 5501 5514
imp 5515 89
imp 5516 89
imp 254 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 169 1013
imp 5526 89
all 5527
imp 5528 89
imp 5529 924
all 5530
all 5531
s 861
* 5533 5
s 5534
= 634 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 127
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
imp 5548 89
imp 5532 5549
imp 5550 89
imp 5551 89
imp 254 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
+ 795 635
= 231 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 5397
+ 5561 1
= 5567 51
imp 5568 89
all 5569
imp 5570 89
imp 5571 191
imp 5572 89
imp 5566 5573
imp 5574 89
= 7 635
imp 5576 89
all 5577
imp 5578 89
imp 5579 1571
= 1012 5
imp 5581 89
all 5582
imp 5583 89
+ 1013 112
= 5585 127
= 634 1770
imp 5587 89
all 5588
imp 5589 89
+ 1775 127
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5590 5596
imp 5597 89
imp 5598 89
imp 1767 5599
imp 5600 89
imp 5601 89
imp 254 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 1654
imp 5611 89
imp 5612 89
imp 1368 5613
imp 5614 89
imp 5615 89
imp 5586 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5584 5630
imp 5631 89
imp 5580 5632
imp 5633 89
imp 5634 89
imp 5575 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 2310
imp 5641 89
imp 5642 89
imp 5560 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 5421
imp 5525 5652
imp 319 5653
imp 4045 5654
= 231 591
imp 5656 89
all 5657
imp 5658 89
* 5 1145
s 5660
+ 5661 1
= 5662 280
imp 5663 89
all 5664
imp 5665 89
+ 285 5660
= 127 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 273 5674
imp 2433 5675
all 5676
all 5677
imp 5678 3602
imp 5679 89
imp 5680 89
imp 254 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
+ 1004 861
= 231 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 5562
+ 5690 1
= 5696 51
imp 5697 89
all 5698
imp 5699 89
imp 5700 191
imp 5701 89
imp 5695 5702
imp 5703 89
imp 5704 3548
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 2310
imp 5710 89
imp 5711 89
imp 3459 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 186
imp 5689 5721
imp 565 5722
imp 5659 5723
all 5724
= 231 762
imp 5726 89
all 5727
imp 5728 89
* 5 1266
s 5730
+ 5731 1
= 5732 280
imp 5733 89
all 5734
imp 5735 89
+ 285 5730
= 127 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 273 5744
imp 2433 5745
all 5746
all 5747
imp 5748 3602
imp 5749 89
imp 5750 89
imp 254 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
+ 1145 861
= 231 5760
imp 5761 89
all 5762
imp 5763 89
+ 1004 635
= 231 5765
imp 5764 5766
+ 5760 1
= 5768 51
imp 5769 89
all 5770
imp 5771 89
imp 5772 191
imp 5773 89
imp 5767 5774
imp 5775 89
imp 5776 3548
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 2310
imp 5782 89
imp 5783 89
imp 3459 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 186
imp 5759 5793
imp 565 5794
imp 5729 5795
all 5796
all 5797
spec 3631 127 4115
spec 5798 1 5799
spec 5725 17 5800
spec 5655 5 5801
mp 3898 5802 4115
= 239 6
imp 5804 89
all 5805
imp 5806 89
imp 5807 235
spec 342 51 4115
spec 5808 1 5809
subst 5369 112 193 4115 4115
mp 5807 5810 5811
mp 235 5803 5812
imp 583 4061
all 5814
all 5815
s 3037
= 3330 5817
imp 5818 89
all 5819
imp 5820 89
* 1 5817
+ 5822 584
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5821 5828
imp 5829 89
imp 5830 89
imp 5816 5831
imp 5832 89
imp 5833 89
imp 254 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
subst 5842 112 193 4115 4115
mp 5498 5813 5843
+ 795 127
= 231 5845
imp 5846 89
all 5847
imp 5848 89
= 231 2253
imp 5849 5850
+ 5845 1
= 5852 51
imp 5853 89
all 5854
imp 5855 89
imp 5856 191
imp 5857 89
imp 5851 5858
imp 5859 89
imp 5860 2722
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 2528
imp 5866 89
imp 5867 89
imp 1547 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
subst 5876 112 193 4115 4115
mp 5463 5844 5877
mp 1841 4115 5878
intro 5879
gen 5880
mp 5360 5381 5881
intro 5882
dne 5883
intro 5884
intro 5885
intro 5886
intro 5887
gen 5888
gen 5889
gen 5890
gen 5891
mp 3644 5357 5892
intro 5893
imp 1079 3918
all 5895
all 5896
imp 5897 1098
imp 5898 89
imp 5899 89
imp 254 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 755 4061
all 5911
all 5912
imp 5913 849
imp 5914 89
imp 5915 89
imp 254 5916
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
spec 907 112 4115
spec 5927 17 5928
+ 795 762
= 231 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 2735
+ 5930 1
= 5936 51
imp 5937 89
all 5938
imp 5939 89
imp 5940 191
imp 5941 89
imp 5935 5942
imp 5943 89
imp 5944 3870
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 2310
imp 5950 89
imp 5951 89
imp 1930 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
+ 1004 274
= 231 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 5846
+ 5963 1
= 5969 51
imp 5970 89
all 5971
imp 5972 89
imp 5973 191
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 2303
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 2310
imp 5983 89
imp 5984 89
imp 2226 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
spec 2325 127 4115
spec 5996 112 5997
* 584 17
s 5999
+ 6000 1
= 6001 112
imp 6002 89
all 6003
imp 6004 89
= 634 6000
imp 6006 89
all 6007
imp 6008 89
* 591 112
s 6010
= 1012 6011
imp 6012 89
all 6013
imp 6014 89
+ 6011 1
= 6016 5
imp 6017 89
all 6018
imp 6019 89
imp 6020 5584
imp 6015 6021
= 3330 17
imp 6023 89
all 6024
imp 6025 89
imp 108 3485
imp 6026 6027
all 6028
* 274 5
s 6030
spec 125 373 4115
spec 6029 6031 6032
spec 6022 17 6033
= 373 6031
= 633 1
imp 6036 5584
spec 110 373 4115
spec 6037 6031 6038
= 633 193
= 1 5999
* 584 1
* 1 584
= 6042 6043
spec 66 274 4115
spec 6044 5 6045
refl 6030
law 6047
subst 6041 6030 275 6046 6048
imp 3428 4061
all 6050
all 6051
= 3330 3434
imp 6053 89
all 6054
imp 6055 89
+ 3439 584
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 89
imp 6052 6065
imp 6066 89
imp 6067 89
imp 254 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 1044 4061
all 6077
all 6078
imp 6079 1064
imp 6080 89
imp 6081 89
imp 254 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 1008 5675
all 6091
all 6092
imp 6093 1029
imp 6094 89
imp 6095 89
imp 254 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
= 169 1621
imp 6105 89
all 6106
imp 6107 89
imp 6108 5675
all 6109
all 6110
s 1013
* 6112 5
s 6113
= 737 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 112
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
imp 6127 89
imp 6111 6128
imp 6129 89
imp 6130 89
imp 254 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
* 17 584
= 1 6140
imp 6139 6141
imp 6104 6142
imp 1149 5745
all 6144
all 6145
imp 6146 1919
imp 6147 89
imp 6148 89
imp 254 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 2027 5745
all 6158
all 6159
= 737 2033
imp 6161 89
all 6162
imp 6163 89
+ 2038 112
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 89
imp 6160 6173
imp 6174 89
imp 6175 89
imp 254 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
= 1 830
imp 6184 6185
imp 6157 6186
all 6187
* 5 1229
s 6189
+ 6190 1
= 6191 280
imp 6192 89
all 6193
imp 6194 89
+ 285 6189
= 127 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6195 6201
imp 6202 89
imp 273 6203
imp 1482 6204
all 6205
all 6206
imp 6207 1536
imp 6208 89
imp 6209 89
imp 254 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 2433 6204
all 6219
all 6220
imp 6221 2452
imp 6222 89
imp 6223 89
imp 254 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
= 1 2371
imp 6232 6233
imp 6218 6234
all 6235
all 6236
spec 2470 274 4115
spec 6237 127 6238
spec 6188 5 6239
spec 6143 112 6240
mp 6090 6241 4115
mp 6076 6242 4115
subst 4970 275 6030 6049 6243
refl 373
law 6245
subst 6040 112 6030 6244 6246
mp 6035 6039 6247
mp 6009 6034 6248
* 2227 5
+ 6250 1
= 6251 112
imp 6252 89
all 6253
imp 6254 89
= 6001 6250
imp 6256 89
all 6257
imp 6258 89
* 2739 17
= 6016 6260
imp 6261 89
all 6262
imp 6263 89
+ 6260 1
= 6265 5
imp 6266 89
all 6267
imp 6268 89
imp 6269 6020
imp 6264 6270
* 762 127
s 6272
+ 6273 1
= 6274 17
imp 6275 89
all 6276
imp 6277 89
= 6274 5
imp 6279 89
all 6280
imp 6281 89
imp 108 6282
imp 6278 6283
all 6284
* 1796 1
spec 125 6031 4115
spec 6285 6286 6287
spec 6271 17 6288
= 3330 2227
imp 6290 89
all 6291
imp 6292 89
= 1207 2739
imp 6294 89
all 6295
imp 6296 89
* 2739 5
= 6016 6298
imp 6299 89
all 6300
imp 6301 89
imp 121 6302
imp 565 6303
imp 6297 6304
= 4282 2734
imp 6306 89
all 6307
imp 6308 89
* 762 17
s 6310
+ 6311 1
* 2734 5
= 6312 6313
imp 6314 89
all 6315
imp 6316 89
imp 108 6317
imp 319 6318
imp 6309 6319
all 6320
= 4370 112
imp 6322 89
all 6323
imp 6324 89
* 795 17
s 6326
+ 6327 1
= 6328 148
imp 6329 89
all 6330
imp 6331 89
imp 108 6332
imp 319 6333
imp 6325 6334
all 6335
all 6336
spec 2483 274 4115
spec 6337 1796 6338
spec 6321 5 6339
spec 6305 1 6340
+ 0 584
s 6342
+ 6343 1
= 6344 2227
imp 6345 89
all 6346
imp 6347 89
= 3330 6343
imp 6349 89
all 6350
imp 6351 89
+ 0 591
s 6353
= 1207 6354
imp 6355 89
all 6356
imp 6357 89
+ 6354 1
= 6359 5
imp 6360 89
all 6361
imp 6362 89
imp 6363 4148
imp 6358 6364
= 4282 17
imp 6366 89
all 6367
imp 6368 89
= 4282 5
imp 6370 89
all 6371
imp 6372 89
imp 108 6373
imp 6369 6374
all 6375
+ 0 274
s 6377
spec 125 635 4115
spec 6376 6378 6379
spec 6365 1796 6380
= 635 6378
= 861 1
imp 6383 4148
spec 110 635 4115
spec 6384 6378 6385
= 1 6343
= 6343 1
+ 1 584
= 1214 6389
spec 15 274 4115
spec 6390 51 6391
= 1 3060
= 3060 1
+ 584 0
s 6395
= 6396 193
add0 274
law 6398
refl 4226
law 6400
subst 6397 2953 274 6399 6401
addS 274 0
law 6403
subst 6394 4226 635 6402 6404
refl 3209
law 6406
subst 6393 3209 635 6405 6407
= 6343 193
spec 3 274 4115
refl 6378
law 6411
subst 6409 6377 274 6410 6412
subst 6388 635 3209 6408 6413
subst 6388 3209 4904 6392 6414
subst 6387 6378 4904 6415 6412
subst 6383 3209 4904 6392 6408
subst 6383 4904 6378 6416 6417
mp 6382 6386 6418
mp 6352 6381 6419
= 3685 2227
imp 6421 89
all 6422
imp 6423 89
= 6344 3677
imp 6425 89
all 6426
imp 6427 89
= 6359 3717
imp 6429 89
all 6430
imp 6431 89
= 3723 5
imp 6433 89
all 6434
imp 6435 89
imp 6436 6363
imp 6432 6437
+ 0 762
s 6439
+ 6440 1
= 6441 17
imp 6442 89
all 6443
imp 6444 89
= 6441 5
imp 6446 89
all 6447
imp 6448 89
imp 108 6449
imp 6445 6450
all 6451
spec 125 6378 4115
spec 6452 3682 6453
spec 6438 1796 6454
= 1214 584
imp 6456 89
all 6457
imp 6458 89
+ 584 5
= 6359 6460
imp 6461 89
all 6462
imp 6463 89
imp 2760 6464
imp 4045 6465
+ 0 17
s 6467
+ 6468 1
+ 591 5
= 6469 6470
imp 6471 89
all 6472
imp 6473 89
imp 108 6474
imp 5659 6475
all 6476
= 6469 135
imp 6478 89
all 6479
imp 6480 89
imp 108 6481
imp 565 6482
all 6483
all 6484
spec 2495 0 4115
spec 6485 127 6486
spec 6477 274 6487
spec 6466 274 6488
mp 3898 6489 4115
spec 92 274 4115
mp 6459 6490 6491
mp 6428 6455 6492
= 3682 1796
= 3677 1
imp 6495 6436
spec 110 3682 4115
spec 6496 1796 6497
= 1 2227
spec 6390 127 6391
refl 1796
law 6501
subst 6499 1796 3682 6500 6502
mp 6494 6498 6503
mp 6424 6493 6504
mp 6348 6420 6505
mp 6293 6341 6506
= 737 1015
imp 6508 89
all 6509
imp 6510 89
+ 1020 112
= 17 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6511 6517
imp 6518 89
imp 6519 89
imp 6093 6520
imp 6521 89
imp 6522 89
imp 254 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 235
imp 755 5745
all 6533
all 6534
imp 6535 849
imp 6536 89
imp 6537 89
imp 254 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 235
all 6547
spec 2500 274 4115
mp 4045 6549 4115
spec 6548 127 6550
spec 6532 5 6551
mp 6090 6552 4115
mp 319 6507 6553
+ 1004 795
= 231 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 5931
+ 6555 1
= 6561 51
imp 6562 89
all 6563
imp 6564 89
imp 6565 191
imp 6566 89
imp 6560 6567
imp 6568 89
imp 6569 4020
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 2310
imp 6575 89
imp 6576 89
imp 1648 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 121
imp 6104 6586
+ 1145 1004
= 231 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 6556
+ 6588 1
= 6594 51
imp 6595 89
all 6596
imp 6597 89
imp 6598 191
imp 6599 89
imp 6593 6600
imp 6601 89
= 7 1004
imp 6603 89
all 6604
imp 6605 89
imp 6606 1571
= 5056 5
imp 6608 89
all 6609
imp 6610 89
= 5061 127
imp 5122 1654
imp 6613 89
imp 6614 89
imp 1368 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6611 6632
imp 6633 89
imp 6607 6634
imp 6635 89
imp 6636 89
imp 6602 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 2310
imp 6643 89
imp 6644 89
imp 2278 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 108
imp 6157 6654
all 6655
+ 1266 584
= 231 6657
imp 6658 89
all 6659
imp 6660 89
+ 1145 274
= 231 6662
imp 6661 6663
+ 6657 1
= 6665 51
imp 6666 89
all 6667
imp 6668 89
imp 6669 191
imp 6670 89
imp 6664 6671
imp 6672 89
imp 6673 2883
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 2310
imp 6679 89
imp 6680 89
imp 1075 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 108
imp 6218 6690
all 6691
all 6692
spec 3588 274 4115
spec 6693 127 6694
spec 6656 5 6695
spec 6587 1 6696
mp 6090 6697 4115
mp 5960 6698 4115
mp 108 6554 6699
mp 6259 6289 6700
= 6286 17
= 6250 1
imp 6703 6269
spec 110 6286 4115
spec 6704 17 6705
+ 795 1013
= 231 6707
imp 6708 89
all 6709
imp 6710 89
+ 762 1048
= 231 6712
imp 6711 6713
+ 6707 1
= 6715 51
imp 6716 89
all 6717
imp 6718 89
imp 6719 191
imp 6720 89
imp 6714 6721
imp 6722 89
= 7 1013
imp 6724 89
all 6725
imp 6726 89
imp 6727 1571
+ 1586 112
= 6729 127
= 169 4515
imp 6731 89
all 6732
imp 6733 89
imp 6734 924
all 6735
all 6736
s 3488
* 6738 5
s 6739
= 634 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 127
= 17 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
imp 6753 89
imp 6737 6754
imp 6755 89
imp 6756 89
imp 254 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 1654
imp 6766 89
imp 6767 89
imp 1368 6768
imp 6769 89
imp 6770 89
imp 6730 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6373 6785
imp 6786 89
imp 6728 6787
imp 6788 89
imp 6789 89
imp 6723 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 2528
imp 6796 89
imp 6797 89
imp 2058 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
+ 1004 1153
= 231 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 6708
+ 6807 1
= 6813 51
imp 6814 89
all 6815
imp 6816 89
imp 6817 191
imp 6818 89
imp 6812 6819
imp 6820 89
= 7 1153
imp 6822 89
all 6823
imp 6824 89
imp 6825 1571
= 4370 5
imp 6827 89
all 6828
imp 6829 89
+ 1267 112
= 6831 127
= 169 5071
imp 6833 89
all 6834
imp 6835 89
imp 6836 924
all 6837
all 6838
s 3968
* 6840 5
s 6841
= 634 6842
imp 6843 89
all 6844
imp 6845 89
* 1 6842
+ 6847 127
= 17 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6846 6853
imp 6854 89
imp 6855 89
imp 6839 6856
imp 6857 89
imp 6858 89
imp 254 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 1654
imp 6868 89
imp 6869 89
imp 1368 6870
imp 6871 89
imp 6872 89
imp 6832 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6830 6887
imp 6888 89
imp 6826 6889
imp 6890 89
imp 6891 89
imp 6821 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 4983
imp 6898 89
imp 6899 89
imp 1724 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
* 2227 1
= 112 6909
imp 6585 6910
imp 6908 6911
+ 1145 1621
= 231 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 6808
+ 6913 1
= 6919 51
imp 6920 89
all 6921
imp 6922 89
imp 6923 191
imp 6924 89
imp 6918 6925
imp 6926 89
= 7 1621
imp 6928 89
all 6929
imp 6930 89
imp 6931 1571
= 4496 5
imp 6933 89
all 6934
imp 6935 89
+ 1230 112
= 6937 127
= 169 5182
imp 6939 89
all 6940
imp 6941 89
imp 6942 924
all 6943
all 6944
s 4515
* 6946 5
s 6947
= 634 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 127
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
imp 6961 89
imp 6945 6962
imp 6963 89
imp 6964 89
imp 254 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 1654
imp 6974 89
imp 6975 89
imp 1368 6976
imp 6977 89
imp 6978 89
imp 6938 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6936 6993
imp 6994 89
imp 6932 6995
imp 6996 89
imp 6997 89
imp 6927 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 2890
imp 7004 89
imp 7005 89
imp 5610 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
* 2739 1
= 5 7015
imp 6653 7016
imp 7014 7017
all 7018
+ 1266 861
= 231 7020
imp 7021 89
all 7022
imp 7023 89
+ 1145 635
= 231 7025
imp 7024 7026
+ 7020 1
= 7028 51
imp 7029 89
all 7030
imp 7031 89
imp 7032 191
imp 7033 89
imp 7027 7034
imp 7035 89
imp 7036 3548
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 2890
imp 7042 89
imp 7043 89
imp 3459 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
+ 762 17
* 7053 1
= 5 7054
imp 6689 7055
imp 7052 7056
all 7057
all 7058
spec 3582 274 4115
spec 7059 127 7060
spec 7019 17 7061
spec 6912 1 7062
mp 6806 7063 4115
mp 5960 7064 4115
subst 4162 17 6286 7065 4164
mp 6702 6706 7066
mp 6255 6701 7067
mp 6005 6249 7068
mp 1875 4115 7069
intro 7070
gen 7071
mp 5962 5998 7072
intro 7073
dne 7074
mp 1841 4115 7075
intro 7076
gen 7077
mp 5910 5929 7078
intro 7079
dne 7080
intro 7081
intro 7082
intro 7083
intro 7084
gen 7085
gen 7086
gen 7087
gen 7088
mp 3632 5894 7089
intro 7090
imp 3624 108
imp 3613 7092
all 7093
all 7094
imp 3587 7095
all 7096
imp 258 845
all 7098
all 7099
imp 7100 1381
imp 7101 89
imp 7102 89
imp 254 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
= 231 6395
imp 7112 89
all 7113
imp 7114 89
imp 7115 2954
+ 6395 1
= 7117 51
imp 7118 89
all 7119
imp 7120 89
imp 7121 191
imp 7122 89
imp 7116 7123
imp 7124 89
imp 7125 2995
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 2310
imp 7131 89
imp 7132 89
imp 1392 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 108
imp 7111 7142
all 7143
all 7144
ind 3587
= 17 1
imp 7147 121
spec 110 5 4115
spec 7148 1 7149
= 1 5
+ 591 0
= 231 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 7112
+ 7152 1
= 7158 51
imp 7159 89
all 7160
imp 7161 89
imp 7162 191
imp 7163 89
imp 7157 7164
imp 7165 89
imp 7166 2995
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 2310
imp 7172 89
imp 7173 89
imp 1392 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 1452
spec 3013 17 4115
spec 7183 1 7184
mp 7141 7185 4115
refl 1
law 7187
subst 7151 1 51 7186 7188
imp 258 2386
all 7190
all 7191
imp 7192 1440
imp 7193 89
imp 7194 89
imp 254 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 1452
spec 2358 17 4115
spec 7204 5 7205
mp 7111 7206 4115
subst 7147 51 1 7189 7207
mp 104 7150 7208
intro 7209
intro 7210
gen 7211
gen 7212
mp 7145 7146 7213
+ 5999 1
= 7215 112
imp 7216 89
all 7217
imp 7218 89
= 128 5999
imp 7220 89
all 7221
imp 7222 89
= 2248 6010
imp 7224 89
all 7225
imp 7226 89
+ 6010 1
= 7228 5
imp 7229 89
all 7230
imp 7231 89
imp 7232 2252
imp 7227 7233
spec 4201 6030 4202
spec 7234 17 7235
= 112 6030
imp 4970 2252
spec 110 112 4115
spec 7238 6030 7239
mp 7237 7240 6244
mp 7223 7236 7241
= 7215 6250
imp 7243 89
all 7244
imp 7245 89
= 7228 6260
imp 7247 89
all 7248
imp 7249 89
imp 6269 7232
imp 7250 7251
+ 6272 1
= 7253 17
imp 7254 89
all 7255
imp 7256 89
= 7253 5
imp 7258 89
all 7259
imp 7260 89
imp 108 7261
imp 7257 7262
all 7263
spec 125 6030 4115
spec 7264 6286 7265
spec 7252 17 7266
= 1214 2227
imp 7268 89
all 7269
imp 7270 89
= 2756 2739
imp 7272 89
all 7273
imp 7274 89
= 7228 6298
imp 7276 89
all 7277
imp 7278 89
imp 121 7279
imp 7275 7280
= 3804 2734
imp 7282 89
all 7283
imp 7284 89
+ 6310 1
= 7286 6313
imp 7287 89
all 7288
imp 7289 89
imp 108 7290
imp 7285 7291
all 7292
= 3953 112
imp 7294 89
all 7295
imp 7296 89
+ 6326 1
= 7298 148
imp 7299 89
all 7300
imp 7301 89
imp 108 7302
imp 7297 7303
all 7304
all 7305
spec 157 274 4115
spec 7306 1796 7307
spec 7293 5 7308
spec 7281 1 7309
= 1796 1796
spec 7269 127 4115
mp 7311 7312 6502
intro 7313
mp 7271 7310 7314
spec 6656 5 4115
spec 6587 1 7316
mp 6090 7317 4115
mp 5960 7318 4115
mp 108 7315 7319
mp 7246 7267 7320
mp 6255 7321 7067
mp 7219 7242 7322
mp 132 4115 7323
intro 7324
gen 7325
mp 5962 5998 7326
intro 7327
dne 7328
mp 117 4115 7329
intro 7330
gen 7331
mp 5910 5929 7332
intro 7333
dne 7334
intro 7335
intro 7336
gen 7337
gen 7338
intro 7339
gen 7340
mp 7097 7214 7341
gen 7342
mp 3589 7091 7343
intro 7344
= 2157 0
imp 7346 89
= 1002 193
imp 7348 89
all 7349
spec 198 2157 4115
mp 7347 7351 4115
* 1002 5
= 17 7353
= 112 1
+ 1 51
* 7356 5
* 1796 17
= 1 7358
* 1 17
+ 5 51
* 7361 17
= 7360 7362
= 1 1796
refl 1002
law 7365
subst 7364 1002 193 4115 7366
* 6 17
= 7368 1
+ 64 5
= 1 7362
= 7362 1
* 231 5
+ 51 5
* 7374 17
= 7375 1
+ 5 64
= 25 42
spec 15 5 4115
spec 7378 64 7379
+ 240 64
* 51 17
* 5 17
+ 7382 7383
+ 1 7383
= 7384 7385
spec 56 5 4115
refl 7381
law 7388
subst 7386 240 5 7387 7389
* 7374 1
+ 55 59
= 7391 7392
all 7393
spec 80 51 4115
spec 7394 1 7395
spec 7393 5 7396
subst 7376 7381 7377 7390 7397
subst 7376 7377 7370 7380 7398
= 7362 7360
spec 15 1 4115
spec 14 51 7401
refl 7357
law 7403
subst 7400 7356 231 7402 7404
subst 7372 7373 7370 7399 7405
subst 7371 7357 7370 7406 7404
= 7368 7360
= 6 1
= 1 7361
= 7361 1
+ 1 0
s 7412
+ 5 0
s 7414
= 7415 193
add0 1
law 7417
refl 7413
law 7419
subst 7416 7412 1 7418 7420
addS 1 0
law 7422
subst 7411 7413 193 7421 7423
refl 7356
law 7425
subst 7410 7356 193 7424 7426
subst 7409 7356 231 7402 7427
* 193 5
refl 7429
law 7430
subst 7408 193 231 7428 7431
subst 7369 7373 7370 7399 7432
subst 7369 7370 7357 7407 7433
subst 7363 193 1002 7367 7434
refl 7353
law 7436
subst 7359 7353 7357 7435 7437
= 737 584
imp 7439 89
all 7440
imp 7441 89
imp 7442 191
= 1214 112
imp 7444 89
all 7445
imp 7446 89
= 1219 584
imp 1180 2505
imp 7449 89
imp 7450 89
imp 7448 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7447 7465
imp 7466 89
imp 7443 7467
imp 7468 89
imp 7469 2890
imp 7470 89
imp 7471 89
imp 1204 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
= 169 3072
imp 7481 89
all 7482
imp 7483 89
imp 7484 924
all 7485
all 7486
s 3220
* 7488 5
s 7489
= 634 7490
imp 7491 89
all 7492
imp 7493 89
* 1 7490
+ 7495 127
= 17 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7494 7501
imp 7502 89
imp 7503 89
imp 7487 7504
imp 7505 89
imp 7506 89
imp 254 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
s 3049
+ 7516 1
= 7517 3060
imp 7518 89
all 7519
imp 7520 89
imp 7521 191
= 4272 3049
imp 7523 89
all 7524
imp 7525 89
+ 3109 112
= 7527 3060
= 1012 3112
imp 7529 89
all 7530
imp 7531 89
+ 3117 274
= 17 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 7540 89
imp 3108 7541
imp 7542 89
imp 7543 89
imp 254 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
= 634 3233
imp 7553 89
all 7554
imp 7555 89
+ 3238 127
= 17 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 89
imp 3230 7565
imp 7566 89
imp 7567 89
imp 254 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 1728
imp 7577 89
imp 7578 89
imp 7552 7579
imp 7580 89
imp 7581 89
imp 7528 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7526 7596
imp 7597 89
imp 7522 7598
imp 7599 89
imp 7600 2528
imp 7601 89
imp 7602 89
imp 7515 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
= 3048 3062
imp 7612 89
all 7613
imp 7614 89
imp 7615 191
= 4361 3046
imp 7617 89
all 7618
imp 7619 89
+ 3072 112
= 7621 3062
+ 1221 51
= 169 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 924
all 7628
all 7629
s 3259
* 7631 5
s 7632
= 634 7633
imp 7634 89
all 7635
imp 7636 89
* 1 7633
+ 7638 127
= 17 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
imp 7646 89
imp 7630 7647
imp 7648 89
imp 7649 89
imp 254 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 1728
imp 7659 89
imp 7660 89
imp 3100 7661
imp 7662 89
imp 7663 89
imp 7622 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7620 7678
imp 7679 89
imp 7616 7680
imp 7681 89
imp 7682 4983
imp 7683 89
imp 7684 89
imp 3137 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
= 634 591
imp 7694 89
all 7695
imp 7696 89
imp 7697 191
= 2756 127
imp 7699 89
all 7700
imp 7701 89
= 2761 591
imp 1906 4319
imp 7704 89
imp 7705 89
imp 7703 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7702 7720
imp 7721 89
imp 7698 7722
imp 7723 89
imp 7724 2310
imp 7725 89
imp 7726 89
imp 1930 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
* 7361 1
= 112 7736
imp 7735 7737
imp 7693 7738
= 634 3075
imp 7740 89
all 7741
imp 7742 89
+ 3080 127
= 17 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 89
imp 3071 7752
imp 7753 89
imp 7754 89
imp 254 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
s 3209
+ 7764 1
= 7765 3220
imp 7766 89
all 7767
imp 7768 89
imp 7769 191
= 4487 3209
imp 7771 89
all 7772
imp 7773 89
+ 3101 112
= 7775 3220
= 1012 3269
imp 7777 89
all 7778
imp 7779 89
+ 3274 274
= 17 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7780 7786
imp 7787 89
imp 7788 89
imp 3266 7789
imp 7790 89
imp 7791 89
imp 254 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
+ 3811 51
= 169 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 924
all 7806
all 7807
s 3223
* 7809 5
s 7810
= 634 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 127
= 17 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
imp 7824 89
imp 7808 7825
imp 7826 89
imp 7827 89
imp 254 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 1728
imp 7837 89
imp 7838 89
imp 7800 7839
imp 7840 89
imp 7841 89
imp 7776 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7774 7856
imp 7857 89
imp 7770 7858
imp 7859 89
imp 7860 2890
imp 7861 89
imp 7862 89
imp 7763 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
= 1012 762
imp 7872 89
all 7873
imp 7874 89
imp 7875 191
= 3804 274
imp 7877 89
all 7878
imp 7879 89
= 3809 762
imp 1613 4407
imp 7882 89
imp 7883 89
imp 7881 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7880 7898
imp 7899 89
imp 7876 7900
imp 7901 89
imp 7902 2310
imp 7903 89
imp 7904 89
imp 1648 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
* 3163 1
= 5 7914
imp 7913 7915
imp 7871 7916
all 7917
spec 3403 1 4115
spec 3402 112 7919
spec 7918 17 7920
spec 7739 5 7921
= 737 3062
imp 7923 89
all 7924
imp 7925 89
imp 7926 191
= 4361 112
imp 7928 89
all 7929
imp 7930 89
= 7621 584
imp 1180 7661
imp 7933 89
imp 7934 89
imp 7932 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7931 7949
imp 7950 89
imp 7927 7951
imp 7952 89
imp 7953 4983
imp 7954 89
imp 7955 89
imp 3137 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
subst 7410 7356 231 7402 7426
subst 7409 231 7356 7965 7428
subst 7410 193 1002 7367 7966
s 2734
+ 7968 1
= 7969 112
imp 7970 89
all 7971
imp 7972 89
imp 7973 191
= 113 2734
imp 7975 89
all 7976
imp 7977 89
= 1881 6588
+ 3811 1221
= 169 7980
imp 7981 89
all 7982
imp 7983 89
imp 7984 924
all 7985
all 7986
+ 1258 1229
s 7988
* 7989 5
s 7990
= 1012 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 274
= 17 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
imp 8004 89
imp 7987 8005
imp 8006 89
imp 8007 89
imp 254 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 1958
imp 8017 89
imp 8018 89
imp 7979 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 7978 8033
imp 8034 89
imp 7974 8035
imp 8036 89
imp 8037 4983
imp 8038 89
imp 8039 89
imp 1547 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
+ 51 112
= 1 3046
spec 4907 51 4908
refl 3049
law 8052
subst 8050 3049 8049 8051 8053
= 3046 1
+ 112 0
s 8056
= 4225 193
refl 8057
law 8059
subst 8058 8056 112 4167 8060
addS 112 0
law 8062
subst 8055 8057 373 8061 8063
subst 8050 3049 373 8064 8053
subst 6036 3049 8049 8051 8065
subst 6036 8049 3049 8054 8066
+ 274 633
= 231 8068
imp 8069 89
all 8070
imp 8071 89
+ 51 1002
+ 127 373
= 8073 8074
imp 8072 8075
+ 8068 1
= 8077 51
imp 8078 89
all 8079
imp 8080 89
= 1002 0
imp 8081 8082
imp 8083 89
imp 8076 8084
imp 8085 89
imp 6108 924
all 8087
all 8088
= 634 6114
imp 8090 89
all 8091
imp 8092 89
+ 6119 127
= 17 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 8093 8099
imp 8100 89
imp 8101 89
imp 8089 8102
imp 8103 89
imp 8104 89
imp 254 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 6713 89
all 8114
imp 8115 89
imp 8116 3461
+ 6712 1
= 8118 51
imp 8119 89
all 8120
imp 8121 89
imp 8122 191
imp 8123 89
imp 8117 8124
imp 8125 89
= 7 1048
imp 8127 89
all 8128
imp 8129 89
imp 8130 1571
+ 1621 112
= 8132 127
= 169 3968
imp 8134 89
all 8135
imp 8136 89
imp 8137 924
all 8138
all 8139
s 1230
* 8141 5
s 8142
= 634 8143
imp 8144 89
all 8145
imp 8146 89
* 1 8143
+ 8148 127
= 17 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8147 8154
imp 8155 89
imp 8156 89
imp 8140 8157
imp 8158 89
imp 8159 89
imp 254 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 1654
imp 8169 89
imp 8170 89
imp 1368 8171
imp 8172 89
imp 8173 89
imp 8133 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 4148 8188
imp 8189 89
imp 8131 8190
imp 8191 89
imp 8192 89
imp 8126 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 2528
imp 8199 89
imp 8200 89
imp 8113 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 6795 4983
imp 8210 89
imp 8211 89
imp 2058 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 3466 89
all 8221
imp 8222 89
imp 8223 8069
+ 3465 1
= 8225 51
imp 8226 89
all 8227
imp 8228 89
imp 8229 191
imp 8230 89
imp 8224 8231
imp 8232 89
= 737 1048
imp 8234 89
all 8235
imp 8236 89
imp 8237 191
= 1207 112
imp 8239 89
all 8240
imp 8241 89
= 8132 584
imp 8168 1728
imp 8244 89
imp 8245 89
imp 1180 8246
imp 8247 89
imp 8248 89
imp 8243 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8242 8263
imp 8264 89
imp 8238 8265
imp 8266 89
imp 8267 4983
imp 8268 89
imp 8269 89
imp 2058 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8233 8278
imp 8220 8279
imp 6897 2890
imp 8281 89
imp 8282 89
imp 1724 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 737 1013
imp 8292 89
all 8293
imp 8294 89
imp 8295 191
= 4282 112
imp 8297 89
all 8298
imp 8299 89
= 6729 584
imp 6765 1728
imp 8302 89
imp 8303 89
imp 1180 8304
imp 8305 89
imp 8306 89
imp 8301 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8300 8321
imp 8322 89
imp 8296 8323
imp 8324 89
imp 8325 2890
imp 8326 89
imp 8327 89
imp 1724 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 3476 8336
imp 8291 8337
all 8338
+ 1145 584
= 231 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 5964
+ 8340 1
= 8346 51
imp 8347 89
all 8348
imp 8349 89
imp 8350 191
imp 8351 89
imp 8345 8352
imp 8353 89
imp 8354 2883
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 2890
imp 8360 89
imp 8361 89
imp 1075 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 5850 89
all 8371
imp 8372 89
+ 591 17
= 231 8374
imp 8373 8375
+ 2253 1
= 8377 51
imp 8378 89
all 8379
imp 8380 89
imp 8381 191
imp 8382 89
imp 8376 8383
imp 8384 89
imp 8385 2946
imp 8370 8386
all 8387
all 8388
spec 2951 127 4115
spec 8389 373 8390
spec 8339 17 8391
spec 8280 1002 8392
mp 8209 8393 4115
imp 8069 8233
= 8 3465
= 25 3460
imp 8397 89
all 8398
imp 8399 89
imp 8400 8396
= 3468 17
imp 8402 89
all 8403
imp 8404 89
imp 8405 191
imp 8406 89
imp 8401 8407
imp 8408 89
imp 8396 8409
all 8410
spec 3407 8074 4115
spec 8411 51 8412
spec 8395 1002 8413
+ 51 1796
= 8415 1
+ 51 4707
= 1 8068
= 8068 1
+ 127 8049
+ 274 4218
= 8421 1
= 8415 231
spec 4221 112 4222
refl 8073
law 8425
subst 8423 1002 4707 8424 8426
+ 274 231
+ 51 2248
= 8428 8429
+ 584 8
+ 5 1214
= 8431 8432
all 8433
spec 34 127 4115
spec 8434 51 8435
spec 8430 112 8436
subst 8422 8073 8417 8427 8437
= 8068 2248
refl 8074
law 8440
subst 8439 373 8049 8066 8441
subst 8419 8420 8417 8438 8442
subst 8418 8074 8417 8443 8441
subst 8416 8417 8074 8444 8427
mp 8075 8414 8445
mp 8086 8394 8446
subst 8048 373 3049 8067 8447
subst 7964 1002 7356 7967 8448
mp 7611 7922 8449
imp 2816 2890
imp 8451 89
imp 8452 89
imp 1204 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 5949 2528
imp 8462 89
imp 8463 89
imp 1930 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 4778 2528
imp 8473 89
imp 8474 89
imp 1930 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 2242 8483
imp 8472 8484
imp 6574 2890
imp 8486 89
imp 8487 89
imp 1648 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 2848 4844
imp 8496 8497
all 8498
spec 8389 112 8390
spec 8499 5 8500
spec 8485 1 8501
mp 8461 8502 4115
imp 2232 2242
= 8 2227
= 25 2739
imp 8506 89
all 8507
imp 8508 89
imp 8509 8505
= 2840 17
imp 8511 89
all 8512
imp 8513 89
imp 8514 191
imp 8515 89
imp 8510 8516
imp 8517 89
imp 8505 8518
all 8519
spec 3407 1002 4115
spec 8520 51 8521
spec 8504 1 8522
= 7374 1
subst 7364 1002 7356 7967 7366
subst 8524 7356 1002 8525 7965
mp 2153 8523 8526
mp 2650 8503 8527
mp 7480 8450 8528
subst 7355 7357 7353 7438 8529
mp 7354 4115 8530
intro 8531
gen 8532
mp 7350 7352 8533
intro 8534
dne 8535
mp 3577 4115 8536
intro 8537
= 1 7353
= 64 0
subst 4169 2157 0 4115 4215
spec 49 1 4115
subst 8540 0 2157 8541 8542
refl 3576
law 8544
subst 8539 3576 0 8543 8545
s 2227
+ 8547 1
= 8548 635
imp 8549 89
all 8550
imp 8551 89
imp 8552 191
= 1012 2227
imp 8554 89
all 8555
imp 8556 89
= 5585 5930
= 169 7988
imp 8559 89
all 8560
imp 8561 89
imp 8562 924
all 8563
all 8564
+ 1266 1145
s 8566
* 8567 5
s 8568
= 1012 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 274
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
imp 8582 89
imp 8565 8583
imp 8584 89
imp 8585 89
imp 254 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 5610 1728
imp 8595 89
imp 8596 89
imp 8594 8597
imp 8598 89
imp 8599 89
imp 8558 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8557 8614
imp 8615 89
imp 8553 8616
imp 8617 89
imp 8618 2890
imp 8619 89
imp 8620 89
imp 3459 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
s 1002
+ 8630 1
= 8631 373
imp 8632 89
all 8633
imp 8634 89
s 1796
+ 8636 1
= 8637 633
imp 8638 89
all 8639
imp 8640 89
s 2739
+ 8642 1
= 8643 861
imp 8644 89
all 8645
imp 8646 89
imp 8647 191
= 3330 2739
imp 8649 89
all 8650
imp 8651 89
= 3486 6555
+ 1221 1258
= 169 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 924
all 8659
all 8660
+ 1229 1266
s 8662
* 8663 5
s 8664
= 1012 8665
imp 8666 89
all 8667
imp 8668 89
* 1 8665
+ 8670 274
= 17 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8669 8676
imp 8677 89
imp 8678 89
imp 8661 8679
imp 8680 89
imp 8681 89
imp 254 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 3523 1728
imp 8691 89
imp 8692 89
imp 8690 8693
imp 8694 89
imp 8695 89
imp 8653 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8652 8710
imp 8711 89
imp 8648 8712
imp 8713 89
imp 8714 2310
imp 8715 89
imp 8716 89
imp 8113 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 191
imp 8641 8726
= 8548 17
imp 8728 89
all 8729
imp 8730 89
= 7969 127
imp 8732 89
all 8733
imp 8734 89
imp 8735 191
= 128 2734
imp 8737 89
all 8738
imp 8739 89
= 1577 6588
imp 8016 2543
imp 8742 89
imp 8743 89
imp 8741 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8740 8758
imp 8759 89
imp 8736 8760
imp 8761 89
imp 8762 2310
imp 8763 89
imp 8764 89
imp 2226 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 191
imp 8731 8774
all 8775
spec 3423 2157 4115
spec 8776 168 8777
spec 8727 5 8778
spec 314 17 4115
subst 5416 0 2157 8541 8780
mp 8635 8779 8781
= 231 8074
imp 8783 89
all 8784
imp 8785 89
+ 51 2157
+ 112 168
= 8787 8788
imp 8786 8789
+ 8074 1
= 8791 51
imp 8792 89
all 8793
imp 8794 89
imp 8795 7346
imp 8796 89
imp 8790 8797
imp 8798 89
imp 8072 8783
imp 8081 191
imp 8801 89
imp 8800 8802
imp 8803 89
= 737 861
imp 8805 89
all 8806
imp 8807 89
imp 8808 191
= 3330 112
imp 8810 89
all 8811
imp 8812 89
= 3486 584
imp 1180 8693
imp 8815 89
imp 8816 89
imp 8814 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8813 8831
imp 8832 89
imp 8809 8833
imp 8834 89
imp 8835 2528
imp 8836 89
imp 8837 89
imp 8113 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8804 8846
imp 8209 8847
imp 6795 2890
imp 8849 89
imp 8850 89
imp 2058 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8267 2890
imp 8860 89
imp 8861 89
imp 2058 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8233 8870
imp 8859 8871
all 8872
+ 1004 584
= 231 8874
imp 8875 89
all 8876
imp 8877 89
+ 795 274
= 231 8879
imp 8878 8880
+ 8874 1
= 8882 51
imp 8883 89
all 8884
imp 8885 89
imp 8886 191
imp 8887 89
imp 8881 8888
imp 8889 89
imp 8890 2883
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 2890
imp 8896 89
imp 8897 89
imp 1075 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
= 231 1577
imp 8907 89
all 8908
imp 8909 89
+ 584 17
= 231 8911
imp 8910 8912
+ 1577 1
= 8914 51
imp 8915 89
all 8916
imp 8917 89
imp 8918 191
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8922 2946
imp 8906 8923
all 8924
all 8925
spec 2951 112 4115
spec 8926 168 8927
spec 8873 5 8928
spec 8848 2157 8929
mp 3564 8930 4115
imp 8783 8804
= 8 8068
= 25 3465
imp 8934 89
all 8935
imp 8936 89
imp 8937 8933
= 8225 17
imp 8939 89
all 8940
imp 8941 89
imp 8942 191
imp 8943 89
imp 8938 8944
imp 8945 89
imp 8933 8946
all 8947
spec 3407 8788 4115
spec 8948 51 8949
spec 8932 2157 8950
= 8073 1
+ 51 4712
= 1 8074
= 8074 1
+ 51 17
+ 112 8956
= 8420 1
= 8073 231
refl 8787
law 8960
subst 8959 2157 4712 4909 8961
+ 127 231
+ 51 128
= 8963 8964
+ 274 8
+ 5 2248
= 8966 8967
all 8968
spec 34 112 4115
spec 8969 51 8970
spec 8965 17 8971
subst 8958 8787 8953 8962 8972
= 8074 128
= 373 1
+ 1 112
= 113 8976
spec 15 17 4115
spec 8977 51 8978
= 1 3049
= 3049 1
+ 17 0
s 8982
= 8057 193
add0 17
law 8985
refl 8983
law 8987
subst 8984 8982 17 8986 8988
addS 17 0
law 8990
subst 8981 8983 168 8989 8991
refl 3163
law 8993
subst 8980 3163 168 8992 8994
subst 8975 3163 8956 8979 8995
refl 8788
law 8997
subst 8974 168 8956 8996 8998
subst 8955 8957 8953 8973 8999
subst 8954 8788 8953 9000 8998
subst 8952 8953 8788 9001 8962
mp 8789 8951 9002
mp 8799 8931 9003
mp 8629 8782 9004
subst 7147 0 3576 8546 9005
mp 3577 4115 9006
intro 9007
mp 7347 8538 9008
intro 9009
dne 9010
intro 9011
intro 9012
gen 9013
gen 9014
gen 9015
gen 9016
mp 3583 7345 9017
intro 9018
imp 1512 89
all 9020
spec 988 5 4115
* 1 0
mul0 1
law 9024
imp 1875 1000
imp 1930 1115
imp 9027 89
imp 9028 89
imp 1906 9029
imp 9030 89
imp 9031 89
imp 1882 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 1880 9046
imp 9047 89
imp 9026 9048
imp 9049 89
imp 3385 2889
imp 1075 9051
imp 5298 9052
all 9053
imp 4428 2528
imp 9055 89
imp 9056 89
imp 1648 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 2526 2309
imp 1204 9066
imp 9065 9067
all 9068
all 9069
= 4496 584
imp 9071 89
all 9072
imp 9073 89
imp 9074 191
= 1214 1004
imp 9076 89
all 9077
imp 9078 89
= 1219 1229
imp 4542 2505
imp 9081 89
imp 9082 89
imp 9080 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9079 9097
imp 9098 89
imp 9075 9099
imp 9100 89
imp 9101 2528
imp 9102 89
imp 9103 89
imp 1204 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
= 4282 127
imp 9113 89
all 9114
imp 9115 89
imp 9116 191
= 128 762
imp 9118 89
all 9119
imp 9120 89
= 1577 1145
imp 4316 2543
imp 9123 89
imp 9124 89
imp 9122 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 9121 9139
imp 9140 89
imp 9117 9141
imp 9142 89
imp 9143 2309
imp 2226 9144
imp 9112 9145
all 9146
all 9147
all 9148
spec 2571 112 4115
spec 9149 17 9150
spec 9070 5 9151
spec 9054 1 9152
spec 2567 0 9153
mp 3655 9154 4115
mp 1512 9155 4115
imp 5584 1000
= 8 274
imp 9158 89
all 9159
imp 9160 89
= 1002 762
imp 1613 1118
imp 9163 89
imp 9164 89
imp 9162 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9161 9179
imp 9180 89
imp 9157 9181
imp 9182 89
imp 5584 9183
spec 1141 112 4115
spec 9184 17 9185
mp 1875 9186 4115
mp 9050 9156 9187
subst 7147 9023 0 9025 9188
mp 1571 4115 9189
intro 9190
gen 9191
mp 9021 9022 9192
intro 9193
dne 9194
intro 9195
intro 9196
gen 9197
gen 9198
gen 9199
mp 3424 9019 9200
intro 9201
imp 2631 89
all 9203
= 25 274
imp 9205 89
all 9206
imp 9207 89
imp 9208 433
= 2248 17
imp 9210 89
all 9211
imp 9212 89
imp 9213 191
imp 9214 89
imp 9209 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
spec 998 17 4115
spec 9220 5 9221
imp 1576 1877
= 2248 127
imp 9224 89
all 9225
imp 9226 89
imp 9227 191
imp 9228 89
imp 9223 9229
imp 9230 89
= 25 18
= 13 42
= 5 17
imp 9233 9234
spec 46 1 4115
spec 45 5 9236
spec 9235 17 9237
= 135 1
= 1 2157
refl 18
law 9241
subst 9240 18 112 4115 9242
mp 2627 4115 4115
intro 9244
intro 9245
mp 2630 4115 9246
intro 9247
dne 9248
spec 1878 5 4115
mp 2621 9250 4115
intro 9251
mp 1880 9249 9252
subst 9239 112 18 9243 9253
mp 9232 9238 9254
subst 9231 1 5 9255 4115
mp 2626 4115 9256
intro 9257
gen 9258
mp 9204 9222 9259
intro 9260
dne 9261
intro 9262
gen 9263
gen 9264
gen 9265
mp 3408 9202 9266
intro 9267
* 3046 5
= 17 9269
* 3209 17
= 112 9271
+ 3179 1
= 9273 3060
imp 9274 89
all 9275
imp 9276 89
imp 9277 191
= 4272 3062
imp 9279 89
all 9280
imp 9281 89
= 7527 3072
= 1012 7633
imp 9284 89
all 9285
imp 9286 89
+ 7638 274
= 17 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9287 9293
imp 9294 89
imp 9295 89
imp 7630 9296
imp 9297 89
imp 9298 89
imp 254 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 7579
imp 9308 89
imp 9309 89
imp 9283 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9282 9324
imp 9325 89
imp 9278 9326
imp 9327 89
imp 9328 89
all 9329
+ 7488 1
= 9331 17
imp 9332 89
all 9333
imp 9334 89
imp 9335 191
= 25 3220
imp 9337 89
all 9338
imp 9339 89
= 1143 3101
= 1012 7811
imp 9342 89
all 9343
imp 9344 89
+ 7816 274
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 89
imp 7808 9354
imp 9355 89
imp 9356 89
imp 254 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 1845
imp 9366 89
imp 9367 89
imp 9341 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9340 9382
imp 9383 89
imp 9336 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
spec 2151 3209 4115
spec 9389 3046 9390
* 3060 112
= 127 9392
= 274 1
* 635 17
* 9395 1
* 861 112
* 9397 5
= 9398 1
* 1 635
* 17 9400
* 5 861
* 112 9402
= 9403 1
* 5 3060
* 17 9405
* 3062 127
= 1 9407
* 3062 1
* 17 3062
* 112 9410
= 9409 9411
= 1 127
imp 1211 1571
imp 1257 2861
imp 9415 89
imp 9416 89
imp 1220 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 1218 9431
imp 9432 89
imp 9414 9433
imp 9434 89
= 3330 1155
imp 9436 89
all 9437
imp 9438 89
+ 1160 584
= 17 9440
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
imp 9439 9445
imp 9446 89
imp 9447 89
imp 1152 9448
imp 9449 89
imp 9450 89
imp 254 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
= 127 328
imp 4340 9460
imp 9459 9461
imp 5045 9462
imp 5146 5315
imp 9464 89
imp 9465 89
imp 1294 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 4428 4982
imp 1648 9475
imp 9474 9476
all 9477
= 5163 1145
imp 9479 89
all 9480
imp 9481 89
imp 9482 191
+ 1145 1
= 9484 1266
imp 9485 89
all 9486
imp 9487 89
+ 1258 112
= 9489 1221
= 634 5073
imp 9491 89
all 9492
imp 9493 89
+ 5078 127
= 17 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9494 9500
imp 9501 89
imp 9502 89
imp 5070 9503
imp 9504 89
imp 9505 89
imp 254 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 1728
imp 9515 89
imp 9516 89
imp 5209 9517
imp 9518 89
imp 9519 89
imp 9490 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9488 9534
imp 9535 89
imp 9483 9536
imp 9537 89
imp 9538 2528
imp 9539 89
imp 9540 89
imp 2786 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 5032 2309
imp 2278 9550
imp 9549 9551
all 9552
all 9553
+ 1230 1
= 9555 584
imp 9556 89
all 9557
imp 9558 89
imp 9559 191
= 1214 1229
imp 9561 89
all 9562
imp 9563 89
= 1219 3811
v n21
= 169 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 924
all 9571
all 9572
s 5063
* 9574 5
s 9575
= 1012 9576
imp 9577 89
all 9578
imp 9579 89
* 1 9576
+ 9581 274
= 17 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9580 9587
imp 9588 89
imp 9589 89
imp 9573 9590
imp 9591 89
imp 9592 89
imp 254 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 2505
imp 9602 89
imp 9603 89
imp 9565 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9564 9618
imp 9619 89
imp 9560 9620
imp 9621 89
imp 9622 2528
imp 9623 89
imp 9624 89
imp 1204 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
= 5050 127
imp 9634 89
all 9635
imp 9636 89
imp 9637 191
= 128 1145
imp 9639 89
all 9640
imp 9641 89
= 1577 1258
imp 5098 2543
imp 9644 89
imp 9645 89
imp 9643 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9642 9660
imp 9661 89
imp 9638 9662
imp 9663 89
imp 9664 2309
imp 2226 9665
imp 9633 9666
all 9667
all 9668
all 9669
spec 2571 584 4115
spec 9670 274 9671
spec 9554 112 9672
spec 9478 17 9673
spec 9463 5 9674
mp 4994 9675 4115
mp 1040 9676 4115
mp 9435 9677 4115
refl 112
law 9679
subst 9413 112 69 9678 9680
* 3062 421
= 9682 1
* 5 6140
+ 7383 9684
= 1 9411
= 9411 1
+ 5 2327
* 17 9688
* 17 591
+ 17 9690
* 112 9691
= 9692 1
* 17 2327
+ 69 9694
* 112 9690
+ 421 9696
= 9697 1
+ 7383 9694
* 17 112
+ 9700 9696
+ 9700 1
= 9701 9702
= 9696 1
* 7383 584
* 9700 1
* 17 328
= 9706 9707
* 148 1
* 112 59
= 9709 9710
all 9711
spec 86 5 4115
spec 9712 17 9713
spec 9708 584 9714
* 69 584
* 421 591
* 1 591
= 9717 9718
= 328 2401
spec 66 17 4115
spec 9720 5 9721
refl 9716
law 9723
subst 9719 69 7383 9722 9724
= 1 9717
* 421 1
* 112 70
= 9727 9728
* 127 5
* 9730 1
* 127 59
= 9731 9732
all 9733
spec 86 17 4115
spec 9734 5 9735
spec 9729 584 9736
subst 9726 9716 9694 9737 9724
subst 9704 9716 9705 9725 9738
subst 9704 9705 9684 9715 9739
refl 9699
law 9741
subst 9703 9694 9684 9740 9742
+ 1 9696
= 9697 9744
refl 9695
law 9746
subst 9745 69 7383 9722 9747
subst 9698 9699 9685 9743 9748
* 112 25
+ 421 328
= 9750 9751
* 127 8
* 127 1
+ 9730 9754
= 9753 9755
all 9756
spec 74 17 4115
spec 9757 5 9758
spec 9752 2327 9759
subst 9693 9695 9685 9749 9760
= 9411 328
= 9410 1
+ 51 584
* 5 9764
+ 51 591
* 17 9766
= 9767 1
* 5 51
+ 9769 2327
* 17 51
+ 9771 9690
+ 1 9690
= 9772 9773
spec 53 5 4115
refl 9770
law 9776
subst 9774 9769 5 9775 9777
* 17 231
+ 9771 70
= 9779 9780
* 112 8
+ 148 328
= 9782 9783
all 9784
spec 74 5 4115
spec 9785 51 9786
spec 9781 584 9787
subst 9768 9770 9688 9778 9788
= 9410 70
+ 1 591
= 2756 9791
spec 15 584 4115
spec 9792 51 9793
refl 9405
law 9795
subst 9790 3060 9764 9794 9796
subst 9763 9765 9688 9789 9797
refl 9406
law 9799
subst 9762 9405 9688 9798 9800
subst 9687 9689 9685 9761 9801
subst 9686 9406 9685 9802 9800
* 9764 7383
* 9766 9700
= 9805 1
* 51 7383
* 584 7383
+ 9807 9808
* 51 9700
* 591 9700
+ 9810 9811
= 9812 1
+ 7383 9808
+ 9700 9811
= 9815 9702
= 9811 1
* 5 5999
* 17 6010
= 9819 70
* 591 1
= 9821 9718
spec 66 584 4115
spec 9822 17 9823
refl 9818
law 9825
subst 9820 5999 6140 9824 9826
* 2327 17
* 9690 1
* 17 9821
= 9829 9830
spec 9712 584 9713
spec 9831 17 9832
* 584 5
* 9834 17
* 591 17
* 9836 112
= 9837 2401
spec 9822 5 9823
refl 9835
law 9840
subst 9838 9834 2327 9839 9841
= 1 9837
* 9836 1
* 591 70
= 9844 9845
* 762 5
* 9847 1
* 762 59
= 9848 9849
all 9850
spec 86 584 4115
spec 9851 5 9852
spec 9846 17 9853
subst 9843 9835 9808 9854 9841
subst 9817 9835 9828 9842 9855
subst 9817 9828 9818 9833 9856
subst 9817 9818 9684 9827 9857
refl 9814
law 9859
subst 9816 9808 9684 9858 9860
+ 1 9811
= 9812 9862
spec 56 7383 4115
refl 9809
law 9865
subst 9863 9807 7383 9864 9866
subst 9813 9814 9685 9861 9867
* 9766 1
+ 55 9821
= 9869 9870
spec 7394 584 7395
spec 9871 7383 9872
subst 9806 9809 9685 9868 9873
* 9764 69
* 9766 421
= 9876 9869
refl 9875
law 9878
subst 9877 69 7383 9722 9879
* 1 421
= 9682 9881
* 3060 69
refl 9883
law 9884
subst 9882 3060 9764 9794 9885
subst 9683 9875 9804 9880 9886
subst 9683 9804 9685 9874 9887
subst 9683 9685 9406 9803 9888
subst 9412 69 112 9681 9889
refl 9392
law 9891
subst 9408 9392 9406 9890 9892
= 9403 328
= 9402 1
* 1 3209
= 9405 1
* 3060 5
* 3062 17
= 9899 1
= 1 9410
subst 9901 9405 9688 9798 9796
* 9764 5
* 9766 17
= 9904 1
+ 240 9834
+ 7382 9836
= 9907 1
+ 5 9834
+ 17 9836
= 9910 25
refl 9909
law 9912
subst 9911 9834 2327 9839 9913
+ 1 9836
= 9907 9915
refl 9906
law 9917
subst 9916 240 5 7387 9918
subst 9908 9909 9688 9914 9919
spec 9871 5 9872
subst 9905 9906 9688 9920 9921
= 9899 7360
refl 9898
law 9924
subst 9923 3060 9764 9794 9925
subst 9900 9903 9688 9922 9926
subst 9900 9688 9405 9902 9927
= 1 9899
imp 4286 2655
imp 2786 2663
imp 9931 89
imp 9932 89
imp 4316 9933
imp 9934 89
imp 9935 89
imp 4292 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 4291 9950
imp 9951 89
imp 9930 9952
imp 9953 89
= 9331 3062
imp 9955 89
all 9956
imp 9957 89
imp 9958 191
= 4361 3220
imp 9960 89
all 9961
imp 9962 89
= 7621 3101
imp 9365 7661
imp 9965 89
imp 9966 89
imp 9964 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9963 9981
imp 9982 89
imp 9959 9983
imp 9984 89
* 1 3060
= 9899 9986
imp 9985 9987
imp 9954 9988
imp 4374 1571
imp 4404 3848
imp 9991 89
imp 9992 89
imp 4380 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 4379 10007
imp 10008 89
imp 9990 10009
imp 10010 89
+ 3110 1
= 10012 3220
imp 10013 89
all 10014
imp 10015 89
imp 10016 191
= 4487 3109
imp 10018 89
all 10019
imp 10020 89
= 7775 3064
+ 3960 51
= 169 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 924
all 10028
all 10029
s 7623
* 10031 5
s 10032
= 1012 10033
imp 10034 89
all 10035
imp 10036 89
* 1 10033
+ 10038 274
= 17 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10037 10044
imp 10045 89
imp 10046 89
imp 10030 10047
imp 10048 89
imp 10049 89
imp 254 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 7839
imp 10059 89
imp 10060 89
imp 10022 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10021 10075
imp 10076 89
imp 10017 10077
imp 10078 89
* 3220 5
* 1 3062
= 10080 10081
imp 10079 10082
imp 10011 10083
all 10084
= 4496 112
imp 10086 89
all 10087
imp 10088 89
imp 10089 1571
= 113 1004
imp 10091 89
all 10092
imp 10093 89
= 1881 1229
imp 4542 1933
imp 10096 89
imp 10097 89
imp 10095 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10094 10112
imp 10113 89
imp 10090 10114
imp 10115 89
+ 3073 1
= 10117 3049
imp 10118 89
all 10119
imp 10120 89
imp 10121 191
= 3055 3072
imp 10123 89
all 10124
imp 10125 89
= 3061 3259
+ 4507 51
= 169 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 924
all 10133
all 10134
s 7801
* 10136 5
s 10137
= 1012 10138
imp 10139 89
all 10140
imp 10141 89
* 1 10138
+ 10143 274
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10142 10149
imp 10150 89
imp 10151 89
imp 10135 10152
imp 10153 89
imp 10154 89
imp 254 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 3140
imp 10164 89
imp 10165 89
imp 10127 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10126 10180
imp 10181 89
imp 10122 10182
imp 10183 89
* 3109 5
= 10185 3164
imp 10184 10186
imp 10116 10187
all 10188
all 10189
spec 3170 584 4115
spec 10190 274 10191
spec 10085 5 10192
spec 9989 1 10193
mp 9435 10194 4115
mp 9328 10195 4115
subst 9929 9898 9896 10196 9925
subst 9897 9898 9405 9928 10197
* 1 274
+ 1 10199
= 1 9405
* 1 4904
= 9765 1
+ 52 10199
+ 1 2327
= 9770 10205
spec 53 1 4115
refl 10204
law 10208
subst 10206 52 1 10207 10209
* 5 231
+ 9769 59
= 10211 10212
spec 74 1 4115
spec 73 51 10214
spec 10213 274 10215
subst 10203 10204 10200 10210 10216
= 9405 59
refl 9896
law 10219
subst 10218 3209 4904 6392 10220
subst 9897 10202 10200 10217 10221
subst 10201 9896 10200 10222 10220
= 9402 59
refl 9400
law 10225
subst 10224 635 4904 6417 10226
subst 9895 10202 10200 10217 10227
subst 9895 10200 9896 10223 10228
subst 9895 9896 9405 10198 10229
refl 9401
law 10231
subst 9894 9400 9405 10230 10232
subst 9404 9406 9392 9893 10233
* 17 274
* 1 10235
+ 7360 10236
= 1 9403
* 17 10200
* 112 9688
= 10240 1
* 17 10199
+ 70 10242
* 112 2327
+ 148 10244
= 10245 1
+ 7360 10242
+ 2464 10244
+ 2464 1
= 10248 10249
= 10244 1
* 7360 274
* 2464 1
* 5 328
= 10253 10254
spec 86 1 4115
spec 85 17 10256
spec 10255 274 10257
* 70 274
* 148 584
= 10260 6043
spec 9720 1 9721
refl 10259
law 10263
subst 10261 70 7360 10262 10264
= 1 10260
spec 9734 1 9735
spec 9711 274 10267
subst 10266 10259 10242 10268 10264
subst 10251 10259 10252 10265 10269
subst 10251 10252 10236 10258 10270
refl 10247
law 10272
subst 10250 10242 10236 10271 10273
+ 1 10244
= 10245 10275
refl 10243
law 10277
subst 10276 70 7360 10262 10278
subst 10246 10247 10237 10274 10279
spec 9757 1 9758
spec 9784 10199 10281
subst 10241 10243 10237 10280 10282
subst 9894 9400 10200 10228 10232
subst 9404 10239 10237 10283 10284
subst 10238 9401 10237 10285 10232
+ 17 10235
* 10287 1
* 112 584
+ 112 10289
* 10290 5
= 10291 1
* 10235 1
+ 70 10293
* 10289 5
+ 148 10295
= 10296 1
+ 7360 10293
+ 2464 10295
= 10299 10249
= 10295 1
* 274 1
* 17 10302
* 112 9834
= 10304 328
spec 6044 1 6045
refl 10303
law 10307
subst 10305 10302 10199 10306 10308
* 10289 1
* 112 6042
= 10310 10311
spec 9734 274 9735
spec 10312 1 10313
subst 10301 10303 10242 10309 10314
subst 10301 10242 10236 10271 10315
refl 10298
law 10317
subst 10300 10293 10236 10316 10318
+ 1 10295
= 10296 10320
refl 10294
law 10322
subst 10321 70 7360 10262 10323
subst 10297 10298 10237 10319 10324
* 10290 1
+ 328 10310
= 10326 10327
+ 127 5
* 10329 1
+ 9754 59
= 10330 10331
all 10332
spec 80 17 4115
spec 10333 10235 10334
spec 10328 1 10335
subst 10292 10294 10237 10325 10336
= 9398 64
= 9397 1
* 4904 17
* 9764 112
= 10341 1
* 274 17
+ 7382 10343
* 51 112
* 584 112
+ 10345 10346
= 10347 1
+ 17 10343
+ 112 10346
= 10350 113
spec 6044 17 6045
refl 10349
law 10353
subst 10351 10343 10235 10352 10354
+ 1 10346
= 10347 10356
spec 56 17 4115
refl 10344
law 10359
subst 10357 7382 17 10358 10360
subst 10348 10349 10287 10355 10361
* 9764 1
+ 55 6042
= 10363 10364
spec 7394 274 7395
spec 10365 17 10366
subst 10342 10344 10287 10362 10367
= 9397 2401
refl 9395
law 10370
subst 10369 635 4904 6417 10371
subst 10339 10340 10287 10368 10372
refl 9396
law 10374
subst 10338 9395 10287 10373 10375
subst 9399 10288 10237 10337 10376
subst 9399 10237 9401 10286 10377
subst 9399 9401 9392 10234 10378
* 1013 274
s 10380
+ 10381 1
= 10382 7490
imp 10383 89
all 10384
imp 10385 89
+ 7495 10380
= 17 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10386 10392
imp 10393 89
imp 10394 89
imp 7487 10395
imp 10396 89
imp 10397 89
imp 254 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10079 5034
imp 10407 89
imp 10408 89
imp 7763 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
= 10117 3109
imp 10418 89
all 10419
imp 10420 89
imp 10421 191
+ 3109 1
= 10423 3072
imp 10424 89
all 10425
imp 10426 89
+ 3064 112
= 10428 3259
= 634 10033
imp 10430 89
all 10431
imp 10432 89
+ 10038 127
= 17 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10433 10439
imp 10440 89
imp 10441 89
imp 10030 10442
imp 10443 89
imp 10444 89
imp 254 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 1728
imp 10454 89
imp 10455 89
imp 10163 10456
imp 10457 89
imp 10458 89
imp 10429 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10427 10473
imp 10474 89
imp 10422 10475
imp 10476 89
imp 10477 5315
imp 10478 89
imp 10479 89
imp 3294 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
* 1153 584
s 10489
+ 10490 1
= 10491 3112
imp 10492 89
all 10493
imp 10494 89
+ 3117 10489
= 17 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10495 10501
imp 10502 89
imp 10503 89
imp 3108 10504
imp 10505 89
imp 10506 89
imp 254 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
* 9397 1
= 274 10516
imp 9985 10517
imp 10515 10518
imp 10488 10519
+ 3267 1
= 10521 3072
imp 10522 89
all 10523
imp 10524 89
imp 10525 191
+ 3072 1
= 10527 3101
imp 10528 89
all 10529
imp 10530 89
+ 3259 112
= 10532 3223
+ 5063 51
= 169 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 924
all 10539
all 10540
s 10023
* 10542 5
s 10543
= 1012 10544
imp 10545 89
all 10546
imp 10547 89
* 1 10544
+ 10549 274
= 17 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10548 10555
imp 10556 89
imp 10557 89
imp 10541 10558
imp 10559 89
imp 10560 89
imp 254 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
= 634 10138
imp 10570 89
all 10571
imp 10572 89
+ 10143 127
= 17 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10573 10579
imp 10580 89
imp 10581 89
imp 10135 10582
imp 10583 89
imp 10584 89
imp 254 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 1728
imp 10594 89
imp 10595 89
imp 10569 10596
imp 10597 89
imp 10598 89
imp 10533 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10531 10613
imp 10614 89
imp 10526 10615
imp 10616 89
= 762 59
imp 10618 89
imp 10617 10619
imp 10620 89
imp 10621 89
imp 7576 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10079 5033
imp 7763 10631
imp 10630 10632
all 10633
+ 3231 1
= 10635 3101
imp 10636 89
all 10637
imp 10638 89
imp 10639 191
+ 3101 1
= 10641 3064
imp 10642 89
all 10643
imp 10644 89
+ 3223 112
= 10646 7623
+ 5174 51
= 169 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 924
all 10653
all 10654
s 10128
* 10656 5
s 10657
= 1012 10658
imp 10659 89
all 10660
imp 10661 89
* 1 10658
+ 10663 274
= 17 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10662 10669
imp 10670 89
imp 10671 89
imp 10655 10672
imp 10673 89
imp 10674 89
imp 254 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
= 634 10544
imp 10684 89
all 10685
imp 10686 89
+ 10549 127
= 17 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 89
imp 10541 10696
imp 10697 89
imp 10698 89
imp 254 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 1728
imp 10708 89
imp 10709 89
imp 10683 10710
imp 10711 89
imp 10712 89
imp 10647 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10645 10727
imp 10728 89
imp 10640 10729
imp 10730 89
imp 10731 2528
imp 10732 89
imp 10733 89
imp 7658 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10477 2309
imp 3294 10743
imp 10742 10744
all 10745
all 10746
+ 7631 1
= 10748 584
imp 10749 89
all 10750
imp 10751 89
imp 10752 191
= 1214 3259
imp 10754 89
all 10755
imp 10756 89
= 1219 7801
+ 9566 51
= 169 10759
imp 10760 89
all 10761
imp 10762 89
imp 10763 924
all 10764
all 10765
s 10534
* 10767 5
s 10768
= 1012 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 274
= 17 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
imp 10782 89
imp 10766 10783
imp 10784 89
imp 10785 89
imp 254 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 2505
imp 10795 89
imp 10796 89
imp 10758 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10757 10811
imp 10812 89
imp 10753 10813
imp 10814 89
imp 10815 2528
imp 10816 89
imp 10817 89
imp 1204 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
= 10521 127
imp 10827 89
all 10828
imp 10829 89
imp 10830 191
= 128 3101
imp 10832 89
all 10833
imp 10834 89
= 1577 3223
imp 10569 2543
imp 10837 89
imp 10838 89
imp 10836 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10835 10853
imp 10854 89
imp 10831 10855
imp 10856 89
imp 10857 2309
imp 2226 10858
imp 10826 10859
all 10860
all 10861
all 10862
spec 2571 3060 4115
spec 10863 3209 10864
spec 10747 127 10865
spec 10634 9395 10866
spec 10520 1 10867
mp 10417 10868 4115
imp 583 924
all 10870
all 10871
= 10491 5817
imp 10873 89
all 10874
imp 10875 89
+ 5822 10489
= 17 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
imp 10876 10882
imp 10883 89
imp 10884 89
imp 10872 10885
imp 10886 89
imp 10887 89
imp 254 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
subst 6393 3209 4904 6392 6407
subst 6383 4904 3209 10897 6417
= 737 1155
imp 10899 89
all 10900
imp 10901 89
+ 1160 112
= 17 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10902 10908
imp 10909 89
imp 10910 89
imp 1152 10911
imp 10912 89
imp 10913 89
imp 254 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
* 1153 112
s 10923
+ 10924 1
= 10925 2033
imp 10926 89
all 10927
imp 10928 89
+ 2038 10923
= 17 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
imp 10937 89
imp 2030 10938
imp 10939 89
imp 10940 89
imp 254 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10922 10949
spec 984 274 4115
spec 10950 17 10951
mp 1040 10952 4115
subst 10896 635 3209 10898 10953
mp 10406 10869 10954
mp 9328 10955 4115
subst 9394 9396 9392 10379 10956
mp 9393 4115 10957
intro 10958
gen 10959
mp 9330 9391 10960
intro 10961
dne 10962
mp 9272 4115 10963
intro 10964
gen 10965
mp 4936 4968 10966
intro 10967
dne 10968
mp 9270 4115 10969
intro 10970
gen 10971
mp 4933 4934 10972
intro 10973
dne 10974
intro 10975
intro 10976
gen 10977
gen 10978
gen 10979
gen 10980
mp 3404 9268 10981
intro 10982
* 3046 17
= 10984 1
* 633 17
= 10986 1
* 5 373
= 10988 1
+ 1 7360
* 5 3049
= 1 10991
= 10991 1
* 1 8956
* 5 8049
= 10995 1
+ 52 7360
+ 9769 2464
+ 1 2464
= 10998 10999
refl 10997
law 11001
subst 11000 52 1 10207 11002
spec 10213 17 10215
subst 10996 10997 10990 11003 11004
= 10991 59
refl 3164
law 11007
subst 11006 3163 8956 8979 11008
subst 10993 10994 10990 11005 11009
subst 10992 3164 10990 11010 11008
= 10988 59
refl 3038
law 11013
subst 11012 168 8956 8996 11014
subst 10989 10994 10990 11005 11015
subst 10989 10990 3164 11011 11016
imp 1570 2655
imp 1613 2666
imp 11019 89
imp 11020 89
imp 1578 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 1576 11035
imp 11036 89
imp 11018 11037
imp 11038 89
imp 1758 191
imp 1795 1731
imp 11041 89
imp 11042 89
imp 1760 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 639 11057
imp 11058 89
imp 11040 11059
imp 11060 89
* 1 373
= 10986 11062
imp 11061 11063
imp 11039 11064
imp 3334 1571
imp 3364 2281
imp 11067 89
imp 11068 89
imp 3340 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 3339 11083
imp 11084 89
imp 11066 11085
imp 11086 89
+ 5533 1
= 11088 635
imp 11089 89
all 11090
imp 11091 89
imp 11092 191
= 1012 861
imp 11094 89
all 11095
imp 11096 89
= 5585 1153
= 1012 3498
imp 11099 89
all 11100
imp 11101 89
+ 3503 274
= 17 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11102 11108
imp 11109 89
imp 11110 89
imp 3495 11111
imp 11112 89
imp 11113 89
imp 254 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
imp 11122 8597
imp 11123 89
imp 11124 89
imp 11098 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11097 11139
imp 11140 89
imp 11093 11141
imp 11142 89
* 1 633
= 1486 11144
imp 11143 11145
imp 11087 11146
all 11147
imp 8242 1571
= 113 591
imp 11150 89
all 11151
imp 11152 89
= 1881 1004
imp 1257 1933
imp 11155 89
imp 11156 89
imp 11154 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11153 11171
imp 11172 89
imp 11149 11173
imp 11174 89
+ 3432 1
= 11176 373
imp 11177 89
all 11178
imp 11179 89
imp 11180 191
= 2022 1621
= 1012 8143
imp 11183 89
all 11184
imp 11185 89
+ 8148 274
= 17 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
imp 11194 89
imp 8140 11195
imp 11196 89
imp 11197 89
imp 254 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 2061
imp 11207 89
imp 11208 89
imp 11182 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 8237 11223
imp 11224 89
imp 11181 11225
imp 11226 89
= 1083 3038
imp 11227 11228
imp 11175 11229
all 11230
all 11231
spec 3044 112 4115
spec 11232 17 11233
spec 11148 5 11234
spec 11065 1 11235
mp 1954 11236 4115
= 1754 5
imp 11238 89
all 11239
imp 11240 89
imp 11241 1571
= 8 635
imp 11243 89
all 11244
imp 11245 89
= 1002 1013
imp 1075 1654
imp 11248 89
imp 11249 89
imp 1795 11250
imp 11251 89
imp 11252 89
imp 11247 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11246 11267
imp 11268 89
imp 11242 11269
imp 11270 89
= 1 373
refl 168
law 11273
subst 11272 168 8956 8996 11274
subst 8981 8956 168 11275 8979
= 7 3046
imp 11277 89
all 11278
imp 11279 89
imp 11280 1571
= 3668 5
imp 11282 89
all 11283
imp 11284 89
+ 3062 112
= 11286 127
imp 7763 1654
imp 11288 89
imp 11289 89
imp 1368 11290
imp 11291 89
imp 11292 89
imp 11287 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11285 11307
imp 11308 89
imp 11281 11309
imp 11310 89
= 1 633
subst 11312 373 8049 8066 6246
subst 8055 8049 373 11313 8051
subst 11311 3049 373 11314 4115
subst 11271 3163 168 11276 11315
mp 3036 11237 11316
subst 10987 3038 3164 11017 11317
+ 5 2464
= 1 10986
* 8049 5
* 4218 17
= 11322 1
+ 240 148
+ 7382 146
= 11325 1
+ 5 148
+ 17 146
= 11328 25
* 1 127
= 9754 11330
spec 66 112 4115
spec 11331 5 11332
refl 11327
law 11334
subst 11329 148 2464 11333 11335
+ 1 146
= 11325 11337
refl 11324
law 11339
subst 11338 240 5 7387 11340
subst 11326 11327 11319 11336 11341
* 4218 1
+ 55 9754
= 11343 11344
spec 7394 112 7395
spec 11345 5 11346
subst 11323 11324 11319 11342 11347
= 10986 7360
refl 3037
law 11350
subst 11349 373 8049 8066 11351
subst 10987 11321 11319 11348 11352
subst 11320 3037 11319 11353 11351
= 10984 7360
refl 3162
law 11356
subst 11355 3049 8049 8051 11357
subst 10985 11321 11319 11348 11358
subst 10985 11319 3037 11354 11359
subst 10985 3037 3164 11318 11360
intro 11361
intro 11362
gen 11363
gen 11364
gen 11365
gen 11366
mp 3171 10983 11367
intro 11368
imp 1875 89
imp 5584 89
imp 11371 9161
spec 1426 112 4115
spec 11372 17 11373
mp 11370 11374 4115
= 10986 10988
imp 1011 6520
imp 11377 89
imp 11378 89
imp 254 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
spec 988 127 4115
* 635 112
* 17 633
= 11391 11392
* 861 127
* 112 635
= 11394 11395
* 1048 274
* 127 861
= 11397 11398
= 69 193
imp 11400 89
all 11401
= 59 0
imp 11403 89
spec 198 59 4115
= 0 59
imp 235 4127
spec 189 0 4115
spec 11407 59 11408
= 231 148
imp 11410 89
all 11411
imp 11412 89
imp 235 11413
imp 565 11414
spec 326 5 4115
spec 11415 1 11416
= 737 1623
imp 11418 89
all 11419
imp 11420 89
+ 1628 112
= 17 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11421 11427
imp 11428 89
imp 11429 89
imp 1620 11430
imp 11431 89
imp 11432 89
imp 254 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 235
spec 1836 584 4115
spec 11442 5 11443
mp 1930 11444 4115
mp 319 11417 11445
= 737 1050
imp 11447 89
all 11448
imp 11449 89
+ 1055 112
= 17 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11458 89
imp 1047 11459
imp 11460 89
imp 11461 89
imp 254 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 235
spec 1836 112 4115
spec 11471 1 11472
mp 1109 11473 4115
mp 235 11446 11474
mp 323 11409 11475
= 1 69
refl 59
law 11478
subst 11477 59 0 4115 11479
mp 11406 11476 11480
intro 11481
mp 11404 11405 11482
* 1013 584
* 274 1048
= 11484 11485
* 11484 193
* 11485 193
= 11487 11488
* 1153 591
* 11490 193
* 584 1013
* 11492 193
= 11491 11493
= 11490 11492
imp 11494 11495
* 1621 762
* 11497 193
= 11498 221
= 11497 5
imp 11499 11500
all 11501
spec 229 11484 4115
spec 11502 11485 11503
spec 11496 1 11504
* 11490 1
* 11492 1
= 11506 11507
* 11490 421
= 11509 1
* 1013 9716
* 11485 69
* 1153 9717
= 11513 1
* 1013 112
* 1153 127
= 11516 1
* 1048 17
* 11518 5
* 11519 274
* 11515 17
* 11521 584
= 11522 1
* 5 10235
* 274 591
* 17 11525
* 5 11526
+ 11524 11527
* 11492 421
= 1 11529
= 11529 1
+ 274 11525
* 11532 7383
* 584 762
+ 584 11534
* 11535 9700
= 11536 1
* 274 7383
* 11525 7383
+ 11538 11539
* 584 9700
* 11534 9700
+ 11541 11542
= 11543 1
+ 11524 11539
* 17 10289
+ 11546 11542
+ 11546 1
= 11547 11548
= 11542 1
* 5 9690
* 274 11551
* 112 762
* 17 11553
* 584 11554
= 11555 1
* 274 9690
* 5 11557
* 584 11553
* 17 11559
= 11560 70
= 11559 1
* 10235 591
spec 10312 591 10313
* 10343 591
* 10346 762
* 1 762
= 11566 11567
refl 11565
law 11569
subst 11568 10343 10235 10352 11570
= 1 11566
* 10346 1
* 584 328
= 11573 11574
* 591 5
* 11576 1
* 591 59
= 11577 11578
all 11579
spec 86 274 4115
spec 11580 17 11581
spec 11575 591 11582
subst 11572 11565 11557 11583 11570
subst 11562 11565 11563 11571 11584
subst 11562 11563 11526 11564 11585
refl 11558
law 11587
subst 11561 11557 11526 11586 11588
* 275 9690
* 6140 1
* 17 6042
= 11591 11592
spec 9712 274 9713
spec 11593 9690 11594
* 6030 9690
* 5999 11553
* 1 11553
= 11597 11598
refl 11596
law 11600
subst 11599 6030 275 6046 11601
= 1 11597
* 5999 1
* 584 70
= 11604 11605
spec 11580 5 11581
spec 11606 9690 11607
subst 11603 11596 11552 11608 11601
subst 11556 11596 11590 11602 11609
subst 11556 11590 11558 11595 11610
subst 11556 11558 11527 11589 11611
* 591 7383
* 274 11613
* 762 9700
* 584 11615
= 11616 6042
= 11615 1
* 5 9836
* 762 112
* 17 11620
= 11621 70
* 762 1
= 11623 11567
spec 66 591 4115
spec 11624 17 11625
refl 11619
law 11627
subst 11622 9836 9690 11626 11628
* 830 17
* 17 762
* 11631 1
* 17 11623
= 11632 11633
spec 9712 591 9713
spec 11634 17 11635
* 11576 17
* 6310 112
= 11638 2401
spec 11624 5 11625
refl 11637
law 11641
subst 11639 11576 830 11640 11642
= 1 11638
* 6310 1
* 762 70
= 11645 11646
* 795 5
* 11648 1
* 795 59
= 11649 11650
all 11651
spec 86 591 4115
spec 11652 5 11653
spec 11647 17 11654
subst 11644 11637 11613 11655 11642
subst 11618 11637 11630 11643 11656
subst 11618 11630 11619 11636 11657
subst 11618 11619 11551 11629 11658
refl 11614
law 11660
subst 11617 11613 11551 11659 11661
* 11534 1
* 584 11623
= 11663 11664
spec 11580 591 11581
spec 11665 7383 11666
subst 11550 11614 11552 11662 11667
subst 11550 11552 11527 11612 11668
refl 11545
law 11670
subst 11549 11539 11527 11669 11671
+ 1 11542
= 11543 11673
= 11541 1
* 5 10343
* 17 10346
= 11677 70
refl 11676
law 11679
subst 11678 10343 10235 10352 11680
* 275 17
spec 11593 17 11594
* 6030 17
* 5999 112
= 11685 2401
refl 11684
law 11687
subst 11686 6030 275 6046 11688
= 1 11685
spec 11606 17 11607
subst 11690 11684 11538 11691 11688
subst 11675 11684 11682 11689 11692
subst 11675 11682 11676 11683 11693
subst 11675 11676 11524 11681 11694
refl 11540
law 11696
subst 11674 11538 11524 11695 11697
subst 11544 11545 11528 11672 11698
* 11535 1
+ 6042 11663
= 11700 11701
* 6470 1
+ 9821 59
= 11703 11704
all 11705
spec 80 274 4115
spec 11706 11525 11707
spec 11702 7383 11708
subst 11537 11540 11528 11699 11709
* 11532 69
* 11535 421
= 11712 11700
refl 11711
law 11714
subst 11713 69 7383 9722 11715
= 11529 9881
= 11492 1
* 274 9766
+ 51 762
* 584 11720
= 11721 1
* 274 51
+ 11723 11525
* 584 51
+ 11725 11534
+ 1 11534
= 11726 11727
spec 53 274 4115
refl 11724
law 11730
subst 11728 11723 274 11729 11731
* 584 231
+ 11725 6042
= 11733 11734
* 591 8
+ 11576 9821
= 11736 11737
all 11738
spec 74 274 4115
spec 11739 51 11740
spec 11735 591 11741
subst 11722 11724 11532 11732 11742
= 11492 6042
= 1013 1
+ 1 762
= 3804 11746
spec 15 591 4115
spec 11747 51 11748
= 1 3220
= 3220 1
s 7152
+ 762 0
s 11753
= 11754 193
add0 591
law 11756
refl 11752
law 11758
subst 11755 7152 591 11757 11759
addS 591 0
law 11761
subst 11751 11752 1048 11760 11762
refl 3062
law 11764
subst 11750 3062 1048 11763 11765
subst 11745 3062 9766 11749 11766
refl 11485
law 11768
subst 11744 1048 9766 11767 11769
subst 11718 11719 11532 11743 11770
refl 11512
law 11772
subst 11717 11485 11532 11771 11773
subst 11531 11711 11533 11716 11774
subst 11531 11533 11528 11710 11775
subst 11530 11512 11528 11776 11773
+ 7383 11551
* 11778 274
+ 9700 11554
* 11780 584
= 11781 1
* 7383 274
* 11551 274
+ 11783 11784
* 9700 584
* 11554 584
+ 11786 11787
= 11788 1
+ 11524 11784
+ 11546 11787
= 11791 11548
= 11787 1
* 9690 274
* 5 11794
* 11553 584
* 17 11796
= 11797 70
= 11796 1
* 591 274
* 17 11800
* 762 584
* 112 11802
= 11803 328
spec 11624 274 11625
refl 11801
law 11806
subst 11804 11800 11525 11805 11807
* 11553 1
* 112 11623
= 11809 11810
spec 9734 591 9735
spec 11811 274 11812
subst 11799 11801 11526 11808 11813
refl 11795
law 11815
subst 11798 11794 11526 11814 11816
* 11554 1
* 17 11809
= 11818 11819
spec 9712 9690 9713
spec 11820 274 11821
subst 11793 11795 11527 11817 11822
refl 11790
law 11824
subst 11792 11784 11527 11823 11825
+ 1 11787
= 11788 11827
spec 9708 274 9714
refl 11785
law 11830
subst 11828 11783 11524 11829 11831
subst 11789 11790 11528 11826 11832
* 11780 1
+ 9706 11818
= 11834 11835
* 112 127
+ 11837 5
* 11838 1
* 11837 1
+ 11840 59
= 11839 11841
all 11842
spec 80 7383 4115
spec 11843 11551 11844
spec 11836 274 11845
subst 11782 11785 11528 11833 11846
= 11522 6043
= 11521 1
* 9691 5
+ 112 11553
* 11851 17
= 11852 1
* 9690 5
+ 69 11854
* 11553 17
+ 421 11856
= 11857 1
+ 7383 11854
+ 9700 11856
= 11860 9702
= 11856 1
* 17 830
* 112 11631
= 11864 1
* 7383 591
spec 9708 591 9714
* 69 591
* 421 762
= 11869 11567
refl 11868
law 11871
subst 11870 69 7383 9722 11872
= 1 11869
spec 9729 591 9736
subst 11874 11868 11863 11875 11872
subst 11865 11868 11866 11873 11876
subst 11865 11866 11551 11867 11877
* 17 11576
* 112 6310
= 11880 328
refl 11879
law 11882
subst 11881 11576 830 11640 11883
spec 11811 5 11812
subst 11862 11879 11863 11884 11885
subst 11862 11863 11551 11878 11886
refl 11859
law 11888
subst 11861 11854 11551 11887 11889
+ 1 11856
= 11857 11891
refl 11855
law 11893
subst 11892 69 7383 9722 11894
subst 11858 11859 11778 11890 11895
* 11851 1
+ 328 11809
= 11897 11898
spec 10333 9690 10334
spec 11899 5 11900
subst 11853 11855 11778 11896 11901
= 11521 7360
= 11515 1
* 11720 112
= 11905 1
+ 10345 11620
= 11907 1
+ 112 11620
= 11909 113
refl 9910
law 11911
subst 11910 9836 9690 11626 11912
+ 1 11620
= 11907 11914
refl 9907
law 11916
subst 11915 7382 17 10358 11917
subst 11908 9910 9691 11913 11918
* 11720 1
+ 55 11623
= 11920 11921
spec 7394 591 7395
spec 11922 17 11923
subst 11906 9907 9691 11919 11924
= 11515 2401
refl 11518
law 11927
subst 11926 1048 9766 11767 11928
subst 11904 9904 9691 11925 11929
refl 11519
law 11931
subst 11903 11518 9691 11930 11932
subst 11849 11850 11778 11902 11933
refl 11520
law 11935
subst 11848 11519 11778 11934 11936
subst 11523 11779 11528 11847 11937
subst 11523 11528 11512 11777 11938
= 1 11522
* 1621 274
s 11941
+ 11942 1
= 11943 1699
imp 11944 89
all 11945
imp 11946 89
+ 1704 11941
= 17 11948
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 11947 11953
imp 11954 89
imp 11955 89
imp 1696 11956
imp 11957 89
imp 11958 89
imp 254 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
* 1586 584
s 11968
+ 11969 1
= 11970 1770
imp 11971 89
all 11972
imp 11973 89
+ 1775 11968
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 89
imp 1767 11983
imp 11984 89
imp 11985 89
imp 254 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
+ 1048 127
= 11995 1013
+ 2031 1
= 11997 1013
imp 11998 89
all 11999
imp 12000 89
= 274 0
imp 12001 12002
= 4282 1153
imp 12004 89
all 12005
imp 12006 89
= 6729 1267
= 1012 6842
imp 12009 89
all 12010
imp 12011 89
+ 6847 274
= 17 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12012 12018
imp 12019 89
imp 12020 89
imp 6839 12021
imp 12022 89
imp 12023 89
imp 254 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
* 59 795
= 12033 17
imp 12034 89
imp 1109 12035
imp 12036 89
imp 12037 89
imp 6765 12038
imp 12039 89
imp 12040 89
imp 12032 12041
imp 12042 89
imp 12043 89
imp 12008 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12007 12058
imp 12059 89
imp 12003 12060
imp 12061 89
+ 1697 1
= 12063 1153
imp 12064 89
all 12065
imp 12066 89
= 584 0
imp 12067 12068
= 4370 1621
imp 12070 89
all 12071
imp 12072 89
= 6831 1230
= 1012 6948
imp 12075 89
all 12076
imp 12077 89
+ 6953 274
= 17 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12078 12084
imp 12085 89
imp 12086 89
imp 6945 12087
imp 12088 89
imp 12089 89
imp 254 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
* 59 1004
= 12099 17
imp 12100 89
imp 1109 12101
imp 12102 89
imp 12103 89
imp 6867 12104
imp 12105 89
imp 12106 89
imp 12098 12107
imp 12108 89
imp 12109 89
imp 12074 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12073 12124
imp 12125 89
imp 12069 12126
imp 12127 89
+ 1013 274
= 12129 1153
* 1267 591
s 12131
+ 12132 1
= 12133 3498
imp 12134 89
all 12135
imp 12136 89
+ 3503 12131
= 17 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 89
imp 3495 12146
imp 12147 89
imp 12148 89
imp 254 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
* 11515 1
* 12158 584
= 12159 11516
imp 11387 12160
imp 11994 12161
imp 12157 12162
imp 12130 12163
imp 12128 12164
+ 1768 1
= 12166 1621
imp 12167 89
all 12168
imp 12169 89
= 591 0
imp 12170 12171
= 4496 1586
imp 12173 89
all 12174
imp 12175 89
= 6937 3488
= 169 9574
imp 12178 89
all 12179
imp 12180 89
imp 12181 924
all 12182
all 12183
s 5071
* 12185 5
s 12186
= 1012 12187
imp 12188 89
all 12189
imp 12190 89
* 1 12187
+ 12192 274
= 17 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12191 12198
imp 12199 89
imp 12200 89
imp 12184 12201
imp 12202 89
imp 12203 89
imp 254 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
* 59 1145
= 12213 17
imp 12214 89
imp 1109 12215
imp 12216 89
imp 12217 89
imp 6973 12218
imp 12219 89
imp 12220 89
imp 12212 12221
imp 12222 89
imp 12223 89
imp 12177 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12176 12238
imp 12239 89
imp 12172 12240
imp 12241 89
+ 1153 584
= 12243 1621
* 1230 762
s 12245
+ 12246 1
= 12247 8143
imp 12248 89
all 12249
imp 12250 89
+ 8148 12245
= 17 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12251 12257
imp 12258 89
imp 12259 89
imp 8140 12260
imp 12261 89
imp 12262 89
imp 254 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
* 59 591
= 12272 11941
imp 10922 12273
imp 3523 12274
imp 12271 12275
imp 12244 12276
imp 12242 12277
all 12278
+ 3496 1
= 12280 1586
imp 12281 89
all 12282
imp 12283 89
= 762 0
imp 12284 12285
= 5050 1267
imp 12287 89
all 12288
imp 12289 89
+ 3488 112
= 12291 3968
s 5174
= 169 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 924
all 12298
all 12299
s 5182
* 12301 5
s 12302
= 1012 12303
imp 12304 89
all 12305
imp 12306 89
* 1 12303
+ 12308 274
= 17 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12307 12314
imp 12315 89
imp 12316 89
imp 12300 12317
imp 12318 89
imp 12319 89
imp 254 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
= 634 12187
imp 12329 89
all 12330
imp 12331 89
+ 12192 127
= 17 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 12340 89
imp 12184 12341
imp 12342 89
imp 12343 89
imp 254 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
* 59 1266
= 12353 17
imp 12354 89
imp 1109 12355
imp 12356 89
imp 12357 89
imp 12352 12358
imp 12359 89
imp 12360 89
imp 12328 12361
imp 12362 89
imp 12363 89
imp 12292 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12290 12378
imp 12379 89
imp 12286 12380
imp 12381 89
+ 1621 591
= 12383 1586
= 1012 6740
imp 12385 89
all 12386
imp 12387 89
+ 6745 274
= 17 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12388 12394
imp 12395 89
imp 12396 89
imp 6737 12397
imp 12398 89
imp 12399 89
imp 254 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 11441 1296
imp 8168 12409
imp 12408 12410
imp 12384 12411
imp 12382 12412
all 12413
all 12414
+ 8141 1
= 12416 1267
imp 12417 89
all 12418
imp 12419 89
= 795 0
imp 12420 12421
= 5163 1230
imp 12423 89
all 12424
imp 12425 89
+ 3968 112
= 12427 4515
s 9566
= 169 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 924
all 12434
all 12435
s 9574
* 12437 5
s 12438
= 1012 12439
imp 12440 89
all 12441
imp 12442 89
* 1 12439
+ 12444 274
= 17 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12443 12450
imp 12451 89
imp 12452 89
imp 12436 12453
imp 12454 89
imp 12455 89
imp 254 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
= 634 12303
imp 12465 89
all 12466
imp 12467 89
+ 12308 127
= 17 12469
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 89
imp 12300 12477
imp 12478 89
imp 12479 89
imp 254 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
* 59 1229
= 12489 17
imp 12490 89
imp 1109 12491
imp 12492 89
imp 12493 89
imp 12488 12494
imp 12495 89
imp 12496 89
imp 12464 12497
imp 12498 89
imp 12499 89
imp 12428 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12426 12514
imp 12515 89
imp 12422 12516
imp 12517 89
imp 1109 12034
imp 6765 12519
imp 12032 12520
imp 12008 12521
imp 12518 12522
all 12523
all 12524
all 12525
+ 6738 1
= 12527 1230
imp 12528 89
all 12529
imp 12530 89
imp 12531 1212
= 9555 3488
imp 12533 89
all 12534
imp 12535 89
+ 4515 112
= 12537 5071
v n22
s 12539
= 169 12540
imp 12541 89
all 12542
imp 12543 89
imp 12544 924
all 12545
all 12546
s 12293
* 12548 5
s 12549
= 1012 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 274
= 17 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
imp 12563 89
imp 12547 12564
imp 12565 89
imp 12566 89
imp 254 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
= 634 12439
imp 12576 89
all 12577
imp 12578 89
+ 12444 127
= 17 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12579 12585
imp 12586 89
imp 12587 89
imp 12436 12588
imp 12589 89
imp 12590 89
imp 254 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 1300
imp 12600 89
imp 12601 89
imp 12575 12602
imp 12603 89
imp 12604 89
imp 12538 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12536 12619
imp 12620 89
imp 12532 12621
imp 12622 89
imp 6867 1553
imp 12098 12624
imp 12074 12625
imp 12623 12626
all 12627
all 12628
all 12629
all 12630
+ 6840 1
= 12632 584
imp 12633 89
all 12634
imp 12635 89
imp 12636 1212
= 1214 3968
imp 12638 89
all 12639
imp 12640 89
= 1219 5182
v n23
s 12643
= 169 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 924
all 12649
all 12650
s 12429
* 12652 5
s 12653
= 1012 12654
imp 12655 89
all 12656
imp 12657 89
* 1 12654
+ 12659 274
= 17 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12658 12665
imp 12666 89
imp 12667 89
imp 12651 12668
imp 12669 89
imp 12670 89
imp 254 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 1303
imp 12680 89
imp 12681 89
imp 12642 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12641 12696
imp 12697 89
imp 12637 12698
imp 12699 89
= 1143 3488
imp 12212 1554
imp 12701 12702
imp 12700 12703
all 12704
all 12705
all 12706
all 12707
all 12708
spec 1563 1013 4115
spec 12709 1048 12710
spec 12631 274 12711
spec 12526 127 12712
spec 12415 11515 12713
spec 12279 11518 12714
spec 12165 5 12715
mp 12062 12716 4115
= 12129 1
+ 591 127
s 12719
s 4081
= 12721 193
refl 12720
law 12723
subst 12722 12719 762 4115 12724
+ 127 591
+ 51 12726
= 1 12721
= 12721 1
+ 12726 51
+ 274 762
+ 12731 51
= 12732 1
+ 127 9766
spec 8430 591 8436
+ 127 3062
+ 274 3220
= 12737 2248
refl 12736
law 12739
subst 12738 3062 9766 11749 12740
+ 12731 1
+ 274 3804
= 12742 12743
+ 6460 1
= 12745 8431
all 12746
spec 23 127 4115
spec 12747 591 12748
spec 12744 51 12749
subst 12733 12736 12734 12741 12750
subst 12733 12734 12727 12735 12751
s 12726
= 1 12732
+ 12726 0
s 12755
+ 12731 0
s 12757
= 12758 193
add0 12726
law 12760
refl 12756
law 12762
subst 12759 12755 12726 12761 12763
addS 12726 0
law 12765
subst 12733 12756 12753 12764 12766
refl 12730
law 12768
subst 12754 12730 12753 12767 12769
spec 11747 127 11748
subst 12722 12719 12726 12771 12724
subst 12729 12753 12730 12770 12772
subst 12729 12730 12727 12752 12773
subst 12728 12720 12727 12774 12724
+ 9766 127
+ 11720 274
= 12777 1
+ 51 12719
+ 51 4081
= 12780 231
refl 12779
law 12782
subst 12781 12719 12726 12771 12783
+ 11720 1
+ 51 3804
= 12785 12786
+ 7374 1
+ 51 8
= 12788 12789
all 12790
spec 23 51 4115
spec 12791 591 12792
spec 12787 127 12793
subst 12778 12779 12727 12784 12794
= 12129 4220
refl 11995
law 12797
subst 12796 1048 9766 11767 12798
subst 12718 12776 12727 12795 12799
subst 12718 12727 12720 12775 12800
subst 12718 12720 1013 12725 12801
mp 11996 12717 12802
= 3330 1588
imp 12804 89
all 12805
imp 12806 89
+ 1593 584
= 17 12808
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 12807 12813
imp 12814 89
imp 12815 89
imp 1585 12816
imp 12817 89
imp 12818 89
imp 254 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
= 737 1269
imp 12828 89
all 12829
imp 12830 89
+ 1274 112
= 17 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12831 12837
imp 12838 89
imp 12839 89
imp 1265 12840
imp 12841 89
imp 12842 89
imp 254 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
* 1267 112
s 12852
+ 12853 1
= 12854 3498
imp 12855 89
all 12856
imp 12857 89
+ 3503 12852
= 17 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12858 12864
imp 12865 89
imp 12866 89
imp 3495 12867
imp 12868 89
imp 12869 89
imp 254 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12851 12878
spec 984 762 4115
spec 12879 112 12880
mp 12827 12881 4115
mp 11994 12803 12882
= 737 1588
imp 12884 89
all 12885
imp 12886 89
+ 1593 112
= 17 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12887 12893
imp 12894 89
imp 12895 89
imp 1585 12896
imp 12897 89
imp 12898 89
imp 254 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
* 1586 112
s 12908
+ 12909 1
= 12910 1770
imp 12911 89
all 12912
imp 12913 89
+ 1775 12908
= 17 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12914 12920
imp 12921 89
imp 12922 89
imp 1767 12923
imp 12924 89
imp 12925 89
imp 254 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12907 12934
spec 984 591 4115
spec 12935 17 12936
mp 1906 12937 4115
mp 11967 12883 12938
mp 1075 12939 4115
subst 11940 11520 11515 12940 11936
subst 11517 11520 11512 11939 12941
* 1153 1
= 11513 12943
= 12719 762
imp 4374 12068
imp 3845 12104
imp 12947 89
imp 12948 89
imp 4404 12949
imp 12950 89
imp 12951 89
imp 4380 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 4379 12966
imp 12967 89
imp 12946 12968
imp 12969 89
imp 5002 12171
imp 3995 12218
imp 12972 89
imp 12973 89
imp 4542 12974
imp 12975 89
imp 12976 89
imp 5008 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 5007 12991
imp 12992 89
imp 12971 12993
imp 12994 89
= 4081 795
= 1207 1269
imp 12997 89
all 12998
imp 12999 89
+ 1274 591
= 17 13001
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 13000 13006
imp 13007 89
imp 13008 89
imp 1265 13009
imp 13010 89
imp 13011 89
imp 254 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
* 328 591
= 13021 127
imp 11387 13022
imp 12827 13023
imp 13020 13024
imp 12996 13025
imp 12995 13026
imp 5054 12285
imp 5122 12358
imp 13029 89
imp 13030 89
imp 5098 13031
imp 13032 89
imp 13033 89
imp 5062 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
all 13046
imp 13047 89
imp 5060 13048
imp 13049 89
imp 13028 13050
imp 13051 89
= 4076 1004
= 4282 1232
imp 13054 89
all 13055
imp 13056 89
+ 1237 762
= 17 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13057 13063
imp 13064 89
imp 13065 89
imp 1228 13066
imp 13067 89
imp 13068 89
imp 254 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
= 1295 274
imp 10922 13078
imp 1294 13079
imp 13077 13080
imp 13053 13081
imp 13052 13082
all 13083
imp 9482 12421
imp 9514 12494
imp 13086 89
imp 13087 89
imp 5209 13088
imp 13089 89
imp 13090 89
imp 9490 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 9488 13105
imp 13106 89
imp 13085 13107
imp 13108 89
+ 1004 591
= 13110 1145
imp 11441 12034
imp 2786 13112
imp 4316 13113
imp 13111 13114
imp 13109 13115
all 13116
all 13117
= 9555 1266
imp 13119 89
all 13120
imp 13121 89
= 1004 0
imp 13122 13123
+ 1266 1
= 13125 1229
imp 13126 89
all 13127
imp 13128 89
+ 1221 112
= 13130 3811
= 634 5184
imp 13132 89
all 13133
imp 13134 89
+ 5189 127
= 17 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13135 13141
imp 13142 89
imp 13143 89
imp 5181 13144
imp 13145 89
imp 13146 89
imp 254 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
* 59 1258
= 13156 17
imp 13157 89
imp 1109 13158
imp 13159 89
imp 13160 89
imp 13155 13161
imp 13162 89
imp 13163 89
imp 9601 13164
imp 13165 89
imp 13166 89
imp 13131 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
imp 13129 13181
imp 13182 89
imp 13124 13183
imp 13184 89
imp 1109 12100
imp 3845 13186
imp 4404 13187
imp 4380 13188
imp 13185 13189
all 13190
all 13191
all 13192
+ 3488 1
= 13194 1229
imp 13195 89
all 13196
imp 13197 89
imp 13198 1212
+ 1229 1
= 13200 1258
imp 13201 89
all 13202
imp 13203 89
+ 3811 112
= 13205 3960
= 169 12539
imp 13207 89
all 13208
imp 13209 89
imp 13210 924
all 13211
all 13212
* 12293 5
s 13214
= 1012 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 274
= 17 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
imp 13228 89
imp 13213 13229
imp 13230 89
imp 13231 89
imp 254 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
= 634 9576
imp 13241 89
all 13242
imp 13243 89
+ 9581 127
= 17 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13244 13250
imp 13251 89
imp 13252 89
imp 9573 13253
imp 13254 89
imp 13255 89
imp 254 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 1300
imp 13265 89
imp 13266 89
imp 13240 13267
imp 13268 89
imp 13269 89
imp 13206 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13204 13284
imp 13285 89
imp 13199 13286
imp 13287 89
imp 3995 1553
imp 4542 13289
imp 5008 13290
imp 13288 13291
all 13292
all 13293
all 13294
all 13295
+ 3968 1
= 13297 584
imp 13298 89
all 13299
imp 13300 89
imp 13301 1212
= 1214 1221
imp 13303 89
all 13304
imp 13305 89
= 1219 4507
= 169 12643
imp 13308 89
all 13309
imp 13310 89
imp 13311 924
all 13312
all 13313
* 12429 5
s 13315
= 1012 13316
imp 13317 89
all 13318
imp 13319 89
* 1 13316
+ 13321 274
= 17 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
imp 13329 89
imp 13314 13330
imp 13331 89
imp 13332 89
imp 254 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 1303
imp 13342 89
imp 13343 89
imp 13307 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13306 13358
imp 13359 89
imp 13302 13360
imp 13361 89
= 1143 1258
imp 5098 1554
imp 13363 13364
imp 13362 13365
all 13366
all 13367
all 13368
all 13369
all 13370
spec 1563 762 4115
spec 13371 591 13372
spec 13296 584 13373
spec 13193 127 13374
spec 13118 112 13375
spec 13084 17 13376
spec 13027 5 13377
mp 12970 13378 4115
mp 12945 13379 4115
mp 12827 13380 4115
mp 1906 13381 4115
mp 1075 13382 4115
refl 11511
law 13384
subst 12944 9716 112 13383 13385
subst 11514 11515 11512 12942 13386
* 17 11534
* 5 13388
+ 9684 13389
= 1 11513
* 11720 9684
+ 51 795
* 112 591
* 17 13394
* 13393 13395
= 13396 1
* 51 9684
* 762 9684
+ 13398 13399
* 51 13395
* 795 13395
+ 13401 13402
= 13403 1
+ 9684 13399
+ 13395 13402
+ 13395 1
= 13406 13407
= 13402 1
* 762 6140
* 5 13410
* 795 13394
* 17 13412
= 13413 70
= 13412 1
* 17 11802
* 795 591
* 112 13417
= 13418 328
* 795 1
* 1 795
= 13420 13421
spec 66 762 4115
spec 13422 584 13423
refl 13416
law 13425
subst 13419 11802 11534 13424 13426
* 11631 584
* 112 795
* 13429 1
* 112 13420
= 13430 13431
spec 9734 762 9735
spec 13432 584 13433
* 6310 584
* 795 112
* 13436 591
= 13437 9718
spec 13422 17 13423
refl 13435
law 13440
subst 13438 6310 11631 13439 13441
= 1 13437
* 13436 1
* 795 328
= 13444 13445
* 1004 5
* 13447 1
* 1004 59
= 13448 13449
all 13450
spec 86 762 4115
spec 13451 17 13452
spec 13446 584 13453
subst 13443 13435 13410 13454 13441
subst 13415 13435 13428 13442 13455
subst 13415 13428 13416 13434 13456
subst 13415 13416 13388 13427 13457
refl 13411
law 13459
subst 13414 13410 13388 13458 13460
* 2371 6140
* 17 795
* 13463 1
* 17 13420
= 13464 13465
spec 9712 762 9713
spec 13466 6140 13467
* 9847 6140
* 6326 13394
* 1 13394
= 13470 13471
spec 13422 5 13423
refl 13469
law 13474
subst 13472 9847 2371 13473 13475
= 1 13470
* 6326 1
* 795 70
= 13478 13479
spec 13451 5 13452
spec 13480 6140 13481
subst 13477 13469 13399 13482 13475
subst 13409 13469 13462 13476 13483
subst 13409 13462 13411 13468 13484
subst 13409 13411 13389 13461 13485
refl 13405
law 13487
subst 13408 13399 13389 13486 13488
+ 1 13402
= 13403 13490
spec 56 9684 4115
refl 13400
law 13493
subst 13491 13398 9684 13492 13494
subst 13404 13405 13390 13489 13495
* 13393 1
+ 55 13420
= 13497 13498
spec 7394 762 7395
spec 13499 9684 13500
subst 13397 13400 13390 13496 13501
* 11720 9716
* 13393 9717
= 13504 13497
= 9717 1
subst 13506 9705 9684 9715 9725
refl 13503
law 13508
subst 13505 9716 9684 13507 13509
* 1 9717
= 11513 13511
= 1153 1
+ 1 795
= 3953 13514
spec 15 762 4115
spec 13515 51 13516
= 1 3109
= 3109 1
+ 795 0
s 13520
= 13521 193
add0 762
law 13523
refl 11754
law 13525
subst 13522 11753 762 13524 13526
addS 762 0
law 13528
subst 13519 11754 1013 13527 13529
refl 3220
law 13531
subst 13518 3220 1013 13530 13532
subst 13513 3220 11720 13517 13533
subst 13512 1013 11720 13534 13385
subst 11514 13503 13392 13510 13535
subst 11514 13392 13390 13502 13536
subst 13391 11511 13390 13537 13385
* 11535 7383
* 591 795
+ 591 13540
* 13541 9700
= 13542 1
* 11534 7383
+ 9808 13544
* 13540 9700
+ 9811 13546
= 13547 1
+ 9684 13544
+ 13395 13546
= 13550 13407
= 13546 1
* 5 11631
* 584 13553
* 17 13429
* 591 13555
= 13556 1
* 584 11631
* 5 13558
* 591 13429
* 17 13560
= 13561 70
= 13560 1
* 6140 762
* 13394 1
* 112 9821
= 13565 13566
spec 9734 584 9735
spec 13567 762 13568
* 5999 762
* 6010 795
= 13571 13421
refl 13570
law 13573
subst 13572 5999 6140 9824 13574
= 1 13571
* 6010 1
* 591 328
= 13577 13578
spec 9851 17 9852
spec 13579 762 13580
subst 13576 13570 13558 13581 13574
subst 13563 13570 13564 13575 13582
subst 13563 13564 13388 13569 13583
refl 13559
law 13585
subst 13562 13558 13388 13584 13586
* 2327 11631
spec 9831 11631 9832
* 9834 11631
* 9836 13429
* 1 13429
= 13591 13592
refl 13590
law 13594
subst 13593 9834 2327 9839 13595
= 1 13591
spec 9846 11631 9853
subst 13597 13590 13554 13598 13595
subst 13557 13590 13588 13596 13599
subst 13557 13588 13559 13589 13600
subst 13557 13559 13389 13587 13601
* 762 7383
* 584 13603
* 795 9700
* 591 13605
= 13606 9821
= 13605 1
* 5 6310
* 17 13436
= 13610 70
refl 13609
law 13612
subst 13611 6310 11631 13439 13613
* 2371 17
spec 13466 17 13467
* 9847 17
* 6326 112
= 13618 2401
refl 13617
law 13620
subst 13619 9847 2371 13473 13621
= 1 13618
spec 13480 17 13481
subst 13623 13617 13603 13624 13621
subst 13608 13617 13615 13622 13625
subst 13608 13615 13609 13616 13626
subst 13608 13609 13553 13614 13627
refl 13604
law 13629
subst 13607 13603 13553 13628 13630
* 13540 1
* 591 13420
= 13632 13633
spec 9851 762 9852
spec 13634 7383 13635
subst 13552 13604 13554 13631 13636
subst 13552 13554 13389 13602 13637
refl 13549
law 13639
subst 13551 13544 13389 13638 13640
+ 1 13546
= 13547 13642
refl 13545
law 13644
subst 13643 9808 9684 9858 13645
subst 13548 13549 13390 13641 13646
* 13541 1
+ 9821 13632
= 13648 13649
+ 762 5
* 13651 1
+ 11623 59
= 13652 13653
all 13654
spec 80 584 4115
spec 13655 11534 13656
spec 13650 7383 13657
subst 13543 13545 13390 13647 13658
* 11535 69
* 13541 421
= 13661 13648
refl 13660
law 13663
subst 13662 69 7383 9722 13664
= 11509 9881
= 11490 1
* 11720 584
* 13393 591
= 13669 1
* 51 584
+ 13671 11802
* 51 591
+ 13673 13417
= 13674 1
+ 584 11802
+ 591 13417
= 13677 2756
refl 13676
law 13679
subst 13678 11802 11534 13424 13680
+ 1 13417
= 13674 13682
spec 56 584 4115
refl 13672
law 13685
subst 13683 13671 584 13684 13686
subst 13675 13676 11535 13681 13687
spec 13499 584 13500
subst 13670 13672 11535 13688 13689
= 11490 9718
refl 11484
law 13692
subst 13691 1013 11720 13534 13693
subst 13667 13668 11535 13690 13694
* 11484 69
refl 13696
law 13697
subst 13666 11484 11535 13695 13698
subst 11510 13660 13539 13665 13699
subst 11510 13539 13390 13659 13700
subst 11510 13390 11511 13538 13701
subst 11510 11511 11512 13387 13702
subst 11508 69 193 4115 13703
mp 11489 11505 13704
mp 11486 4115 13705
intro 13706
gen 13707
mp 11402 11483 13708
intro 13709
dne 13710
mp 11399 4115 13711
intro 13712
gen 13713
mp 4933 4934 13714
intro 13715
dne 13716
mp 11396 4115 13717
intro 13718
gen 13719
mp 11389 11390 13720
intro 13721
dne 13722
mp 11393 4115 13723
intro 13724
gen 13725
mp 11389 11390 13726
intro 13727
dne 13728
mp 11376 4115 13729
intro 13730
gen 13731
mp 1879 11375 13732
intro 13733
dne 13734
mp 3039 4115 13735
intro 13736
= 643 10988
= 1 17
imp 2564 191
imp 1570 13740
imp 6026 191
= 25 584
imp 13743 89
all 13744
imp 13745 89
= 1143 795
imp 3364 1845
imp 13748 89
imp 13749 89
imp 13747 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13746 13764
imp 13765 89
imp 13742 13766
imp 13767 89
imp 13768 191
imp 6026 13769
all 13770
spec 1870 112 4115
spec 13771 17 13772
spec 13741 5 13773
mp 1875 13774 4115
mp 1954 13775 4115
refl 5
law 13777
subst 13739 5 0 13776 13778
* 633 0
= 13780 11062
imp 11061 191
imp 1758 13782
= 11088 17
imp 13784 89
all 13785
imp 13786 89
imp 13787 191
= 25 861
imp 13789 89
all 13790
imp 13791 89
= 1143 1153
imp 11122 1845
imp 13794 89
imp 13795 89
imp 13793 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13792 13810
imp 13811 89
imp 13788 13812
imp 13813 89
imp 13814 191
imp 13787 13815
all 13816
spec 1870 373 4115
spec 13817 168 13818
spec 13783 1 13819
= 1754 6
imp 13821 89
all 13822
imp 13823 89
imp 5584 13824
spec 175 373 4115
spec 13825 17 13826
mp 1875 13827 4115
mp 2087 13820 13828
mp 3036 13829 4115
subst 7151 1 0 13830 7188
= 13780 1
* 0 168
* 0 373
= 1 13834
= 13834 1
* 0 8956
spec 49 8956 4115
= 13834 48
refl 13833
law 13840
subst 13839 168 8956 8996 13841
subst 13836 13837 0 13838 13842
subst 13835 13833 0 13843 13841
* 8049 0
mul0 8049
law 13846
= 13780 9023
* 373 0
refl 13849
law 13850
subst 13848 373 8049 8066 13851
subst 13832 13845 0 13847 13852
subst 13832 0 13833 13844 13853
subst 13781 0 1 13831 13854
subst 13738 0 5 13779 13855
mp 3039 4115 13856
intro 13857
mp 11370 13737 13858
intro 13859
dne 13860
intro 13861
intro 13862
gen 13863
gen 13864
gen 13865
gen 13866
mp 3045 11369 13867
intro 13868
imp 565 316
= 113 51
imp 13871 89
all 13872
imp 13873 89
imp 13874 191
imp 13875 89
imp 13870 13876
imp 13877 89
imp 13878 89
all 13879
= 25 127
imp 13881 89
all 13882
imp 13883 89
imp 13884 351
= 128 17
imp 13886 89
all 13887
imp 13888 89
imp 13889 191
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
spec 998 5 4115
spec 13896 51 13897
= 5 51
= 737 0
imp 13900 89
all 13901
imp 13902 89
imp 13903 191
= 1343 584
imp 1180 2585
imp 13906 89
imp 13907 89
imp 13905 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 4125 13922
imp 13923 89
imp 13904 13924
imp 13925 89
imp 13926 2890
imp 13927 89
imp 13928 89
imp 1392 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
spec 2619 1 4115
spec 2618 5 13938
= 231 8056
imp 13940 89
all 13941
imp 13942 89
= 231 8982
imp 13943 13944
+ 8056 1
= 13946 51
imp 13947 89
all 13948
imp 13949 89
imp 13950 191
imp 13951 89
imp 13945 13952
imp 13953 89
imp 7130 2890
imp 13955 89
imp 13956 89
imp 1392 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 7171 2528
imp 13966 89
imp 13967 89
imp 1392 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 2959 89
all 13977
imp 13978 89
imp 13979 13940
+ 2958 1
= 13981 51
imp 13982 89
all 13983
imp 13984 89
imp 13985 191
imp 13986 89
imp 13980 13987
imp 13988 89
imp 13926 2528
imp 13990 89
imp 13991 89
imp 1392 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 13989 14000
imp 13976 14001
= 231 11753
imp 14003 89
all 14004
imp 14005 89
imp 14006 7153
+ 11753 1
= 14008 51
imp 14009 89
all 14010
imp 14011 89
imp 14012 191
imp 14013 89
imp 14007 14014
imp 14015 89
imp 14016 2995
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 2890
imp 14022 89
imp 14023 89
imp 1392 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 2969 13937
imp 14032 14033
all 14034
spec 4878 0 4879
spec 14035 5 14036
spec 14002 1 14037
mp 13965 14038 4115
imp 235 8524
= 8 51
imp 14041 89
all 14042
imp 14043 89
imp 14044 1571
imp 14045 89
imp 14040 14046
imp 14047 89
= 1 8056
refl 8982
law 14050
subst 14049 8982 17 8986 14051
subst 14048 17 8982 14052 4115
mp 13954 14039 14053
mp 13937 13939 14054
mp 13899 4115 14055
intro 14056
gen 14057
mp 13880 13898 14058
intro 14059
dne 14060
intro 14061
gen 14062
gen 14063
mp 3014 13869 14064
intro 14065
= 634 584
imp 14067 89
all 14068
imp 14069 89
imp 14070 191
= 1214 127
imp 14072 89
all 14073
imp 14074 89
= 1219 591
imp 1906 2505
imp 14077 89
imp 14078 89
imp 14076 14079
imp 14080 89
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14075 14093
imp 14094 89
imp 14071 14095
imp 14096 89
imp 14097 2528
imp 14098 89
imp 14099 89
imp 1204 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 2888 89
all 14109
imp 8385 2192
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
spec 2201 127 4115
spec 14118 112 14119
= 1012 591
imp 14121 89
all 14122
imp 14123 89
imp 14124 191
= 2756 274
imp 14126 89
all 14127
imp 14128 89
= 2761 762
imp 1613 4319
imp 14131 89
imp 14132 89
imp 14130 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 14129 14147
imp 14148 89
imp 14125 14149
imp 14150 89
imp 14151 4983
imp 14152 89
imp 14153 89
imp 1930 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 5310 89
imp 14097 14163
imp 14164 89
imp 14165 89
imp 1040 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
spec 14160 5 4115
spec 14169 1 4115
mp 1075 4115 4115
= 8956 1796
imp 2231 14175
imp 2238 2655
imp 14177 89
imp 14176 14178
imp 14179 89
imp 2754 2655
imp 1368 9933
imp 14182 89
imp 14183 89
imp 2762 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 2760 14198
imp 14199 89
imp 14181 14200
imp 14201 89
imp 14202 89
imp 2750 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 2848 2882
imp 14208 14209
imp 3802 2655
imp 3845 2663
imp 14212 89
imp 14213 89
imp 1368 14214
imp 14215 89
imp 14216 89
imp 3810 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 3808 14231
imp 14232 89
imp 14211 14233
imp 14234 89
imp 14235 89
imp 5944 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 2750 2810
imp 14241 14242
all 14243
+ 1004 127
= 231 14245
imp 14246 89
all 14247
imp 14248 89
= 231 1219
imp 14249 14250
+ 14245 1
= 14252 51
imp 14253 89
all 14254
imp 14255 89
imp 14256 191
imp 14257 89
imp 14251 14258
imp 14259 89
imp 14260 2688
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14250 89
all 14266
imp 14267 89
= 231 7053
imp 14268 14269
+ 1219 1
= 14271 51
imp 14272 89
all 14273
imp 14274 89
imp 14275 191
imp 14276 89
imp 14270 14277
imp 14278 89
imp 14279 2191
imp 14265 14280
all 14281
all 14282
spec 2698 274 4115
spec 14283 127 14284
spec 14244 1 14285
spec 14210 17 14286
mp 2888 14287 4115
mp 14180 14288 4115
mp 2935 4115 14289
imp 5949 4983
imp 14291 89
imp 14292 89
imp 1930 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 6574 5034
imp 14302 89
imp 14303 89
imp 1648 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 2816 5310
imp 1040 14313
imp 14312 14314
imp 6642 5315
imp 14316 89
imp 14317 89
imp 2278 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
imp 5949 4982
imp 1930 14327
imp 14326 14328
all 14329
= 231 8566
imp 14331 89
all 14332
imp 14333 89
imp 14334 6589
+ 8566 1
= 14336 51
imp 14337 89
all 14338
imp 14339 89
imp 14340 191
imp 14341 89
imp 14335 14342
imp 14343 89
= 7 1145
imp 14345 89
all 14346
imp 14347 89
imp 14348 1571
= 9484 5
imp 14350 89
all 14351
imp 14352 89
= 9489 127
imp 9514 1654
imp 14355 89
imp 14356 89
imp 1368 14357
imp 14358 89
imp 14359 89
imp 14354 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14353 14374
imp 14375 89
imp 14349 14376
imp 14377 89
imp 14378 89
imp 14344 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 2528
imp 14385 89
imp 14386 89
imp 1294 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 6574 2309
imp 1648 14396
imp 14395 14397
all 14398
all 14399
+ 1229 591
= 231 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 6658
+ 14401 1
= 14407 51
imp 14408 89
all 14409
imp 14410 89
imp 14411 191
imp 14412 89
imp 14406 14413
imp 14414 89
imp 14415 2811
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14420 2528
imp 14421 89
imp 14422 89
imp 1204 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 6663 89
all 14432
imp 14433 89
imp 14434 14246
+ 6662 1
= 14436 51
imp 14437 89
all 14438
imp 14439 89
imp 14440 191
imp 14441 89
imp 14435 14442
imp 14443 89
imp 14444 2303
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 14449 2309
imp 2226 14450
imp 14431 14451
all 14452
all 14453
all 14454
spec 2834 274 4115
spec 14455 127 14456
spec 14400 112 14457
spec 14330 5 14458
spec 14315 1 14459
mp 14301 14460 4115
mp 1075 14461 4115
mp 2888 14462 4115
mp 2889 14290 14463
intro 14464
mp 2937 14174 14465
intro 14466
mp 2940 14173 14467
intro 14468
mp 14171 14172 14469
intro 14470
mp 14162 4115 14471
intro 14472
gen 14473
mp 14110 14120 14474
intro 14475
dne 14476
mp 14108 4115 14477
intro 14478
gen 14479
mp 4933 4934 14480
intro 14481
dne 14482
intro 14483
intro 14484
gen 14485
gen 14486
gen 14487
gen 14488
mp 2952 14066 14489
intro 14490
= 112 69
= 127 421
* 127 112
= 64 14494
= 3330 1015
imp 14496 89
all 14497
imp 14498 89
+ 1020 584
= 17 14500
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14499 14505
imp 14506 89
imp 14507 89
imp 1011 14508
imp 14509 89
imp 14510 89
imp 254 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 10922 7147
imp 1180 14520
imp 11441 104
imp 1648 14522
all 14523
spec 1551 274 4115
spec 14524 5 14525
spec 14521 112 14526
mp 1204 14527 4115
mp 14519 14528 4115
subst 13739 5 112 14529 13778
= 9754 14494
imp 2754 4277
= 12272 17
imp 14533 89
imp 1109 14534
imp 14535 89
imp 14536 89
imp 2786 14537
imp 14538 89
imp 14539 89
imp 1368 14540
imp 14541 89
imp 14542 89
imp 2762 14543
imp 14544 89
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 2760 14557
imp 14558 89
imp 14532 14559
imp 14560 89
imp 14561 89
imp 2750 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 5949 104
imp 14241 14568
imp 3951 2655
imp 3995 2663
imp 14571 89
imp 14572 89
imp 1368 14573
imp 14574 89
imp 14575 89
imp 3959 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 3957 14590
imp 14591 89
imp 14570 14592
imp 14593 89
imp 14594 89
imp 6569 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
imp 6574 104
imp 14600 14601
all 14602
+ 1145 127
= 231 14604
imp 14605 89
all 14606
imp 14607 89
= 231 2761
imp 14608 14609
+ 14604 1
= 14611 51
imp 14612 89
all 14613
imp 14614 89
imp 14615 191
imp 14616 89
imp 14610 14617
imp 14618 89
imp 14619 2688
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14619 2722
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 104
imp 14624 14630
all 14631
all 14632
spec 2732 584 4115
spec 14633 274 14634
spec 14603 1 14635
spec 14569 17 14636
mp 2816 14637 4115
mp 14567 14638 4115
subst 7151 1 17 14639 7188
refl 421
law 14641
subst 14531 17 1 14640 14642
subst 14495 112 5 14530 14643
subst 9394 59 421 14644 4115
intro 14645
mp 2527 4115 4115
intro 14647
intro 14648
mp 2817 4115 14649
intro 14650
dne 14651
mp 2527 14646 14652
intro 14653
mp 2816 4115 4115
intro 14655
intro 14656
mp 2817 4115 14657
intro 14658
dne 14659
mp 2816 14654 14660
intro 14661
mp 2818 4115 4115
intro 14663
intro 14664
mp 2820 4115 14665
intro 14666
dne 14667
mp 2818 14662 14668
intro 14669
mp 1204 4115 4115
intro 14671
intro 14672
mp 2820 4115 14673
intro 14674
dne 14675
mp 1204 14670 14676
intro 14677
mp 2821 14678 4115
mp 14493 4115 14679
intro 14680
gen 14681
mp 2823 4115 14682
intro 14683
dne 14684
mp 14492 4115 14685
intro 14686
gen 14687
mp 2826 4115 14688
intro 14689
dne 14690
intro 14691
intro 14692
intro 14693
gen 14694
gen 14695
gen 14696
gen 14697
gen 14698
mp 2835 14491 14699
intro 14700
imp 583 4277
= 2253 274
imp 2278 14537
imp 14704 89
imp 14705 89
imp 1040 14706
imp 14707 89
imp 14708 89
imp 14703 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 9213 14723
imp 14724 89
imp 14702 14725
imp 14726 89
imp 583 191
imp 1040 2914
imp 14729 89
imp 14730 89
imp 14703 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 9213 14745
imp 14746 89
imp 14728 14747
imp 14748 89
imp 14749 7355
imp 14727 14750
imp 7442 1571
imp 1180 2861
imp 14753 89
imp 14754 89
imp 7448 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
all 14767
imp 14768 89
imp 7447 14769
imp 14770 89
imp 14752 14771
imp 14772 89
imp 7469 104
imp 14773 14774
all 14775
spec 1984 1 4115
spec 1983 112 14777
spec 14776 17 14778
spec 14751 5 14779
mp 2687 14780 4115
imp 2246 2655
imp 2278 2663
imp 14783 89
imp 14784 89
imp 1368 14785
imp 14786 89
imp 14787 89
imp 2254 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 2252 14802
imp 14803 89
imp 14782 14804
imp 14805 89
imp 14806 89
imp 2242 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 2852 4277
imp 1294 14537
imp 14814 89
imp 14815 89
imp 1368 14816
imp 14817 89
imp 14818 89
imp 2858 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 2857 14833
imp 14834 89
imp 14813 14835
imp 14836 89
imp 14837 89
imp 2848 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 2242 14806
imp 14843 14844
all 14210
imp 5860 2688
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 8385 2191
imp 14851 14852
all 14853
all 14854
spec 2698 127 4115
spec 14855 112 14856
spec 14846 5 14857
spec 14845 1 14858
mp 14812 14859 4115
mp 2650 14860 4115
mp 2721 14781 14861
intro 14862
mp 2687 4115 4115
intro 14864
intro 14865
mp 2689 4115 14866
intro 14867
dne 14868
mp 2687 14863 14869
intro 14870
mp 2650 4115 4115
intro 14872
intro 14873
mp 2689 4115 14874
intro 14875
dne 14876
mp 2650 14871 14877
intro 14878
mp 2690 14879 4115
mp 37 4115 14880
intro 14881
gen 14882
mp 2692 4115 14883
intro 14884
dne 14885
intro 14886
intro 14887
gen 14888
gen 14889
gen 14890
gen 14891
mp 2733 14701 14892
intro 14893
= 169 127
imp 14895 89
all 14896
imp 14897 89
imp 14898 2655
= 1577 274
imp 1040 2666
imp 14901 89
imp 14902 89
imp 14900 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 13889 14917
imp 14918 89
imp 14899 14919
imp 14920 89
imp 2246 4277
imp 1368 14706
imp 14923 89
imp 14924 89
imp 2254 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 2252 14939
imp 14940 89
imp 14922 14941
imp 14942 89
= 7374 1002
imp 2640 14944
imp 2646 1571
imp 14946 89
imp 14945 14947
imp 14948 89
= 7374 1796
imp 2231 14950
imp 2238 1571
imp 14952 89
imp 14951 14953
imp 14954 89
imp 2242 104
imp 14955 14956
= 7374 2227
imp 2838 14958
imp 2844 1571
imp 14960 89
imp 14959 14961
imp 14962 89
imp 2848 104
imp 14963 14964
all 14965
= 18 2739
imp 7978 14967
= 2742 112
imp 14969 89
all 14970
imp 14971 89
imp 14972 1571
imp 14973 89
imp 14968 14974
imp 14975 89
imp 7978 8506
imp 14972 191
imp 14978 89
imp 14977 14979
imp 14980 89
imp 14981 104
imp 14976 14982
all 14983
all 14984
spec 2636 1002 4115
spec 14985 51 14986
spec 14966 1 14987
spec 14957 5 14988
mp 2650 14989 4115
mp 14949 14990 4115
subst 14943 1 5 14991 4115
intro 14992
mp 2687 14993 14869
intro 14994
mp 2650 14995 14877
intro 14996
mp 2690 14997 4115
mp 14921 4115 14998
intro 14999
gen 15000
mp 2692 4115 15001
intro 15002
dne 15003
intro 15004
intro 15005
gen 15006
gen 15007
gen 15008
gen 15009
mp 2699 14894 15010
intro 15011
imp 132 89
= 18 25
= 8976 13
= 112 5
imp 15015 15016
all 15017
spec 46 5 4115
spec 15018 1 15019
spec 44 17 15020
= 2157 1
= 1 135
imp 2252 89
imp 15024 9161
spec 206 112 4115
spec 15025 17 15026
mp 15013 15027 4115
mp 1880 9249 15028
refl 25
law 15030
subst 15023 25 112 15029 15031
mp 2622 4115 4115
intro 15033
intro 15034
mp 2625 4115 15035
intro 15036
dne 15037
mp 1880 15038 15028
subst 15022 112 25 15032 15039
mp 15014 15021 15040
mp 104 4115 15041
intro 15042
mp 2628 4115 4115
intro 15044
intro 15045
mp 2630 4115 15046
intro 15047
dne 15048
mp 132 15049 4115
subst 7151 1 0 15050 7188
mp 2623 4115 4115
intro 15052
intro 15053
mp 2625 4115 15054
intro 15055
dne 15056
mp 132 15057 4115
subst 7147 0 1 15051 15058
mp 104 4115 15059
intro 15060
mp 15013 15043 15061
intro 15062
dne 15063
intro 15064
intro 15065
gen 15066
gen 15067
gen 15068
gen 15069
mp 2637 15012 15070
intro 15071
* 51 51
spec 56 51 4115
imp 258 1341
= 2 17
imp 15076 89
all 15077
imp 15078 89
= 1343 274
imp 1040 1401
imp 15081 89
imp 15082 89
imp 15080 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15079 15097
imp 15098 89
imp 15075 15099
imp 15100 89
= 1012 0
imp 15102 89
all 15103
imp 15104 89
imp 15105 191
= 2 274
imp 15107 89
all 15108
imp 15109 89
= 1343 762
imp 1613 2585
imp 15112 89
imp 15113 89
imp 15111 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15110 15128
imp 15129 89
imp 15106 15130
imp 15131 89
imp 15132 2890
imp 15133 89
imp 15134 89
imp 1392 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
= 5 55
imp 13926 15144
imp 938 15145
imp 15143 15146
= 3330 0
imp 15148 89
all 15149
imp 15150 89
imp 15151 191
= 2 584
imp 15153 89
all 15154
imp 15155 89
= 1343 795
imp 3364 2585
imp 15158 89
imp 15159 89
imp 15157 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15156 15174
imp 15175 89
imp 15152 15176
imp 15177 89
imp 15178 2528
imp 15179 89
imp 15180 89
imp 1392 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 2606 2309
imp 1392 15190
imp 15189 15191
all 15192
= 1207 0
imp 15194 89
all 15195
imp 15196 89
imp 15197 191
= 2 591
imp 15199 89
all 15200
imp 15201 89
= 1343 1004
imp 1257 2585
imp 15204 89
imp 15205 89
imp 15203 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15202 15220
imp 15221 89
imp 15198 15222
imp 15223 89
imp 15224 2528
imp 15225 89
imp 15226 89
imp 1392 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15132 2309
imp 1392 15236
imp 15235 15237
all 15238
all 15239
= 4282 584
imp 15241 89
all 15242
imp 15243 89
imp 15244 191
= 1214 762
imp 15246 89
all 15247
imp 15248 89
= 1219 1145
imp 4316 2505
imp 15251 89
imp 15252 89
imp 15250 15253
imp 15254 89
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 15249 15267
imp 15268 89
imp 15245 15269
imp 15270 89
imp 15271 2528
imp 15272 89
imp 15273 89
imp 1204 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
= 3330 127
imp 15283 89
all 15284
imp 15285 89
imp 15286 191
= 128 584
imp 15288 89
all 15289
imp 15290 89
= 1577 795
imp 3364 2543
imp 15293 89
imp 15294 89
imp 15292 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15291 15309
imp 15310 89
imp 15287 15311
imp 15312 89
imp 15313 2309
imp 2226 15314
imp 15282 15315
all 15316
all 15317
all 15318
spec 2571 5 4115
spec 15319 0 15320
spec 15240 1 15321
spec 15193 51 15322
spec 15147 51 15323
mp 2617 15324 4115
mp 938 15325 4115
spec 1422 5 4115
mp 15101 15326 15327
subst 104 15073 51 15074 15328
intro 15329
gen 15330
gen 15331
mp 2620 15072 15332
intro 15333
imp 1211 2655
imp 1294 2663
imp 15336 89
imp 15337 89
imp 1257 15338
imp 15339 89
imp 15340 89
imp 1220 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 1218 15355
imp 15356 89
imp 15335 15357
imp 15358 89
imp 4286 1571
imp 4316 2789
imp 15361 89
imp 15362 89
imp 4292 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 4291 15377
imp 15378 89
imp 15360 15379
imp 15380 89
imp 4340 104
imp 15381 15382
imp 4428 104
imp 10011 15384
all 15385
imp 10089 191
imp 4542 1958
imp 15388 89
imp 15389 89
imp 10095 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
all 15402
imp 15403 89
imp 10094 15404
imp 15405 89
imp 15387 15406
imp 15407 89
imp 15408 104
imp 10116 15409
all 15410
all 15411
spec 1984 584 4115
spec 15412 274 15413
spec 15386 1 15414
spec 15383 17 15415
mp 2526 15416 4115
mp 15359 15417 4115
subst 7151 1 17 15418 7188
subst 14531 17 1 15419 14642
subst 14495 112 5 14530 15420
subst 9394 59 421 15421 4115
intro 15422
mp 2529 4115 14649
intro 15424
dne 15425
mp 2527 15423 15426
intro 15427
mp 2526 4115 4115
intro 15429
intro 15430
mp 2529 4115 15431
intro 15432
dne 15433
mp 2526 15428 15434
intro 15435
mp 2530 4115 4115
intro 15437
intro 15438
mp 2532 4115 15439
intro 15440
dne 15441
mp 2530 15436 15442
intro 15443
mp 2532 4115 14673
intro 15445
dne 15446
mp 1204 15444 15447
intro 15448
mp 2533 15449 4115
mp 14493 4115 15450
intro 15451
gen 15452
mp 2535 4115 15453
intro 15454
dne 15455
mp 14492 4115 15456
intro 15457
gen 15458
mp 2538 4115 15459
intro 15460
dne 15461
intro 15462
intro 15463
intro 15464
gen 15465
gen 15466
gen 15467
gen 15468
gen 15469
mp 2572 15334 15470
intro 15471
imp 2370 235
all 15473
imp 2498 15474
all 15475
imp 2356 235
all 15477
ind 2498
imp 7100 1440
imp 15480 89
imp 15481 89
imp 254 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 1452
spec 2358 5 4115
spec 15491 1 15492
mp 2356 15493 4115
subst 7151 1 51 15494 7188
spec 92 51 4115
subst 235 51 1 15495 15496
intro 15497
gen 15498
mp 15478 15479 15499
= 5 11330
imp 15501 89
imp 5908 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 2463 15507
imp 865 3918
all 15509
all 15510
imp 15511 1467
imp 15512 89
imp 15513 89
imp 254 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 4064 1501
imp 15523 89
imp 15524 89
imp 254 15525
imp 15526 89
imp 15527 89
all 15528
imp 15529 89
imp 15530 89
all 15531
imp 15532 89
= 5 10199
imp 15534 89
imp 15533 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15522 15540
all 15541
spec 2411 17 4115
spec 15542 5 15543
spec 15508 1 15544
mp 2370 15545 4115
mp 2402 4115 4115
intro 15547
intro 15548
mp 2404 4115 15549
intro 15550
dne 15551
subst 13739 5 2401 15552 13778
spec 326 1 4115
spec 325 112 15554
imp 5908 235
spec 15556 1 4115
mp 2400 4115 4115
intro 15558
intro 15559
mp 2404 4115 15560
intro 15561
dne 15562
mp 2400 15557 15563
mp 235 15555 15564
mp 432 15565 4115
subst 235 2401 5 15553 15566
mp 319 4115 15567
intro 15568
gen 15569
mp 2407 15546 15570
intro 15571
dne 15572
intro 15573
gen 15574
intro 15575
gen 15576
mp 15476 15500 15577
intro 15578
gen 15579
mp 2501 15472 15580
intro 15581
+ 633 17
+ 15583 1
= 15584 135
imp 15585 89
all 15586
imp 15587 89
= 2486 15583
imp 15589 89
all 15590
imp 15591 89
s 1143
+ 15593 1
+ 635 112
= 15594 15595
imp 15596 89
all 15597
imp 15598 89
+ 15595 1
= 15600 5
imp 15601 89
all 15602
imp 15603 89
= 15594 5
imp 15605 89
all 15606
imp 15607 89
imp 15604 15608
imp 15599 15609
s 4606
+ 15611 1
= 15612 17
imp 15613 89
all 15614
imp 15615 89
= 15612 5
imp 15617 89
all 15618
imp 15619 89
imp 108 15620
imp 15616 15621
all 15622
+ 373 5
s 135
spec 125 15625 4115
spec 15623 15624 15626
spec 15610 25 15627
= 15625 15624
= 2485 1
imp 15630 15608
spec 110 15625 4115
spec 15631 15624 15632
= 1 15583
s 128
= 634 15635
spec 11 112 4115
spec 15636 5 15637
refl 15624
law 15639
subst 15634 15624 15625 15638 15640
mp 15629 15633 15641
mp 15592 15628 15642
= 15600 10329
imp 15644 89
all 15645
imp 15646 89
imp 121 15647
imp 1570 15648
+ 861 17
+ 15650 1
= 15651 547
imp 15652 89
all 15653
imp 15654 89
imp 108 15655
imp 3334 15656
all 15657
+ 1048 17
+ 15659 1
= 15660 135
imp 15661 89
all 15662
imp 15663 89
imp 108 15664
imp 8242 15665
all 15666
all 15667
spec 144 373 4115
spec 15668 17 15669
spec 15658 5 15670
spec 15649 1 15671
mp 1875 15672 4115
mp 108 15673 4115
mp 15588 15643 15674
intro 15675
intro 15676
gen 15677
gen 15678
gen 15679
gen 15680
mp 2496 15582 15681
intro 15682
+ 10986 1
= 15684 148
imp 15685 89
all 15686
imp 15687 89
= 2473 10986
imp 15689 89
all 15690
imp 15691 89
* 274 112
s 15693
+ 15694 1
= 15695 11391
imp 15696 89
all 15697
imp 15698 89
+ 11391 1
= 15700 5
imp 15701 89
all 15702
imp 15703 89
= 15695 5
imp 15705 89
all 15706
imp 15707 89
imp 15704 15708
imp 15699 15709
* 584 127
s 15711
+ 15712 1
= 15713 17
imp 15714 89
all 15715
imp 15716 89
= 15713 5
imp 15718 89
all 15719
imp 15720 89
imp 108 15721
imp 15717 15722
all 15723
s 148
spec 125 15725 4115
spec 15724 3037 15726
spec 15710 70 15727
+ 146 51
+ 15729 1
= 15730 10986
imp 15731 89
all 15732
imp 15733 89
= 2473 15729
imp 15735 89
all 15736
imp 15737 89
+ 15693 51
= 15695 15739
imp 15740 89
all 15741
imp 15742 89
+ 15739 1
= 15744 5
imp 15745 89
all 15746
imp 15747 89
imp 15748 15708
imp 15743 15749
+ 148 51
spec 15724 15751 15726
spec 15750 3037 15752
= 15725 15751
= 2472 1
imp 15755 15708
spec 110 15725 4115
spec 15756 15751 15757
+ 51 2464
= 1 15729
= 15729 1
+ 2464 51
* 17 127
+ 15763 1
+ 1 15763
= 15764 15765
spec 15 2464 4115
spec 15766 51 15767
= 15729 7356
refl 15751
law 15770
subst 15769 148 2464 11333 15771
subst 15761 15762 15759 15768 15772
subst 15760 15751 15759 15773 15771
s 2464
+ 15763 51
= 1 15776
= 15776 1
+ 2464 0
s 15779
+ 15763 0
s 15781
= 15782 193
add0 2464
law 15784
refl 15780
law 15786
subst 15783 15779 2464 15785 15787
addS 2464 0
law 15789
subst 15778 15780 15775 15788 15790
refl 15762
law 15792
subst 15777 15762 15775 15791 15793
= 2472 193
refl 15725
law 15796
subst 15795 148 2464 11333 15797
subst 15755 15775 15762 15794 15798
subst 15755 15762 15759 15768 15799
subst 15755 15759 15751 15774 15800
mp 15754 15758 15801
mp 15738 15753 15802
+ 146 17
+ 15804 1
= 15805 10986
imp 15806 89
all 15807
imp 15808 89
= 15730 15804
imp 15810 89
all 15811
imp 15812 89
+ 15693 112
= 15744 15814
imp 15815 89
all 15816
imp 15817 89
+ 15814 1
= 15819 5
imp 15820 89
all 15821
imp 15822 89
imp 15823 15748
imp 15818 15824
+ 15711 51
+ 15826 1
= 15827 17
imp 15828 89
all 15829
imp 15830 89
= 15827 5
imp 15832 89
all 15833
imp 15834 89
imp 108 15835
imp 15831 15836
all 15837
+ 148 5
spec 125 15751 4115
spec 15838 15839 15840
spec 15825 3037 15841
= 147 146
imp 15843 89
all 15844
imp 15845 89
+ 15693 1
= 15847 15693
imp 15848 89
all 15849
imp 15850 89
+ 15693 5
= 15744 15852
imp 15853 89
all 15854
imp 15855 89
imp 235 15856
imp 15851 15857
+ 15711 1
= 15859 15711
imp 15860 89
all 15861
imp 15862 89
+ 15711 17
+ 15864 1
+ 15711 5
= 15865 15866
imp 15867 89
all 15868
imp 15869 89
imp 108 15870
imp 15863 15871
all 15872
+ 11800 1
= 15874 112
imp 15875 89
all 15876
imp 15877 89
+ 11800 17
+ 15879 1
= 15880 135
imp 15881 89
all 15882
imp 15883 89
imp 108 15884
imp 15878 15885
all 15886
all 15887
spec 144 148 4115
spec 15888 148 15889
spec 15873 51 15890
spec 15858 5 15891
spec 92 148 4115
mp 15846 15892 15893
mp 319 15894 4115
mp 15813 15842 15895
= 15839 3037
= 15804 1
imp 15898 15823
spec 110 15839 4115
spec 15899 3037 15900
+ 2464 5
spec 15766 5 15767
= 15804 42
refl 15839
law 15905
subst 15904 148 2464 11333 15906
subst 15898 15902 11319 15903 15907
subst 15898 11319 3037 11354 15908
mp 15897 15901 15909
mp 15809 15896 15910
mp 15734 15803 15911
mp 15692 15728 15912
= 15700 9730
imp 15914 89
all 15915
imp 15916 89
imp 121 15917
imp 1570 15918
* 861 17
+ 15920 1
= 15921 6030
imp 15922 89
all 15923
imp 15924 89
imp 108 15925
imp 3334 15926
all 15927
+ 11518 1
= 15929 148
imp 15930 89
all 15931
imp 15932 89
imp 108 15933
imp 8242 15934
all 15935
all 15936
spec 157 373 4115
spec 15937 17 15938
spec 15928 5 15939
spec 15919 1 15940
mp 1875 15941 4115
mp 108 15942 4115
mp 15688 15913 15943
intro 15944
intro 15945
intro 15946
gen 15947
gen 15948
gen 15949
gen 15950
mp 2484 15683 15951
intro 15952
* 127 584
s 15954
+ 15955 1
= 15956 2438
imp 15957 89
all 15958
imp 15959 89
+ 2443 15954
= 17 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 15960 15966
imp 15967 89
imp 15968 89
imp 2436 15969
imp 15970 89
imp 15971 89
imp 254 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 5529 3918
all 15981
all 15982
imp 15983 5549
imp 15984 89
imp 15985 89
imp 254 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
= 737 5535
imp 15995 89
all 15996
imp 15997 89
+ 5540 112
= 17 15999
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
imp 15998 16004
imp 16005 89
imp 16006 89
imp 15983 16007
imp 16008 89
imp 16009 89
imp 254 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 104
imp 15994 16019
imp 6052 3448
imp 16021 89
imp 16022 89
imp 254 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
= 737 3434
imp 16032 89
all 16033
imp 16034 89
+ 3439 112
= 17 16036
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 16035 16041
imp 16042 89
imp 16043 89
imp 6052 16044
imp 16045 89
imp 16046 89
imp 254 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 16055 104
imp 16031 16056
all 16057
imp 1482 5675
all 16059
all 16060
imp 16061 1536
imp 16062 89
imp 16063 89
imp 254 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16061 1501
imp 16073 89
imp 16074 89
imp 254 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 104
imp 16072 16084
all 16085
all 16086
spec 2428 112 4115
spec 16087 168 16088
spec 16058 1 16089
spec 16020 2464 16090
mp 2463 16091 4115
s 13394
+ 16093 1
= 16094 5535
imp 16095 89
all 16096
imp 16097 89
+ 5540 13394
= 17 16099
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 16098 16104
imp 16105 89
imp 16106 89
imp 15983 16107
imp 16108 89
imp 16109 89
imp 254 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 5908 16118
s 11553
+ 16120 1
= 16121 874
imp 16122 89
all 16123
imp 16124 89
+ 879 11553
= 17 16126
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 16125 16131
imp 16132 89
imp 16133 89
imp 5501 16134
imp 16135 89
imp 16136 89
imp 254 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
imp 5924 16145
all 16146
spec 902 112 4115
spec 16147 17 16148
spec 16119 5 16149
mp 2423 16150 4115
mp 15980 16092 16151
intro 16152
intro 16153
gen 16154
gen 16155
gen 16156
gen 16157
mp 2471 15953 16158
intro 16159
imp 2463 104
imp 3613 16161
all 16162
all 16163
imp 2427 16164
all 16165
imp 15490 104
imp 7111 16167
all 16168
all 16169
ind 2427
spec 7204 1 7205
mp 15490 16172 4115
subst 7151 1 51 16173 7188
subst 7147 51 1 16174 7207
intro 16175
intro 16176
gen 16177
gen 16178
mp 16170 16171 16179
= 17 11330
imp 16181 89
imp 5908 16182
imp 16183 89
imp 16184 89
all 16185
imp 6079 11459
imp 16187 89
imp 16188 89
imp 254 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 15535
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16018 16202
imp 5501 1467
imp 16204 89
imp 16205 89
imp 254 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
all 16212
imp 16213 89
= 5 6043
imp 16215 89
imp 16083 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16214 16221
all 16222
spec 2411 112 4115
spec 16223 17 16224
spec 16203 5 16225
mp 3613 16226 4115
= 17 10199
imp 16228 89
imp 16197 16229
imp 16230 89
imp 16231 89
all 16232
imp 6531 16216
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16055 16238
imp 865 5675
all 16240
all 16241
imp 16242 1467
imp 16243 89
imp 16244 89
imp 254 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 1482 5745
all 16254
all 16255
imp 16256 1501
imp 16257 89
imp 16258 89
imp 254 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
= 5 9718
imp 16268 89
imp 16267 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16253 16274
all 16275
spec 2411 127 4115
spec 16276 112 16277
spec 16239 5 16278
mp 15994 16279 4115
= 6140 1
mp 16228 4115 4115
intro 16282
intro 16283
mp 16230 4115 16284
intro 16285
dne 16286
subst 4162 17 10199 16287 4164
= 6140 6043
imp 6531 7147
imp 6104 16290
imp 6146 10911
imp 16292 89
imp 16293 89
imp 254 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16302 104
imp 6157 16303
all 16304
spec 16305 5 4115
spec 16291 1 16306
= 112 275
imp 16308 89
imp 6090 16309
mp 6090 4115 4115
intro 16311
intro 16312
mp 16310 4115 16313
intro 16314
dne 16315
mp 6090 16307 16316
mp 16197 4115 4115
intro 16318
intro 16319
mp 16230 4115 16320
intro 16321
dne 16322
mp 16197 16317 16323
refl 275
law 16325
subst 16289 5 1 16324 16326
subst 16281 10199 17 16288 16327
mp 16308 4115 4115
intro 16329
intro 16330
mp 16310 4115 16331
intro 16332
dne 16333
subst 4970 275 17 16328 16334
mp 4969 4115 16335
intro 16336
gen 16337
mp 16233 16280 16338
intro 16339
dne 16340
mp 37 4115 16341
intro 16342
gen 16343
mp 16186 16227 16344
intro 16345
dne 16346
intro 16347
intro 16348
gen 16349
gen 16350
intro 16351
gen 16352
mp 16166 16180 16353
gen 16354
mp 2429 16160 16355
intro 16356
imp 16186 89
= 112 10199
imp 16359 89
imp 16197 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
s 9395
= 7 16366
imp 16367 89
all 16368
imp 16369 89
* 1 16366
+ 16371 5
= 112 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16370 16377
imp 16378 89
imp 16379 89
all 16380
= 274 266
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 264 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
all 16391
spec 410 5 4115
spec 16392 1 16393
spec 408 112 16394
= 127 6043
imp 16396 89
imp 6531 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
spec 16400 1 4115
= 127 247
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 245 16408
imp 16409 89
= 584 266
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 264 16415
imp 16416 89
= 584 3910
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 3909 16422
imp 16423 89
imp 16417 16424
imp 1079 16425
all 16426
all 16427
= 169 1084
imp 16429 89
all 16430
imp 16431 89
+ 1089 17
= 127 16433
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 16432 16438
imp 16439 89
imp 16440 89
imp 16428 16441
imp 16442 89
imp 16443 89
imp 16410 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
spec 16195 17 4115
s 7382
= 239 16451
imp 16452 89
all 16453
imp 16454 89
* 1 16451
+ 16456 51
= 112 16457
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 16455 16462
imp 16463 89
* 278 127
s 16465
= 2373 16466
imp 16467 89
all 16468
imp 16469 89
* 1 16466
+ 16471 2371
= 274 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16470 16477
imp 16478 89
imp 819 16479
imp 1482 16480
all 16481
all 16482
imp 16483 16380
imp 16484 89
imp 16485 89
imp 16464 16486
imp 16487 89
spec 16447 5 4115
mp 16464 4115 4115
= 7 456
imp 16491 89
all 16492
imp 16493 89
* 1 456
+ 16495 5
= 584 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16494 16501
imp 16502 89
* 5471 274
s 16504
= 3905 16505
imp 16506 89
all 16507
imp 16508 89
* 1 16505
+ 16510 3903
= 584 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 16509 16516
imp 16517 89
imp 16503 16518
imp 8295 16519
* 278 584
s 16521
= 4048 16522
imp 16523 89
all 16524
imp 16525 89
* 1 16522
+ 16527 4046
= 591 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16526 16533
imp 16534 89
imp 600 16535
imp 3428 16536
all 16537
spec 16538 5 4115
spec 16520 1 16539
= 2756 1048
imp 16541 89
all 16542
imp 16543 89
imp 3808 3890
imp 4806 16545
= 634 17
imp 16547 89
all 16548
imp 16549 89
imp 108 5421
imp 16550 16551
all 16552
spec 125 6 4115
spec 16553 584 16554
spec 16546 861 16555
mp 1482 16556 4115
spec 102 584 4115
mp 16544 16557 16558
mp 2433 16540 16559
mp 819 16560 4115
intro 16561
intro 16562
gen 16563
gen 16564
mp 16483 4115 16565
mp 16379 16566 4115
intro 16567
mp 16485 16490 16568
intro 16569
mp 16488 16489 16570
intro 16571
mp 16449 16450 16572
intro 16573
mp 16197 4115 16574
* 1753 17
s 16576
= 2329 16577
imp 16578 89
all 16579
imp 16580 89
* 1 16577
+ 16582 2327
= 112 16583
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 16581 16588
imp 16589 89
= 634 16577
imp 16591 89
all 16592
imp 16593 89
+ 16582 127
= 112 16595
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 16594 16600
imp 16601 89
* 5533 112
s 16603
= 1012 16604
imp 16605 89
all 16606
imp 16607 89
* 1 16604
+ 16609 274
= 127 16610
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16608 16615
imp 16616 89
= 7 16604
imp 16618 89
all 16619
imp 16620 89
+ 16609 5
= 127 16622
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16621 16627
imp 16628 89
imp 16629 4970
imp 16617 16630
* 3432 127
s 16632
= 169 16633
imp 16634 89
all 16635
imp 16636 89
* 1 16633
+ 16638 17
= 274 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16637 16644
imp 16645 89
= 7 16633
imp 16647 89
all 16648
imp 16649 89
+ 16638 5
= 274 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16650 16656
imp 16657 89
imp 16658 104
imp 16646 16659
all 16660
= 169 456
imp 16662 89
all 16663
imp 16664 89
+ 16495 17
= 584 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16665 16671
imp 16672 89
imp 16503 104
imp 16673 16674
all 16675
all 16676
= 591 534
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 532 16682
imp 16683 89
= 591 689
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 688 16689
imp 16690 89
imp 16691 104
imp 16684 16692
all 16693
all 16694
all 16695
spec 702 17 4115
spec 16696 5 16697
spec 16677 633 16698
spec 16661 112 16699
spec 16631 10199 16700
mp 16602 16701 4115
= 1012 635
imp 16703 89
all 16704
imp 16705 89
= 3330 861
imp 16707 89
all 16708
imp 16709 89
s 9397
= 7 16711
imp 16712 89
all 16713
imp 16714 89
* 1 16711
+ 16716 5
= 127 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16715 16722
imp 16723 89
= 832 16604
imp 16725 89
all 16726
imp 16727 89
+ 16609 830
= 127 16729
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 16728 16734
imp 16735 89
imp 16724 16736
imp 16710 16737
imp 2433 16480
all 16739
spec 16740 127 4115
spec 16738 1 16741
spec 92 633 4115
mp 16706 16742 16743
mp 16379 16744 4115
mp 16590 16702 16745
mp 16359 16575 16746
intro 16747
mp 16362 16403 16748
intro 16749
mp 16402 4115 16750
intro 16751
gen 16752
mp 16381 16395 16753
intro 16754
dne 16755
intro 16756
mp 1466 4115 4115
intro 16758
intro 16759
mp 2360 4115 16760
intro 16761
dne 16762
mp 1466 16757 16763
intro 16764
mp 868 4115 4115
intro 16766
intro 16767
mp 2360 4115 16768
intro 16769
dne 16770
mp 868 16765 16771
intro 16772
mp 2361 4115 4115
intro 16774
intro 16775
mp 2363 4115 16776
intro 16777
dne 16778
mp 2361 16773 16779
intro 16780
mp 254 4115 4115
intro 16782
intro 16783
mp 2363 4115 16784
intro 16785
dne 16786
mp 254 16781 16787
intro 16788
mp 2364 16789 4115
mp 16365 4115 16790
intro 16791
gen 16792
mp 2366 4115 16793
intro 16794
dne 16795
mp 16358 4115 16796
intro 16797
gen 16798
mp 2369 4115 16799
intro 16800
dne 16801
intro 16802
gen 16803
gen 16804
gen 16805
mp 2412 16357 16806
intro 16807
= 17 51
= 634 16451
imp 16810 89
all 16811
imp 16812 89
+ 16456 127
= 112 16814
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 16813 16819
imp 16820 89
= 7 16451
imp 16822 89
all 16823
imp 16824 89
+ 16456 5
= 112 16826
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16825 16831
imp 16832 89
imp 16833 7355
imp 16821 16834
s 10345
= 169 16836
imp 16837 89
all 16838
imp 16839 89
* 1 16836
+ 16841 17
= 127 16842
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
imp 16840 16847
imp 16848 89
= 7 16836
imp 16850 89
all 16851
imp 16852 89
+ 16841 5
= 127 16854
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16853 16859
imp 16860 89
imp 16861 104
imp 16849 16862
all 16863
= 584 534
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 532 16869
imp 16870 89
= 584 689
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 688 16876
imp 16877 89
imp 16878 104
imp 16871 16879
all 16880
all 16881
all 16882
spec 702 5 4115
spec 16883 1 16884
spec 700 0 16885
spec 16864 17 16886
spec 16835 51 16887
mp 1439 16888 4115
mp 254 16889 4115
intro 16890
mp 1439 4115 4115
intro 16892
intro 16893
mp 2346 4115 16894
intro 16895
dne 16896
mp 1439 16891 16897
intro 16898
mp 2345 4115 4115
intro 16900
intro 16901
mp 2346 4115 16902
intro 16903
dne 16904
mp 2345 16899 16905
intro 16906
mp 2347 4115 4115
intro 16908
intro 16909
mp 2349 4115 16910
intro 16911
dne 16912
mp 2347 16907 16913
intro 16914
mp 2349 4115 16784
intro 16916
dne 16917
mp 254 16915 16918
intro 16919
mp 2350 16920 4115
mp 16809 4115 16921
intro 16922
gen 16923
mp 2352 4115 16924
intro 16925
dne 16926
mp 13899 4115 16927
intro 16928
gen 16929
mp 2355 4115 16930
intro 16931
dne 16932
intro 16933
gen 16934
gen 16935
mp 2359 16808 16936
intro 16937
spec 988 1 4115
imp 3575 89
all 16940
imp 16941 89
imp 2727 89
all 16943
imp 4874 2192
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
all 16950
imp 16951 89
spec 2201 17 4115
spec 16952 5 16953
imp 2816 2310
imp 16955 89
imp 16956 89
imp 1204 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
= 421 59
imp 16969 89
imp 2888 16970
imp 16971 89
imp 16972 89
imp 1075 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
spec 16966 59 4115
= 1012 1084
imp 16983 89
all 16984
imp 16985 89
+ 1089 274
= 17 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16986 16992
imp 16993 89
imp 16994 89
imp 1082 16995
imp 16996 89
imp 16997 89
imp 254 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
= 69 70
imp 17007 89
imp 2308 17008
imp 17009 89
imp 17010 89
imp 17006 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
spec 16979 5 4115
= 59 59
imp 17018 89
imp 2727 17019
imp 17020 89
imp 17021 89
imp 1547 17022
imp 17023 89
spec 17014 1 4115
mp 1547 4115 4115
mp 2727 4115 4115
mp 17018 17027 11479
intro 17028
mp 17021 17026 17029
intro 17030
mp 17024 17025 17031
intro 17032
mp 17016 17017 17033
intro 17034
mp 16981 16982 17035
intro 17036
mp 16968 4115 17037
intro 17038
gen 17039
mp 16944 16954 17040
intro 17041
dne 17042
mp 16942 4115 17043
intro 17044
gen 17045
mp 987 16939 17046
intro 17047
dne 17048
gen 17049
gen 17050
mp 2326 16938 17051
intro 17052
imp 2158 89
all 17054
imp 17055 89
= 231 18
imp 17056 17057
+ 2157 1
= 17059 51
imp 17060 89
all 17061
imp 17062 89
imp 17063 191
imp 17064 89
imp 17058 17065
imp 17066 89
imp 17067 89
all 17068
= 25 1002
imp 17070 89
all 17071
imp 17072 89
= 8 2157
imp 17073 17074
= 2160 17
imp 17076 89
all 17077
imp 17078 89
imp 17079 191
imp 17080 89
imp 17075 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
spec 998 8 4115
spec 17086 51 17087
imp 16944 89
imp 812 191
= 1881 274
imp 1040 1958
imp 17092 89
imp 17093 89
imp 17091 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 117 17108
imp 17109 89
imp 17090 17110
imp 17111 89
imp 17112 89
all 17113
spec 2151 1 4115
spec 2150 5 17115
imp 2308 89
all 17117
imp 17118 89
spec 17117 1 4115
= 7374 2157
imp 2156 17121
imp 2164 1571
imp 17123 89
imp 17122 17124
imp 17125 89
imp 17126 17113
imp 17127 89
spec 2725 5 4115
mp 17126 4115 4115
mp 17112 17130 4115
intro 17131
mp 17128 17129 17132
intro 17133
mp 2727 17120 17134
intro 17135
mp 17119 4115 17136
intro 17137
gen 17138
mp 17114 17116 17139
intro 17140
dne 17141
mp 17089 4115 17142
intro 17143
gen 17144
mp 17069 17088 17145
intro 17146
dne 17147
gen 17148
gen 17149
mp 2202 17053 17150
intro 17151
+ 5471 1
= 17153 17
imp 17154 89
all 17155
imp 17156 89
imp 17157 191
= 25 373
imp 17159 89
all 17160
imp 17161 89
= 1143 861
= 1012 2033
imp 17164 89
all 17165
imp 17166 89
+ 2038 274
= 17 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 17167 17173
imp 17174 89
imp 17175 89
imp 2030 17176
imp 17177 89
imp 17178 89
imp 254 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 1845
imp 17188 89
imp 17189 89
imp 17163 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17162 17204
imp 17205 89
imp 17158 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
all 17211
imp 2151 17212
all 17213
imp 319 191
= 25 0
imp 17216 89
all 17217
imp 17218 89
= 1143 0
= 1012 241
imp 17221 89
all 17222
imp 17223 89
+ 246 274
= 17 17225
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
imp 17224 17230
imp 17231 89
imp 17232 89
imp 927 17233
imp 17234 89
imp 17235 89
imp 254 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 1845
imp 17245 89
imp 17246 89
imp 17220 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17219 17261
imp 17262 89
imp 17215 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
all 17268
ind 2151
imp 235 1000
imp 216 89
all 17272
imp 17273 89
imp 17244 1118
imp 17275 89
imp 17276 89
imp 8082 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17274 17291
imp 17292 89
imp 17271 17293
imp 17294 89
spec 17266 0 4115
imp 235 17295
spec 1141 0 4115
spec 17297 1 17298
spec 4129 1 4130
spec 97 1 4115
mp 97 17300 17301
subst 191 0 1 4115 4246
mp 191 4115 17303
intro 17304
mp 4127 17302 17305
mp 235 17299 17306
mp 17295 17296 17307
intro 17308
mp 17268 4115 17309
intro 17310
imp 235 1341
imp 17244 1990
imp 17313 89
imp 17314 89
imp 8082 17315
imp 17316 89
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17274 17329
imp 17330 89
imp 17312 17331
imp 17332 89
spec 17266 51 4115
subst 7151 1 0 4115 7188
spec 1422 0 4115
subst 17333 0 1 17335 17336
mp 17333 17334 17337
intro 17338
mp 17268 4115 17339
intro 17340
mp 192 17311 17341
intro 17342
dne 17343
gen 17344
mp 17269 17270 17345
spec 198 1 4115
mp 192 17347 4115
= 2083 112
imp 17349 89
all 17350
imp 17351 89
imp 17352 191
= 113 633
imp 17354 89
all 17355
imp 17356 89
= 1881 1048
imp 2117 1958
imp 17359 89
imp 17360 89
imp 17358 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17357 17375
imp 17376 89
imp 17353 17377
imp 17378 89
imp 17379 89
all 17380
imp 17381 89
imp 16550 191
= 1143 591
imp 1906 1845
imp 17385 89
imp 17386 89
imp 17384 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 13884 17401
imp 17402 89
imp 17383 17403
imp 17404 89
imp 17405 89
all 17406
= 1012 17
imp 17408 89
all 17409
imp 17410 89
imp 17411 191
= 1143 762
imp 1613 1845
imp 17414 89
imp 17415 89
imp 17413 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
all 17428
imp 17429 89
imp 9208 17430
imp 17431 89
imp 17412 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
spec 17437 1 4115
= 1754 127
imp 17439 89
all 17440
imp 17441 89
imp 17442 191
= 128 635
imp 17444 89
all 17445
imp 17446 89
= 1577 1013
imp 1795 2543
imp 17449 89
imp 17450 89
imp 17448 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17447 17465
imp 17466 89
imp 17443 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
= 1012 373
imp 17473 89
all 17474
imp 17475 89
imp 17476 191
= 2022 762
imp 1613 2061
imp 17479 89
imp 17480 89
imp 17478 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 2905 17495
imp 17496 89
imp 17477 17497
imp 17498 89
imp 17499 89
all 17500
imp 13768 89
all 17502
imp 17503 89
spec 17504 6 4115
= 11088 274
imp 17506 89
all 17507
imp 17508 89
imp 17509 191
= 2248 861
imp 17511 89
all 17512
imp 17513 89
= 2253 1153
imp 11122 2914
imp 17516 89
imp 17517 89
imp 17515 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17514 17532
imp 17533 89
imp 17510 17534
imp 17535 89
imp 17536 89
all 17537
imp 17538 89
imp 17442 216
imp 1648 1802
imp 17541 89
imp 17542 89
imp 1795 17543
imp 17544 89
imp 17545 89
imp 17448 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17447 17560
imp 17561 89
imp 17540 17562
imp 17563 89
spec 17537 8 4115
= 11088 5
imp 17566 89
all 17567
imp 17568 89
= 18 0
imp 17569 17570
= 8 861
imp 17572 89
all 17573
imp 17574 89
= 1002 1153
* 59 2227
= 17577 17
imp 17578 89
imp 1109 17579
imp 17580 89
imp 17581 89
imp 1075 17582
imp 17583 89
imp 17584 89
imp 11122 17585
imp 17586 89
imp 17587 89
imp 17576 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17575 17602
imp 17603 89
imp 17571 17604
imp 17605 89
subst 9413 112 168 4115 9680
= 1012 112
imp 17608 89
all 17609
imp 17610 89
imp 17611 1571
= 113 274
imp 17613 89
all 17614
imp 17615 89
= 1881 762
imp 1613 1933
imp 17618 89
imp 17619 89
imp 17617 17620
imp 17621 89
imp 17622 89
all 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 17616 17634
imp 17635 89
imp 17612 17636
imp 17637 89
imp 15286 2655
imp 3364 2666
imp 17640 89
imp 17641 89
imp 15292 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 15291 17656
imp 17657 89
imp 17639 17658
imp 17659 89
= 3330 633
imp 17661 89
all 17662
imp 17663 89
imp 17664 191
= 1688 795
imp 3364 1731
imp 17667 89
imp 17668 89
imp 17666 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 14070 17683
imp 17684 89
imp 17665 17685
imp 17686 89
= 11088 633
imp 17688 89
all 17689
imp 17690 89
imp 17691 17216
= 634 861
imp 17693 89
all 17694
imp 17695 89
= 1688 1153
* 59 4606
= 17698 17
imp 17699 89
imp 1109 17700
imp 17701 89
imp 17702 89
imp 1724 17703
imp 17704 89
imp 17705 89
imp 11122 17706
imp 17707 89
imp 17708 89
imp 17697 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17696 17723
imp 17724 89
imp 17692 17725
imp 17726 89
imp 17687 17727
imp 17660 17728
= 1207 274
imp 17730 89
all 17731
imp 17732 89
imp 17733 1571
= 2248 591
imp 17735 89
all 17736
imp 17737 89
= 2253 1004
imp 1257 2281
imp 17740 89
imp 17741 89
imp 17739 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17738 17756
imp 17757 89
imp 17734 17758
imp 17759 89
= 1207 635
imp 17761 89
all 17762
imp 17763 89
imp 17764 191
= 5585 1004
imp 1257 8597
imp 17767 89
imp 17768 89
imp 17766 17769
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 14124 17783
imp 17784 89
imp 17765 17785
imp 17786 89
= 11176 635
imp 17788 89
all 17789
imp 17790 89
imp 17791 216
= 1012 1048
imp 17793 89
all 17794
imp 17795 89
= 5585 1621
imp 5610 1802
imp 17798 89
imp 17799 89
imp 11206 17800
imp 17801 89
imp 17802 89
imp 17797 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17796 17817
imp 17818 89
imp 17792 17819
imp 17820 89
imp 17787 17821
imp 17760 17822
all 17823
imp 8300 1571
= 1881 1145
imp 4316 1933
imp 17827 89
imp 17828 89
imp 17826 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 4480 17843
imp 17844 89
imp 17825 17845
imp 17846 89
= 4282 373
imp 17848 89
all 17849
imp 17850 89
imp 17851 191
= 2022 1145
imp 4316 2061
imp 17854 89
imp 17855 89
imp 17853 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 4806 17870
imp 17871 89
imp 17852 17872
imp 17873 89
+ 6112 1
= 17875 373
imp 17876 89
all 17877
imp 17878 89
imp 17879 216
= 2022 1586
imp 12408 2120
imp 17882 89
imp 17883 89
imp 17881 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 8295 17898
imp 17899 89
imp 17880 17900
imp 17901 89
imp 17874 17902
imp 17847 17903
all 17904
all 17905
spec 2146 127 4115
spec 17906 17 17907
spec 17824 5 17908
spec 17729 1 17909
mp 17638 17910 4115
mp 17499 17911 4115
subst 17606 168 112 17607 17912
mp 17564 17565 17913
intro 17914
mp 17539 4115 17915
intro 17916
gen 17917
mp 17501 17505 17918
intro 17919
dne 17920
mp 17472 4115 17921
intro 17922
gen 17923
mp 17407 17438 17924
intro 17925
dne 17926
mp 17382 4115 17927
intro 17928
gen 17929
mp 196 17348 17930
intro 17931
dne 17932
mp 17211 4115 17933
intro 17934
+ 278 1
= 17936 5
imp 17937 89
all 17938
imp 17939 89
imp 17940 1341
= 8 168
imp 17942 89
all 17943
imp 17944 89
= 1002 635
= 1012 6114
imp 17947 89
all 17948
imp 17949 89
+ 6119 274
= 17 17951
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 17950 17956
imp 17957 89
imp 17958 89
imp 8089 17959
imp 17960 89
imp 17961 89
imp 254 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 17970 1990
imp 17971 89
imp 17972 89
imp 17946 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17945 17987
imp 17988 89
imp 17941 17989
imp 17990 89
spec 17209 51 4115
= 17153 5
imp 17993 89
all 17994
imp 17995 89
imp 17996 1341
= 8 373
imp 17998 89
all 17999
imp 18000 89
= 1002 861
imp 17187 1990
imp 18003 89
imp 18004 89
imp 18002 18005
imp 18006 89
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 18001 18019
imp 18020 89
imp 17997 18021
imp 18022 89
spec 1422 6 4115
subst 18023 0 1 17335 18024
mp 17991 17992 18025
intro 18026
mp 17211 4115 18027
intro 18028
mp 192 17935 18029
intro 18030
dne 18031
gen 18032
intro 18033
gen 18034
mp 17214 17346 18035
mp 2152 17152 18036
intro 18037
imp 4969 89
= 17 112
imp 18040 89
imp 7355 89
imp 18042 5421
imp 707 18043
spec 210 17 4115
spec 18044 112 18045
mp 1880 18046 11375
subst 4162 17 112 4115 4164
mp 4969 4115 18048
intro 18049
mp 18041 18047 18050
imp 1758 17570
imp 1724 17582
imp 18053 89
imp 18054 89
imp 1795 18055
imp 18056 89
imp 18057 89
imp 1760 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 639 18072
imp 18073 89
imp 18052 18074
imp 18075 89
imp 1682 1571
imp 1613 5425
imp 18078 89
imp 18079 89
imp 1689 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
all 18092
imp 18093 89
imp 1687 18094
imp 18095 89
imp 18077 18096
imp 18097 89
+ 633 5
= 18099 274
imp 3334 4277
imp 3364 14706
imp 18102 89
imp 18103 89
imp 3340 18104
imp 18105 89
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 3339 18118
imp 18119 89
imp 18101 18120
imp 18121 89
= 3330 635
imp 18123 89
all 18124
imp 18125 89
imp 18126 191
= 1012 584
imp 18128 89
all 18129
imp 18130 89
= 5585 795
imp 3364 8597
imp 18133 89
imp 18134 89
imp 18132 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
imp 18131 18149
imp 18150 89
imp 18127 18151
imp 18152 89
= 113 0
imp 11092 18154
* 59 12719
= 18156 17
imp 18157 89
imp 1109 18158
imp 18159 89
imp 18160 89
imp 5610 18161
imp 18162 89
imp 18163 89
imp 11122 18164
imp 18165 89
imp 18166 89
imp 11098 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 11097 18181
imp 18182 89
imp 18155 18183
imp 18184 89
imp 18153 18185
imp 18122 18186
imp 18100 18187
+ 635 17
= 18189 584
= 1207 861
imp 18191 89
all 18192
imp 18193 89
imp 18194 191
= 3330 591
imp 18196 89
all 18197
imp 18198 89
= 3486 1004
imp 1257 8693
imp 18201 89
imp 18202 89
imp 18200 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18199 18217
imp 18218 89
imp 18195 18219
imp 18220 89
= 11176 861
imp 18222 89
all 18223
imp 18224 89
imp 18225 216
= 3330 1048
imp 18227 89
all 18228
imp 18229 89
= 3486 1621
imp 3523 1802
imp 18232 89
imp 18233 89
imp 11206 18234
imp 18235 89
imp 18236 89
imp 18231 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 18248 89
all 18249
imp 18250 89
imp 18230 18251
imp 18252 89
imp 18226 18253
imp 18254 89
imp 18221 18255
imp 9435 18256
imp 18190 18257
all 18258
= 15650 591
= 4282 1048
imp 18261 89
all 18262
imp 18263 89
imp 18264 191
= 1207 762
imp 18266 89
all 18267
imp 18268 89
= 8132 1145
imp 4316 8246
imp 18271 89
imp 18272 89
imp 18270 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18269 18287
imp 18288 89
imp 18265 18289
imp 18290 89
= 17875 1048
imp 18292 89
all 18293
imp 18294 89
imp 18295 216
= 1207 1013
imp 18297 89
all 18298
imp 18299 89
= 8132 1586
imp 8168 1802
imp 18302 89
imp 18303 89
imp 12408 18304
imp 18305 89
imp 18306 89
imp 18301 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 18300 18321
imp 18322 89
imp 18296 18323
imp 18324 89
imp 18291 18325
imp 15381 18326
imp 18260 18327
all 18328
all 18329
= 1565 762
= 4370 127
imp 18332 89
all 18333
imp 18334 89
imp 18335 1571
= 128 795
imp 18337 89
all 18338
imp 18339 89
= 1577 1266
imp 4404 1657
imp 18342 89
imp 18343 89
imp 18341 18344
imp 18345 89
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
all 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18340 18358
imp 18359 89
imp 18336 18360
imp 18361 89
= 4370 633
imp 18363 89
all 18364
imp 18365 89
imp 18366 191
= 634 795
imp 18368 89
all 18369
imp 18370 89
= 1688 1266
imp 4404 1731
imp 18373 89
imp 18374 89
imp 18372 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18371 18389
imp 18390 89
imp 18367 18391
imp 18392 89
= 11997 633
imp 18394 89
all 18395
imp 18396 89
imp 18397 216
= 634 1153
imp 18399 89
all 18400
imp 18401 89
= 1688 1267
imp 12032 1805
imp 18404 89
imp 18405 89
imp 18403 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18402 18420
imp 18421 89
imp 18398 18422
imp 18423 89
imp 18393 18424
imp 18362 18425
imp 18331 18426
all 18427
all 18428
all 18429
spec 1833 127 4115
spec 18430 112 18431
spec 18330 1 18432
spec 18259 17 18433
spec 18188 5 18434
mp 2018 18435 4115
mp 11039 18436 4115
mp 18098 18437 4115
mp 18076 4115 18438
intro 18439
gen 18440
mp 2020 18051 18441
intro 18442
dne 18443
mp 2141 4115 18444
intro 18445
= 1 18
= 13 51
= 737 112
imp 18449 89
all 18450
imp 18451 89
imp 18452 1341
= 113 112
imp 18454 89
all 18455
imp 18456 89
= 1881 584
imp 1930 1398
imp 18459 89
imp 18460 89
imp 1180 18461
imp 18462 89
imp 18463 89
imp 18458 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18457 18478
imp 18479 89
imp 18453 18480
imp 18481 89
imp 18452 1571
imp 1180 1933
imp 18484 89
imp 18485 89
imp 18458 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18457 18500
imp 18501 89
imp 18483 18502
imp 18503 89
= 634 127
imp 18505 89
all 18506
imp 18507 89
imp 18508 2655
imp 4161 89
all 18510
imp 18511 89
= 1577 591
imp 1906 2666
imp 18514 89
imp 18515 89
imp 18513 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18512 18530
imp 18531 89
imp 18509 18532
imp 18533 89
imp 18508 191
imp 1906 2543
imp 18536 89
imp 18537 89
imp 18513 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18512 18552
imp 18553 89
imp 18535 18554
imp 18555 89
imp 18556 7147
imp 18534 18557
imp 4137 1571
= 2248 274
imp 18560 89
all 18561
imp 18562 89
= 2253 762
imp 1613 2281
imp 18565 89
imp 18566 89
imp 18564 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18563 18581
imp 18582 89
imp 18559 18583
imp 18584 89
imp 4137 191
imp 1613 2914
imp 18587 89
imp 18588 89
imp 18564 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18563 18603
imp 18604 89
imp 18586 18605
imp 18606 89
imp 18607 104
imp 18585 18608
all 18609
imp 8813 1571
= 113 584
imp 18612 89
all 18613
imp 18614 89
= 1881 795
imp 3364 1933
imp 18617 89
imp 18618 89
imp 18616 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18615 18633
imp 18634 89
imp 18611 18635
imp 18636 89
imp 8813 191
imp 3364 1958
imp 18639 89
imp 18640 89
imp 18616 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 18615 18655
imp 18656 89
imp 18638 18657
imp 18658 89
imp 18659 104
imp 18637 18660
all 18661
all 18662
spec 1984 17 4115
spec 18663 17 18664
spec 18610 5 18665
spec 18558 51 18666
subst 2687 112 17 4115 4115
mp 18504 18667 18668
spec 2011 17 4115
mp 18482 18669 18670
subst 13739 5 51 18671 13778
= 231 51
imp 1752 191
imp 1682 18674
spec 13771 168 13772
spec 18675 1 18676
subst 9413 112 17 4115 9680
spec 92 168 4115
subst 5416 17 112 18678 18679
mp 2016 18677 18680
mp 2082 18681 4115
subst 7151 1 0 18682 7188
add0 51
law 18684
subst 18673 0 1 18683 18685
subst 18448 51 5 18672 18686
refl 8
law 18688
subst 18447 8 51 18687 18689
imp 5416 1341
imp 1724 1398
imp 18692 89
imp 18693 89
imp 1368 18694
imp 18695 89
imp 18696 89
imp 5422 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 5421 18711
imp 18712 89
imp 18691 18713
imp 18714 89
= 373 193
subst 18716 17 112 18678 11274
spec 2011 168 4115
subst 18715 168 373 18717 18718
subst 11061 51 8 18690 18719
mp 2141 4115 18720
intro 18721
mp 18039 18446 18722
intro 18723
dne 18724
mp 2141 4115 18725
intro 18726
= 13 0
= 2 0
= 113 373
imp 18730 89
all 18731
imp 18732 89
imp 707 5584
imp 1570 18734
spec 6029 17 6032
spec 18735 168 18736
mp 1875 18737 4115
spec 102 17 4115
mp 18733 18738 18739
mp 2016 18677 18740
mp 2082 18741 4115
subst 7151 1 0 18742 7188
add0 0
law 18744
subst 18729 0 1 18743 18745
subst 18728 0 5 13779 18746
subst 18447 8 0 18747 18689
imp 11241 1000
imp 1795 1118
imp 18750 89
imp 18751 89
imp 11247 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 11246 18766
imp 18767 89
imp 18749 18768
imp 18769 89
imp 11241 18770
spec 1141 373 4115
spec 18771 168 18772
mp 2087 18773 13828
subst 11061 0 8 18748 18774
mp 2141 4115 18775
intro 18776
mp 11370 18727 18777
intro 18778
dne 18779
intro 18780
intro 18781
gen 18782
gen 18783
gen 18784
gen 18785
mp 2147 18038 18786
intro 18787
= 169 17
imp 18789 89
all 18790
imp 18791 89
imp 18792 1341
= 25 17
imp 18794 89
all 18795
imp 18796 89
= 1143 274
imp 1204 1398
imp 18799 89
imp 18800 89
imp 1040 18801
imp 18802 89
imp 18803 89
imp 18798 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18797 18818
imp 18819 89
imp 18793 18820
imp 18821 89
* 52 51
= 18823 1
= 7414 5
= 8982 17
= 1393 5
imp 18827 18482
imp 1451 18828
imp 1547 18829
imp 1547 18830
imp 18826 18831
= 8056 112
imp 18508 1341
imp 1648 1398
imp 18835 89
imp 18836 89
imp 1906 18837
imp 18838 89
imp 18839 89
imp 18513 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18512 18854
imp 18855 89
imp 18834 18856
imp 18857 89
imp 1394 18858
imp 1451 18859
imp 2226 18860
imp 17006 18861
imp 18833 18862
all 18863
= 2958 127
imp 4137 1341
imp 2278 1398
imp 18867 89
imp 18868 89
imp 1613 18869
imp 18870 89
imp 18871 89
imp 18564 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
imp 18563 18886
imp 18887 89
imp 18866 18888
imp 18889 89
imp 1394 18890
imp 1451 18891
imp 1075 18892
imp 1368 18893
imp 18865 18894
all 18895
all 18896
= 3330 584
imp 18898 89
all 18899
imp 18900 89
imp 18901 1341
= 1219 795
imp 1294 1398
imp 18904 89
imp 18905 89
imp 3364 18906
imp 18907 89
imp 18908 89
imp 18903 18909
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
imp 6459 18923
imp 18924 89
imp 18902 18925
imp 18926 89
imp 1394 18927
imp 1109 18928
imp 1204 18929
imp 1040 18930
imp 18798 18931
all 18932
all 18933
all 18934
= 1207 591
imp 18936 89
all 18937
imp 18938 89
imp 18939 1212
= 2756 591
imp 18941 89
all 18942
imp 18943 89
= 2761 1004
imp 2786 1300
imp 18946 89
imp 18947 89
imp 1257 18948
imp 18949 89
imp 18950 89
imp 18945 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
all 18957
imp 18958 89
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
imp 18944 18965
imp 18966 89
imp 18940 18967
imp 18968 89
imp 1206 18969
imp 1109 18970
imp 1930 18971
imp 1180 18972
imp 18458 18973
all 18974
all 18975
all 18976
all 18977
imp 15244 1212
imp 4316 1303
imp 18980 89
imp 18981 89
imp 15250 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 15249 18996
imp 18997 89
imp 18979 18998
imp 18999 89
imp 1206 19000
imp 1109 19001
imp 1204 19002
imp 1906 19003
imp 17384 19004
all 19005
all 19006
all 19007
all 19008
all 19009
spec 1335 5 4115
spec 19010 5 19011
spec 18978 51 19012
spec 18935 0 19013
spec 18897 1 19014
spec 18864 1 19015
spec 18832 51 19016
add0 5
law 19018
mp 18825 19017 19019
mp 952 19020 4115
mp 952 19021 4115
mp 938 19022 4115
* 9769 51
= 19024 1
= 19024 52
refl 18823
law 19027
subst 19026 52 1 10207 19028
subst 19025 52 1 10207 19029
mp 18824 19023 19030
mp 18822 4115 19031
intro 19032
gen 19033
mp 987 16939 19034
intro 19035
dne 19036
gen 19037
mp 2012 18788 19038
intro 19039
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 19044 19045
* 591 193
= 19047 19044
= 591 584
imp 19048 19049
* 762 193
= 19051 221
= 762 5
imp 19052 19053
all 19054
spec 229 584 4115
spec 19055 274 19056
spec 19050 1 19057
= 9821 6042
* 591 421
= 19060 1
* 274 69
* 69 274
* 421 584
= 19064 1
* 584 421
= 1 19066
= 19066 1
= 19066 6042
refl 19062
law 19070
subst 19069 69 7383 9722 19071
subst 19068 11538 11524 11695 19072
subst 19067 19062 11524 19073 19071
= 19064 6043
refl 19063
law 19076
subst 19075 69 7383 9722 19077
subst 19065 11783 11524 11829 19078
subst 19065 11524 19062 19074 19079
= 1 19064
imp 4374 12002
imp 3845 12038
imp 19083 89
imp 19084 89
imp 4404 19085
imp 19086 89
imp 19087 89
imp 4380 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 4379 19102
imp 19103 89
imp 19082 19104
imp 19105 89
imp 5002 12068
imp 3995 12104
imp 19108 89
imp 19109 89
imp 4542 19110
imp 19111 89
imp 19112 89
imp 5008 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
all 19125
imp 19126 89
imp 5007 19127
imp 19128 89
imp 19107 19129
imp 19130 89
* 328 584
= 19132 127
imp 11387 19133
imp 12827 19134
imp 13020 19135
imp 12996 19136
imp 19131 19137
imp 5054 12171
imp 5122 12218
imp 19140 89
imp 19141 89
imp 5098 19142
imp 19143 89
imp 19144 89
imp 5062 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 5060 19159
imp 19160 89
imp 19139 19161
imp 19162 89
= 12272 274
imp 10922 19164
imp 1294 19165
imp 13077 19166
imp 13053 19167
imp 19163 19168
all 19169
imp 9482 12285
imp 9514 12358
imp 19172 89
imp 19173 89
imp 5209 19174
imp 19175 89
imp 19176 89
imp 9490 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 9488 19191
imp 19192 89
imp 19171 19193
imp 19194 89
imp 2786 12409
imp 4316 19196
imp 13111 19197
imp 19195 19198
all 19199
all 19200
imp 13122 12421
imp 13155 12494
imp 19203 89
imp 19204 89
imp 9601 19205
imp 19206 89
imp 19207 89
imp 13131 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 13129 19222
imp 19223 89
imp 19202 19224
imp 19225 89
imp 3845 12519
imp 4404 19227
imp 4380 19228
imp 19226 19229
all 19230
all 19231
all 19232
spec 13296 274 13373
spec 19233 127 19234
spec 19201 112 19235
spec 19170 17 19236
spec 19138 5 19237
mp 19106 19238 4115
mp 12945 19239 4115
mp 12827 19240 4115
mp 1906 19241 4115
mp 1075 19242 4115
subst 19081 19063 112 19243 19077
subst 4970 19063 19062 19080 19244
subst 13506 112 19062 19245 13383
subst 9726 9716 9684 13507 9724
= 19060 9821
* 584 69
refl 19249
law 19250
subst 19248 69 7383 9722 19251
subst 19061 9808 9684 9858 19252
subst 19061 9684 9716 19247 19253
subst 19061 9716 19062 19246 19254
subst 19059 69 193 4115 19255
mp 19046 19058 19256
mp 19043 4115 19257
intro 19258
gen 19259
mp 11402 11483 19260
intro 19261
dne 19262
mp 19042 4115 19263
intro 19264
gen 19265
mp 4933 4934 19266
intro 19267
dne 19268
mp 19041 4115 19269
intro 19270
gen 19271
mp 11389 11390 19272
intro 19273
dne 19274
mp 4969 4115 19275
intro 19276
gen 19277
mp 11389 11390 19278
intro 19279
dne 19280
mp 37 4115 19281
intro 19282
gen 19283
mp 1879 11375 19284
intro 19285
dne 19286
mp 104 4115 19287
intro 19288
spec 13741 1 13773
mp 1875 19290 4115
mp 1979 19291 4115
subst 7151 1 0 19292 7188
subst 7147 0 1 19293 13776
mp 104 4115 19294
intro 19295
mp 11370 19289 19296
intro 19297
dne 19298
intro 19299
intro 19300
gen 19301
gen 19302
gen 19303
gen 19304
mp 1985 19040 19305
intro 19306
mp 1842 4115 4115
intro 19308
intro 19309
mp 1865 4115 19310
intro 19311
dne 19312
mp 1841 19313 4115
intro 19314
intro 19315
gen 19316
gen 19317
gen 19318
mp 1871 19307 19319
intro 19320
imp 1478 235
all 19322
imp 1836 19323
all 19324
imp 1451 235
all 19326
ind 1836
spec 1453 1 4115
mp 1451 19329 4115
subst 7151 1 51 19330 7188
spec 314 0 4115
subst 235 51 1 19331 19332
intro 19333
gen 19334
mp 19327 19328 19335
imp 5384 2452
imp 19337 89
imp 19338 89
imp 254 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
= 5 378
imp 19348 89
imp 1109 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19347 19354
spec 1522 5 4115
spec 19355 1 19356
mp 1478 19357 4115
subst 13739 5 1513 4115 13778
= 231 373
imp 19360 89
all 19361
imp 19362 89
= 231 633
imp 19364 89
all 19365
imp 19366 89
= 231 640
imp 19368 89
all 19369
imp 19370 89
imp 235 19371
imp 19367 19372
spec 326 168 4115
spec 19373 1 19374
mp 19363 19375 8780
imp 1109 235
spec 19377 1 4115
mp 1512 19378 4115
mp 235 19376 19379
subst 235 1513 5 19359 19380
intro 19381
mp 1514 4115 4115
intro 19383
intro 19384
mp 1516 4115 19385
intro 19386
dne 19387
mp 1514 19382 19388
intro 19389
mp 1512 4115 4115
intro 19391
intro 19392
mp 1516 4115 19393
intro 19394
dne 19395
mp 1512 19390 19396
intro 19397
mp 1517 19398 4115
mp 319 4115 19399
intro 19400
gen 19401
mp 1519 19358 19402
intro 19403
dne 19404
intro 19405
gen 19406
intro 19407
gen 19408
mp 19325 19336 19409
mp 1837 19321 19410
intro 19411
imp 11092 17570
imp 5610 17582
imp 19414 89
imp 19415 89
imp 11122 19416
imp 19417 89
imp 19418 89
imp 11098 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 11097 19433
imp 19434 89
imp 19413 19435
imp 19436 89
imp 18225 7346
* 59 2739
= 19439 17
imp 19440 89
imp 1109 19441
imp 19442 89
imp 19443 89
imp 3523 19444
imp 19445 89
imp 19446 89
imp 11206 19447
imp 19448 89
imp 19449 89
imp 18231 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 18230 19464
imp 19465 89
imp 19438 19466
imp 19467 89
imp 18295 8082
* 59 2734
= 19470 17
imp 19471 89
imp 1109 19472
imp 19473 89
imp 19474 89
imp 8168 19475
imp 19476 89
imp 19477 89
imp 12408 19478
imp 19479 89
imp 19480 89
imp 18301 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 18300 19495
imp 19496 89
imp 19469 19497
imp 19498 89
* 635 1
* 1083 19500
* 19501 1002
= 19502 11518
s 11515
+ 19504 1
= 19505 6114
imp 19506 89
all 19507
imp 19508 89
+ 6119 11515
= 17 19510
imp 19511 89
all 19512
imp 19513 89
imp 19514 89
imp 19509 19515
imp 19516 89
imp 19517 89
imp 8089 19518
imp 19519 89
imp 19520 89
imp 254 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
s 11516
+ 19530 1
= 19531 2033
imp 19532 89
all 19533
imp 19534 89
+ 2038 11516
= 17 19536
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
imp 19535 19541
imp 19542 89
imp 19543 89
imp 2030 19544
imp 19545 89
imp 19546 89
imp 254 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
+ 861 635
= 19556 1048
+ 1048 861
= 19558 1013
imp 2030 6173
imp 19560 89
imp 19561 89
imp 254 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
* 11518 1
* 19571 1796
= 19572 11515
= 1796 0
imp 12001 19574
* 59 5930
= 19576 17
imp 19577 89
imp 1109 19578
imp 19579 89
imp 19580 89
imp 6765 19581
imp 19582 89
imp 19583 89
imp 12032 19584
imp 19585 89
imp 19586 89
imp 12008 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 12007 19601
imp 19602 89
imp 19575 19603
imp 19604 89
imp 19573 19605
imp 19570 19606
imp 11967 19607
imp 11994 19608
imp 19559 19609
+ 1013 1048
= 19611 1153
= 737 1699
imp 19613 89
all 19614
imp 19615 89
+ 1704 112
= 17 19617
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 19616 19622
imp 19623 89
imp 19624 89
imp 1696 19625
imp 19626 89
imp 19627 89
imp 254 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
= 17577 11516
= 2227 0
imp 12067 19638
* 59 6555
= 19640 17
imp 19641 89
imp 1109 19642
imp 19643 89
imp 19644 89
imp 6867 19645
imp 19646 89
imp 19647 89
imp 12098 19648
imp 19649 89
imp 19650 89
imp 12074 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 12073 19665
imp 19666 89
imp 19639 19667
imp 19668 89
imp 19637 19669
imp 19636 19670
imp 5610 19671
imp 12157 19672
imp 19612 19673
all 19674
+ 1153 1013
= 19676 1621
= 737 1770
imp 19678 89
all 19679
imp 19680 89
+ 1775 112
= 17 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 19681 19687
imp 19688 89
imp 19689 89
imp 1767 19690
imp 19691 89
imp 19692 89
imp 254 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
= 2739 0
imp 12170 19702
* 59 6588
= 19704 17
imp 19705 89
imp 1109 19706
imp 19707 89
imp 19708 89
imp 6973 19709
imp 19710 89
imp 19711 89
imp 12212 19712
imp 19713 89
imp 19714 89
imp 12177 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
all 19724
imp 19725 89
imp 19726 89
all 19727
imp 19728 89
imp 12176 19729
imp 19730 89
imp 19703 19731
imp 19732 89
imp 19440 19733
imp 19701 19734
imp 3523 19735
imp 11206 19736
imp 19677 19737
all 19738
all 19739
= 2734 0
imp 12284 19741
* 59 8566
= 19743 17
imp 19744 89
imp 1109 19745
imp 19746 89
imp 19747 89
imp 12352 19748
imp 19749 89
imp 19750 89
imp 12328 19751
imp 19752 89
imp 19753 89
imp 12292 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 12290 19768
imp 19769 89
imp 19742 19770
imp 19771 89
imp 19471 19772
imp 1109 19773
imp 8168 19774
imp 12408 19775
imp 18301 19776
all 19777
all 19778
all 19779
imp 12420 1212
imp 12488 1300
imp 19782 89
imp 19783 89
imp 12464 19784
imp 19785 89
imp 19786 89
imp 12428 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 12426 19801
imp 19802 89
imp 19781 19803
imp 19804 89
imp 1206 19805
imp 1109 19806
imp 6765 19807
imp 12032 19808
imp 12008 19809
all 19810
all 19811
all 19812
all 19813
= 1143 1230
= 12527 584
imp 19816 89
all 19817
imp 19818 89
imp 19819 1212
= 1214 3488
imp 19821 89
all 19822
imp 19823 89
= 1219 5071
imp 12575 1303
imp 19826 89
imp 19827 89
imp 19825 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19824 19842
imp 19843 89
imp 19820 19844
imp 19845 89
imp 1206 19846
imp 1109 19847
imp 1204 19848
imp 12098 19849
imp 19815 19850
all 19851
all 19852
all 19853
all 19854
all 19855
spec 1335 1048 4115
spec 19856 861 19857
spec 19814 1002 19858
spec 19780 635 19859
spec 19740 11518 19860
spec 19675 1083 19861
spec 19610 19500 19862
= 19558 1
+ 861 274
s 19865
+ 1048 584
s 19867
= 19868 193
refl 19866
law 19870
subst 19869 19865 591 4115 19871
+ 51 3677
+ 51 19873
= 1 19868
= 19868 1
+ 19873 51
+ 51 3717
+ 19878 51
= 19879 1
+ 3677 51
+ 51 19881
+ 3717 51
+ 51 19883
= 19884 231
= 19883 1
+ 274 9764
+ 584 231
+ 51 1214
= 19888 19889
+ 591 8
+ 5 2756
= 19891 19892
all 19893
spec 34 274 4115
spec 19894 51 19895
spec 19890 584 19896
+ 274 3060
+ 584 3062
= 19899 1214
refl 19898
law 19901
subst 19900 3060 9764 9794 19902
+ 584 2756
= 3723 19904
+ 6470 1
= 19906 19891
all 19907
spec 23 274 4115
spec 19908 584 19909
spec 19905 51 19910
subst 19886 19898 19887 19903 19911
subst 19886 19887 19873 19897 19912
refl 19882
law 19914
subst 19885 19881 19873 19913 19915
+ 19878 1
+ 51 3723
= 19917 19918
spec 12791 3677 12792
spec 19919 51 19920
subst 19880 19882 19874 19916 19921
s 19873
= 1 19879
+ 19873 0
s 19925
+ 19878 0
s 19927
= 19928 193
add0 19873
law 19930
refl 19926
law 19932
subst 19929 19925 19873 19931 19933
addS 19873 0
law 19935
subst 19880 19926 19923 19934 19936
refl 19877
law 19938
subst 19924 19877 19923 19937 19939
= 19867 1
+ 9764 274
+ 9766 584
= 19943 1
+ 51 2227
+ 51 2739
= 19946 231
spec 9792 274 9793
refl 19945
law 19949
subst 19947 2227 3677 19948 19950
+ 9766 1
+ 51 2756
= 19952 19953
spec 12791 584 12792
spec 19954 274 19955
subst 19944 19945 19873 19951 19956
= 19867 6389
= 1048 1
= 1 3062
= 3062 1
= 11752 193
add0 584
law 19963
refl 6396
law 19965
subst 19962 6395 584 19964 19966
addS 584 0
law 19968
subst 19961 6396 861 19967 19969
refl 3060
law 19971
subst 19960 3060 861 19970 19972
subst 19959 3060 9764 9794 19973
refl 19865
law 19975
subst 19958 861 9764 19974 19976
subst 19941 19942 19873 19957 19977
subst 19869 19865 19873 19978 19871
subst 19876 19923 19877 19940 19979
subst 19876 19877 19874 19922 19980
subst 19875 19866 19874 19981 19871
+ 9764 4904
+ 9766 9764
= 19984 1
+ 584 4904
+ 51 19986
+ 591 9764
+ 51 19988
= 19989 231
= 19988 1
+ 591 231
= 19992 19953
+ 762 8
+ 5 3804
= 19994 19995
all 19996
spec 34 584 4115
spec 19997 51 19998
spec 19993 274 19999
subst 19991 19945 19873 19951 20000
refl 19987
law 20002
subst 19990 19986 19873 20001 20003
spec 19954 4904 19955
subst 19985 19987 19874 20004 20005
+ 9764 635
+ 9766 861
= 20008 19952
refl 20007
law 20010
subst 20009 635 4904 6417 20011
+ 1 861
= 19558 20013
refl 19556
law 20015
subst 20014 861 9764 19974 20016
subst 19864 20007 19983 20012 20017
subst 19864 19983 19874 20006 20018
subst 19864 19874 19866 19982 20019
subst 19864 19866 1048 19872 20020
mp 19557 19863 20021
mp 11967 20022 12938
* 1621 112
s 20024
+ 20025 1
= 20026 1699
imp 20027 89
all 20028
imp 20029 89
+ 1704 20024
= 17 20031
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
imp 20030 20036
imp 20037 89
imp 20038 89
imp 1696 20039
imp 20040 89
imp 20041 89
imp 254 20042
imp 20043 89
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
all 20048
imp 20049 89
imp 11441 20050
spec 984 584 4115
spec 20051 5 20052
mp 1930 20053 4115
mp 19555 20023 20054
spec 10950 1 10951
mp 11387 20056 4115
mp 19529 20055 20057
* 11518 1083
* 20059 1796
= 20060 1
* 5 19500
* 20062 127
* 861 20063
* 1083 1
* 20065 112
* 635 20066
+ 20064 20067
* 17 1083
* 20069 274
* 1048 20070
* 11519 127
* 861 20072
+ 20071 20073
= 20074 1
+ 15920 9395
* 1048 112
+ 20077 9397
* 193 112
= 20078 20079
= 1 762
= 1 19867
subst 20082 19865 591 4115 19976
refl 591
law 20084
subst 20081 591 19865 20083 20085
= 20078 1
+ 10235 6140
+ 17 20088
+ 17 20089
* 19866 17
* 19868 112
= 1 20092
= 20092 1
* 19874 17
+ 51 19878
* 20096 112
= 20097 1
* 19873 17
+ 7382 20099
* 19878 112
+ 10345 20101
= 20102 1
+ 17 20099
+ 112 20101
= 20105 113
= 20101 1
* 3677 17
+ 7382 20108
* 3717 112
+ 10345 20110
= 20111 1
+ 17 20108
+ 112 20110
= 20114 113
= 20110 1
+ 10343 5999
+ 10346 6010
= 20118 1
+ 10235 5999
+ 10289 6010
+ 10289 1
= 20121 20122
refl 20120
law 20124
subst 20123 5999 6140 9824 20125
+ 1 6010
= 20118 20127
refl 20117
law 20129
subst 20128 10343 10235 10352 20130
subst 20119 20120 20088 20126 20131
* 3717 1
+ 6042 9821
= 20133 20134
spec 11706 584 11707
spec 20135 17 20136
subst 20116 20117 20088 20132 20137
refl 20113
law 20139
subst 20115 20108 20088 20138 20140
+ 1 20110
= 20111 20142
refl 20109
law 20144
subst 20143 7382 17 10358 20145
subst 20112 20113 20089 20141 20146
* 19878 1
+ 55 20133
= 20148 20149
spec 7394 3677 7395
spec 20150 17 20151
subst 20107 20109 20089 20147 20152
refl 20104
law 20154
subst 20106 20099 20089 20153 20155
+ 1 20101
= 20102 20157
refl 20100
law 20159
subst 20158 7382 17 10358 20160
subst 20103 20104 20090 20156 20161
* 20096 1
+ 55 20148
= 20163 20164
spec 7394 19873 7395
spec 20165 17 20166
subst 20098 20100 20090 20162 20167
= 20092 2401
refl 20091
law 20170
subst 20169 19866 19874 19981 20171
subst 20094 20095 20090 20168 20172
subst 20093 20091 20090 20173 20171
+ 17 6140
+ 20175 10287
+ 112 13394
+ 20177 10290
= 20178 1
+ 6140 10287
+ 17 20180
+ 13394 10290
+ 112 20182
= 20183 113
= 20182 1
+ 6140 10235
+ 17 20186
+ 13394 10289
+ 112 20188
= 20189 113
+ 13394 1
+ 1 13394
= 20191 20192
spec 15 6140 4115
spec 20193 10235 20194
refl 20187
law 20196
subst 20190 20186 20088 20195 20197
+ 13394 113
+ 112 20191
= 20199 20200
* 127 762
+ 20202 8
+ 20202 1
+ 5 20204
= 20203 20205
all 20206
spec 34 6140 4115
spec 20207 17 20208
spec 20201 10235 20209
subst 20185 20187 20089 20198 20210
refl 20181
law 20212
subst 20184 20180 20089 20211 20213
+ 20177 1
= 20215 20200
+ 10329 1
+ 127 8
= 20217 20218
all 20219
spec 23 17 4115
spec 20220 6140 20221
spec 20216 10287 20222
subst 20179 20181 20090 20214 20223
+ 20175 9395
+ 20177 9397
= 20226 20215
refl 20225
law 20228
subst 20227 9395 10287 10373 20229
+ 1 9397
= 20078 20231
= 20077 1
* 9764 17
* 9766 112
= 20235 1
+ 7382 5999
+ 10345 6010
= 20238 1
+ 17 5999
+ 112 6010
= 20241 113
refl 20240
law 20243
subst 20242 5999 6140 9824 20244
= 20238 20127
refl 20237
law 20247
subst 20246 7382 17 10358 20248
subst 20239 20240 20175 20245 20249
spec 9871 17 9872
subst 20236 20237 20175 20250 20251
= 20077 2401
refl 15920
law 20254
subst 20253 861 9764 19974 20255
subst 20233 20234 20175 20252 20256
refl 20076
law 20258
subst 20232 15920 20175 20257 20259
subst 20087 20225 20176 20230 20260
subst 20087 20176 20090 20224 20261
subst 20087 20090 20091 20174 20262
subst 20080 19865 591 20086 20263
* 1048 1
+ 20265 20073
= 20266 20078
= 1 20070
= 3465 591
imp 4286 1212
imp 4316 18948
imp 20271 89
imp 20272 89
imp 4292 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
all 20282
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
imp 4291 20287
imp 20288 89
imp 20270 20289
imp 20290 89
= 3460 762
= 10259 112
imp 19570 20293
imp 1906 20294
imp 12827 20295
imp 20292 20296
imp 19106 20297
= 6712 795
= 2658 127
imp 19636 20300
imp 2278 20301
imp 13020 20302
imp 20299 20303
imp 19131 20304
all 20305
= 6707 1004
imp 19701 14533
imp 1294 20308
imp 1257 20309
imp 20307 20310
imp 19163 20311
all 20312
all 20313
imp 1109 1296
imp 2786 20315
imp 4316 20316
imp 4292 20317
imp 19195 20318
all 20319
all 20320
all 20321
imp 13122 1212
imp 13155 1300
imp 20324 89
imp 20325 89
imp 9601 20326
imp 20327 89
imp 20328 89
imp 13131 20329
imp 20330 89
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 13129 20343
imp 20344 89
imp 20323 20345
imp 20346 89
imp 3845 1553
imp 4404 20348
imp 4380 20349
imp 20347 20350
all 20351
all 20352
all 20353
all 20354
= 13194 584
imp 20356 89
all 20357
imp 20358 89
imp 20359 1212
= 1214 1258
imp 20361 89
all 20362
imp 20363 89
= 1219 3960
imp 13240 1303
imp 20366 89
imp 20367 89
imp 20365 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20364 20382
imp 20383 89
imp 20360 20384
imp 20385 89
= 1143 1229
imp 4542 1554
imp 20387 20388
imp 20386 20389
all 20390
all 20391
all 20392
all 20393
all 20394
spec 1563 591 4115
spec 20395 584 20396
spec 20355 127 20397
spec 20322 635 20398
spec 20314 17 20399
spec 20306 5 20400
spec 20298 19500 20401
mp 20291 20402 4115
= 3460 1
subst 20082 19865 19873 19978 19976
= 3460 2756
refl 3465
law 20407
subst 20406 635 4904 6417 20408
subst 20404 19986 19873 20001 20409
subst 20404 19873 19865 20405 20410
subst 20404 19865 591 4115 20411
mp 20269 20403 20412
mp 1906 20413 4115
mp 1930 20414 4115
mp 19529 20415 20057
refl 20063
law 20417
subst 20268 20063 17 20416 20418
* 861 1
+ 20077 20420
= 20421 20078
= 1 20072
= 19865 591
imp 18264 4277
imp 8168 14537
imp 20426 89
imp 20427 89
imp 4316 20428
imp 20429 89
imp 20430 89
imp 18270 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 18269 20445
imp 20446 89
imp 20425 20447
imp 20448 89
= 4370 1013
imp 20450 89
all 20451
imp 20452 89
imp 20453 1212
= 4282 795
imp 20455 89
all 20456
imp 20457 89
= 6729 1266
imp 6765 1300
imp 20460 89
imp 20461 89
imp 4404 20462
imp 20463 89
imp 20464 89
imp 20459 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
imp 20458 20479
imp 20480 89
imp 20454 20481
imp 20482 89
= 19867 762
* 19571 127
= 20485 112
imp 10922 20486
imp 11967 20487
imp 12827 20488
imp 20484 20489
imp 20483 20490
= 4496 1153
imp 20492 89
all 20493
imp 20494 89
imp 20495 12002
= 4370 1004
imp 20497 89
all 20498
imp 20499 89
= 6831 1229
imp 6867 12038
imp 20502 89
imp 20503 89
imp 4542 20504
imp 20505 89
imp 20506 89
imp 20501 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20500 20521
imp 20522 89
imp 20496 20523
imp 20524 89
+ 1013 591
= 20526 795
= 1649 127
imp 11441 20528
imp 5610 20529
imp 13020 20530
imp 20527 20531
imp 20525 20532
all 20533
= 5050 1621
imp 20535 89
all 20536
imp 20537 89
imp 20538 12068
= 4496 1145
imp 20540 89
all 20541
imp 20542 89
= 6937 1258
imp 6973 12104
imp 20545 89
imp 20546 89
imp 5098 20547
imp 20548 89
imp 20549 89
imp 20544 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
all 20562
imp 20563 89
imp 20543 20564
imp 20565 89
imp 20539 20566
imp 20567 89
+ 1153 762
= 20569 1004
imp 12907 2659
imp 3523 20571
imp 1257 20572
imp 20570 20573
imp 20568 20574
all 20575
all 20576
= 5163 1586
imp 20578 89
all 20579
imp 20580 89
imp 20581 12171
= 5050 1266
imp 20583 89
all 20584
imp 20585 89
= 12291 1221
imp 12352 12218
imp 20588 89
imp 20589 89
imp 5209 20590
imp 20591 89
imp 20592 89
imp 20587 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
all 20605
imp 20606 89
imp 20586 20607
imp 20608 89
imp 20582 20609
imp 20610 89
imp 1109 14533
imp 8168 20612
imp 4316 20613
imp 18270 20614
imp 20611 20615
all 20616
all 20617
all 20618
= 9555 1267
imp 20620 89
all 20621
imp 20622 89
imp 20623 1212
= 5163 1229
imp 20625 89
all 20626
imp 20627 89
= 12427 3811
imp 9601 19784
imp 20630 89
imp 20631 89
imp 20629 20632
imp 20633 89
imp 20634 89
all 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20628 20646
imp 20647 89
imp 20624 20648
imp 20649 89
imp 6765 1553
imp 4404 20651
imp 20459 20652
imp 20650 20653
all 20654
all 20655
all 20656
all 20657
spec 20395 861 20396
spec 20658 112 20659
spec 20619 274 20660
spec 20577 17 20661
spec 20534 1083 20662
spec 20491 1 20663
mp 20449 20664 4115
mp 20424 20665 4115
mp 1906 20666 4115
mp 19555 20667 20054
mp 11387 20668 4115
refl 20066
law 20670
subst 20423 20066 17 20669 20671
subst 20422 17 20066 20672 20259
subst 20267 17 20063 20419 20673
subst 20075 20076 11518 20264 20674
* 1 2464
* 5 869
* 1 20677
* 274 584
* 112 20679
* 5 20680
* 1 20681
* 5 10289
* 1 20683
* 5 127
* 1 20685
* 127 274
* 5 20687
* 1 20688
* 127 20679
* 5 20690
* 1 20691
* 5 15954
* 1 20693
+ 20692 20694
+ 20689 20695
+ 20686 20696
+ 20684 20697
+ 20682 20698
+ 20678 20699
+ 20676 20700
= 1 20074
+ 20682 20684
+ 20678 20703
+ 20676 20704
+ 20697 20705
* 17 20679
* 5 20707
* 584 591
* 274 20709
* 17 20710
* 5 20711
+ 20712 11527
+ 20708 20713
+ 11524 20714
* 5 15763
* 17 15954
* 5 20717
* 127 20709
* 17 20719
* 5 20720
* 127 591
* 17 20722
* 5 20723
+ 20721 20724
+ 20718 20725
+ 20716 20726
+ 20715 20727
= 20728 1
+ 20684 20696
+ 20682 20730
+ 20678 20731
+ 20676 20732
+ 20686 20733
+ 20724 20714
+ 20721 20735
+ 20718 20736
+ 20716 20737
+ 11524 20738
= 20739 1
+ 20686 20732
+ 20676 20741
+ 11524 20737
+ 20716 20743
+ 20716 1
= 20744 20745
= 20743 1
+ 20686 20731
+ 20678 20748
+ 11524 20736
+ 20718 20750
+ 20718 1
= 20751 20752
= 20750 1
+ 20686 20730
+ 20682 20755
+ 11524 20735
+ 20721 20757
+ 20721 1
= 20758 20759
+ 20724 1
+ 11524 20761
+ 11524 1
+ 20724 20763
= 20762 20764
+ 11546 8
+ 5 11548
= 20766 20767
all 20768
spec 34 20686 4115
spec 20769 20684 20770
spec 20765 20696 20771
refl 20756
law 20773
subst 20760 20755 20698 20772 20774
+ 11524 20759
+ 20721 20763
= 20776 20777
spec 20769 20682 20770
spec 20778 20730 20779
subst 20754 20756 20699 20775 20780
refl 20749
law 20782
subst 20753 20748 20699 20781 20783
+ 11524 20752
+ 20718 20763
= 20785 20786
spec 20769 20678 20770
spec 20787 20731 20788
subst 20747 20749 20700 20784 20789
refl 20742
law 20791
subst 20746 20741 20700 20790 20792
+ 11524 20745
+ 20716 20763
= 20794 20795
spec 20769 20676 20770
spec 20796 20732 20797
subst 20740 20742 20701 20793 20798
+ 20696 20705
+ 20686 20800
+ 20714 20727
+ 11524 20802
= 20803 20763
= 20802 1
+ 20684 20695
+ 20682 20806
+ 20678 20807
+ 20676 20808
+ 20689 20809
+ 20724 20713
+ 20721 20811
+ 20718 20812
+ 20716 20813
+ 20708 20814
= 20815 1
+ 20689 20808
+ 20676 20817
+ 20708 20813
+ 20716 20819
= 20820 20745
= 20819 1
+ 20689 20807
+ 20678 20823
+ 20708 20812
+ 20718 20825
= 20826 20752
= 20825 1
+ 20689 20806
+ 20682 20829
+ 20708 20811
+ 20721 20831
= 20832 20759
+ 20708 20761
+ 20708 1
+ 20724 20835
= 20834 20836
* 112 20709
* 17 20838
+ 20839 8
+ 20839 1
+ 5 20841
= 20840 20842
all 20843
spec 34 20689 4115
spec 20844 20684 20845
spec 20837 20695 20846
refl 20830
law 20848
subst 20833 20829 20730 20847 20849
+ 20708 20759
+ 20721 20835
= 20851 20852
spec 20844 20682 20845
spec 20853 20806 20854
subst 20828 20830 20731 20850 20855
refl 20824
law 20857
subst 20827 20823 20731 20856 20858
+ 20708 20752
+ 20718 20835
= 20860 20861
spec 20844 20678 20845
spec 20862 20807 20863
subst 20822 20824 20732 20859 20864
refl 20818
law 20866
subst 20821 20817 20732 20865 20867
+ 20708 20745
+ 20716 20835
= 20869 20870
spec 20844 20676 20845
spec 20871 20808 20872
subst 20816 20818 20733 20868 20873
+ 20695 20705
+ 20689 20875
+ 20713 20727
+ 20708 20877
= 20878 20835
= 20877 1
+ 20684 20694
+ 20682 20881
+ 20678 20882
+ 20676 20883
+ 20692 20884
+ 20724 11527
+ 20721 20886
+ 20718 20887
+ 20716 20888
+ 20712 20889
= 20890 1
+ 20692 20883
+ 20676 20892
+ 20712 20888
+ 20716 20894
= 20895 20745
= 20894 1
+ 20692 20882
+ 20678 20898
+ 20712 20887
+ 20718 20900
= 20901 20752
= 20900 1
+ 20692 20881
+ 20682 20904
+ 20712 20886
+ 20721 20906
= 20907 20759
+ 20712 20761
+ 20712 1
+ 20724 20910
= 20909 20911
* 591 762
* 584 20913
* 112 20914
* 17 20915
+ 20916 8
+ 20916 1
+ 5 20918
= 20917 20919
all 20920
spec 34 20692 4115
spec 20921 20684 20922
spec 20912 20694 20923
refl 20905
law 20925
subst 20908 20904 20806 20924 20926
+ 20712 20759
+ 20721 20910
= 20928 20929
spec 20921 20682 20922
spec 20930 20881 20931
subst 20903 20905 20807 20927 20932
refl 20899
law 20934
subst 20902 20898 20807 20933 20935
+ 20712 20752
+ 20718 20910
= 20937 20938
spec 20921 20678 20922
spec 20939 20882 20940
subst 20897 20899 20808 20936 20941
refl 20893
law 20943
subst 20896 20892 20808 20942 20944
+ 20712 20745
+ 20716 20910
= 20946 20947
spec 20921 20676 20922
spec 20948 20883 20949
subst 20891 20893 20809 20945 20950
+ 20694 20705
+ 20692 20952
+ 11527 20727
+ 20712 20954
= 20955 20910
= 20954 1
+ 20694 20704
+ 20676 20958
+ 11527 20726
+ 20716 20960
= 20961 20745
= 20960 1
+ 20694 20703
+ 20678 20964
+ 11527 20725
+ 20718 20966
= 20967 20752
= 20966 1
+ 20694 20684
+ 20682 20970
+ 11527 20724
+ 20721 20972
= 20973 20759
+ 11527 1
+ 1 11527
= 20975 20976
spec 15 20694 4115
spec 20977 20684 20978
refl 20971
law 20980
subst 20974 20970 20881 20979 20981
+ 11527 20759
+ 20721 20975
= 20983 20984
* 112 11534
* 17 20986
+ 20987 8
+ 20987 1
+ 5 20989
= 20988 20990
all 20991
spec 34 20694 4115
spec 20992 20682 20993
spec 20985 20684 20994
subst 20969 20971 20882 20982 20995
refl 20965
law 20997
subst 20968 20964 20882 20996 20998
+ 11527 20752
+ 20718 20975
= 21000 21001
spec 20992 20678 20993
spec 21002 20703 21003
subst 20963 20965 20883 20999 21004
refl 20959
law 21006
subst 20962 20958 20883 21005 21007
+ 11527 20745
+ 20716 20975
= 21009 21010
spec 20992 20676 20993
spec 21011 20704 21012
subst 20957 20959 20884 21008 21013
refl 20953
law 21015
subst 20956 20952 20884 21014 21016
+ 20713 1
+ 20712 20975
= 21018 21019
+ 20916 5
+ 21021 1
= 21022 20917
all 21023
spec 23 20692 4115
spec 21024 20694 21025
spec 21020 20705 21026
subst 20880 20953 20885 21017 21027
subst 20880 20885 20809 20951 21028
refl 20876
law 21030
subst 20879 20875 20809 21029 21031
+ 20714 1
+ 20708 21018
= 21033 21034
+ 20839 5
+ 21036 1
= 21037 20840
all 21038
spec 23 20689 4115
spec 21039 20695 21040
spec 21035 20705 21041
subst 20805 20876 20810 21032 21042
subst 20805 20810 20733 20874 21043
refl 20801
law 21045
subst 20804 20800 20733 21044 21046
+ 20715 1
+ 11524 21033
= 21048 21049
+ 11546 5
+ 21051 1
= 21052 20766
all 21053
spec 23 20686 4115
spec 21054 20696 21055
spec 21050 20705 21056
subst 20729 20801 20734 21047 21057
subst 20729 20734 20701 20799 21058
+ 20697 20067
+ 20715 20073
= 21061 21048
= 20073 1
+ 20676 20684
* 4904 21064
+ 20716 20724
* 9764 21066
= 21067 1
+ 20678 20682
+ 21064 21069
+ 20718 20721
+ 21066 21071
= 21072 1
+ 20684 21069
+ 20676 21074
+ 20724 21071
+ 20716 21076
= 21077 20745
= 21076 1
+ 20684 20682
+ 20678 21080
+ 20724 20721
+ 20718 21082
= 21083 20752
+ 1 20724
= 20761 21085
spec 15 20684 4115
spec 21086 20682 21087
refl 21081
law 21089
subst 21084 21080 20703 21088 21090
+ 20724 20752
+ 20718 20761
= 21092 21093
* 274 762
* 112 21095
* 17 21096
+ 21097 8
+ 21097 1
+ 5 21099
= 21098 21100
all 21101
spec 34 20684 4115
spec 21102 20678 21103
spec 21094 20682 21104
subst 21079 21081 20704 21091 21105
refl 21075
law 21107
subst 21078 21074 20704 21106 21108
+ 21066 1
+ 20716 20761
= 21110 21111
* 17 869
+ 21113 5
+ 21114 1
+ 21113 8
= 21115 21116
all 21117
spec 23 20676 4115
spec 21118 20684 21119
spec 21112 21069 21120
subst 21073 21075 20705 21109 21121
* 51 21064
* 274 21064
+ 21123 21124
* 51 21066
* 584 21066
+ 21126 21127
= 21128 1
+ 21064 21124
+ 21066 21127
= 21131 21110
= 21127 1
* 274 20676
* 274 20684
+ 21134 21135
* 584 20716
* 584 20724
+ 21137 21138
= 21139 1
+ 20678 21135
+ 20718 21138
= 21142 20752
= 21138 1
* 274 20683
* 1 21145
* 584 20723
* 5 21147
= 21148 59
= 21147 1
* 274 10289
* 5 21151
* 584 20722
* 17 21153
= 21154 70
= 21153 1
* 869 584
* 15954 1
* 127 6042
= 21158 21159
* 6030 1
* 274 59
= 21161 21162
all 21163
spec 86 112 4115
spec 21164 274 21165
spec 21160 584 21166
* 15693 584
* 15711 591
= 21169 9718
spec 6044 112 6045
refl 21168
law 21172
subst 21170 15693 869 21171 21173
= 1 21169
* 15711 1
* 584 9754
= 21176 21177
spec 11580 112 11581
spec 21178 584 21179
subst 21175 21168 21151 21180 21173
subst 21156 21168 21157 21174 21181
subst 21156 21157 20680 21167 21182
refl 21152
law 21184
subst 21155 21151 20680 21183 21185
* 275 10289
spec 11593 10289 11594
* 6030 10289
* 5999 20722
* 1 20722
= 21190 21191
refl 21189
law 21193
subst 21192 6030 275 6046 21194
= 1 21190
spec 11606 10289 11607
subst 21196 21189 21145 21197 21194
subst 21150 21189 21187 21195 21198
subst 21150 21187 21152 21188 21199
subst 21150 21152 20681 21186 21200
refl 21146
law 21202
subst 21149 21145 20681 21201 21203
* 10199 20683
* 2327 1
* 5 6042
= 21206 21207
spec 85 274 10256
spec 21208 20683 21209
* 10302 20683
* 9834 20723
* 1 20723
= 21212 21213
refl 21211
law 21215
subst 21214 10302 10199 10306 21216
= 1 21212
* 9834 1
* 584 59
= 21219 21220
spec 11580 1 11581
spec 21221 20683 21222
subst 21218 21211 21135 21223 21216
subst 21144 21211 21205 21217 21224
subst 21144 21205 21146 21210 21225
subst 21144 21146 20682 21204 21226
refl 21141
law 21228
subst 21143 21135 20682 21227 21229
+ 1 21138
= 21139 21231
= 21137 1
* 274 2464
* 1 21234
* 584 15763
* 5 21236
= 21237 59
= 21236 1
* 5 15693
* 17 15711
= 21241 70
refl 21240
law 21243
subst 21242 15693 869 21171 21244
* 275 112
spec 11593 112 11594
* 6030 112
* 5999 127
= 21249 11330
refl 21248
law 21251
subst 21250 6030 275 6046 21252
= 1 21249
spec 11606 112 11607
subst 21254 21248 21234 21255 21252
subst 21239 21248 21246 21253 21256
subst 21239 21246 21240 21247 21257
subst 21239 21240 20677 21245 21258
refl 21235
law 21260
subst 21238 21234 20677 21259 21261
* 10199 2464
spec 21208 2464 21209
* 10302 2464
* 9834 15763
* 1 15763
= 21266 21267
refl 21265
law 21269
subst 21268 10302 10199 10306 21270
= 1 21266
spec 21221 2464 21222
subst 21272 21265 21134 21273 21270
subst 21233 21265 21263 21271 21274
subst 21233 21263 21235 21264 21275
subst 21233 21235 20678 21262 21276
refl 21136
law 21278
subst 21232 21134 20678 21277 21279
subst 21140 21141 21069 21230 21280
* 584 20745
+ 21137 6042
= 21282 21283
spec 11739 20676 11740
spec 21284 20684 21285
subst 21133 21136 21069 21281 21286
refl 21130
law 21288
subst 21132 21124 21069 21287 21289
+ 1 21127
= 21128 21291
= 21126 1
* 51 20676
* 51 20684
+ 21294 21295
* 51 20716
* 51 20724
+ 21297 21298
= 21299 1
+ 20676 21295
+ 20716 21298
= 21302 20745
spec 56 20684 4115
refl 21301
law 21305
subst 21303 21295 20684 21304 21306
+ 1 21298
= 21299 21308
spec 56 20676 4115
refl 21296
law 21311
subst 21309 21294 20676 21310 21312
subst 21300 21301 21064 21307 21313
* 51 20745
+ 21297 55
= 21315 21316
* 51 8
+ 240 55
= 21318 21319
all 21320
spec 74 51 4115
spec 21321 20676 21322
spec 21317 20684 21323
subst 21293 21296 21064 21314 21324
refl 21125
law 21326
subst 21292 21123 21064 21325 21327
subst 21129 21130 21070 21290 21328
spec 10365 21064 10366
subst 21068 21125 21070 21329 21330
subst 21068 21070 20705 21122 21331
* 4904 20066
* 9764 20072
= 21334 10363
= 20072 1
* 1 2327
+ 64 21337
* 21338 112
* 11778 127
= 21340 1
* 64 112
* 21337 112
+ 21342 21343
* 7383 127
* 11551 127
+ 21345 21346
= 21347 1
+ 20676 21343
+ 20716 21346
= 21350 20745
= 21346 1
* 2327 112
* 1 21353
* 9690 127
* 5 21355
= 21356 59
= 21355 1
* 5 10346
* 591 127
* 17 21360
= 21361 70
spec 9822 112 9823
refl 21359
law 21364
subst 21362 10346 10289 21363 21365
spec 9831 112 9832
subst 21358 21359 20683 21366 21367
refl 21354
law 21369
subst 21357 21353 20683 21368 21370
* 11551 1
* 5 9829
= 21372 21373
spec 85 2327 10256
spec 21374 112 21375
subst 21352 21354 20684 21371 21376
refl 21349
law 21378
subst 21351 21343 20684 21377 21379
+ 1 21346
= 21347 21381
* 7383 1
* 5 70
= 21383 21384
spec 85 5 10256
spec 21385 112 21386
refl 21344
law 21388
subst 21382 21342 20676 21387 21389
subst 21348 21349 21064 21380 21390
* 11778 1
+ 21383 21372
= 21392 21393
+ 9700 5
* 21395 1
+ 9706 59
= 21396 21397
all 21398
spec 80 64 4115
spec 21399 21337 21400
spec 21394 112 21401
subst 21341 21344 21064 21391 21402
= 20072 11330
= 11519 1
* 9688 1
= 11850 1
+ 59 21206
= 11855 1
+ 64 21206
+ 7383 1
= 11859 21411
= 11854 1
* 5 6043
= 11863 1
* 64 584
spec 21385 584 21386
= 11868 9718
= 70 7360
spec 66 5 4115
spec 21419 1 21420
refl 2658
law 21422
subst 21418 59 64 21421 21423
= 1 11868
spec 9712 1 9713
spec 84 584 21426
subst 21425 2658 21414 21427 21423
subst 21415 2658 21416 21424 21428
subst 21415 21416 21337 21417 21429
= 11879 70
spec 9822 1 9823
refl 21207
law 21433
subst 21431 6042 6043 21432 21434
spec 9831 1 9832
subst 21413 21207 21414 21435 21436
subst 21413 21414 21337 21430 21437
refl 21410
law 21439
subst 21412 21206 21337 21438 21440
+ 1 11854
= 11855 21442
refl 21408
law 21444
subst 21443 59 64 21421 21445
subst 21409 21410 21338 21441 21446
* 9691 1
+ 70 9829
= 21448 21449
* 135 1
+ 328 59
= 21451 21452
all 21453
spec 80 5 4115
spec 21454 2327 21455
spec 21450 1 21456
subst 21407 21408 21338 21447 21457
= 11519 64
= 11518 1
= 11518 7360
refl 1083
law 21462
subst 21461 861 9764 19974 21463
subst 21460 9903 9688 9922 21464
refl 20065
law 21466
subst 21459 1083 9688 21465 21467
subst 21405 21406 21338 21458 21468
subst 21404 20065 21338 21469 20671
subst 21336 21339 21064 21403 21470
refl 21333
law 21472
subst 21335 20066 21064 21471 21473
* 1 20072
= 20073 21475
refl 20067
law 21477
subst 21476 635 4904 6417 21478
subst 21063 21333 21065 21474 21479
subst 21063 21065 20705 21332 21480
refl 21060
law 21482
subst 21062 20067 20705 21481 21483
+ 1 20073
= 20074 21485
= 20071 1
+ 20686 20689
* 9764 21488
+ 11524 20708
* 9766 21490
= 21491 1
+ 21488 20695
+ 21490 1
+ 11524 20835
= 21494 21495
spec 21054 20689 21055
spec 21496 20695 21497
* 51 21488
* 584 21488
+ 21499 21500
* 51 21490
* 591 21490
+ 21502 21503
= 21504 1
+ 21488 21500
+ 21490 21503
= 21507 21494
= 21503 1
+ 20694 20692
spec 20977 20692 20978
* 584 20686
* 584 20689
+ 21512 21513
* 591 11524
* 591 20708
+ 21515 21516
= 21517 1
+ 20694 21513
+ 11527 21516
= 21520 20975
= 21516 1
* 584 20688
* 1 21523
* 591 20707
* 5 21525
= 21526 59
= 21525 1
* 584 20687
* 5 21529
* 591 20679
* 17 21531
= 21532 70
= 21531 1
* 584 274
* 127 21535
* 591 584
* 274 21537
= 21538 10302
spec 9822 274 9823
refl 21536
law 21541
subst 21539 21535 20679 21540 21542
* 15954 274
* 11525 1
* 274 9821
= 21545 21546
all 21221
spec 86 127 4115
spec 21548 584 21549
spec 21547 274 21550
* 15711 274
* 11800 584
= 21553 6043
spec 9822 127 9823
refl 21552
law 21556
subst 21554 15711 15954 21555 21557
= 1 21553
* 11800 1
* 591 10302
= 21560 21561
spec 9851 127 9852
spec 21562 274 21563
subst 21559 21552 21529 21564 21557
subst 21534 21552 21544 21558 21565
subst 21534 21544 21536 21551 21566
subst 21534 21536 20690 21543 21567
refl 21530
law 21569
subst 21533 21529 20690 21568 21570
* 2327 20687
spec 9831 20687 9832
* 9834 20687
* 9836 20679
* 1 20679
= 21575 21576
refl 21574
law 21578
subst 21577 9834 2327 9839 21579
= 1 21575
spec 9846 20687 9853
subst 21581 21574 21523 21582 21579
subst 21528 21574 21572 21580 21583
subst 21528 21572 21530 21573 21584
subst 21528 21530 20691 21571 21585
refl 21524
law 21587
subst 21527 21523 20691 21586 21588
* 6043 20688
* 830 1
* 5 9821
= 21591 21592
spec 85 584 10256
spec 21593 20688 21594
* 6042 20688
* 11576 20707
* 1 20707
= 21597 21598
refl 21596
law 21600
subst 21599 6042 6043 21432 21601
= 1 21597
spec 9851 1 9852
spec 11579 20688 21604
subst 21603 21596 21513 21605 21601
subst 21522 21596 21590 21602 21606
subst 21522 21590 21524 21595 21607
subst 21522 21524 20692 21589 21608
refl 21519
law 21610
subst 21521 21513 20692 21609 21611
+ 1 21516
= 21517 21613
= 21515 1
* 584 20685
* 1 21616
* 591 10235
* 5 21618
= 21619 59
= 21618 1
* 5 15711
= 11801 70
refl 21622
law 21624
subst 21623 15711 15954 21555 21625
* 2327 127
spec 9831 127 9832
* 9834 127
* 9836 274
= 21630 10199
refl 21629
law 21632
subst 21631 9834 2327 9839 21633
= 1 21630
spec 9846 127 9853
subst 21635 21629 21616 21636 21633
subst 21621 21629 21627 21634 21637
subst 21621 21627 21622 21628 21638
subst 21621 21622 20693 21626 21639
refl 21617
law 21641
subst 21620 21616 20693 21640 21642
* 6043 20685
spec 21593 20685 21594
* 6042 20685
* 11576 10235
= 21647 10236
refl 21646
law 21649
subst 21648 6042 6043 21432 21650
= 1 21647
spec 11579 20685 21604
subst 21652 21646 21512 21653 21650
subst 21615 21646 21644 21651 21654
subst 21615 21644 21617 21645 21655
subst 21615 21617 20694 21643 21656
refl 21514
law 21658
subst 21614 21512 20694 21657 21659
subst 21518 21519 21510 21612 21660
* 591 20763
+ 21515 9821
= 21662 21663
* 762 8
+ 9847 11623
= 21665 21666
all 21667
spec 74 584 4115
spec 21668 20686 21669
spec 21664 20689 21670
subst 21509 21514 21510 21661 21671
subst 21509 21510 20695 21511 21672
refl 21506
law 21674
subst 21508 21500 20695 21673 21675
+ 1 21503
= 21504 21677
= 21502 1
* 51 20686
* 51 20689
+ 21680 21681
* 51 11524
* 51 20708
+ 21683 21684
= 21685 1
+ 20686 21681
+ 11524 21684
= 21688 20763
spec 56 20689 4115
refl 21687
law 21691
subst 21689 21681 20689 21690 21692
+ 1 21684
= 21685 21694
spec 56 20686 4115
refl 21682
law 21697
subst 21695 21680 20686 21696 21698
subst 21686 21687 21488 21693 21699
* 51 20763
+ 21683 55
= 21701 21702
spec 21321 20686 21322
spec 21703 20689 21704
subst 21679 21682 21488 21700 21705
refl 21501
law 21707
subst 21678 21499 21488 21706 21708
subst 21505 21506 21493 21676 21709
spec 9871 21488 9872
subst 21492 21501 21493 21710 21711
subst 21492 21493 20697 21498 21712
* 9764 20063
* 9766 20070
= 21715 9869
= 20070 1
* 1 275
+ 64 21718
* 21719 127
* 9685 274
= 21721 1
* 64 127
* 21718 127
+ 21723 21724
* 9684 274
+ 11783 21726
= 21727 1
+ 20686 21724
+ 11524 21726
= 21730 20763
= 21726 1
* 275 127
* 1 21733
* 6140 274
* 5 21735
= 21736 59
= 21735 1
* 274 127
* 5 21739
* 17 21535
= 21741 70
spec 6044 127 6045
refl 21740
law 21744
subst 21742 21739 20687 21743 21745
spec 11593 127 11594
subst 21738 21740 20688 21746 21747
refl 21734
law 21749
subst 21737 21733 20688 21748 21750
* 9684 1
* 5 11591
= 21752 21753
spec 85 275 10256
spec 21754 127 21755
subst 21732 21734 20689 21751 21756
refl 21729
law 21758
subst 21731 21724 20689 21757 21759
+ 1 21726
= 21727 21761
spec 21385 127 21386
refl 21725
law 21764
subst 21762 21723 20686 21763 21765
subst 21728 21729 21488 21760 21766
* 9685 1
+ 21383 21752
= 21768 21769
spec 21399 21718 21400
spec 21770 127 21771
subst 21722 21725 21488 21767 21772
= 20070 10199
= 20069 1
* 5 10200
= 9689 1
* 5 10199
+ 59 21778
= 9695 1
+ 64 21778
= 9699 21411
= 9694 1
* 64 274
spec 21385 274 21386
= 9716 6043
refl 1649
law 21787
subst 21786 59 64 21421 21788
= 1 9716
spec 84 274 21426
subst 21790 1649 21778 21791 21788
subst 21783 1649 21784 21789 21792
subst 21783 21784 21718 21785 21793
refl 21781
law 21795
subst 21782 21778 21718 21794 21796
+ 1 9694
= 9695 21798
refl 21779
law 21800
subst 21799 59 64 21421 21801
subst 21780 21781 21719 21797 21802
spec 9785 1 9786
spec 72 10199 21804
subst 21777 21779 21719 21803 21805
= 20069 70
= 1083 1
* 4904 1
= 9903 1
+ 55 10302
= 9906 1
+ 1 10302
= 9909 8
refl 21813
law 21815
subst 21814 10302 10199 10306 21816
+ 1 9834
= 9906 21818
spec 56 1 4115
refl 21811
law 21821
subst 21819 55 1 21820 21822
subst 21812 21813 10200 21817 21823
spec 10365 1 10366
subst 21810 21811 10200 21824 21825
= 1083 64
refl 19500
law 21828
subst 21827 635 4904 6417 21829
subst 21808 21809 10200 21826 21830
refl 20062
law 21832
subst 21807 19500 10200 21831 21833
subst 21775 21776 21719 21806 21834
subst 21774 20062 21719 21835 20418
subst 21717 21720 21488 21773 21836
refl 21714
law 21838
subst 21716 20063 21488 21837 21839
* 1 20070
= 20071 21841
refl 20064
law 21843
subst 21842 861 9764 19974 21844
subst 21487 21714 21489 21840 21845
subst 21487 21489 20697 21713 21846
refl 20068
law 21848
subst 21486 20064 20697 21847 21849
subst 20075 21060 20706 21484 21850
subst 20075 20706 20701 21059 21851
subst 20702 20068 20701 21852 21849
* 5 20679
* 1 21854
+ 21855 21337
+ 21718 21856
+ 64 21857
* 21858 4707
* 17 20709
* 5 21860
+ 21861 11551
+ 9684 21862
+ 7383 21863
* 21864 3682
= 21865 1
+ 20676 20686
+ 21867 20732
+ 20716 11524
+ 21869 20737
= 21870 1
+ 21869 1
= 21872 20795
spec 21118 20686 21119
spec 21873 20732 21874
subst 21871 20742 20701 20793 21875
* 64 4707
* 21857 4707
+ 21877 21878
* 7383 3682
* 21863 3682
+ 21880 21881
= 21882 1
+ 21867 21878
+ 21869 21881
= 21885 21872
= 21881 1
+ 20678 20689
+ 21888 20807
+ 20718 20708
+ 21890 20812
= 21891 1
+ 21890 1
= 21893 20861
* 112 11525
* 17 21895
+ 21896 5
+ 21897 1
+ 21896 8
= 21898 21899
all 21900
spec 23 20678 4115
spec 21901 20689 21902
spec 21894 20807 21903
subst 21892 20824 20732 20859 21904
* 21718 4707
* 21856 4707
+ 21906 21907
* 9684 3682
* 21862 3682
+ 21909 21910
= 21911 1
+ 21888 21907
+ 21890 21910
= 21914 21893
= 21910 1
+ 20682 20692
+ 21917 20881
+ 20721 20712
+ 21919 20886
= 21920 1
+ 21919 1
= 21922 20929
* 274 20913
* 112 21924
* 17 21925
+ 21926 5
+ 21927 1
+ 21926 8
= 21928 21929
all 21930
spec 23 20682 4115
spec 21931 20692 21932
spec 21923 20881 21933
subst 21921 20905 20807 20927 21934
* 21855 4707
* 21337 4707
+ 21936 21937
* 21861 3682
* 11551 3682
+ 21939 21940
= 21941 1
+ 21917 21937
+ 21919 21940
= 21944 21922
= 21940 1
* 21337 127
+ 21343 21947
+ 21346 11784
= 21949 1
+ 20684 21947
+ 20724 11784
= 21952 20761
= 11784 1
* 1 21627
= 11795 59
= 11794 1
subst 21957 21622 20693 21626 21628
refl 21955
law 21959
subst 21956 21627 20693 21958 21960
spec 21374 127 21375
subst 21954 21955 20694 21961 21962
refl 21951
law 21964
subst 21953 21947 20694 21963 21965
+ 1 11784
= 21949 21967
refl 21948
law 21969
subst 21968 21343 20684 21377 21970
subst 21950 21951 20881 21966 21971
* 11551 128
+ 21346 21372
= 21973 21974
* 11554 8
* 11554 5
+ 21977 11818
= 21976 21978
all 21979
spec 74 21337 4115
spec 21980 112 21981
spec 21975 127 21982
subst 21946 21948 20881 21972 21983
refl 21943
law 21985
subst 21945 21937 20881 21984 21986
+ 1 21940
= 21941 21988
= 21939 1
* 21855 112
* 21855 127
+ 21991 21992
* 21861 127
* 21861 274
+ 21994 21995
= 21996 1
+ 20682 21992
+ 20721 21995
= 21999 20759
= 21995 1
* 21854 127
* 1 22002
* 21860 274
* 5 22004
= 22005 59
= 22004 1
* 20679 127
* 5 22008
* 20709 274
* 17 22010
= 22011 70
= 22010 1
* 274 15954
* 584 11525
= 22015 1
* 20687 584
* 20679 1
* 274 6042
= 22018 22019
spec 21548 274 21549
spec 22020 584 22021
* 21739 584
* 21535 591
= 22024 9718
refl 22023
law 22026
subst 22025 21739 20687 21743 22027
= 1 22024
* 21535 1
* 584 10302
= 22030 22031
spec 11580 127 11581
spec 22032 584 22033
subst 22029 22023 22014 22034 22027
subst 22016 22023 22017 22028 22035
subst 22016 22017 20690 22022 22036
* 274 15711
* 584 11800
= 22039 6042
refl 22038
law 22041
subst 22040 15711 15954 21555 22042
* 20709 1
* 584 9821
= 22044 22045
spec 11580 584 11581
spec 22046 127 22047
subst 22013 22038 22014 22043 22048
subst 22013 22014 20690 22037 22049
refl 22009
law 22051
subst 22012 22008 20690 22050 22052
* 21860 1
* 17 22044
= 22054 22055
spec 9712 20679 9713
spec 22056 127 22057
subst 22007 22009 20691 22053 22058
refl 22003
law 22060
subst 22006 22002 20691 22059 22061
* 21861 1
* 5 22054
= 22063 22064
spec 85 21854 10256
spec 22065 127 22066
subst 22001 22003 20692 22062 22067
refl 21998
law 22069
subst 22000 21992 20692 22068 22070
+ 1 21995
= 21996 22072
= 21994 1
* 21854 112
* 1 22075
* 21860 127
* 5 22077
= 22078 59
= 22077 1
* 20679 112
* 5 22081
* 20709 127
* 17 22083
= 22084 70
= 22083 1
* 274 10346
* 584 21360
= 22088 6042
refl 22087
law 22090
subst 22089 10346 10289 21363 22091
spec 22046 112 22047
subst 22086 22087 21151 22092 22093
subst 22086 21151 20680 21183 22094
refl 22082
law 22096
subst 22085 22081 20680 22095 22097
spec 22056 112 22057
subst 22080 22082 20681 22098 22099
refl 22076
law 22101
subst 22079 22075 20681 22100 22102
spec 22065 112 22066
subst 22074 22076 20682 22103 22104
refl 21993
law 22106
subst 22073 21991 20682 22105 22107
subst 21997 21998 21917 22071 22108
* 21861 128
+ 21994 22063
= 22110 22111
* 112 20913
* 17 22113
* 22114 8
* 22114 5
* 22114 1
+ 22116 22117
= 22115 22118
all 22119
spec 74 21855 4115
spec 22120 112 22121
spec 22112 127 22122
subst 21990 21993 21917 22109 22123
refl 21938
law 22125
subst 21989 21936 21917 22124 22126
subst 21942 21943 21918 21987 22127
* 21862 1
+ 22063 21372
= 22129 22130
+ 22114 5
* 22132 1
+ 22117 59
= 22133 22134
all 22135
spec 80 21855 4115
spec 22136 21337 22137
spec 22131 4707 22138
subst 21916 21938 21918 22128 22139
subst 21916 21918 20807 21935 22140
refl 21913
law 22142
subst 21915 21907 20807 22141 22143
+ 1 21910
= 21911 22145
= 21909 1
* 21718 112
+ 22148 21724
* 9684 127
+ 22150 21726
= 22151 1
+ 20678 21724
+ 20718 21726
= 22154 20752
refl 22153
law 22156
subst 22155 21724 20689 21757 22157
= 22151 21761
= 22150 1
* 1 21246
* 6140 127
* 5 22162
= 22163 59
= 22162 1
subst 22165 21240 20677 21245 21247
refl 22161
law 22167
subst 22164 21246 20677 22166 22168
spec 21754 112 21755
subst 22160 22161 20678 22169 22170
refl 22149
law 22172
subst 22159 22148 20678 22171 22173
subst 22152 22153 21888 22158 22174
* 9684 128
+ 22150 21752
= 22176 22177
* 13395 8
* 13395 5
* 13395 1
+ 22180 22181
= 22179 22182
all 22183
spec 74 21718 4115
spec 22184 112 22185
spec 22178 127 22186
subst 22147 22149 21888 22175 22187
refl 21908
law 22189
subst 22146 21906 21888 22188 22190
subst 21912 21913 21889 22144 22191
* 21863 1
+ 21752 22129
= 22193 22194
+ 13395 5
* 22196 1
+ 22181 59
= 22197 22198
all 22199
spec 80 21718 4115
spec 22200 21856 22201
spec 22195 4707 22202
subst 21887 21908 21889 22192 22203
subst 21887 21889 20732 21905 22204
refl 21884
law 22206
subst 21886 21878 20732 22205 22207
+ 1 21881
= 21882 22209
= 21880 1
+ 21342 21723
+ 21345 11783
= 22213 1
+ 20676 21723
+ 20716 11783
= 22216 20745
refl 22215
law 22218
subst 22217 21723 20686 21763 22219
+ 1 11783
= 22213 22221
refl 22212
law 22223
subst 22222 21342 20676 21387 22224
subst 22214 22215 21867 22220 22225
* 7383 128
+ 21345 21383
= 22227 22228
* 9700 8
* 9700 5
+ 22231 9706
= 22230 22232
all 22233
spec 74 64 4115
spec 22234 112 22235
spec 22229 127 22236
subst 22211 22212 21867 22226 22237
refl 21879
law 22239
subst 22210 21877 21867 22238 22240
subst 21883 21884 21868 22208 22241
* 21864 1
+ 21383 22193
= 22243 22244
spec 21399 21857 21400
spec 22245 4707 22246
subst 21866 21879 21868 22242 22247
subst 21866 21868 20701 21876 22248
* 21858 1002
* 21864 1796
= 22251 22243
refl 22250
law 22253
subst 22252 1002 4707 8424 22254
* 1 1796
= 20060 22256
= 20059 1
* 9688 10200
* 9691 9688
= 22260 1
+ 21719 21856
+ 9685 1
+ 9684 1
+ 7383 22264
= 22263 22265
+ 21395 1
+ 9700 8
= 22267 22268
all 22269
spec 23 64 4115
spec 22270 21718 22271
spec 22266 21856 22272
* 2327 10200
+ 21776 22274
* 9690 9688
+ 9689 22276
= 22277 1
+ 21719 22274
+ 9685 22276
= 22280 22263
= 22276 1
+ 21337 21855
+ 11551 1
+ 1 11551
= 22284 22285
spec 15 21337 4115
spec 22286 21855 22287
* 2327 10199
+ 21206 22289
* 9690 2327
+ 11854 22291
= 22292 1
+ 21337 22289
+ 11551 22291
= 22295 22284
= 22291 1
* 5 21576
* 5 20709
* 17 22299
= 22300 1
* 64 20679
spec 21385 20679 21386
* 59 20679
* 69 20709
* 1 20709
= 22305 22306
refl 22304
law 22308
subst 22307 59 64 21421 22309
= 1 22305
spec 84 20679 21426
subst 22311 22304 22298 22312 22309
subst 22301 22304 22302 22310 22313
subst 22301 22302 21855 22303 22314
* 584 10199
* 5 22316
* 591 2327
* 17 22318
= 22319 70
= 22318 1
* 1 21535
* 5 21537
= 22323 59
refl 22322
law 22325
subst 22324 21535 20679 21540 22326
* 6043 274
spec 21593 274 21594
* 6042 274
* 11576 584
= 22331 6043
refl 22330
law 22333
subst 22332 6042 6043 21432 22334
= 1 22331
spec 11579 274 21604
subst 22336 22330 22316 22337 22334
subst 22321 22330 22328 22335 22338
subst 22321 22328 22322 22329 22339
subst 22321 22322 21576 22327 22340
refl 22317
law 22342
subst 22320 22316 21576 22341 22343
spec 9831 10199 9832
subst 22297 22317 22298 22344 22345
subst 22297 22298 21855 22315 22346
refl 22294
law 22348
subst 22296 22289 21855 22347 22349
+ 1 22291
= 22292 22351
refl 22290
law 22353
subst 22352 21206 21337 21438 22354
subst 22293 22294 22283 22350 22355
* 9690 8
+ 11854 9829
= 22357 22358
* 11553 8
* 11553 5
+ 22361 11809
= 22360 22362
all 22363
spec 74 2327 4115
spec 22364 1 22365
spec 22359 10199 22366
subst 22282 22290 22283 22356 22367
subst 22282 22283 21856 22288 22368
refl 22279
law 22370
subst 22281 22274 21856 22369 22371
+ 1 22276
= 22277 22373
refl 22275
law 22375
subst 22374 21776 21719 21806 22376
subst 22278 22279 22262 22372 22377
spec 21450 10200 21456
subst 22261 22275 22262 22378 22379
subst 22261 22262 21858 22273 22380
* 9688 19500
* 9691 1083
= 22383 21448
refl 22382
law 22385
subst 22384 19500 10200 21831 22386
* 1 1083
= 20059 22388
refl 19501
law 22390
subst 22389 1083 9688 21465 22391
subst 22258 22382 22259 22387 22392
subst 22258 22259 21858 22381 22393
refl 19502
law 22395
subst 22257 19501 21858 22394 22396
subst 20061 22250 21859 22255 22397
subst 20061 21859 20701 22249 22398
subst 20061 20701 20068 21853 22399
subst 20061 20068 11518 20675 22400
mp 19503 20058 22401
mp 19499 4115 22402
intro 22403
gen 22404
mp 11389 11390 22405
intro 22406
dne 22407
mp 19468 4115 22408
intro 22409
gen 22410
mp 11389 11390 22411
intro 22412
dne 22413
mp 19437 4115 22414
intro 22415
gen 22416
mp 11389 11390 22417
intro 22418
dne 22419
intro 22420
intro 22421
intro 22422
gen 22423
gen 22424
gen 22425
gen 22426
gen 22427
mp 1834 19412 22428
intro 22429
mp 1321 4115 4115
intro 22431
intro 22432
mp 1323 4115 22433
intro 22434
dne 22435
spec 1216 112 4115
mp 1144 22437 4115
intro 22438
mp 1218 22436 22439
= 19063 112
= 19064 127
* 14494 591
= 22443 274
* 21739 762
= 22445 584
* 21535 795
= 22447 1
= 1 591
= 4370 1232
imp 22450 89
all 22451
imp 22452 89
+ 1237 795
= 17 22454
imp 22455 89
all 22456
imp 22457 89
imp 22458 89
imp 22453 22459
imp 22460 89
imp 22461 89
imp 1228 22462
imp 22463 89
imp 22464 89
imp 254 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
= 4496 3820
imp 22474 89
all 22475
imp 22476 89
+ 3825 1004
= 17 22478
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
imp 22477 22483
imp 22484 89
imp 22485 89
imp 3818 22486
imp 22487 89
imp 22488 89
imp 254 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
all 22495
imp 22496 89
= 737 3820
imp 22498 89
all 22499
imp 22500 89
+ 3825 112
= 17 22502
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
imp 22501 22507
imp 22508 89
imp 22509 89
imp 3818 22510
imp 22511 89
imp 22512 89
imp 254 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
= 591 1
imp 22521 22522
imp 22497 22523
= 737 3970
imp 22525 89
all 22526
imp 22527 89
+ 3975 112
= 17 22529
imp 22530 89
all 22531
imp 22532 89
imp 22533 89
imp 22528 22534
imp 22535 89
imp 22536 89
imp 3967 22537
imp 22538 89
imp 22539 89
imp 254 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
all 22546
imp 22547 89
imp 22548 104
imp 3995 22549
all 22550
spec 1551 1004 4115
spec 22551 584 22552
spec 22524 17 22553
mp 22473 22554 4115
mp 1257 22555 4115
refl 584
law 22557
subst 22449 584 17 22556 22558
* 10199 795
= 22560 112
= 1 584
= 4282 1269
imp 22563 89
all 22564
imp 22565 89
+ 1274 762
= 17 22567
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
imp 22566 22572
imp 22573 89
imp 22574 89
imp 1265 22575
imp 22576 89
imp 22577 89
imp 254 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
= 737 1232
imp 22587 89
all 22588
imp 22589 89
+ 1237 112
= 17 22591
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
imp 22590 22596
imp 22597 89
imp 22598 89
imp 1228 22599
imp 22600 89
imp 22601 89
imp 254 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
= 584 1
imp 22610 22611
imp 22473 22612
imp 22521 104
imp 3845 22614
all 22615
spec 1551 795 4115
spec 22616 274 22617
spec 22613 5 22618
mp 22586 22619 4115
mp 1294 22620 4115
refl 274
law 22622
subst 22562 274 5 22621 22623
* 70 795
= 22625 112
= 1 274
= 1207 1623
imp 22628 89
all 22629
imp 22630 89
+ 1628 591
= 17 22632
imp 22633 89
all 22634
imp 22635 89
imp 22636 89
imp 22631 22637
imp 22638 89
imp 22639 89
imp 1620 22640
imp 22641 89
imp 22642 89
imp 254 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
= 4282 1588
imp 22652 89
all 22653
imp 22654 89
+ 1593 762
= 17 22656
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
imp 22655 22661
imp 22662 89
imp 22663 89
imp 1585 22664
imp 22665 89
imp 22666 89
imp 254 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 12907 9394
imp 22675 22676
imp 12851 104
imp 1294 22678
all 22679
spec 1551 591 4115
spec 22680 127 22681
spec 22677 1 22682
mp 22651 22683 4115
= 634 5817
imp 22685 89
all 22686
imp 22687 89
+ 5822 127
= 17 22689
imp 22690 89
all 22691
imp 22692 89
imp 22693 89
imp 22688 22694
imp 22695 89
imp 22696 89
imp 10872 22697
imp 22698 89
imp 22699 89
imp 254 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
+ 795 591
= 1219 22709
= 4906 11746
= 127 762
imp 22711 22712
= 4220 13
= 274 5
imp 22714 22715
all 22716
spec 46 112 4115
spec 22717 591 22718
spec 22713 795 22719
= 14245 1
+ 1004 762
= 1 22722
refl 22709
law 22724
subst 22723 22709 1004 4115 22725
subst 22721 1004 22709 22726 4115
mp 22710 22720 22727
subst 22708 112 591 22728 4115
mp 11441 22684 22729
refl 127
law 22731
subst 22627 127 1 22730 22732
subst 22626 1 127 22733 4115
subst 22561 5 274 22624 22734
subst 22448 17 584 22559 22735
intro 22736
mp 1296 4115 4115
intro 22738
intro 22739
mp 1298 4115 22740
intro 22741
dne 22742
mp 1296 22737 22743
intro 22744
mp 1109 4115 4115
intro 22746
intro 22747
mp 1298 4115 22748
intro 22749
dne 22750
mp 1109 22745 22751
intro 22752
mp 1299 4115 4115
intro 22754
intro 22755
mp 1301 4115 22756
intro 22757
dne 22758
mp 1299 22753 22759
intro 22760
mp 1294 4115 4115
intro 22762
intro 22763
mp 1301 4115 22764
intro 22765
dne 22766
mp 1294 22761 22767
intro 22768
mp 1302 4115 4115
intro 22770
intro 22771
mp 1304 4115 22772
intro 22773
dne 22774
mp 1302 22769 22775
intro 22776
mp 1257 4115 4115
intro 22778
intro 22779
mp 1304 4115 22780
intro 22781
dne 22782
mp 1257 22777 22783
intro 22784
mp 1305 4115 4115
intro 22786
intro 22787
mp 1307 4115 22788
intro 22789
dne 22790
mp 1305 22785 22791
intro 22792
mp 1220 4115 4115
intro 22794
intro 22795
mp 1307 4115 22796
intro 22797
dne 22798
mp 1220 22793 22799
intro 22800
mp 1308 22801 4115
mp 22446 4115 22802
intro 22803
gen 22804
mp 1310 4115 22805
intro 22806
dne 22807
mp 22444 4115 22808
intro 22809
gen 22810
mp 1313 4115 22811
intro 22812
dne 22813
mp 22442 4115 22814
intro 22815
gen 22816
mp 1316 4115 22817
intro 22818
dne 22819
mp 22441 4115 22820
intro 22821
gen 22822
mp 1319 22440 22823
intro 22824
dne 22825
intro 22826
intro 22827
intro 22828
intro 22829
intro 22830
gen 22831
gen 22832
gen 22833
gen 22834
gen 22835
gen 22836
gen 22837
mp 1564 22430 22838
intro 22839
imp 19347 104
imp 5395 22841
all 22842
all 22843
imp 1551 22844
all 22845
imp 1451 104
imp 1392 22847
all 22848
all 22849
ind 1551
spec 1453 5 4115
mp 1392 22852 4115
subst 7147 51 1 19331 22853
intro 22854
intro 22855
gen 22856
gen 22857
mp 22850 22851 22858
= 17 378
imp 22860 89
imp 1109 22861
imp 22862 89
imp 22863 89
all 22864
imp 5532 16007
imp 22866 89
imp 22867 89
imp 254 22868
imp 22869 89
imp 22870 89
all 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
= 5 643
imp 22877 89
imp 11470 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 22876 22883
spec 1522 17 4115
spec 22884 5 22885
mp 5395 22886 4115
= 17 643
imp 22888 89
imp 11470 22889
imp 22890 89
imp 22891 89
all 22892
imp 3431 16044
imp 22894 89
imp 22895 89
imp 254 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 22901 89
all 22902
imp 22903 89
= 5 19500
imp 22905 89
imp 11387 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22904 22911
spec 1522 112 4115
spec 22912 5 22913
mp 5560 22914 4115
= 9395 1
mp 22888 4115 4115
intro 22917
intro 22918
mp 22890 4115 22919
intro 22920
dne 22921
subst 4162 17 643 22922 4164
= 9395 19500
imp 11387 7147
imp 1040 22925
imp 10922 104
imp 1930 22927
all 22928
spec 22929 5 4115
spec 22926 1 22930
= 112 640
imp 22932 89
imp 1075 22933
intro 14174
intro 22935
mp 22934 4115 22936
intro 22937
dne 22938
mp 1075 22931 22939
mp 11470 4115 4115
intro 22941
intro 22942
mp 22890 4115 22943
intro 22944
dne 22945
mp 11470 22940 22946
refl 640
law 22948
subst 22924 5 1 22947 22949
subst 22916 643 17 22923 22950
mp 22932 4115 4115
intro 22952
intro 22953
mp 22934 4115 22954
intro 22955
dne 22956
subst 4970 640 17 22951 22957
mp 4969 4115 22958
intro 22959
gen 22960
mp 22893 22915 22961
intro 22962
dne 22963
mp 37 4115 22964
intro 22965
gen 22966
mp 22865 22887 22967
intro 22968
dne 22969
intro 22970
intro 22971
gen 22972
gen 22973
intro 22974
gen 22975
mp 22846 22859 22976
mp 1552 22840 22977
intro 22978
imp 22865 89
= 112 643
imp 22981 89
imp 11470 22982
imp 22983 89
imp 22984 89
all 22985
imp 22986 89
= 127 19500
imp 22988 89
imp 11387 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
spec 22992 1 4115
= 584 916
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 915 23000
imp 23001 89
imp 16417 23002
imp 1079 23003
all 23004
all 23005
imp 23006 16441
imp 23007 89
imp 23008 89
imp 16410 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
spec 11468 17 4115
= 911 16466
imp 23016 89
all 23017
imp 23018 89
+ 16471 909
= 274 23020
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
imp 23019 23025
imp 23026 89
imp 819 23027
imp 1482 23028
all 23029
all 23030
imp 23031 16380
imp 23032 89
imp 23033 89
imp 16464 23034
imp 23035 89
spec 23012 5 4115
+ 5817 1
= 23038 16505
imp 23039 89
all 23040
imp 23041 89
+ 16510 3037
= 584 23043
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
imp 23042 23048
imp 23049 89
imp 16503 23050
imp 8295 23051
= 911 16522
imp 23053 89
all 23054
imp 23055 89
+ 16527 909
= 591 23057
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
imp 23056 23062
imp 23063 89
imp 600 23064
imp 3428 23065
all 23066
spec 23067 5 4115
spec 23052 1 23068
mp 2433 23069 16559
mp 819 23070 4115
intro 23071
intro 23072
gen 23073
gen 23074
mp 23031 4115 23075
mp 16379 23076 4115
intro 23077
mp 23033 16490 23078
intro 23079
mp 23036 23037 23080
intro 23081
mp 23014 23015 23082
intro 23083
mp 11470 4115 23084
+ 1487 1
= 23086 16577
imp 23087 89
all 23088
imp 23089 89
+ 16582 1486
= 112 23091
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 23090 23096
imp 23097 89
spec 16631 643 16700
mp 16602 23099 4115
+ 1084 1
= 23101 16604
imp 23102 89
all 23103
imp 23104 89
+ 16609 1083
= 127 23106
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
imp 23105 23111
imp 23112 89
imp 16724 23113
imp 16710 23114
imp 2433 23028
all 23116
spec 23117 127 4115
spec 23115 1 23118
mp 16706 23119 16743
mp 16379 23120 4115
mp 23098 23100 23121
mp 22981 23085 23122
intro 23123
mp 22984 22995 23124
intro 23125
mp 22994 4115 23126
intro 23127
gen 23128
mp 16381 16395 23129
intro 23130
dne 23131
intro 23132
mp 1468 4115 16760
intro 23134
dne 23135
mp 1466 23133 23136
intro 23137
mp 955 4115 4115
intro 23139
intro 23140
mp 1468 4115 23141
intro 23142
dne 23143
mp 955 23138 23144
intro 23145
mp 1469 4115 4115
intro 23147
intro 23148
mp 1471 4115 23149
intro 23150
dne 23151
mp 1469 23146 23152
intro 23153
mp 1471 4115 16784
intro 23155
dne 23156
mp 254 23154 23157
intro 23158
mp 1472 23159 4115
mp 22987 4115 23160
intro 23161
gen 23162
mp 1474 4115 23163
intro 23164
dne 23165
mp 22980 4115 23166
intro 23167
gen 23168
mp 1477 4115 23169
intro 23170
dne 23171
intro 23172
gen 23173
gen 23174
mp 1523 22979 23175
intro 23176
mp 1441 4115 16894
intro 23178
dne 23179
mp 1439 16891 23180
intro 23181
mp 927 4115 4115
intro 23183
intro 23184
mp 1441 4115 23185
intro 23186
dne 23187
mp 927 23182 23188
intro 23189
mp 1442 4115 4115
intro 23191
intro 23192
mp 1444 4115 23193
intro 23194
dne 23195
mp 1442 23190 23196
intro 23197
mp 1444 4115 16784
intro 23199
dne 23200
mp 254 23198 23201
intro 23202
mp 1445 23203 4115
mp 16809 4115 23204
intro 23205
gen 23206
mp 1447 4115 23207
intro 23208
dne 23209
mp 13899 4115 23210
intro 23211
gen 23212
mp 1450 4115 23213
intro 23214
dne 23215
intro 23216
gen 23217
mp 1454 23177 23218
intro 23219
imp 204 89
spec 631 1 4115
spec 630 5 23222
mp 23221 23223 4115
mp 186 4115 23224
intro 23225
dne 23226
intro 23227
gen 23228
gen 23229
mp 1427 23220 23230
intro 23231
* 55 51
= 23233 1
+ 0 5
= 23235 5
= 6467 17
= 23233 5
imp 13903 1341
imp 1180 1401
imp 23240 89
imp 23241 89
imp 13905 23242
imp 23243 89
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
all 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 4125 23256
imp 23257 89
imp 23239 23258
imp 23259 89
imp 23238 23260
imp 1512 23261
imp 938 23262
imp 1547 23263
imp 23237 23264
= 1343 112
imp 2576 1341
imp 1906 1401
imp 23268 89
imp 23269 89
imp 2582 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
imp 2581 23284
imp 23285 89
imp 23267 23286
imp 23287 89
imp 1394 23288
imp 1109 23289
imp 1392 23290
imp 17006 23291
imp 23266 23292
all 23293
+ 0 127
= 23295 127
imp 15105 1341
imp 1613 1401
imp 23298 89
imp 23299 89
imp 15111 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
imp 23311 89
all 23312
imp 23313 89
imp 15110 23314
imp 23315 89
imp 23297 23316
imp 23317 89
imp 1394 23318
imp 11470 23319
imp 1392 23320
imp 1368 23321
imp 23296 23322
all 23323
all 23324
imp 15151 1341
imp 3364 1401
imp 23327 89
imp 23328 89
imp 15157 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 15156 23343
imp 23344 89
imp 23326 23345
imp 23346 89
imp 1394 23347
imp 1109 23348
imp 1392 23349
imp 1040 23350
imp 15080 23351
all 23352
all 23353
all 23354
imp 15197 1212
imp 1392 1300
imp 23357 89
imp 23358 89
imp 1257 23359
imp 23360 89
imp 23361 89
imp 15203 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 15202 23376
imp 23377 89
imp 23356 23378
imp 23379 89
imp 1206 23380
imp 1109 23381
imp 1392 23382
imp 1180 23383
imp 13905 23384
all 23385
all 23386
all 23387
all 23388
spec 19010 0 19011
spec 23389 51 23390
spec 23355 5 23391
spec 23325 1 23392
spec 23294 51 23393
spec 23265 1 23394
spec 3 5 4115
mp 23236 23395 23396
mp 952 23397 4115
mp 938 23398 4115
mp 952 23399 4115
* 240 51
= 23401 1
= 23401 52
refl 23233
law 23404
subst 23403 55 1 21820 23405
subst 23402 52 1 10207 23406
mp 23234 23400 23407
mp 15101 4115 23408
intro 23409
gen 23410
mp 987 16939 23411
intro 23412
dne 23413
gen 23414
mp 1423 23232 23415
intro 23416
spec 181 584 4115
imp 2760 6373
imp 4286 23419
= 4370 17
imp 23421 89
all 23422
imp 23423 89
imp 108 6830
imp 23424 23425
all 23426
spec 125 861 4115
spec 23427 274 23428
spec 23420 584 23429
mp 1211 23430 4115
mp 1218 23431 22439
mp 18939 23418 23432
intro 23433
dne 23434
intro 23435
mp 1213 4115 23436
+ 762 584
= 23438 795
imp 10922 14534
imp 23440 89
imp 23441 89
imp 2278 23442
imp 23443 89
imp 23444 89
imp 3364 23445
imp 23446 89
imp 23447 89
imp 23439 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
spec 1318 112 4115
= 4601 762
= 1207 1588
imp 23462 89
all 23463
imp 23464 89
+ 1593 591
= 17 23466
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
imp 23465 23471
imp 23472 89
imp 23473 89
imp 1585 23474
imp 23475 89
imp 23476 89
imp 254 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
all 23483
imp 23484 89
imp 20300 89
imp 11387 23486
imp 23487 89
imp 23488 89
imp 1648 23489
imp 23490 89
imp 23491 89
imp 23485 23492
imp 23493 89
imp 23494 89
imp 23461 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
spec 23457 17 4115
= 4606 591
= 3330 1623
imp 23506 89
all 23507
imp 23508 89
+ 1628 584
= 17 23510
imp 23511 89
all 23512
imp 23513 89
imp 23514 89
imp 23509 23515
imp 23516 89
imp 23517 89
imp 1620 23518
imp 23519 89
imp 23520 89
imp 254 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 20293 89
imp 11470 23530
imp 23531 89
imp 23532 89
imp 1180 23533
imp 23534 89
imp 23535 89
imp 23529 23536
imp 23537 89
imp 23538 89
imp 23505 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
spec 23501 5 4115
spec 23542 1 4115
mp 1144 4115 4115
mp 1180 4115 4115
mp 1206 22746 4115
intro 23549
mp 1727 14671 23550
intro 23551
mp 1844 23548 23552
intro 23553
mp 1847 23547 23554
intro 23555
mp 1850 23546 23556
intro 23557
mp 23544 23545 23558
intro 23559
mp 23503 23504 23560
intro 23561
mp 23459 23460 23562
intro 23563
intro 23564
mp 1321 23437 23565
intro 23566
intro 23567
intro 23568
intro 23569
intro 23570
intro 23571
gen 23572
gen 23573
gen 23574
gen 23575
gen 23576
gen 23577
gen 23578
mp 1336 23417 23579
intro 23580
intro 4246
mp 1001 4115 23582
spec 181 5 4115
imp 108 3890
imp 1841 23585
spec 16553 1 16554
spec 23586 5 23587
mp 186 23588 4115
mp 204 23589 4115
mp 18792 23584 23590
intro 23591
dne 23592
intro 23593
mp 1136 23583 23594
intro 23595
intro 23596
gen 23597
gen 23598
mp 1142 23581 23599
intro 23600
imp 362 354
spec 206 5 4115
spec 23602 1 23603
mp 200 23604 4115
imp 9204 89
spec 9203 1 4115
intro 4115
mp 990 4115 23608
mp 117 4115 4115
intro 23610
dne 23611
intro 23612
mp 991 23609 23613
intro 23614
mp 994 23607 23615
intro 23616
mp 23606 4115 23617
intro 23618
gen 23619
mp 203 23605 23620
intro 23621
dne 23622
mp 997 4115 23623
intro 23624
= 7412 5
imp 204 23626
imp 108 1000
imp 23628 89
imp 23627 23629
imp 23630 89
spec 995 0 4115
= 7414 1
spec 214 1 4115
spec 213 5 23634
mp 204 23635 4115
mp 108 23636 4115
subst 23633 1 5 23637 7418
intro 23638
mp 23627 4115 23639
mp 23628 23640 23582
intro 23641
mp 23631 23632 23642
intro 23643
mp 997 4115 23644
intro 23645
mp 200 23625 23646
intro 23647
dne 23648
gen 23649
gen 23650
mp 999 23601 23651
intro 23652
imp 1478 89
all 23654
imp 23655 89
imp 988 23656
all 23657
imp 1451 89
all 23659
imp 23660 89
ind 988
spec 23659 51 4115
mp 938 23663 4115
intro 23664
mp 23661 23662 23665
imp 19347 89
all 23667
imp 23668 89
spec 23667 58 4115
s 11391
+ 23671 1
= 23672 2438
imp 23673 89
all 23674
imp 23675 89
+ 2443 11391
= 17 23677
imp 23678 89
all 23679
imp 23680 89
imp 23681 89
imp 23676 23682
imp 23683 89
imp 23684 89
imp 5384 23685
imp 23686 89
imp 23687 89
imp 254 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 1512 23696
spec 984 5 4115
spec 23697 1 23698
mp 952 23699 4115
mp 982 23670 23700
intro 23701
mp 23669 4115 23702
intro 23703
gen 23704
mp 987 4115 23705
intro 23706
dne 23707
intro 23708
gen 23709
mp 23658 23666 23710
mp 989 23653 23711
intro 23712
* 635 127
s 23714
+ 23715 1
= 23716 2438
imp 23717 89
all 23718
imp 23719 89
+ 2443 23714
= 17 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 23720 23726
imp 23727 89
imp 23728 89
imp 5384 23729
imp 23730 89
imp 23731 89
imp 254 23732
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
all 23738
imp 23739 89
* 861 274
s 23741
+ 23742 1
= 23743 5535
imp 23744 89
all 23745
imp 23746 89
+ 5540 23741
= 17 23748
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
imp 23747 23753
imp 23754 89
imp 23755 89
imp 5532 23756
imp 23757 89
imp 23758 89
imp 254 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
all 23765
imp 23766 89
= 7 453
imp 23768 89
all 23769
imp 23770 89
* 1 453
+ 23772 5
= 584 23773
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 23771 23778
imp 23779 89
imp 23780 273
imp 5529 23781
all 23782
all 23783
imp 23784 89
imp 23755 23785
imp 23786 89
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
all 23791
imp 600 273
imp 3428 23793
all 23794
all 23795
imp 23796 89
imp 16043 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
* 373 17
= 795 764
imp 23807 89
all 23808
imp 23809 89
imp 23810 89
imp 761 23811
imp 23812 89
imp 23813 273
imp 755 23814
all 23815
all 23816
imp 23817 89
imp 751 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
all 23826
all 23827
spec 787 5 4115
spec 23828 1 23829
spec 785 373 23830
spec 23805 23806 23831
* 1048 584
s 23833
+ 23834 1
= 23835 3434
imp 23836 89
all 23837
imp 23838 89
+ 3439 23833
= 17 23840
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 23839 23845
imp 23846 89
imp 23847 89
imp 3431 23848
imp 23849 89
imp 23850 89
imp 254 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
* 1013 591
s 23860
+ 23861 1
= 23862 6114
imp 23863 89
all 23864
imp 23865 89
+ 6119 23860
= 17 23867
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
imp 23866 23872
imp 23873 89
imp 23874 89
imp 8089 23875
imp 23876 89
imp 23877 89
imp 254 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
= 112 247
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
imp 245 23891
imp 23892 89
= 274 916
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
imp 915 23898
imp 23899 89
imp 16388 23900
imp 3428 23901
all 23902
all 23903
= 112 23840
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
imp 23839 23909
imp 23910 89
imp 23911 89
imp 23904 23912
imp 23913 89
imp 23914 89
imp 23893 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
spec 23884 5 4115
spec 23918 1 4115
= 239 16836
imp 23923 89
all 23924
imp 23925 89
+ 16841 51
= 127 23927
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
imp 23926 23932
imp 23933 89
= 231 861
imp 23935 89
all 23936
imp 23937 89
= 231 1048
imp 23939 89
all 23940
imp 23941 89
* 51 127
s 23943
= 7 23944
imp 23945 89
all 23946
imp 23947 89
* 1 23944
+ 23949 5
= 274 23950
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
imp 23948 23955
imp 23956 89
imp 23957 16833
imp 23942 23958
spec 23783 0 4115
spec 23959 51 23960
spec 314 274 4115
mp 23938 23961 23962
mp 23934 23963 4115
mp 254 4115 23964
= 5 591
imp 23966 89
* 278 274
s 23968
= 911 23969
imp 23970 89
all 23971
imp 23972 89
* 1 23969
+ 23974 909
= 584 23975
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 23973 23980
imp 23981 89
= 17936 1013
imp 23983 89
all 23984
imp 23985 89
= 17153 1153
imp 23987 89
all 23988
imp 23989 89
* 5471 584
s 23991
= 7 23992
imp 23993 89
all 23994
imp 23995 89
* 1 23992
+ 23997 5
= 591 23998
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
imp 23996 24003
imp 24004 89
* 5471 127
s 24006
= 7 24007
imp 24008 89
all 24009
imp 24010 89
* 1 24007
+ 24012 5
= 274 24013
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
imp 24011 24018
imp 24019 89
imp 24005 24020
imp 23990 24021
imp 771 23780
imp 6108 24023
all 24024
spec 24025 6 4115
spec 24022 58 24026
= 17153 6
imp 24028 89
all 24029
imp 24030 89
imp 3890 24031
spec 175 6 4115
spec 24032 591 24033
mp 1079 24034 4115
mp 23986 24027 24035
= 737 795
imp 24037 89
all 24038
imp 24039 89
* 373 584
s 24041
= 7 24042
imp 24043 89
all 24044
imp 24045 89
* 1 24042
+ 24047 5
= 591 24048
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
imp 24046 24053
imp 24054 89
= 23038 23992
imp 24056 89
all 24057
imp 24058 89
+ 23997 3037
= 591 24060
imp 24061 89
all 24062
imp 24063 89
imp 24064 89
imp 24059 24065
imp 24066 89
imp 24055 24067
imp 24040 24068
* 278 591
s 24070
= 911 24071
imp 24072 89
all 24073
imp 24074 89
* 1 24071
+ 24076 909
= 762 24077
imp 24078 89
all 24079
imp 24080 89
imp 24081 89
imp 24075 24082
imp 24083 89
imp 771 24084
imp 1008 24085
all 24086
spec 24087 5 4115
spec 24069 1 24088
mp 1079 24089 4115
all 24025
imp 2027 805
all 24092
all 24093
= 737 1153
imp 24095 89
all 24096
imp 24097 89
imp 696 24055
imp 24098 24099
imp 24094 24100
* 168 795
s 24102
= 7 24103
imp 24104 89
all 24105
imp 24106 89
* 1 24103
+ 24108 5
= 1004 24109
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
imp 24107 24114
imp 24115 89
imp 24116 771
imp 1693 24117
all 24118
all 24119
imp 23780 771
imp 6108 24121
imp 24120 24122
all 24123
* 168 1004
s 24125
= 7 24126
imp 24127 89
all 24128
imp 24129 89
* 1 24126
+ 24131 5
= 1145 24132
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
imp 24130 24137
imp 24138 89
imp 24139 804
imp 583 24140
all 24141
all 24142
imp 600 804
imp 812 24144
imp 24143 24145
all 24146
all 24147
* 168 1145
s 24149
= 7 24150
imp 24151 89
all 24152
imp 24153 89
* 1 24150
+ 24155 5
= 1266 24156
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
imp 24154 24161
imp 24162 89
= 1004 593
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
imp 590 24168
imp 24169 89
imp 24163 24170
imp 583 24171
all 24172
all 24173
= 762 715
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
imp 713 24179
imp 24180 89
imp 24181 24116
imp 812 24182
imp 24174 24183
all 24184
all 24185
all 24186
* 168 1266
s 24188
= 7 24189
imp 24190 89
all 24191
imp 24192 89
* 1 24189
+ 24194 5
= 1229 24195
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 24193 24200
imp 24201 89
imp 24202 600
imp 583 24203
all 24204
all 24205
imp 819 24139
imp 812 24207
imp 24206 24208
all 24209
all 24210
all 24211
all 24212
= 1258 797
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
imp 794 24218
imp 24219 89
imp 24220 600
imp 583 24221
all 24222
all 24223
= 1266 593
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
imp 590 24229
imp 24230 89
imp 819 24231
imp 812 24232
imp 24224 24233
all 24234
all 24235
all 24236
all 24237
all 24238
spec 828 274 4115
spec 24239 127 24240
spec 24213 112 24241
spec 24187 17 24242
spec 24148 1048 24243
spec 24124 5 24244
spec 24101 1 24245
mp 24091 24246 4115
mp 5529 24247 4115
mp 273 24248 4115
mp 23780 24090 24249
mp 23982 24036 24250
intro 24251
= 25 762
imp 24253 89
all 24254
imp 24255 89
imp 7147 89
imp 24257 3890
imp 121 24258
spec 210 5 4115
spec 24259 591 24260
= 737 6
imp 24262 89
all 24263
imp 24264 89
imp 24265 121
spec 342 5 4115
spec 24266 591 24267
mp 5529 24268 4115
mp 24256 24261 24269
mp 23967 24270 4115
mp 1079 24252 24271
mp 923 4115 24272
intro 24273
s 7368
+ 24275 1
s 6
* 24277 127
s 24278
= 24276 24279
imp 24280 89
all 24281
imp 24282 89
* 1 24279
+ 24284 7368
= 274 24285
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
imp 24283 24290
imp 24291 89
subst 13739 5 591 4115 13778
+ 1155 1
* 2031 127
s 24295
= 24294 24296
imp 24297 89
all 24298
imp 24299 89
* 1 24296
+ 24301 1154
= 274 24302
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 24300 24307
imp 24308 89
= 7 19504
imp 24310 89
all 24311
imp 24312 89
* 1 19504
+ 24314 5
= 127 24315
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
imp 24313 24320
imp 24321 89
= 1207 19504
imp 24323 89
all 24324
imp 24325 89
+ 24314 591
= 127 24327
imp 24328 89
all 24329
imp 24330 89
imp 24331 89
imp 24326 24332
imp 24333 89
= 4282 19530
imp 24335 89
all 24336
imp 24337 89
* 1 19530
+ 24339 762
= 274 24340
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 24338 24345
imp 24346 89
= 7 19530
imp 24348 89
all 24349
imp 24350 89
+ 24339 5
= 274 24352
imp 24353 89
all 24354
imp 24355 89
imp 24356 89
imp 24351 24357
imp 24358 89
imp 24359 22522
imp 24347 24360
= 169 11942
imp 24362 89
all 24363
imp 24364 89
* 1 11942
+ 24366 17
= 584 24367
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
imp 24365 24372
imp 24373 89
= 7 11942
imp 24375 89
all 24376
imp 24377 89
+ 24366 5
= 584 24379
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 24378 24384
imp 24385 89
imp 24386 104
imp 24374 24387
all 24388
= 169 24042
imp 24390 89
all 24391
imp 24392 89
+ 24047 17
= 591 24394
imp 24395 89
all 24396
imp 24397 89
imp 24398 89
imp 24393 24399
imp 24400 89
imp 24055 104
imp 24401 24402
all 24403
all 24404
= 762 534
imp 24406 89
all 24407
imp 24408 89
imp 24409 89
imp 532 24410
imp 24411 89
= 762 689
imp 24413 89
all 24414
imp 24415 89
imp 24416 89
imp 688 24417
imp 24418 89
imp 24419 104
imp 24412 24420
all 24421
all 24422
all 24423
spec 702 112 4115
spec 24424 17 24425
spec 24405 591 24426
spec 24389 584 24427
spec 24361 1 24428
= 1207 10381
imp 24430 89
all 24431
imp 24432 89
* 1 10381
+ 24434 591
= 584 24435
imp 24436 89
all 24437
imp 24438 89
imp 24439 89
imp 24433 24440
imp 24441 89
= 4282 1013
imp 24443 89
all 24444
imp 24445 89
= 4370 1153
imp 24447 89
all 24448
imp 24449 89
= 7 10490
imp 24451 89
all 24452
imp 24453 89
* 1 10490
+ 24455 5
= 591 24456
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
imp 24454 24461
imp 24462 89
imp 24463 24359
imp 24450 24464
spec 24025 591 4115
spec 24465 584 24466
spec 92 1048 4115
mp 24446 24467 24468
mp 24442 24469 4115
mp 24334 24429 24470
= 169 497
imp 24472 89
all 24473
imp 24474 89
* 1 497
+ 24476 17
= 274 24477
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 24475 24482
imp 24483 89
subst 24484 5 591 4115 4115
mp 24322 24471 24485
subst 24309 584 1 24486 4115
subst 24292 591 5 24293 24487
mp 923 4115 24488
intro 24489
mp 23967 24274 24490
intro 24491
dne 24492
intro 24493
intro 24494
gen 24495
gen 24496
mp 5532 4115 24497
mp 23755 24498 4115
intro 24499
mp 23758 23965 24500
intro 24501
mp 23761 23922 24502
intro 24503
mp 23920 23921 24504
intro 24505
intro 24506
mp 23784 4115 4115
intro 24508
intro 24509
mp 23786 4115 24510
intro 24511
dne 24512
mp 23784 24507 24513
intro 24514
mp 23755 4115 4115
intro 24516
intro 24517
mp 23786 4115 24518
intro 24519
dne 24520
mp 23755 24515 24521
intro 24522
mp 23787 24523 4115
mp 23886 4115 24524
intro 24525
gen 24526
mp 23789 4115 24527
intro 24528
dne 24529
mp 23859 4115 24530
intro 24531
gen 24532
mp 23792 23832 24533
intro 24534
dne 24535
intro 24536
mp 751 4115 4115
intro 24538
intro 24539
mp 942 4115 24540
intro 24541
dne 24542
mp 751 24537 24543
intro 24544
mp 941 4115 4115
intro 24546
intro 24547
mp 942 4115 24548
intro 24549
dne 24550
mp 941 24545 24551
intro 24552
mp 943 4115 4115
intro 24554
intro 24555
mp 945 4115 24556
intro 24557
dne 24558
mp 943 24553 24559
intro 24560
mp 945 4115 16784
intro 24562
dne 24563
mp 254 24561 24564
intro 24565
mp 946 24566 4115
mp 23767 4115 24567
intro 24568
gen 24569
mp 948 4115 24570
intro 24571
dne 24572
mp 23740 4115 24573
intro 24574
gen 24575
mp 951 4115 24576
intro 24577
dne 24578
intro 24579
gen 24580
gen 24581
mp 985 23713 24582
intro 24583
= 51 247
imp 24585 89
all 24586
imp 24587 89
imp 24588 89
imp 245 24589
imp 24590 89
= 51 266
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 264 24596
imp 24597 89
= 51 916
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
imp 915 24603
imp 24604 89
imp 24598 24605
imp 258 24606
all 24607
all 24608
imp 24591 89
imp 24609 24610
imp 24611 89
imp 24612 89
imp 24591 24613
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
spec 936 51 4115
s 15073
= 239 24620
imp 24621 89
all 24622
imp 24623 89
* 1 24620
+ 24625 51
= 51 24626
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 24624 24631
imp 24632 89
* 168 51
s 24634
= 7 24635
imp 24636 89
all 24637
imp 24638 89
* 1 24635
+ 24640 5
= 51 24641
imp 24642 89
all 24643
imp 24644 89
imp 24645 89
imp 24639 24646
imp 24647 89
* 278 51
s 24649
= 911 24650
imp 24651 89
all 24652
imp 24653 89
* 1 24650
+ 24655 909
= 51 24656
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
imp 24654 24661
imp 24662 89
imp 24648 24663
imp 258 24664
all 24665
all 24666
imp 24633 89
imp 24667 24668
imp 24669 89
imp 24670 89
imp 24633 24671
imp 24672 89
spec 24616 51 4115
+ 238 0
= 24675 24620
spec 24622 0 4115
= 24675 1
+ 51 51
= 1 24620
= 24620 1
= 1 24679
= 24679 1
+ 51 0
s 24684
= 24685 193
refl 24685
law 24687
subst 24686 24684 51 18685 24688
addS 51 0
law 24690
subst 24683 24685 238 24689 24691
refl 24679
law 24693
subst 24682 24679 238 24692 24694
= 24620 193
refl 24620
law 24697
subst 24696 15073 51 15074 24698
subst 24681 238 24679 24695 24699
subst 24680 24620 24679 24700 24698
+ 24679 0
add0 24679
law 24703
= 24675 7412
refl 24675
law 24706
subst 24705 238 24679 24695 24707
subst 24678 24702 24679 24704 24708
subst 24678 24679 24620 24701 24709
mp 24676 24677 24710
intro 24711
mp 24624 4115 24712
* 0 24620
+ 24714 51
= 51 24715
spec 24628 0 4115
= 1 24715
= 24715 1
+ 0 51
spec 3 51 4115
= 24715 7356
= 24714 1
* 0 24679
spec 49 24679 4115
= 24714 48
refl 24714
law 24727
subst 24726 24620 24679 24700 24728
subst 24723 24724 0 24725 24729
refl 24715
law 24731
subst 24722 24714 0 24730 24732
subst 24719 24720 51 24721 24733
subst 24718 24715 51 24734 24732
mp 24716 24717 24735
intro 24736
mp 24630 24713 24737
intro 24738
mp 24633 4115 24739
imp 97 3890
imp 13903 24741
spec 16553 0 16554
spec 24742 5 24743
mp 258 24744 4115
spec 97 5 4115
mp 15079 24745 24746
mp 18792 23584 24747
intro 24748
dne 24749
intro 24750
intro 24751
gen 24752
gen 24753
mp 24667 4115 24754
mp 24633 24755 24739
intro 24756
mp 24670 24740 24757
intro 24758
mp 24673 24674 24759
intro 24760
mp 24618 24619 24761
intro 24762
mp 938 24584 24763
intro 24764
imp 2370 89
all 24766
imp 24767 89
imp 906 24768
all 24769
imp 2356 89
all 24771
imp 24772 89
ind 906
spec 24771 51 4115
spec 309 1 4115
mp 309 24775 24776
intro 24777
mp 24773 24774 24778
imp 2463 89
all 24780
imp 24781 89
spec 24780 7360 4115
s 10289
+ 24784 1
= 24785 2438
imp 24786 89
all 24787
imp 24788 89
+ 2443 10289
= 17 24790
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 24789 24795
imp 24796 89
imp 24797 89
imp 2436 24798
imp 24799 89
imp 24800 89
imp 254 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 2400 24809
imp 755 3918
all 24811
all 24812
imp 24813 849
imp 24814 89
imp 24815 89
imp 254 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
= 16094 874
imp 24825 89
all 24826
imp 24827 89
+ 879 13394
= 17 24829
imp 24830 89
all 24831
imp 24832 89
imp 24833 89
imp 24828 24834
imp 24835 89
imp 24836 89
imp 15511 24837
imp 24838 89
imp 24839 89
imp 254 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 24824 24848
all 24849
spec 902 17 4115
spec 24850 5 24851
spec 24810 1 24852
mp 860 24853 4115
mp 899 24783 24854
intro 24855
mp 24782 4115 24856
intro 24857
gen 24858
mp 905 4115 24859
intro 24860
dne 24861
intro 24862
gen 24863
mp 24770 24779 24864
gen 24865
mp 908 24765 24866
intro 24867
s 11525
+ 24869 1
= 24870 5535
imp 24871 89
all 24872
imp 24873 89
+ 5540 11525
= 17 24875
imp 24876 89
all 24877
imp 24878 89
imp 24879 89
imp 24874 24880
imp 24881 89
imp 24882 89
imp 15983 24883
imp 24884 89
imp 24885 89
imp 254 24886
imp 24887 89
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
all 24892
imp 24893 89
imp 24882 23785
imp 24895 89
imp 24896 89
all 24897
imp 24898 89
imp 24899 89
all 24900
spec 23805 15763 23831
s 11534
+ 24903 1
= 24904 3434
imp 24905 89
all 24906
imp 24907 89
+ 3439 11534
= 17 24909
imp 24910 89
all 24911
imp 24912 89
imp 24913 89
imp 24908 24914
imp 24915 89
imp 24916 89
imp 6052 24917
imp 24918 89
imp 24919 89
imp 254 24920
imp 24921 89
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
all 24926
imp 24927 89
s 13540
+ 24929 1
= 24930 6114
imp 24931 89
all 24932
imp 24933 89
+ 6119 13540
= 17 24935
imp 24936 89
all 24937
imp 24938 89
imp 24939 89
imp 24934 24940
imp 24941 89
imp 24942 89
imp 6111 24943
imp 24944 89
imp 24945 89
imp 254 24946
imp 24947 89
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
all 24952
imp 24953 89
= 274 4053
imp 24955 89
all 24956
imp 24957 89
imp 24958 89
imp 4052 24959
imp 24960 89
imp 16388 24961
imp 3428 24962
all 24963
all 24964
= 112 24909
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 24908 24970
imp 24971 89
imp 24972 89
imp 24965 24973
imp 24974 89
imp 24975 89
imp 23893 24976
imp 24977 89
imp 24978 89
all 24979
imp 24980 89
spec 24952 5 4115
spec 24979 1 4115
= 3905 23969
imp 24984 89
all 24985
imp 24986 89
+ 23974 3903
= 584 24988
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
imp 24987 24993
imp 24994 89
spec 24022 11567 24026
mp 23986 24996 24035
= 4048 23992
imp 24998 89
all 24999
imp 25000 89
+ 23997 4046
= 591 25002
imp 25003 89
all 25004
imp 25005 89
imp 25006 89
imp 25001 25007
imp 25008 89
imp 24055 25009
imp 24040 25010
= 5662 24071
imp 25012 89
all 25013
imp 25014 89
+ 24076 5660
= 762 25016
imp 25017 89
all 25018
imp 25019 89
imp 25020 89
imp 25015 25021
imp 25022 89
imp 771 25023
imp 1008 25024
all 25025
spec 25026 5 4115
spec 25011 1 25027
mp 1079 25028 4115
mp 23780 25029 24249
mp 24995 24997 25030
intro 25031
mp 1079 25032 24271
mp 3917 4115 25033
intro 25034
* 17 1004
s 25036
+ 25037 1
= 25038 24279
imp 25039 89
all 25040
imp 25041 89
+ 24284 25036
= 274 25043
imp 25044 89
all 25045
imp 25046 89
imp 25047 89
imp 25042 25048
imp 25049 89
= 4048 24296
imp 25051 89
all 25052
imp 25053 89
+ 24301 4046
= 274 25055
imp 25056 89
all 25057
imp 25058 89
imp 25059 89
imp 25054 25060
imp 25061 89
subst 25062 584 1 24486 4115
subst 25050 591 5 24293 25063
mp 3917 4115 25064
intro 25065
mp 23967 25035 25066
intro 25067
dne 25068
intro 25069
intro 25070
gen 25071
gen 25072
mp 15983 4115 25073
mp 24882 25074 4115
intro 25075
mp 24885 23965 25076
intro 25077
mp 24888 24983 25078
intro 25079
mp 24981 24982 25080
intro 25081
intro 25082
mp 24895 4115 24510
intro 25084
dne 25085
mp 23784 25083 25086
intro 25087
mp 24882 4115 4115
intro 25089
intro 25090
mp 24895 4115 25091
intro 25092
dne 25093
mp 24882 25088 25094
intro 25095
mp 24896 25096 4115
mp 24954 4115 25097
intro 25098
gen 25099
mp 24898 4115 25100
intro 25101
dne 25102
mp 24928 4115 25103
intro 25104
gen 25105
mp 24901 24902 25106
intro 25107
dne 25108
intro 25109
mp 850 4115 24540
intro 25111
dne 25112
mp 751 25110 25113
intro 25114
mp 848 4115 4115
intro 25116
intro 25117
mp 850 4115 25118
intro 25119
dne 25120
mp 848 25115 25121
intro 25122
mp 851 4115 4115
intro 25124
intro 25125
mp 853 4115 25126
intro 25127
dne 25128
mp 851 25123 25129
intro 25130
mp 853 4115 16784
intro 25132
dne 25133
mp 254 25131 25134
intro 25135
mp 854 25136 4115
mp 24894 4115 25137
intro 25138
gen 25139
mp 856 4115 25140
intro 25141
dne 25142
mp 15980 4115 25143
intro 25144
gen 25145
mp 859 4115 25146
intro 25147
dne 25148
intro 25149
gen 25150
gen 25151
gen 25152
mp 903 24868 25153
intro 25154
* 373 591
s 25156
= 7 25157
imp 25158 89
all 25159
imp 25160 89
* 1 25157
+ 25162 5
= 762 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
imp 25161 25168
imp 25169 89
imp 25170 89
all 25171
imp 804 89
all 25173
imp 25174 89
= 1004 266
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
imp 264 25180
imp 25181 89
imp 25182 89
all 25183
imp 25184 89
all 25185
spec 410 584 4115
spec 25186 274 25187
spec 25175 5 25188
= 169 25157
imp 25190 89
all 25191
imp 25192 89
+ 25162 17
= 762 25194
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
imp 25193 25199
imp 25200 89
* 633 762
s 25202
= 7 25203
imp 25204 89
all 25205
imp 25206 89
* 1 25203
+ 25208 5
= 795 25209
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
imp 25207 25214
imp 25215 89
* 633 584
s 25217
= 169 25218
imp 25219 89
all 25220
imp 25221 89
* 1 25218
+ 25223 17
= 591 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 25222 25229
imp 25230 89
= 7 25218
imp 25232 89
all 25233
imp 25234 89
+ 25223 5
= 591 25236
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
imp 25235 25241
imp 25242 89
imp 25243 104
imp 25231 25244
* 635 591
s 25246
= 169 25247
imp 25248 89
all 25249
imp 25250 89
* 1 25247
+ 25252 17
= 762 25253
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
imp 25251 25258
imp 25259 89
= 7 25247
imp 25261 89
all 25262
imp 25263 89
+ 25252 5
= 762 25265
imp 25266 89
all 25267
imp 25268 89
imp 25269 89
imp 25264 25270
imp 25271 89
imp 25272 104
imp 25260 25273
all 25274
* 373 762
s 25276
= 169 25277
imp 25278 89
all 25279
imp 25280 89
* 1 25277
+ 25282 17
= 795 25283
imp 25284 89
all 25285
imp 25286 89
imp 25287 89
imp 25281 25288
imp 25289 89
= 7 25277
imp 25291 89
all 25292
imp 25293 89
+ 25282 5
= 795 25295
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
imp 25294 25300
imp 25301 89
imp 25302 104
imp 25290 25303
all 25304
all 25305
= 1004 534
imp 25307 89
all 25308
imp 25309 89
imp 25310 89
imp 532 25311
imp 25312 89
= 1004 689
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
imp 688 25318
imp 25319 89
imp 25320 104
imp 25313 25321
all 25322
all 25323
all 25324
spec 702 274 4115
spec 25325 127 25326
spec 25306 17 25327
spec 25275 1 25328
spec 25245 5 25329
imp 25216 25243
imp 1687 25331
imp 755 24117
all 25333
spec 25334 17 4115
spec 25332 1 25335
mp 2021 25336 4115
mp 25170 25337 4115
mp 16503 25330 25338
mp 16673 25339 4115
subst 25216 1 5 25340 4115
mp 25201 4115 25341
intro 25342
gen 25343
mp 25172 25189 25344
intro 25345
dne 25346
intro 25347
intro 25348
intro 25349
gen 25350
gen 25351
gen 25352
gen 25353
gen 25354
gen 25355
gen 25356
mp 829 25155 25357
intro 25358
imp 436 358
imp 235 25360
all 25361
+ 4863 1
= 25363 5
imp 25364 89
all 25365
imp 25366 89
imp 25367 89
imp 25362 25368
imp 25369 89
imp 25370 89
imp 235 25371
imp 25372 89
imp 25373 89
all 25374
= 4866 5
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 361 25380
imp 25381 89
imp 25382 89
imp 235 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
spec 371 113 4115
spec 25388 5 25389
imp 804 273
imp 1482 25391
all 25392
all 25393
imp 25394 89
imp 1535 25395
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 771 722
imp 755 25404
all 25405
all 25406
imp 25407 89
all 25408
imp 9161 358
imp 235 25410
all 25411
imp 804 722
imp 1482 25413
all 25414
all 25415
imp 25416 89
all 25417
imp 25418 89
imp 2857 25419
imp 25412 25420
imp 235 25421
imp 24116 722
imp 583 25423
all 25424
all 25425
imp 25426 89
all 25427
imp 25428 89
imp 2760 25429
imp 361 25430
imp 235 25431
all 25432
= 1145 593
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
imp 590 25438
imp 25439 89
imp 25440 722
imp 583 25441
all 25442
all 25443
imp 25444 89
all 25445
imp 25446 89
imp 3808 25447
imp 361 25448
imp 235 25449
all 25450
all 25451
spec 735 127 4115
spec 25452 112 25453
spec 25433 17 25454
spec 25422 1 25455
mp 235 25456 4115
mp 25362 25457 4115
= 2248 4863
imp 25459 89
all 25460
imp 25461 89
= 1214 1881
imp 25463 89
all 25464
imp 25465 89
imp 25379 2857
imp 25466 25467
= 2756 17
imp 25469 89
all 25470
imp 25471 89
imp 108 2760
imp 25472 25473
all 25474
spec 125 127 4115
spec 25475 10329 25476
spec 25468 1 25477
= 10329 10329
spec 25460 5 4115
refl 10329
law 25481
mp 25479 25480 25482
intro 25483
mp 25462 25478 25484
mp 25367 25485 4115
mp 2252 25458 25486
imp 24116 273
imp 1079 25488
all 25489
all 25490
imp 25491 89
imp 16994 25492
imp 25493 89
imp 25494 89
all 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
= 634 23671
imp 25501 89
all 25502
imp 25503 89
* 1 23671
+ 25505 127
= 5 25506
imp 25507 89
all 25508
imp 25509 89
imp 25510 89
imp 25504 25511
imp 25512 89
= 127 23773
imp 25514 89
all 25515
imp 25516 89
imp 25517 89
imp 23771 25518
imp 25519 89
= 112 23773
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
imp 23771 25525
imp 25526 89
imp 25520 25527
imp 1482 25528
all 25529
all 25530
imp 25531 89
imp 25513 25532
imp 25533 89
imp 25534 89
all 25535
imp 9161 488
imp 235 25537
all 25538
= 8 584
imp 25540 89
all 25541
imp 25542 89
imp 25543 569
imp 235 25544
all 25545
s 11394
= 169 25547
imp 25548 89
all 25549
imp 25550 89
* 1 25547
+ 25552 17
= 5 25553
imp 25554 89
all 25555
imp 25556 89
imp 25557 89
imp 25551 25558
imp 25559 89
= 274 593
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 590 25565
imp 25566 89
imp 25567 607
imp 1079 25568
all 25569
all 25570
imp 25571 89
imp 25560 25572
imp 25573 89
imp 25574 89
all 25575
imp 25576 89
imp 354 25577
imp 25546 25578
imp 565 25579
imp 354 440
imp 235 25581
all 25582
= 5 16666
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
imp 16665 25588
imp 25589 89
= 584 764
imp 25591 89
all 25592
imp 25593 89
imp 25594 89
imp 761 25595
imp 25596 89
= 112 764
imp 25598 89
all 25599
imp 25600 89
imp 25601 89
imp 761 25602
imp 25603 89
imp 25597 25604
imp 583 25605
all 25606
all 25607
imp 25608 89
imp 25590 25609
imp 25610 89
imp 25611 89
all 25612
imp 25613 89
imp 436 25614
imp 25583 25615
imp 432 25616
all 25617
spec 623 1 4115
spec 622 5 25619
spec 25618 112 25620
spec 25580 17 25621
mp 319 25622 4115
mp 25539 25623 4115
= 4866 17
imp 25625 89
all 25626
imp 25627 89
= 113 1881
imp 25629 89
all 25630
imp 25631 89
= 128 12719
imp 25633 89
all 25634
imp 25635 89
+ 12719 1
= 25637 5
imp 25638 89
all 25639
imp 25640 89
imp 25641 707
imp 25636 25642
imp 108 2252
imp 9213 25644
all 25645
spec 125 17 4115
spec 25646 4863 25647
spec 25643 5 25648
+ 17 274
= 25650 4863
spec 25630 274 4115
spec 8977 274 8978
mp 25651 25652 25653
intro 25654
mp 25632 25649 25655
mp 25628 25656 4115
mp 117 25624 25657
= 3330 1050
imp 25659 89
all 25660
imp 25661 89
+ 1055 584
= 17 25663
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
imp 25662 25668
imp 25669 89
imp 24139 273
imp 1044 25671
all 25672
all 25673
imp 25674 89
imp 25670 25675
imp 25676 89
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
all 25681
imp 25682 89
spec 25681 1 4115
imp 804 25527
imp 1482 25685
all 25686
all 25687
imp 25688 89
imp 25513 25689
imp 25690 89
spec 25495 17 4115
mp 25513 4115 4115
= 274 24048
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
imp 24046 25698
imp 25699 89
= 127 24048
imp 25701 89
all 25702
imp 25703 89
imp 25704 89
imp 24046 25705
imp 25706 89
imp 25700 25707
imp 4806 25708
= 274 764
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
imp 761 25714
imp 25715 89
imp 25597 25716
imp 1044 25717
all 25718
spec 25719 5 4115
spec 25709 1 25720
mp 1482 25721 4115
* 373 795
s 25723
= 7 25724
imp 25725 89
all 25726
imp 25727 89
* 1 25724
+ 25729 5
= 1004 25730
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
imp 25728 25735
imp 25736 89
imp 25737 25700
imp 4806 25738
imp 24139 25597
imp 1044 25740
all 25741
spec 25742 5 4115
spec 25739 1 25743
mp 1482 25744 4115
mp 804 25745 4115
mp 25520 25722 25746
intro 25747
intro 25748
gen 25749
gen 25750
mp 25688 25693 25751
intro 25752
mp 25691 25692 25753
intro 25754
mp 25497 25684 25755
intro 25756
intro 25757
mp 25531 4115 4115
intro 25759
intro 25760
mp 25533 4115 25761
intro 25762
dne 25763
mp 25531 25758 25764
intro 25765
intro 25693
intro 25767
mp 25533 4115 25768
intro 25769
dne 25770
mp 25513 25766 25771
intro 25772
mp 25534 25773 4115
mp 25683 4115 25774
intro 25775
gen 25776
mp 25536 25658 25777
intro 25778
dne 25779
mp 25500 4115 25780
intro 25781
gen 25782
mp 25409 25487 25783
intro 25784
dne 25785
intro 25786
mp 25367 4115 4115
intro 25788
intro 25789
mp 25369 4115 25790
intro 25791
dne 25792
mp 25367 25787 25793
intro 25794
mp 25362 4115 4115
intro 25796
intro 25797
mp 25369 4115 25798
intro 25799
dne 25800
mp 25362 25795 25801
intro 25802
mp 25370 4115 4115
intro 25804
intro 25805
mp 25372 4115 25806
intro 25807
dne 25808
mp 25370 25803 25809
intro 25810
mp 235 4115 4115
intro 25812
intro 25813
mp 25372 4115 25814
intro 25815
dne 25816
mp 235 25811 25817
intro 25818
mp 25373 25819 4115
mp 25403 4115 25820
intro 25821
gen 25822
mp 25375 25390 25823
intro 25824
dne 25825
gen 25826
gen 25827
gen 25828
gen 25829
mp 788 25359 25830
intro 25831
imp 771 25527
imp 14898 25833
all 25834
all 25835
imp 25836 89
all 25837
imp 25838 89
imp 354 25839
all 25840
spec 25840 5 4115
spec 92 5 4115
mp 18797 25842 25843
intro 25844
= 169 633
imp 25846 89
all 25847
imp 25848 89
imp 25849 25833
all 25850
all 25851
imp 25852 89
all 25853
imp 25854 89
imp 495 25855
imp 25840 25856
all 25857
imp 258 723
all 25859
all 25860
imp 25861 89
all 25862
imp 25863 89
imp 15079 25864
ind 25840
= 0 266
imp 25867 89
all 25868
imp 25869 89
imp 25870 89
imp 264 25871
imp 25872 89
imp 23780 25873
imp 258 25874
all 25875
all 25876
spec 25862 0 4115
mp 25877 25878 24754
intro 25879
intro 25880
mp 25865 25866 25881
mp 354 4115 4115
imp 804 607
imp 5467 25884
all 25885
all 25886
imp 25887 89
all 25888
imp 25889 89
imp 24055 89
all 25891
imp 771 89
all 25893
imp 25894 89
= 795 266
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
imp 264 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
all 25905
spec 410 274 4115
spec 25906 127 25907
spec 25895 5 25908
imp 24116 25604
imp 865 25910
all 25911
all 25912
imp 25913 89
all 25914
imp 25915 89
* 633 274
s 25917
= 169 25918
imp 25919 89
all 25920
imp 25921 89
* 1 25918
+ 25923 17
= 5 25924
imp 25925 89
all 25926
imp 25927 89
imp 25928 89
imp 25922 25929
imp 25930 89
imp 25716 25604
imp 755 25932
all 25933
all 25934
imp 25935 89
imp 25931 25936
imp 25937 89
imp 25938 89
all 25939
= 59 584
imp 25941 89
all 25942
imp 25943 89
imp 9161 25944
imp 235 25945
all 25946
* 635 584
s 25948
= 169 25949
imp 25950 89
all 25951
imp 25952 89
* 1 25949
+ 25954 17
= 5 25955
imp 25956 89
all 25957
imp 25958 89
imp 25959 89
imp 25953 25960
imp 25961 89
= 584 797
imp 25963 89
all 25964
imp 25965 89
imp 25966 89
imp 794 25967
imp 25968 89
= 112 797
imp 25970 89
all 25971
imp 25972 89
imp 25973 89
imp 794 25974
imp 25975 89
imp 25969 25976
imp 1482 25977
all 25978
all 25979
imp 25980 89
imp 25962 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
imp 9161 25986
imp 25947 25987
imp 3898 25988
= 59 591
imp 25990 89
all 25991
imp 25992 89
imp 354 25993
imp 235 25994
all 25995
= 5 25194
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
imp 25193 26001
imp 26002 89
= 591 24109
imp 26004 89
all 26005
imp 26006 89
imp 26007 89
imp 24107 26008
imp 26009 89
= 112 24109
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
imp 24107 26015
imp 26016 89
imp 26010 26017
imp 583 26018
all 26019
all 26020
imp 26021 89
imp 26003 26022
imp 26023 89
imp 26024 89
all 26025
imp 26026 89
imp 25543 26027
imp 25996 26028
imp 4045 26029
all 26030
= 762 593
imp 26032 89
all 26033
imp 26034 89
imp 26035 89
imp 590 26036
imp 26037 89
imp 26038 607
imp 583 26039
all 26040
all 26041
imp 26042 89
imp 579 26043
imp 26044 89
imp 26045 89
all 26046
imp 26047 89
imp 354 26048
imp 572 26049
imp 565 26050
all 26051
all 26052
spec 623 5 4115
spec 26053 112 26054
spec 26031 17 26055
spec 25989 1 26056
mp 432 26057 4115
= 8 591
imp 26059 89
all 26060
imp 26061 89
imp 26062 25944
imp 235 26063
spec 26064 1 4115
mp 235 26065 4115
imp 2252 108
imp 9208 26067
spec 125 1 4115
spec 124 112 26069
spec 26068 274 26070
mp 436 26071 4115
mp 15291 26072 4115
mp 25543 26066 26073
intro 26074
intro 26075
gen 26076
mp 443 26058 26077
imp 3808 108
imp 24256 26079
spec 124 584 26069
spec 26080 112 26081
* 633 591
s 26083
= 7 26084
imp 26085 89
all 26086
imp 26087 89
* 1 26084
+ 26089 5
= 762 26090
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 26088 26095
imp 26096 89
= 8 762
imp 26098 89
all 26099
imp 26100 89
imp 26097 26101
= 8 795
imp 26103 89
all 26104
imp 26105 89
imp 804 26106
all 26107
= 8 1004
imp 26109 89
all 26110
imp 26111 89
imp 25182 26112
all 26113
all 26114
spec 628 584 4115
spec 26115 274 26116
spec 26108 17 26117
spec 26102 1 26118
mp 24055 26119 4115
mp 26062 26082 26120
mp 7702 26121 4115
mp 436 26078 26122
imp 24139 25976
imp 2433 26124
all 26125
all 26126
imp 26127 89
all 26128
imp 26129 89
spec 26128 1 4115
= 5 274
imp 26132 89
= 584 25295
imp 26134 89
all 26135
imp 26136 89
imp 26137 89
imp 25294 26138
imp 26139 89
= 127 25295
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 25294 26145
imp 26146 89
imp 26140 26147
imp 4751 26148
= 274 24109
imp 26150 89
all 26151
imp 26152 89
imp 26153 89
imp 24107 26154
imp 26155 89
imp 26010 26156
imp 1079 26157
all 26158
spec 26159 5 4115
spec 26149 1 26160
mp 755 26161 4115
* 373 1004
s 26163
= 7 26164
imp 26165 89
all 26166
imp 26167 89
* 1 26164
+ 26169 5
= 1145 26170
imp 26171 89
all 26172
imp 26173 89
imp 26174 89
imp 26168 26175
imp 26176 89
imp 26177 26140
imp 4751 26178
imp 24163 26010
imp 1079 26180
all 26181
spec 26182 5 4115
spec 26179 1 26183
mp 755 26184 4115
mp 24116 26185 4115
mp 25716 26162 26186
intro 26187
spec 24259 274 24260
spec 24266 274 24267
mp 865 26190 4115
mp 13746 26189 26191
mp 26133 26192 4115
mp 755 26188 26193
mp 25604 4115 26194
intro 26195
* 6 762
s 26197
= 169 26198
imp 26199 89
all 26200
imp 26201 89
* 1 26198
+ 26203 17
= 127 26204
imp 26205 89
all 26206
imp 26207 89
imp 26208 89
imp 26202 26209
imp 26210 89
subst 13739 5 274 4115 13778
* 861 795
s 26213
= 7 26214
imp 26215 89
all 26216
imp 26217 89
* 1 26214
+ 26219 5
= 1004 26220
imp 26221 89
all 26222
imp 26223 89
imp 26224 89
imp 26218 26225
imp 26226 89
* 1048 762
s 26228
= 7 26229
imp 26230 89
all 26231
imp 26232 89
* 1 26229
+ 26234 5
= 127 26235
imp 26236 89
all 26237
imp 26238 89
imp 26239 89
imp 26233 26240
imp 26241 89
= 634 26214
imp 26243 89
all 26244
imp 26245 89
+ 26219 127
= 1004 26247
imp 26248 89
all 26249
imp 26250 89
imp 26251 89
imp 26246 26252
imp 26253 89
* 1048 1004
s 26255
= 1012 26256
imp 26257 89
all 26258
imp 26259 89
* 1 26256
+ 26261 274
= 1145 26262
imp 26263 89
all 26264
imp 26265 89
imp 26266 89
imp 26260 26267
imp 26268 89
= 7 26256
imp 26270 89
all 26271
imp 26272 89
+ 26261 5
= 1145 26274
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
imp 26273 26279
imp 26280 89
imp 26281 4970
imp 26269 26282
* 1013 1145
s 26284
= 169 26285
imp 26286 89
all 26287
imp 26288 89
* 1 26285
+ 26290 17
= 1266 26291
imp 26292 89
all 26293
imp 26294 89
imp 26295 89
imp 26289 26296
imp 26297 89
= 7 26285
imp 26299 89
all 26300
imp 26301 89
+ 26290 5
= 1266 26303
imp 26304 89
all 26305
imp 26306 89
imp 26307 89
imp 26302 26308
imp 26309 89
imp 26310 104
imp 26298 26311
all 26312
* 373 1266
s 26314
= 169 26315
imp 26316 89
all 26317
imp 26318 89
* 1 26315
+ 26320 17
= 1229 26321
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 26319 26326
imp 26327 89
= 7 26315
imp 26329 89
all 26330
imp 26331 89
+ 26320 5
= 1229 26333
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
imp 26332 26338
imp 26339 89
imp 26340 104
imp 26328 26341
all 26342
all 26343
= 1258 534
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
imp 532 26349
imp 26350 89
= 1258 689
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
imp 688 26356
imp 26357 89
imp 26358 104
imp 26351 26359
all 26360
all 26361
all 26362
spec 702 795 4115
spec 26363 762 26364
spec 26344 274 26365
spec 26313 112 26366
spec 26283 1 26367
mp 26254 26368 4115
mp 26227 26369 4115
subst 26242 112 1 26370 4115
intro 26371
* 6 1004
s 26373
= 169 26374
imp 26375 89
all 26376
imp 26377 89
* 1 26374
+ 26379 17
= 1145 26380
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
imp 26378 26385
imp 26386 89
subst 22562 274 5 26212 22623
subst 26387 5 274 26388 4115
mp 26227 26372 26389
subst 26211 274 5 26212 26390
mp 25604 4115 26391
intro 26392
mp 26133 26196 26393
intro 26394
dne 26395
intro 26396
intro 26397
gen 26398
gen 26399
mp 25913 26131 26400
intro 26401
intro 26402
mp 25935 4115 4115
intro 26404
intro 26405
mp 25937 4115 26406
intro 26407
dne 26408
mp 25935 26403 26409
intro 26410
mp 25931 4115 4115
intro 26412
intro 26413
mp 25937 4115 26414
intro 26415
dne 26416
mp 25931 26411 26417
intro 26418
mp 25938 26419 4115
mp 26130 4115 26420
intro 26421
gen 26422
mp 25940 26123 26423
intro 26424
dne 26425
mp 25916 4115 26426
intro 26427
gen 26428
mp 25892 25909 26429
intro 26430
dne 26431
mp 25890 4115 26432
intro 26433
gen 26434
mp 25838 25883 26435
intro 26436
dne 26437
intro 26438
= 25 168
imp 26440 89
all 26441
imp 26442 89
imp 186 108
imp 26443 26444
spec 124 193 26069
spec 26445 17 26446
spec 102 1 4115
mp 102 26447 26448
mp 495 26449 4115
mp 354 26439 26450
intro 26451
intro 26452
gen 26453
mp 25858 25882 26454
mp 25841 25845 26455
intro 26456
intro 26457
intro 26458
gen 26459
gen 26460
gen 26461
gen 26462
mp 736 25832 26463
intro 26464
+ 542 5
= 26466 274
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
imp 688 26471
imp 26472 89
+ 542 17
= 26474 274
imp 26475 89
all 26476
imp 26477 89
imp 26478 89
imp 532 26479
imp 26480 89
= 737 25918
imp 26482 89
all 26483
imp 26484 89
* 25918 1
+ 26486 112
= 26487 584
imp 26488 89
all 26489
imp 26490 89
imp 26491 89
imp 26485 26492
imp 26493 89
= 7 25918
imp 26495 89
all 26496
imp 26497 89
+ 26486 5
= 26499 584
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 26498 26504
imp 26505 89
imp 26506 7147
imp 26494 26507
* 25949 1
+ 26509 17
= 26510 591
imp 26511 89
all 26512
imp 26513 89
imp 26514 89
imp 25953 26515
imp 26516 89
= 7 25949
imp 26518 89
all 26519
imp 26520 89
+ 26509 5
= 26522 591
imp 26523 89
all 26524
imp 26525 89
imp 26526 89
imp 26521 26527
imp 26528 89
imp 26529 104
imp 26517 26530
all 26531
= 659 762
imp 26533 89
all 26534
imp 26535 89
imp 26536 89
imp 658 26537
imp 26538 89
= 379 762
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 377 26544
imp 26545 89
imp 26546 104
imp 26539 26547
all 26548
all 26549
spec 678 127 4115
spec 26550 259 26551
spec 26532 5 26552
spec 26508 1 26553
+ 25923 5
= 584 26555
imp 26556 89
all 26557
imp 26558 89
imp 26559 89
imp 26498 26560
imp 26561 89
imp 26562 26506
* 586 1
+ 26564 5
= 26565 591
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
imp 590 26570
imp 26571 89
imp 600 26572
all 26573
= 762 266
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
imp 264 26579
imp 26580 89
= 393 762
imp 26582 89
all 26583
imp 26584 89
imp 26585 89
imp 264 26586
imp 26587 89
imp 26581 26588
all 26589
all 26590
spec 683 127 4115
spec 26591 112 26592
spec 26574 17 26593
spec 26563 5 26594
mp 541 26595 4115
mp 26481 26554 26596
spec 26563 1 26594
mp 696 26598 4115
mp 26473 26597 26599
intro 26600
intro 26601
gen 26602
gen 26603
gen 26604
gen 26605
gen 26606
mp 703 26465 26607
intro 26608
mp 264 4115 4115
intro 26610
intro 26611
mp 272 4115 26612
intro 26613
dne 26614
mp 264 4115 26615
mp 270 4115 4115
intro 26617
intro 26618
mp 272 4115 26619
intro 26620
dne 26621
spec 26476 1 4115
* 500 5
+ 26624 17
= 26625 1
subst 22627 127 266 4115 22732
= 26625 42
= 542 533
spec 66 260 4115
spec 26629 1 26630
refl 393
law 26632
subst 26628 392 265 26631 26633
subst 26626 266 127 26627 26634
mp 394 26623 26635
intro 26636
mp 26478 4115 26637
intro 26638
gen 26639
mp 269 26622 26640
intro 26641
dne 26642
mp 397 26616 26643
intro 26644
intro 26645
gen 26646
gen 26647
gen 26648
gen 26649
mp 684 26609 26650
intro 26651
imp 645 89
all 26653
+ 640 17
= 641 26655
= 4906 8976
imp 26657 19041
spec 22717 17 22718
spec 26658 640 26659
+ 9395 127
= 26661 1
+ 19500 112
+ 9395 112
= 26663 26664
imp 354 7147
imp 121 26666
spec 214 5 4115
spec 26667 1 26668
= 737 635
imp 26670 89
all 26671
imp 26672 89
+ 1486 112
= 26674 584
+ 19500 127
= 26676 584
imp 26677 204
imp 26675 26678
imp 17696 26679
+ 1083 127
= 26681 591
+ 20420 274
= 26683 591
imp 26684 204
imp 26682 26685
imp 17796 26686
all 26687
= 3330 1013
imp 26689 89
all 26690
imp 26691 89
+ 1049 274
= 26693 762
+ 20265 17
= 26695 762
imp 26696 204
imp 26694 26697
imp 26692 26698
all 26699
all 26700
+ 1014 112
= 26702 795
* 1013 1
+ 26704 17
= 26705 795
imp 26706 204
imp 26703 26707
imp 18402 26708
all 26709
all 26710
all 26711
= 641 1004
= 644 1004
imp 26714 204
imp 26713 26715
imp 639 26716
all 26717
all 26718
all 26719
all 26720
spec 653 274 4115
spec 26721 127 26722
spec 26712 17 26723
spec 26701 112 26724
spec 26688 1 26725
spec 26680 5 26726
mp 26673 26727 4115
mp 645 26728 4115
mp 642 26729 4115
mp 108 26669 26730
= 26661 584
= 26663 584
imp 26733 354
imp 26732 26734
imp 11097 26735
+ 1083 274
= 26737 591
+ 20420 127
= 26739 591
imp 26740 204
imp 26738 26741
imp 18230 26742
all 26743
+ 1049 584
= 26745 762
imp 26746 26697
imp 18300 26747
all 26748
all 26749
spec 26712 112 26723
spec 26750 17 26751
spec 26744 5 26752
spec 26736 1 26753
mp 639 26754 4115
mp 642 26755 4115
mp 645 26756 4115
mp 204 26731 26757
subst 13739 5 1 26758 13778
subst 7151 1 5 26759 7188
refl 26655
law 26761
subst 26665 5 1 26760 26762
= 1 26674
refl 644
law 26765
subst 26764 644 274 4115 26766
subst 22611 644 26655 26763 26767
subst 26662 274 26655 26768 4115
mp 26656 26660 26769
mp 4969 4115 26770
intro 26771
gen 26772
mp 26654 4115 26773
intro 26774
dne 26775
mp 37 4115 26776
intro 26777
gen 26778
mp 662 4115 26779
intro 26780
dne 26781
intro 26782
mp 670 4115 4115
intro 26784
intro 26785
mp 672 4115 26786
intro 26787
dne 26788
mp 670 26783 26789
intro 26790
mp 377 4115 4115
intro 26792
intro 26793
mp 672 4115 26794
intro 26795
dne 26796
mp 377 26791 26797
intro 26798
mp 673 26799 4115
intro 26800
mp 663 4115 4115
intro 26802
intro 26803
mp 665 4115 26804
intro 26805
dne 26806
mp 663 26801 26807
intro 26808
mp 658 4115 4115
intro 26810
intro 26811
mp 665 4115 26812
intro 26813
dne 26814
mp 658 26809 26815
intro 26816
mp 666 26817 4115
intro 26818
intro 26819
gen 26820
gen 26821
gen 26822
gen 26823
mp 679 26652 26824
intro 26825
s 26661
+ 26827 1
= 26828 26661
imp 26829 89
all 26830
imp 26831 89
spec 181 641 4115
+ 26674 1
= 26834 26661
imp 26835 89
all 26836
imp 26837 89
= 26828 26674
imp 26839 89
all 26840
imp 26841 89
+ 9397 274
s 26843
+ 26844 1
+ 15920 127
= 26845 26846
imp 26847 89
all 26848
imp 26849 89
+ 26846 1
= 26851 5
imp 26852 89
all 26853
imp 26854 89
= 26845 5
imp 26856 89
all 26857
imp 26858 89
imp 26855 26859
imp 26850 26860
* 1048 127
+ 26862 584
s 26863
+ 26864 1
= 26865 17
imp 26866 89
all 26867
imp 26868 89
= 26865 5
imp 26870 89
all 26871
imp 26872 89
imp 108 26873
imp 26869 26874
all 26875
s 641
spec 125 26877 4115
spec 26876 644 26878
spec 26861 641 26879
+ 9395 635
+ 26881 1
= 26882 26674
imp 26883 89
all 26884
imp 26885 89
= 26828 26881
imp 26887 89
all 26888
imp 26889 89
+ 9397 861
= 26845 26891
imp 26892 89
all 26893
imp 26894 89
+ 26891 1
= 26896 5
imp 26897 89
all 26898
imp 26899 89
imp 26900 26859
imp 26895 26901
+ 640 633
spec 26876 26903 26878
spec 26902 644 26904
+ 9395 633
+ 26906 1
= 26907 26881
imp 26908 89
all 26909
imp 26910 89
= 26828 26906
imp 26912 89
all 26913
imp 26914 89
+ 9397 635
= 26845 26916
imp 26917 89
all 26918
imp 26919 89
+ 26916 1
= 26921 5
imp 26922 89
all 26923
imp 26924 89
imp 26925 26859
imp 26920 26926
+ 640 373
spec 26876 26928 26878
spec 26927 26903 26929
= 26877 26928
= 26827 1
imp 26932 26859
spec 110 26877 4115
spec 26933 26928 26934
= 1 26906
addS 640 112
law 26937
refl 26928
law 26939
subst 26936 26928 26877 26938 26940
mp 26931 26935 26941
mp 26915 26930 26942
+ 9395 1
= 26944 9395
imp 26945 89
all 26946
imp 26947 89
+ 9397 1
= 26949 9397
imp 26950 89
all 26951
imp 26952 89
+ 9397 5
= 26921 26954
imp 26955 89
all 26956
imp 26957 89
imp 5584 26958
imp 26953 26959
+ 26862 1
= 26961 26862
imp 26962 89
all 26963
imp 26964 89
+ 26862 17
+ 26966 1
+ 26862 5
= 26967 26968
imp 26969 89
all 26970
imp 26971 89
imp 108 26972
imp 26965 26973
all 26974
+ 10380 1
= 26976 112
imp 26977 89
all 26978
imp 26979 89
+ 10380 17
+ 26981 1
= 26982 135
imp 26983 89
all 26984
imp 26985 89
imp 108 26986
imp 26980 26987
all 26988
all 26989
spec 144 640 4115
spec 26990 640 26991
spec 26975 373 26992
spec 26960 633 26993
spec 92 640 4115
mp 26948 26994 26995
mp 639 26996 4115
mp 26911 26943 26997
mp 26890 26905 26998
+ 1486 1
= 27000 26674
imp 27001 89
all 27002
imp 27003 89
= 26882 1486
imp 27005 89
all 27006
imp 27007 89
= 26896 15920
imp 27009 89
all 27010
imp 27011 89
= 15921 5
imp 27013 89
all 27014
imp 27015 89
imp 27016 26900
imp 27012 27017
+ 26862 1048
+ 27019 1
= 27020 17
imp 27021 89
all 27022
imp 27023 89
= 27020 5
imp 27025 89
all 27026
imp 27027 89
imp 108 27028
imp 27024 27029
all 27030
spec 125 26903 4115
spec 27031 643 27032
spec 27018 644 27033
* 635 168
+ 27035 1
= 27036 1486
imp 27037 89
all 27038
imp 27039 89
= 26882 27035
imp 27041 89
all 27042
imp 27043 89
* 861 373
= 26896 27045
imp 27046 89
all 27047
imp 27048 89
+ 27045 1
= 27050 5
imp 27051 89
all 27052
imp 27053 89
imp 27054 26900
imp 27049 27055
* 633 6
spec 27031 27057 27032
spec 27056 643 27058
= 26903 27057
= 26881 1
imp 27061 26900
spec 110 26903 4115
spec 27062 27057 27063
= 1 27035
mulS 633 5
law 27066
refl 27057
law 27068
subst 27065 27057 26903 27067 27069
mp 27060 27064 27070
mp 27044 27059 27071
= 27050 1083
imp 27073 89
all 27074
imp 27075 89
imp 3890 27076
imp 16710 27077
= 1207 1048
imp 27079 89
all 27080
imp 27081 89
= 15929 1049
imp 27083 89
all 27084
imp 27085 89
imp 108 27086
imp 27082 27087
all 27088
* 1013 17
+ 27090 1
= 27091 148
imp 27092 89
all 27093
imp 27094 89
imp 108 27095
imp 8300 27096
all 27097
all 27098
spec 157 633 4115
spec 27099 633 27100
spec 27089 6 27101
spec 27078 1 27102
mp 16706 27103 16743
mp 186 27104 4115
mp 27040 27072 27105
mp 27008 27034 27106
= 644 644
spec 27002 17 4115
mp 27108 27109 26766
intro 27110
mp 27004 27107 27111
mp 26886 26999 27112
mp 26842 26880 27113
= 644 641
= 26674 1
imp 27116 26855
spec 110 644 4115
spec 27117 641 27118
= 1 26661
refl 641
law 27121
subst 27120 641 274 4115 27122
subst 27116 274 641 27123 4115
mp 27115 27119 27124
mp 26838 27114 27125
mp 26832 26833 27126
intro 27127
mp 186 27128 23224
intro 27129
dne 27130
intro 27131
intro 27132
intro 27133
gen 27134
gen 27135
gen 27136
gen 27137
gen 27138
gen 27139
mp 654 26826 27140
intro 27141
imp 7151 89
spec 210 1 4115
spec 209 5 27144
mp 204 27145 23605
subst 7151 1 5 4115 7188
mp 104 7150 27147
mp 108 4115 27148
intro 27149
mp 27143 27146 27150
intro 27151
gen 27152
gen 27153
mp 632 27142 27154
intro 27155
+ 5 265
= 27157 127
spec 9206 265 4115
* 5 500
+ 17 27160
= 27161 1
spec 7378 265 7379
subst 27162 266 127 26627 27163
mp 27158 27159 27164
intro 27165
mp 9208 4115 27166
intro 27167
gen 27168
mp 269 26622 27169
intro 27170
dne 27171
intro 27172
gen 27173
gen 27174
gen 27175
gen 27176
mp 629 27156 27177
intro 27178
* 6 274
s 27180
* 27181 1
* 25918 17
s 27183
= 27182 27184
imp 27185 89
all 27186
imp 27187 89
imp 2654 27188
all 27189
imp 27190 89
all 27191
imp 204 440
imp 235 27193
all 27194
* 6 584
s 27196
* 27197 1
* 24042 17
s 27199
= 27198 27200
imp 27201 89
all 27202
imp 27203 89
imp 495 27204
all 27205
imp 27206 89
all 27207
imp 27208 89
imp 27195 27209
imp 432 27210
spec 514 17 4115
spec 27211 5 27212
mp 565 27213 4115
mp 572 27214 4115
+ 25923 112
= 5 27216
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
imp 26485 27221
imp 27222 89
imp 771 25604
imp 755 27224
all 27225
all 27226
imp 27227 89
imp 27223 27228
imp 27229 89
imp 27230 89
all 27231
imp 27232 89
s 26624
* 499 274
+ 27235 17
* 27234 27236
+ 274 27237
= 27238 534
imp 27239 89
all 27240
imp 27241 89
imp 27242 89
imp 532 27243
imp 27244 89
* 25949 112
s 27246
* 25948 591
+ 27248 127
* 27247 27249
+ 591 27250
= 27251 593
imp 27252 89
all 27253
imp 27254 89
imp 27255 89
imp 590 27256
imp 27257 89
imp 600 27258
imp 583 27259
all 27260
all 27261
imp 27262 89
imp 27245 27263
imp 27264 89
s 392
* 259 127
+ 27267 5
* 27266 27268
+ 127 27269
spec 27231 27270 4115
= 25 499
imp 27272 89
all 27273
imp 27274 89
imp 121 24265
spec 175 5 4115
spec 27276 259 27277
= 128 499
imp 27279 89
all 27280
imp 27281 89
imp 2252 121
imp 17616 27283
imp 108 707
imp 13889 27285
all 27286
spec 125 5 4115
spec 27287 112 27288
spec 27284 259 27289
mp 13884 27290 4115
+ 23943 1
= 27292 499
imp 27293 89
all 27294
imp 27295 89
= 128 23943
imp 27297 89
all 27298
imp 27299 89
* 51 274
= 2248 27301
imp 27302 89
all 27303
imp 27304 89
+ 27301 1
= 27306 5
imp 27307 89
all 27308
imp 27309 89
imp 27310 2252
imp 27305 27311
spec 4201 10345 4202
spec 27312 259 27313
= 112 10345
spec 7238 10345 7239
= 1 23943
spec 56 112 4115
refl 10345
law 27319
subst 27317 10345 112 27318 27320
mp 27315 27316 27321
mp 27300 27314 27322
= 27306 640
imp 27324 89
all 27325
imp 27326 89
imp 2252 27327
imp 19367 27328
= 231 635
imp 27330 89
all 27331
imp 27332 89
+ 7382 1
= 27334 1486
imp 27335 89
all 27336
imp 27337 89
imp 108 27338
imp 27333 27339
all 27340
= 27334 148
imp 27342 89
all 27343
imp 27344 89
imp 108 27345
imp 565 27346
all 27347
all 27348
spec 157 51 4115
spec 27349 168 27350
spec 27341 112 27351
spec 27329 112 27352
mp 19363 27353 8780
spec 92 112 4115
mp 18512 27354 27355
mp 27296 27323 27356
mp 27282 27291 27357
mp 27275 27278 27358
mp 532 4115 27359
* 1 27268
+ 27361 127
* 27362 260
+ 27363 5
= 27270 27364
spec 27240 27362 4115
s 542
* 27367 27236
+ 274 27368
* 1 27236
+ 27370 274
* 27371 500
+ 27372 17
= 27369 27373
s 26486
* 25917 584
+ 27376 5
* 27375 27377
+ 584 27378
* 1 27377
+ 27380 584
* 27381 25918
+ 27382 5
= 27379 27383
all 27384
s 26509
* 25948 17
+ 27387 5
* 27386 27388
+ 17 27389
* 1 27388
+ 27391 17
* 27392 25949
+ 27393 5
= 27390 27394
all 27395
all 27396
spec 527 259 4115
spec 27397 127 27398
spec 27385 5 27399
spec 27374 1 27400
mp 27365 27366 27401
intro 27402
mp 27242 27360 27403
intro 27404
mp 27245 4115 27405
= 26564 27250
imp 27407 89
all 27408
imp 27409 89
* 25157 1
= 27411 5
imp 27412 89
all 27413
imp 27414 89
= 13651 25194
imp 27416 89
all 27417
imp 27418 89
imp 27419 89
imp 25193 27420
imp 27421 89
imp 27415 27422
imp 25201 27423
+ 27376 112
* 27184 27425
= 169 25203
imp 27427 89
all 27428
imp 27429 89
+ 25208 17
= 795 27431
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
imp 27430 27436
imp 27437 89
* 25203 1
= 27439 5
imp 27440 89
all 27441
imp 27442 89
+ 795 5
= 27444 27431
imp 27445 89
all 27446
imp 27447 89
imp 27448 89
imp 27430 27449
imp 27450 89
imp 27443 27451
imp 27438 27452
all 27453
= 169 25724
imp 27455 89
all 27456
imp 27457 89
+ 25729 17
= 1004 27459
imp 27460 89
all 27461
imp 27462 89
imp 27463 89
imp 27458 27464
imp 27465 89
* 25724 1
= 27467 5
imp 27468 89
all 27469
imp 27470 89
+ 1004 5
= 27472 27459
imp 27473 89
all 27474
imp 27475 89
imp 27476 89
imp 27458 27477
imp 27478 89
imp 27471 27479
imp 27466 27480
all 27481
all 27482
= 1145 534
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
imp 532 27488
imp 27489 89
+ 1145 5
= 27491 534
imp 27492 89
all 27493
imp 27494 89
imp 27495 89
imp 532 27496
imp 27497 89
imp 546 27498
imp 27490 27499
all 27500
all 27501
all 27502
spec 560 584 4115
spec 27503 274 27504
spec 27483 5 27505
spec 27454 1 27506
spec 27424 27426 27507
mp 600 27508 4115
= 26564 27247
imp 27510 89
all 27511
imp 27512 89
* 861 591
s 27514
* 27515 127
s 27516
= 27411 27517
imp 27518 89
all 27519
imp 27520 89
* 27517 5
= 27411 27522
imp 27523 89
all 27524
imp 27525 89
imp 27521 27526
= 27439 17
imp 27528 89
all 27529
imp 27530 89
= 27439 69
imp 27532 89
all 27533
imp 27534 89
imp 27531 27535
all 27536
spec 339 27181 4115
spec 27537 27184 27538
spec 27527 27425 27539
* 6 591
s 27541
* 27542 1
= 27543 27517
imp 27544 89
all 27545
imp 27546 89
imp 2852 27547
spec 27548 5 4115
mp 583 27549 4115
mp 27513 27540 27550
mp 27410 27509 27551
intro 27552
intro 27553
gen 27554
gen 27555
mp 27262 27406 27556
intro 27557
mp 27265 27271 27558
intro 27559
mp 27233 4115 27560
intro 27561
gen 27562
mp 27192 27215 27563
intro 27564
dne 27565
intro 27566
intro 27567
intro 27568
gen 27569
gen 27570
gen 27571
gen 27572
mp 624 27179 27573
intro 27574
mp 532 4115 4115
intro 27576
intro 27577
mp 540 4115 27578
intro 27579
dne 27580
mp 532 4115 27581
mp 538 4115 4115
intro 27583
intro 27584
mp 540 4115 27585
intro 27586
dne 27587
= 8911 27216
imp 27589 89
all 27590
imp 27591 89
= 26486 17
imp 27593 89
all 27594
+ 25954 127
= 1577 27596
imp 27597 89
all 27598
imp 27599 89
* 8 25918
+ 27601 112
= 8911 27602
spec 27598 8 4115
* 18 25949
+ 27605 127
= 8976 27606
* 5 25918
+ 27608 112
subst 22449 584 27609 4115 22558
* 17 25949
+ 27611 127
+ 27612 1
= 27613 27606
* 25949 5
= 1 27615
refl 26486
law 27617
subst 27616 26486 17 4115 27618
subst 4162 17 26486 27619 4164
+ 27612 27615
= 27621 1
* 1 20687
+ 275 112
+ 20688 27624
+ 5 27625
+ 10199 27626
+ 27623 27627
+ 1 27628
= 1 27606
= 27606 1
+ 20688 275
+ 5 27632
+ 10199 27633
+ 27623 27634
+ 1 27635
+ 27636 112
+ 20707 6140
+ 17 27638
+ 2327 27639
+ 21854 27640
+ 5 27641
+ 27642 127
= 27643 1
+ 27635 112
+ 1 27645
+ 27641 127
+ 5 27647
= 27648 8
= 27647 1
+ 27634 112
+ 27623 27651
+ 27640 127
+ 21854 27653
+ 21854 1
= 27654 27655
= 27653 1
+ 27633 112
+ 10199 27658
+ 27639 127
+ 2327 27660
+ 2327 1
= 27661 27662
= 27660 1
+ 27632 112
+ 5 27665
+ 27638 127
+ 17 27667
= 27668 25
+ 27638 1
+ 6140 1
+ 20707 27671
= 27670 27672
+ 20838 5
+ 27674 1
+ 20838 8
= 27675 27676
all 27677
spec 23 20688 4115
spec 27678 275 27679
spec 27673 112 27680
refl 27666
law 27682
subst 27669 27665 27625 27681 27683
+ 27639 1
+ 17 27670
= 27685 27686
+ 112 8
= 159 27688
all 27689
spec 23 5 4115
spec 27690 27632 27691
spec 27687 112 27692
subst 27664 27666 27626 27684 27693
refl 27659
law 27695
subst 27663 27658 27626 27694 27696
+ 27640 1
+ 2327 27685
= 27698 27699
+ 9690 5
+ 27701 1
+ 9690 8
= 27702 27703
all 27704
spec 23 10199 4115
spec 27705 27633 27706
spec 27700 112 27707
subst 27657 27659 27627 27697 27708
refl 27652
law 27710
subst 27656 27651 27627 27709 27711
+ 27641 1
+ 21854 27698
= 27713 27714
+ 21860 5
+ 27716 1
+ 21860 8
= 27717 27718
all 27719
spec 23 27623 4115
spec 27720 27634 27721
spec 27715 112 27722
subst 27650 27652 27628 27712 27723
refl 27646
law 27725
subst 27649 27645 27628 27724 27726
+ 27642 1
+ 5 27713
= 27728 27729
spec 23 1 4115
spec 22 27635 27731
spec 27730 112 27732
subst 27644 27646 27629 27727 27733
= 27606 4906
= 27605 1
+ 20687 274
+ 51 27737
* 13 27738
+ 5 17
+ 20679 584
+ 51 27741
* 27740 27742
= 27743 1
+ 27623 10199
+ 1 27745
+ 27746 27633
+ 21854 2327
+ 5 27748
+ 27749 27639
= 27750 1
+ 27745 27633
+ 1 27752
+ 27748 27639
+ 5 27754
= 27755 8
+ 27748 1
+ 21854 27662
= 27757 27758
spec 27720 10199 27721
spec 27759 27633 27760
refl 27753
law 27762
subst 27756 27752 27635 27761 27763
+ 27749 1
+ 5 27757
= 27765 27766
spec 22 27745 27731
spec 27767 27633 27768
subst 27751 27753 27636 27764 27769
* 1 27738
* 5 27738
+ 27771 27772
* 5 27742
* 17 27742
+ 27774 27775
= 27776 1
+ 27746 27772
+ 27749 27775
= 27779 27765
= 27775 1
* 5 27737
+ 9769 27782
* 17 27741
+ 9771 27784
= 27785 1
+ 5 27782
+ 17 27784
= 27788 25
+ 20679 1
* 17 27790
+ 20707 70
= 27791 27792
spec 9785 20687 9786
spec 27793 274 27794
refl 27787
law 27796
subst 27789 27782 27632 27795 27797
+ 1 27784
= 27785 27799
refl 27783
law 27801
subst 27800 9769 5 9775 27802
subst 27786 27787 27633 27798 27803
spec 9781 27737 9787
subst 27781 27783 27633 27804 27805
refl 27778
law 27807
subst 27780 27772 27633 27806 27808
+ 1 27775
= 27776 27810
= 27774 1
* 1 27737
+ 52 27813
* 5 27741
+ 9769 27815
= 27816 1
+ 1 27813
+ 5 27815
= 27819 8
* 5 27790
+ 21854 59
= 27821 27822
spec 73 20687 10214
spec 27823 274 27824
refl 27818
law 27826
subst 27820 27813 27745 27825 27827
+ 1 27815
= 27816 27829
refl 27814
law 27831
subst 27830 52 1 10207 27832
subst 27817 27818 27746 27828 27833
spec 10213 27737 10215
subst 27812 27814 27746 27834 27835
refl 27773
law 27837
subst 27811 27771 27746 27836 27838
subst 27777 27778 27747 27809 27839
* 27740 1
+ 59 70
= 27841 27842
spec 80 1 4115
spec 79 5 27844
spec 27843 27738 27845
subst 27744 27773 27747 27840 27846
subst 27744 27747 27636 27770 27847
* 13 25918
* 27740 25949
= 27850 27841
= 25949 1
+ 27737 51
+ 27741 51
= 27854 1
+ 20687 4904
+ 20679 231
+ 51 27790
= 27857 27858
+ 20709 8
+ 20709 1
+ 5 27861
= 27860 27862
all 27863
spec 34 20687 4115
spec 27864 51 27865
spec 27859 274 27866
+ 20687 3209
+ 20679 3060
= 27869 27790
refl 27868
law 27871
subst 27870 3209 4904 6392 27872
+ 27741 1
+ 20679 1214
= 27874 27875
+ 20709 5
+ 27877 1
= 27878 27860
all 27879
spec 23 20687 4115
spec 27880 274 27881
spec 27876 51 27882
subst 27855 27868 27856 27873 27883
subst 27855 27856 27738 27867 27884
s 27737
= 1 27854
+ 27737 0
s 27888
+ 27741 0
s 27890
= 27891 193
add0 27737
law 27893
refl 27889
law 27895
subst 27892 27888 27737 27894 27896
addS 27737 0
law 27898
subst 27855 27889 27886 27897 27899
refl 27853
law 27901
subst 27887 27853 27886 27900 27902
= 25949 193
= 25948 1
* 4218 274
* 4904 584
= 27907 1
+ 274 20687
spec 6390 20687 6391
+ 27301 20687
+ 13671 20679
+ 1 20679
= 27912 27913
spec 56 274 4115
refl 27911
law 27916
subst 27914 27301 274 27915 27917
= 21809 21811
spec 7394 127 7395
spec 27919 274 27920
subst 27908 27911 27909 27918 27921
subst 27908 27909 27737 27910 27922
= 25948 6043
refl 25917
law 27925
subst 27924 633 4218 4237 27926
subst 27905 27906 27737 27923 27927
refl 25918
law 27929
subst 27904 25917 27737 27928 27930
subst 27852 27886 27853 27903 27931
subst 27852 27853 27738 27885 27932
refl 27849
law 27934
subst 27851 25918 27738 27933 27935
= 27605 25954
spec 7378 1 7379
refl 27601
law 27939
subst 27937 8 13 27938 27940
subst 27736 27849 27739 27936 27941
subst 27736 27739 27636 27848 27942
refl 27602
law 27944
subst 27735 27601 27636 27943 27945
subst 27631 27637 27629 27734 27946
subst 27630 27602 27629 27947 27945
+ 27626 27746
+ 6140 127
+ 20707 27950
+ 17 27951
+ 27952 27749
= 27953 1
+ 10199 27625
+ 27623 27955
+ 1 27956
+ 5 27957
+ 2327 27951
+ 21854 27959
+ 5 27960
+ 17 27961
= 27962 1
+ 5 27956
+ 1 27964
+ 17 27960
+ 5 27966
= 27967 8
= 27966 1
+ 5 27955
+ 27623 27970
+ 17 27959
+ 21854 27972
= 27973 27655
+ 17 27662
+ 2327 25
= 27975 27976
+ 5 113
= 27688 27978
all 27979
spec 34 5 4115
spec 27980 10199 27981
spec 27977 27625 27982
refl 27971
law 27984
subst 27974 27970 27627 27983 27985
+ 17 27655
+ 21854 25
= 27987 27988
spec 27980 27623 27981
spec 27989 27955 27990
subst 27969 27971 27628 27986 27991
refl 27965
law 27993
subst 27968 27964 27628 27992 27994
spec 27980 1 27981
spec 32 27956 27996
subst 27963 27965 27629 27995 27997
+ 27625 27746
+ 5 27999
+ 27951 27749
+ 17 28001
= 28002 25
= 28001 1
+ 10199 27624
+ 27623 28005
+ 1 28006
+ 20688 28007
+ 2327 27950
+ 21854 28009
+ 5 28010
+ 20707 28011
= 28012 1
+ 20688 28006
+ 1 28014
+ 20707 28010
+ 5 28016
= 28017 8
= 28016 1
+ 20688 28005
+ 27623 28020
+ 20707 28009
+ 21854 28022
= 28023 27655
+ 20707 27662
+ 20707 1
+ 2327 28026
= 28025 28027
+ 20838 1
+ 5 28029
= 27676 28030
all 28031
spec 34 20688 4115
spec 28032 10199 28033
spec 28028 27624 28034
refl 28021
law 28036
subst 28024 28020 27955 28035 28037
+ 20707 27655
+ 21854 28026
= 28039 28040
spec 28032 27623 28033
spec 28041 28005 28042
subst 28019 28021 27956 28038 28043
refl 28015
law 28045
subst 28018 28014 27956 28044 28046
+ 20707 8
+ 5 28026
= 28048 28049
spec 28032 1 28033
spec 28050 28006 28051
subst 28013 28015 27957 28047 28052
+ 27624 27746
+ 20688 28054
+ 27950 27749
+ 20707 28056
= 28057 28026
= 28056 1
+ 10199 112
+ 27623 28060
+ 1 28061
+ 275 28062
+ 2327 127
+ 21854 28064
+ 5 28065
+ 6140 28066
= 28067 1
+ 275 28061
+ 1 28069
+ 6140 28065
+ 5 28071
= 28072 8
= 28071 1
+ 275 28060
+ 27623 28075
+ 6140 28064
+ 21854 28077
= 28078 27655
+ 6140 27662
+ 2327 27671
= 28080 28081
+ 13394 8
+ 5 20191
= 28083 28084
all 28085
spec 34 275 4115
spec 28086 10199 28087
spec 28082 112 28088
refl 28076
law 28090
subst 28079 28075 28005 28089 28091
+ 6140 27655
+ 21854 27671
= 28093 28094
spec 28086 27623 28087
spec 28095 28060 28096
subst 28074 28076 28006 28092 28097
refl 28070
law 28099
subst 28073 28069 28006 28098 28100
+ 6140 8
+ 5 27671
= 28102 28103
spec 28086 1 28087
spec 28104 28061 28105
subst 28068 28070 28007 28101 28106
+ 112 27746
+ 275 28108
+ 127 27749
+ 6140 28110
= 28111 27671
= 28110 1
+ 112 27745
+ 1 28114
+ 127 27748
+ 5 28116
= 28117 8
= 28116 1
+ 112 10199
+ 27623 28120
+ 127 2327
+ 21854 28122
= 28123 27655
spec 4907 10199 4908
refl 28121
law 28126
subst 28124 28120 28060 28125 28127
+ 127 27655
+ 21854 128
= 28129 28130
spec 8969 27623 8970
spec 28131 10199 28132
subst 28119 28121 28061 28128 28133
refl 28115
law 28135
subst 28118 28114 28061 28134 28136
+ 5 128
= 20218 28138
spec 8969 1 8970
spec 28139 27745 28140
subst 28113 28115 28062 28137 28141
refl 28109
law 28143
subst 28112 28108 28062 28142 28144
+ 27950 1
+ 6140 128
= 28146 28147
+ 13394 5
+ 28149 1
= 28150 28083
all 28151
spec 23 275 4115
spec 28152 112 28153
spec 28148 27746 28154
subst 28059 28109 28063 28145 28155
subst 28059 28063 28007 28107 28156
refl 28055
law 28158
subst 28058 28054 28007 28157 28159
+ 27951 1
+ 20707 28146
= 28161 28162
spec 27678 27624 27679
spec 28163 27746 28164
subst 28004 28055 28008 28160 28165
subst 28004 28008 27957 28053 28166
refl 28000
law 28168
subst 28003 27999 27957 28167 28169
+ 27952 1
+ 17 28161
= 28171 28172
spec 27690 27625 27691
spec 28173 27746 28174
subst 27954 28000 27958 28170 28175
subst 27954 27958 27629 27998 28176
+ 27626 26486
+ 27952 27615
= 28179 28171
= 27615 1
* 27738 1
* 27742 5
= 28183 1
* 27737 1
+ 55 28185
* 27741 5
+ 240 28187
= 28188 1
+ 1 28185
+ 5 28187
= 28191 8
= 28187 1
* 20687 1
+ 28194 10302
* 20679 5
+ 28196 9834
= 28197 1
+ 27623 10302
+ 21854 9834
= 28200 27655
refl 28199
law 28202
subst 28201 10302 10199 10306 28203
= 28197 21818
= 28196 1
* 127 10199
* 274 2327
= 28208 1
* 11330 274
* 275 1
* 5 10302
= 28211 28212
spec 85 127 10256
spec 28213 274 28214
* 9754 274
* 6030 584
= 28217 6043
= 10302 10199
spec 66 127 4115
spec 28219 1 28220
refl 28216
law 28222
subst 28218 9754 11330 28221 28223
= 1 28217
spec 21548 1 21549
spec 21163 274 28226
subst 28225 28216 28207 28227 28223
subst 28209 28216 28210 28224 28228
subst 28209 28210 27623 28215 28229
* 127 10302
* 274 9834
= 28232 10302
refl 28231
law 28234
subst 28233 10302 10199 10306 28235
spec 22020 1 22021
subst 28206 28231 28207 28236 28237
subst 28206 28207 27623 28230 28238
refl 28195
law 28240
subst 28205 28194 27623 28239 28241
subst 28198 28199 27745 28204 28242
* 27741 1
+ 22018 6042
= 28244 28245
* 27877 1
+ 22044 59
= 28247 28248
all 28249
spec 80 20687 4115
spec 28250 274 28251
spec 28246 1 28252
subst 28193 28195 27745 28243 28253
refl 28190
law 28255
subst 28192 28185 27745 28254 28256
+ 1 28187
= 28188 28258
refl 28186
law 28260
subst 28259 55 1 21820 28261
subst 28189 28190 27746 28257 28262
* 27742 1
+ 55 28244
= 28264 28265
spec 7394 27737 7395
spec 28266 1 28267
subst 28184 28186 27746 28263 28268
= 27615 64
subst 28270 25918 27738 27933 27618
subst 28181 28182 27746 28269 28271
refl 28178
law 28273
subst 28180 26486 27746 28272 28274
+ 1 27615
= 27621 28276
= 27612 1
= 27612 4906
= 27611 1
= 27611 70
refl 27608
law 28282
subst 28281 25918 27738 27933 28283
subst 28280 27772 27633 27806 28284
refl 27609
law 28286
subst 28279 27608 27633 28285 28287
subst 28278 27658 27626 27694 28288
+ 27609 26486
refl 28290
law 28291
subst 28277 27609 27626 28289 28292
subst 27622 28178 27949 28275 28293
subst 27622 27949 27629 28177 28294
subst 27622 27629 27602 27948 28295
subst 27614 26486 17 27620 28296
subst 27607 27609 584 27610 28297
mp 27603 27604 28298
intro 28299
mp 27600 4115 28300
intro 28301
gen 28302
mp 27595 4115 28303
intro 28304
dne 28305
mp 27592 4115 28306
intro 28307
gen 28308
mp 537 27588 28309
intro 28310
dne 28311
mp 551 27582 28312
intro 28313
intro 28314
intro 28315
gen 28316
gen 28317
gen 28318
gen 28319
gen 28320
mp 561 27575 28321
intro 28322
+ 14494 17
* 738 28324
+ 112 28325
= 28326 1
* 1 9700
* 112 112
* 17 28329
* 1 28330
+ 17 9700
+ 5 28332
+ 28331 28333
+ 28328 28334
+ 20676 28335
+ 64 28336
* 5 28324
+ 28338 112
* 28339 633
+ 28340 17
= 1 28341
= 28341 1
+ 28331 28332
+ 28328 28344
+ 20676 28345
+ 64 28346
+ 28347 5
* 5 11837
* 127 127
* 112 28350
* 5 28351
+ 112 11837
+ 28352 28353
+ 28349 28354
+ 20716 28355
+ 7383 28356
+ 28357 17
= 28358 1
+ 28346 5
+ 64 28360
+ 28356 17
+ 7383 28362
= 28363 21411
= 28362 1
+ 28345 5
+ 20676 28366
+ 28355 17
+ 20716 28368
= 28369 20745
= 28368 1
+ 28344 5
+ 28328 28372
+ 28354 17
+ 28349 28374
+ 28349 1
= 28375 28376
= 28374 1
+ 28332 5
+ 28331 28379
+ 28353 17
+ 28352 28381
+ 28352 1
= 28382 28383
= 28381 1
+ 5 9700
+ 17 28386
+ 112 25
+ 17 113
= 28388 28389
all 28139
spec 34 17 4115
spec 28391 5 28392
spec 28390 9700 28393
+ 17 21395
+ 11837 17
+ 112 28396
= 28397 113
+ 11837 1
+ 1 11837
= 28399 28400
spec 15 9700 4115
spec 28401 5 28402
refl 28395
law 28404
subst 28398 21395 28386 28403 28405
+ 28353 1
+ 112 28399
= 28407 28408
spec 20220 9700 20221
spec 28409 5 28410
subst 28385 28395 28387 28406 28411
subst 28385 28387 28333 28394 28412
refl 28380
law 28414
subst 28384 28379 28333 28413 28415
+ 28354 1
+ 28352 28407
= 28417 28418
* 274 274
* 127 28420
* 17 28421
+ 28422 5
+ 28423 1
+ 28422 8
= 28424 28425
all 28426
spec 23 28331 4115
spec 28427 28332 28428
spec 28419 5 28429
subst 28378 28380 28334 28416 28430
refl 28373
law 28432
subst 28377 28372 28334 28431 28433
+ 28355 1
+ 28349 28417
= 28435 28436
* 17 20687
+ 28438 5
+ 28439 1
+ 28438 8
= 28440 28441
all 28442
spec 23 28328 4115
spec 28443 28344 28444
spec 28437 5 28445
subst 28371 28373 28335 28434 28446
refl 28367
law 28448
subst 28370 28366 28335 28447 28449
+ 28356 1
+ 20716 28435
= 28451 28452
spec 21118 28345 21119
spec 28453 5 28454
subst 28365 28367 28336 28450 28455
refl 28361
law 28457
subst 28364 28360 28336 28456 28458
+ 28357 1
+ 7383 28451
= 28460 28461
spec 22270 28346 22271
spec 28462 5 28463
subst 28359 28361 28337 28459 28464
= 28341 42
= 28340 1
+ 28328 17
+ 64 28468
* 28469 8049
+ 28349 112
+ 7383 28471
* 28472 4218
= 28473 1
+ 64 20676
+ 28475 28345
+ 7383 20716
+ 28477 1
+ 7383 20745
= 28478 28479
spec 22270 20676 22271
spec 28480 28345 28481
* 64 8049
* 28468 8049
+ 28483 28484
* 7383 4218
* 28471 4218
+ 28486 28487
= 28488 1
+ 28475 28484
+ 28477 28487
= 28491 28478
= 28487 1
+ 28328 28331
+ 28494 28332
+ 28349 28352
+ 28496 1
+ 28349 28383
= 28497 28498
spec 28443 28331 28444
spec 28499 28332 28500
* 28328 8049
* 17 8049
+ 28502 28503
* 28349 4218
* 112 4218
+ 28505 28506
= 28507 1
+ 28494 28503
+ 28496 28506
= 28510 28497
= 28506 1
+ 9771 9700
* 112 51
+ 28514 11837
= 28515 28400
spec 53 17 4115
refl 28513
law 28518
subst 28516 9771 17 28517 28519
* 112 231
+ 28514 328
= 28521 28522
spec 9757 51 9758
spec 28523 112 28524
subst 28512 28513 28332 28520 28525
refl 28509
law 28527
subst 28511 28503 28332 28526 28528
+ 1 28506
= 28507 28530
= 28505 1
* 28328 51
* 28328 112
+ 28533 28534
* 28349 51
* 28349 127
+ 28536 28537
= 28538 1
+ 28328 28534
+ 28349 28537
= 28541 28376
= 28537 1
* 9700 112
* 1 28544
* 11837 127
* 5 28546
= 28547 59
* 112 9754
= 11840 28549
spec 9734 112 9735
spec 28550 112 28551
refl 28545
law 28553
subst 28548 28544 28330 28552 28554
* 28349 1
* 5 11840
= 28556 28557
spec 85 9700 10256
spec 28558 112 28559
subst 28543 28545 28331 28555 28560
refl 28540
law 28562
subst 28542 28534 28331 28561 28563
+ 1 28537
= 28538 28565
spec 53 28328 4115
refl 28535
law 28568
subst 28566 28533 28328 28567 28569
subst 28539 28540 28494 28564 28570
* 28349 231
+ 28536 28556
= 28572 28573
* 28438 8
* 28438 5
* 28438 1
+ 28576 28577
= 28575 28578
all 28579
spec 74 28328 4115
spec 28580 51 28581
spec 28574 112 28582
subst 28532 28535 28494 28571 28583
refl 28504
law 28585
subst 28531 28502 28494 28584 28586
subst 28508 28509 28495 28529 28587
* 28471 1
+ 28556 328
= 28589 28590
* 28439 1
+ 28577 59
= 28592 28593
all 28594
spec 80 28328 4115
spec 28595 17 28596
spec 28591 8049 28597
subst 28493 28504 28495 28588 28598
subst 28493 28495 28345 28501 28599
refl 28490
law 28601
subst 28492 28484 28345 28600 28602
+ 1 28487
= 28488 28604
= 28486 1
* 64 51
+ 28607 21342
* 7383 51
+ 28609 21345
= 28610 1
+ 64 21342
+ 7383 21345
= 28613 21411
refl 28612
law 28615
subst 28614 21342 20676 21387 28616
+ 1 21345
= 28610 28618
spec 53 64 4115
refl 28608
law 28621
subst 28619 28607 64 28620 28622
subst 28611 28612 28475 28617 28623
* 7383 231
+ 28609 21383
= 28625 28626
spec 22234 51 22235
spec 28627 112 28628
subst 28606 28608 28475 28624 28629
refl 28485
law 28631
subst 28605 28483 28475 28630 28632
subst 28489 28490 28476 28603 28633
* 28472 1
+ 21383 28589
= 28635 28636
spec 21399 28468 21400
spec 28637 8049 28638
subst 28474 28485 28476 28634 28639
subst 28474 28476 28347 28482 28640
* 28469 373
* 28472 633
= 28643 28635
refl 28642
law 28645
subst 28644 373 8049 8066 28646
= 28340 11144
= 28339 1
+ 64 28328
+ 28650 17
+ 7383 28349
+ 28652 1
+ 7383 28376
= 28653 28654
spec 22270 28328 22271
spec 28655 17 28656
= 28339 8976
= 28338 1
* 1 28386
* 5 25
+ 7383 59
= 28661 28662
spec 73 5 10214
spec 28663 9700 28664
= 28338 59
= 28324 1
= 28324 42
spec 11331 17 11332
refl 517
law 28670
subst 28668 421 9700 28669 28671
subst 28667 21395 28386 28403 28672
refl 520
law 28674
subst 28666 517 28386 28673 28675
subst 28659 28660 28650 28665 28676
refl 521
law 28678
subst 28658 520 28650 28677 28679
subst 28649 28651 28469 28657 28680
refl 522
law 28682
subst 28648 521 28469 28681 28683
subst 28467 28642 28470 28647 28684
subst 28467 28470 28347 28641 28685
refl 523
law 28687
subst 28466 522 28347 28686 28688
subst 28343 28348 28337 28465 28689
subst 28342 523 28337 28690 28688
+ 28331 28386
+ 28328 28692
+ 20676 28693
+ 64 28694
+ 17 28695
+ 17 11837
+ 28352 28697
+ 28349 28698
+ 20716 28699
+ 7383 28700
+ 112 28701
= 28702 1
+ 17 28694
+ 64 28704
+ 112 28700
+ 7383 28706
= 28707 21411
= 28706 1
+ 17 28693
+ 20676 28710
+ 112 28699
+ 20716 28712
= 28713 20745
= 28712 1
+ 17 28692
+ 28328 28716
+ 112 28698
+ 28349 28718
= 28719 28376
= 28718 1
+ 28331 28387
+ 112 28697
+ 28352 28723
= 28724 28383
refl 28722
law 28726
subst 28725 28387 28333 28394 28727
+ 112 28383
+ 28352 113
= 28729 28730
spec 28391 28331 28392
spec 28731 28386 28732
subst 28721 28722 28334 28728 28733
refl 28717
law 28735
subst 28720 28716 28334 28734 28736
+ 112 28376
+ 28349 113
= 28738 28739
spec 28391 28328 28392
spec 28740 28692 28741
subst 28715 28717 28335 28737 28742
refl 28711
law 28744
subst 28714 28710 28335 28743 28745
+ 112 20745
+ 20716 113
= 28747 28748
spec 28391 20676 28392
spec 28749 28693 28750
subst 28709 28711 28336 28746 28751
refl 28705
law 28753
subst 28708 28704 28336 28752 28754
+ 112 21411
+ 7383 113
= 28756 28757
spec 28391 64 28392
spec 28758 28694 28759
subst 28703 28705 28337 28755 28760
= 28326 113
= 28325 1
+ 1 2401
+ 51 28764
* 28765 28386
+ 5 20685
+ 51 28767
* 28768 28697
= 28769 1
+ 20676 28494
+ 64 28771
+ 28386 28772
+ 20716 28496
+ 7383 28774
+ 28697 28775
= 28776 1
+ 28331 9700
+ 28328 28778
+ 20676 28779
+ 64 28780
+ 5 28781
+ 28352 11837
+ 28349 28783
+ 20716 28784
+ 7383 28785
+ 17 28786
= 28787 1
+ 5 28780
+ 64 28789
+ 17 28785
+ 7383 28791
= 28792 21411
= 28791 1
+ 5 28779
+ 20676 28795
+ 17 28784
+ 20716 28797
= 28798 20745
= 28797 1
+ 5 28778
+ 28328 28801
+ 17 28783
+ 28349 28803
= 28804 28376
+ 17 28383
+ 28352 25
= 28806 28807
spec 27980 28331 27981
spec 28808 9700 28809
refl 28802
law 28811
subst 28805 28801 28692 28810 28812
+ 17 28376
+ 28349 25
= 28814 28815
spec 27980 28328 27981
spec 28816 28778 28817
subst 28800 28802 28693 28813 28818
refl 28796
law 28820
subst 28799 28795 28693 28819 28821
+ 17 20745
+ 20716 25
= 28823 28824
spec 27980 20676 27981
spec 28825 28779 28826
subst 28794 28796 28694 28822 28827
refl 28790
law 28829
subst 28793 28789 28694 28828 28830
+ 17 21411
+ 7383 25
= 28832 28833
spec 27980 64 27981
spec 28834 28780 28835
subst 28788 28790 28695 28831 28836
+ 9700 28772
+ 5 28838
+ 11837 28775
+ 17 28840
= 28841 25
= 28840 1
+ 9700 28771
+ 64 28844
+ 11837 28774
+ 7383 28846
= 28847 21411
= 28846 1
+ 9700 28494
+ 20676 28850
+ 11837 28496
+ 20716 28852
= 28853 20745
= 28852 1
+ 9700 28331
+ 28328 28856
+ 11837 28352
+ 28349 28858
= 28859 28376
spec 28401 28331 28402
refl 28857
law 28862
subst 28860 28856 28778 28861 28863
+ 11837 28376
+ 28349 28399
= 28865 28866
+ 20687 8
+ 20687 1
+ 5 28869
= 28868 28870
all 28871
spec 34 9700 4115
spec 28872 28328 28873
spec 28867 28331 28874
subst 28855 28857 28779 28864 28875
refl 28851
law 28877
subst 28854 28850 28779 28876 28878
+ 11837 20745
+ 20716 28399
= 28880 28881
spec 28872 20676 28873
spec 28882 28494 28883
subst 28849 28851 28780 28879 28884
refl 28845
law 28886
subst 28848 28844 28780 28885 28887
+ 11837 21411
+ 7383 28399
= 28889 28890
spec 28872 64 28873
spec 28891 28771 28892
subst 28843 28845 28781 28888 28893
refl 28839
law 28895
subst 28842 28838 28781 28894 28896
+ 28697 1
+ 17 28399
= 28898 28899
spec 27690 9700 27691
spec 28900 28772 28901
subst 28777 28839 28782 28897 28902
subst 28777 28782 28695 28837 28903
* 51 28386
* 28764 28386
+ 28905 28906
* 51 28697
* 28767 28697
+ 28908 28909
= 28910 1
+ 28386 28906
+ 28697 28909
= 28913 28898
= 28909 1
+ 20676 28331
+ 28650 28916
+ 20716 28352
+ 28652 28918
= 28919 1
+ 28328 28916
+ 64 28921
+ 28349 28918
+ 7383 28923
= 28924 21411
+ 28349 20745
+ 20716 28376
= 28926 28927
+ 28438 1
+ 5 28929
= 28441 28930
all 28931
spec 34 28328 4115
spec 28932 20676 28933
spec 28928 28331 28934
refl 28922
law 28936
subst 28925 28921 28771 28935 28937
spec 28655 28916 28656
subst 28920 28922 28772 28938 28939
* 2401 28386
+ 28660 28941
* 5 28697
* 20685 28697
+ 28943 28944
= 28945 1
+ 28650 28941
+ 28652 28944
= 28948 28653
= 28944 1
* 2401 5
* 2401 9700
+ 28951 28952
* 20685 17
* 20685 11837
+ 28954 28955
= 28956 1
+ 20676 28952
+ 20716 28955
= 28959 20745
= 28955 1
* 112 9700
* 1 28962
* 127 11837
* 5 28964
= 28965 59
= 28964 1
* 421 112
* 14494 127
= 28969 11330
refl 28968
law 28971
subst 28970 421 9700 28669 28972
= 1 28969
* 14494 1
* 127 328
= 28975 28976
spec 21164 17 21165
spec 28977 112 28978
subst 28974 28968 28962 28979 28972
subst 28967 28968 28544 28973 28980
subst 28967 28544 28330 28552 28981
refl 28963
law 28983
subst 28966 28962 28330 28982 28984
* 20685 1
* 5 9754
= 28986 28987
spec 85 112 10256
spec 28988 9700 28989
subst 28961 28963 28331 28985 28990
refl 28958
law 28992
subst 28960 28952 28331 28991 28993
+ 1 28955
= 28956 28995
= 28954 1
* 1 148
* 5 146
= 28999 59
refl 28998
law 29001
subst 29000 148 2464 11333 29002
spec 28988 5 28989
subst 28997 28998 20676 29003 29004
refl 28953
law 29006
subst 28996 28951 20676 29005 29007
subst 28957 28958 28916 28994 29008
* 20685 25
+ 28954 28986
= 29010 29011
* 10235 8
* 10235 5
+ 29014 10293
= 29013 29015
all 29016
spec 74 2401 4115
spec 29017 5 29018
spec 29012 9700 29019
subst 28950 28953 28916 29009 29020
refl 28947
law 29022
subst 28949 28941 28916 29021 29023
+ 1 28944
= 28945 29025
refl 28942
law 29027
subst 29026 28660 28650 28665 29028
subst 28946 28947 28917 29024 29029
* 28767 1
+ 59 28986
= 29031 29032
spec 79 2401 27844
spec 29033 28386 29034
subst 28915 28942 28917 29030 29035
subst 28915 28917 28772 28940 29036
refl 28912
law 29038
subst 28914 28906 28772 29037 29039
+ 1 28909
= 28910 29041
= 28908 1
+ 240 9810
* 51 11837
+ 7382 29045
= 29046 1
+ 5 9810
+ 17 29045
= 29049 25
spec 56 9700 4115
refl 29048
law 29052
subst 29050 9810 9700 29051 29053
+ 1 29045
= 29046 29055
refl 29044
law 29057
subst 29056 240 5 7387 29058
subst 29047 29048 28386 29054 29059
* 51 25
+ 7382 55
= 29061 29062
spec 21321 5 21322
spec 29063 9700 29064
subst 29043 29044 28386 29060 29065
refl 28907
law 29067
subst 29042 28905 28386 29066 29068
subst 28911 28912 28773 29040 29069
* 28768 1
+ 55 29031
= 29071 29072
spec 7394 28764 7395
spec 29073 28386 29074
subst 28770 28907 28773 29070 29075
subst 28770 28773 28695 28904 29076
* 28765 517
* 28768 28324
= 29079 29071
refl 29078
law 29081
subst 29080 517 28386 28673 29082
* 1 28324
= 28325 29084
= 738 1
+ 28764 51
+ 28767 51
= 29088 1
+ 51 2401
+ 1 29090
+ 5 231
= 29092 12789
spec 34 1 4115
spec 33 51 29094
spec 29093 2401 29095
+ 2401 51
+ 1 29097
+ 20685 51
+ 5 29099
= 29100 8
+ 20685 1
+ 1 20685
= 29102 29103
spec 15 2401 4115
spec 29104 51 29105
refl 29098
law 29107
subst 29101 29097 29090 29106 29108
+ 28767 1
+ 5 29102
= 29110 29111
spec 22 2401 27731
spec 29112 51 29113
subst 29089 29098 29091 29109 29114
subst 29089 29091 28765 29096 29115
s 28764
= 1 29088
+ 28764 0
s 29119
+ 28767 0
s 29121
= 29122 193
add0 28764
law 29124
refl 29120
law 29126
subst 29123 29119 28764 29125 29127
addS 28764 0
law 29129
subst 29089 29120 29117 29128 29130
refl 29087
law 29132
subst 29118 29087 29117 29131 29133
= 738 193
= 640 1
* 8049 1
* 4218 5
= 29138 1
+ 55 328
+ 240 9730
= 29141 1
+ 1 328
+ 5 9730
= 29144 8
spec 11331 1 11332
refl 29143
law 29147
subst 29145 328 2401 29146 29148
+ 1 9730
= 29141 29150
refl 29140
law 29152
subst 29151 55 1 21820 29153
subst 29142 29143 28764 29149 29154
spec 11345 1 11346
subst 29139 29140 28764 29155 29156
= 640 64
refl 378
law 29159
subst 29158 373 8049 8066 29160
subst 29136 29137 28764 29157 29161
refl 516
law 29163
subst 29135 378 28764 29162 29164
subst 29086 29117 29087 29134 29165
subst 29086 29087 28765 29116 29166
refl 518
law 29168
subst 29085 516 28765 29167 29169
subst 28763 29078 28766 29083 29170
subst 28763 28766 28695 29077 29171
refl 519
law 29173
subst 28762 518 28695 29172 29174
subst 28327 28696 28337 28761 29175
subst 28327 28337 523 28691 29176
gen 29177
gen 29178
gen 29179
gen 29180
mp 528 28323 29181
intro 29182
imp 495 27188
all 29184
imp 29185 89
all 29186
imp 29187 89
imp 204 29188
all 29189
spec 29189 1 4115
spec 92 1 4115
mp 92 29191 29192
intro 29193
imp 377 27188
all 29195
imp 29196 89
all 29197
imp 29198 89
imp 451 29199
imp 29189 29200
all 29201
imp 1340 506
all 29203
imp 29204 89
all 29205
imp 29206 89
imp 97 29207
ind 29189
* 6 112
s 29210
* 29211 1
* 260 0
s 29213
= 29212 29214
imp 29215 89
all 29216
imp 29217 89
imp 1340 29218
all 29219
spec 29205 0 4115
spec 181 1 4115
imp 97 186
imp 258 29223
all 23586
spec 125 193 4115
spec 29225 0 29226
spec 29224 1 29227
mp 1340 29228 4115
mp 97 29229 17301
mp 180 29222 29230
intro 29231
dne 29232
intro 29233
gen 29234
mp 29220 29221 29235
intro 29236
intro 29237
mp 29208 29209 29238
spec 26445 5 26446
mp 102 29240 26448
mp 451 29241 4115
mp 204 4115 29242
* 25949 17
s 29244
= 27198 29245
imp 29246 89
all 29247
imp 29248 89
imp 5416 29249
all 29250
imp 29251 89
all 29252
imp 29253 89
* 456 5
= 29255 27375
imp 29256 89
all 29257
imp 29258 89
imp 29259 89
all 29260
* 586 5
= 29262 27386
imp 29263 89
all 29264
imp 29265 89
imp 29266 89
all 29267
imp 29268 89
imp 2654 29269
imp 18512 29270
imp 25947 29271
imp 3898 29272
imp 25543 25993
imp 235 29274
all 29275
* 757 5
s 27411
= 29277 29278
imp 29279 89
all 29280
imp 29281 89
imp 29282 89
all 29283
imp 29284 89
imp 451 29285
imp 9208 29286
imp 29276 29287
imp 4045 29288
all 29289
= 59 762
imp 29291 89
all 29292
imp 29293 89
imp 436 29294
imp 235 29295
all 29296
* 790 5
* 25277 1
s 29299
= 29298 29300
imp 29301 89
all 29302
imp 29303 89
imp 29304 89
all 29305
imp 29306 89
imp 451 29307
imp 447 29308
imp 29297 29309
imp 5659 29310
all 29311
all 29312
spec 472 112 4115
spec 29313 17 29314
spec 29290 17 29315
spec 29273 5 29316
mp 432 29317 4115
mp 443 29318 4115
spec 92 17 4115
mp 18457 29319 29320
mp 812 29321 4115
* 27515 17
s 29323
= 27543 29324
imp 29325 89
all 29326
imp 29327 89
imp 5579 29328
all 29329
imp 29330 89
all 29331
imp 29332 89
* 26198 1
* 26229 17
s 29335
= 29334 29336
imp 29337 89
all 29338
imp 29339 89
imp 3480 29340
all 29341
imp 29342 89
all 29343
imp 29344 89
* 127 29324
+ 29346 17
* 27515 29347
s 29348
= 27543 29349
imp 29350 89
all 29351
imp 29352 89
imp 5579 29353
all 29354
* 17 27375
+ 29356 1
spec 29343 29357 4115
* 790 1
= 29359 5
imp 29360 89
all 29361
imp 29362 89
s 27615
* 27247 29364
* 112 29364
+ 29366 5
* 25949 29367
s 29368
= 1 29349
* 27515 1
s 29371
* 127 29372
+ 29373 1
* 27515 29374
s 29375
* 27517 29372
= 29376 29377
* 26229 1
s 29379
* 5 29380
+ 29381 1
* 26229 29382
s 29383
* 26229 5
s 29385
* 29386 29380
= 29384 29387
all 29388
spec 483 25949 4115
spec 29389 112 29390
spec 29378 5 29391
refl 29369
law 29393
subst 29370 29369 29365 29392 29394
imp 9413 89
* 27517 29324
= 27543 29397
imp 29398 89
all 29399
imp 29400 89
* 26229 274
s 29402
= 29359 29403
imp 29404 89
all 29405
imp 29406 89
* 29403 5
= 29359 29408
imp 29409 89
all 29410
imp 29411 89
imp 29407 29412
= 27467 17
imp 29414 89
all 29415
imp 29416 89
= 27467 69
imp 29418 89
all 29419
imp 29420 89
imp 29417 29421
all 29422
* 193 584
s 29424
spec 339 29425 4115
spec 29423 27247 29426
spec 29413 29364 29427
= 29334 29403
imp 29429 89
all 29430
imp 29431 89
imp 2852 29432
spec 29433 1 4115
spec 209 127 27144
spec 342 1 4115
spec 341 127 29436
mp 5579 29437 4115
mp 9161 29435 29438
mp 29396 29439 4115
mp 2246 29434 29440
mp 27547 29428 29441
mp 29401 4115 29442
intro 29443
* 26229 112
s 29445
* 29403 29446
= 29334 29447
imp 29448 89
all 29449
imp 29450 89
subst 7151 1 127 4115 7188
* 861 762
s 29453
* 29454 1
= 29455 5
imp 29456 89
all 29457
imp 29458 89
* 29364 27247
= 1 29397
* 27517 1
* 1 27517
= 29462 29463
spec 66 27247 4115
spec 29464 29364 29465
refl 29365
law 29467
subst 29461 29365 29460 29466 29468
* 25247 1
= 29470 29324
imp 29471 89
all 29472
imp 29473 89
= 29455 29446
imp 29475 89
all 29476
imp 29477 89
* 29446 5
= 29455 29479
imp 29480 89
all 29481
imp 29482 89
imp 29478 29483
* 1048 795
s 29485
* 29486 1
= 29487 17
imp 29488 89
all 29489
imp 29490 89
= 29487 69
imp 29492 89
all 29493
imp 29494 89
imp 29491 29495
all 29496
spec 339 25218 4115
spec 29497 29364 29498
spec 29484 27247 29499
* 25218 17
= 29501 29364
spec 29472 17 4115
mp 29502 29503 4115
intro 29504
mp 29474 29500 29505
subst 29459 29460 29365 29469 29506
subst 29451 127 1 29452 29507
mp 29401 4115 29508
intro 29509
mp 29396 29444 29510
intro 29511
dne 29512
subst 29363 29365 29369 29395 29513
intro 29514
gen 29515
mp 29355 29358 29516
intro 29517
mp 29345 4115 29518
intro 29519
gen 29520
mp 29258 4115 29521
intro 29522
dne 29523
mp 29333 4115 29524
intro 29525
gen 29526
mp 29261 29322 29527
intro 29528
dne 29529
mp 29254 4115 29530
intro 29531
gen 29532
mp 29187 29243 29533
intro 29534
dne 29535
intro 29536
intro 29537
gen 29538
mp 29202 29239 29539
mp 29190 29194 29540
intro 29541
intro 29542
gen 29543
gen 29544
mp 515 29183 29545
intro 29546
* 17 15725
+ 29548 5
* 112 29549
s 29550
= 29551 1
* 17 17
* 5 29553
* 1 29554
+ 7360 7383
+ 29555 29556
+ 51 29557
s 421
* 29559 15725
= 1 29560
= 29560 1
+ 51 7383
+ 51 7360
* 29563 29564
+ 51 9700
* 29566 15759
= 29567 1
+ 29555 7383
+ 29564 29569
* 5 28330
+ 29571 9700
+ 15759 29572
= 29573 1
+ 7360 29569
+ 51 29575
+ 2464 29572
+ 51 29577
= 29578 231
+ 29571 1
+ 2464 29580
+ 29571 10249
= 29581 29582
+ 15763 8
+ 5 15764
= 29584 29585
all 29586
spec 34 7360 4115
spec 29587 29555 29588
spec 29583 7383 29589
refl 29576
law 29591
subst 29579 29575 29557 29590 29592
+ 15759 1
+ 51 10249
= 29594 29595
spec 12791 7360 12792
spec 29596 29569 29597
subst 29574 29576 29558 29593 29598
* 51 29564
* 7383 29564
+ 29600 29601
* 51 15759
* 9700 15759
+ 29603 29604
= 29605 1
+ 29564 29601
+ 15759 29604
= 29608 29594
= 29604 1
+ 7383 29555
+ 1 9700
= 9702 29612
spec 15 7383 4115
spec 29613 29555 29614
* 7383 7360
+ 28609 29616
* 9700 51
* 9700 2464
+ 29618 29619
= 29620 1
+ 7383 29616
+ 9700 29619
= 29623 9702
= 29619 1
* 1 29553
* 5 29626
* 5 28329
* 17 29628
= 29629 1
* 64 29553
spec 21385 29553 21386
* 59 29553
* 69 28329
* 1 28329
= 29634 29635
refl 29633
law 29637
subst 29636 59 64 21421 29638
= 1 29634
spec 84 29553 21426
subst 29640 29633 29627 29641 29638
subst 29630 29633 29631 29639 29642
subst 29630 29631 29555 29632 29643
* 17 7360
* 5 29645
* 112 2464
* 17 29647
= 29648 70
= 29647 1
* 7360 17
spec 10255 17 10257
* 70 17
* 148 112
= 29654 2401
refl 29653
law 29656
subst 29655 70 7360 10262 29657
= 1 29654
spec 9711 17 10267
subst 29659 29653 29645 29660 29657
subst 29650 29653 29651 29658 29661
subst 29650 29651 29626 29652 29662
refl 29646
law 29664
subst 29649 29645 29626 29663 29665
spec 9708 7360 9714
subst 29625 29646 29627 29666 29667
subst 29625 29627 29555 29644 29668
refl 29622
law 29670
subst 29624 29616 29555 29669 29671
+ 1 29619
= 29620 29673
spec 53 7383 4115
refl 29617
law 29676
subst 29674 28609 7383 29675 29677
subst 29621 29622 29611 29672 29678
* 9700 231
+ 29618 9706
= 29680 29681
* 11837 8
* 11837 5
+ 29684 11840
= 29683 29685
all 29686
spec 74 7383 4115
spec 29687 51 29688
spec 29682 7360 29689
subst 29610 29617 29611 29679 29690
subst 29610 29611 29569 29615 29691
refl 29607
law 29693
subst 29609 29601 29569 29692 29694
+ 1 29604
= 29605 29696
= 29603 1
* 51 7360
+ 15073 29699
* 51 2464
+ 15073 29701
= 29702 1
+ 51 29699
+ 51 29701
= 29705 231
spec 56 7360 4115
refl 29704
law 29708
subst 29706 29699 7360 29707 29709
+ 1 29701
= 29702 29711
refl 29700
law 29713
subst 29712 15073 51 15074 29714
subst 29703 29704 29564 29710 29715
* 51 231
+ 15073 55
= 29717 29718
spec 21321 51 21322
spec 29719 7360 29720
subst 29698 29700 29564 29716 29721
refl 29602
law 29723
subst 29697 29600 29564 29722 29724
subst 29606 29607 29570 29695 29725
* 29566 1
+ 55 9706
= 29727 29728
spec 7394 7383 7395
spec 29729 29564 29730
subst 29568 29602 29570 29726 29731
subst 29568 29570 29558 29599 29732
* 29563 474
* 29566 15725
= 29735 29727
= 15725 1
+ 7360 51
= 10249 10999
spec 15 7360 4115
spec 29739 51 29740
s 7360
= 1 15762
= 15762 1
+ 7360 0
s 29745
= 15780 193
add0 7360
law 29748
refl 29746
law 29750
subst 29747 29745 7360 29749 29751
addS 7360 0
law 29753
subst 29744 29746 29742 29752 29754
refl 29738
law 29756
subst 29743 29738 29742 29755 29757
= 15725 193
refl 474
law 29760
subst 29759 70 7360 10262 29761
subst 29737 29742 29738 29758 29762
subst 29737 29738 29564 29741 29763
refl 29734
law 29765
subst 29736 474 29564 29764 29766
* 1 15725
= 29560 29768
= 29559 1
+ 7383 51
spec 29613 51 29614
s 7383
+ 9700 51
= 1 29774
= 29774 1
+ 7383 0
s 29777
+ 9700 0
s 29779
= 29780 193
add0 7383
law 29782
refl 29778
law 29784
subst 29781 29777 7383 29783 29785
addS 7383 0
law 29787
subst 29776 29778 29773 29786 29788
refl 29771
law 29790
subst 29775 29771 29773 29789 29791
= 29559 193
refl 479
law 29794
subst 29793 69 7383 9722 29795
subst 29770 29773 29771 29792 29796
subst 29770 29771 29563 29772 29797
refl 480
law 29799
subst 29769 479 29563 29798 29800
subst 29562 29734 29565 29767 29801
subst 29562 29565 29558 29733 29802
subst 29561 480 29558 29803 29800
+ 29557 51
+ 2464 9700
+ 29571 29806
+ 29807 51
= 29808 1
+ 51 29556
+ 29555 29810
+ 29571 231
+ 51 29580
= 29812 29813
* 17 28351
+ 29815 8
+ 29815 1
+ 5 29817
= 29816 29818
all 29819
spec 34 29555 4115
spec 29820 51 29821
spec 29814 29556 29822
+ 29556 51
+ 29555 29824
+ 29806 51
+ 29571 29826
= 29827 29580
= 29826 1
+ 7360 29563
+ 2464 231
= 29831 29595
spec 29587 51 29588
spec 29832 7383 29833
+ 7360 29771
+ 2464 29774
= 29836 10249
refl 29835
law 29838
subst 29837 29771 29563 29772 29839
+ 29806 1
+ 2464 9702
= 29841 29842
+ 15763 5
+ 29844 1
= 29845 29584
all 29846
spec 23 7360 4115
spec 29847 7383 29848
spec 29843 51 29849
subst 29829 29835 29830 29840 29850
subst 29829 29830 29810 29834 29851
refl 29825
law 29853
subst 29828 29824 29810 29852 29854
+ 29807 1
+ 29571 29841
= 29856 29857
+ 29815 5
+ 29859 1
= 29860 29816
all 29861
spec 23 29555 4115
spec 29862 29556 29863
spec 29858 51 29864
subst 29809 29825 29811 29855 29865
subst 29809 29811 29558 29823 29866
s 29557
= 1 29808
+ 29557 0
s 29870
+ 29807 0
s 29872
= 29873 193
add0 29557
law 29875
refl 29871
law 29877
subst 29874 29870 29557 29876 29878
addS 29557 0
law 29880
subst 29809 29871 29868 29879 29881
refl 29805
law 29883
subst 29869 29805 29868 29882 29884
= 29551 193
= 29550 1
* 1 7383
+ 29888 5
+ 1 29889
* 17 29890
* 5 9700
+ 29892 17
+ 5 29893
* 112 29894
= 29895 1
* 17 29889
+ 70 29897
* 112 29893
+ 148 29899
= 29900 1
+ 7360 29897
+ 2464 29899
= 29903 10249
= 29899 1
* 17 29888
+ 29906 69
* 112 29892
+ 29908 421
= 29909 1
+ 29555 69
+ 29571 421
= 29912 29580
refl 29911
law 29914
subst 29913 69 7383 9722 29915
+ 1 421
= 29909 29917
= 29908 1
* 17 7383
* 1 29920
* 5 28962
= 29922 59
= 28962 1
* 7383 17
spec 9708 17 9714
* 69 17
= 28968 2401
refl 29927
law 29929
subst 29928 69 7383 9722 29930
= 1 28968
spec 9729 17 9736
subst 29932 29927 29920 29933 29930
subst 29924 29927 29925 29931 29934
subst 29924 29925 29554 29926 29935
refl 29921
law 29937
subst 29923 29920 29554 29936 29938
* 7360 7383
spec 10255 7383 10257
* 70 7383
* 148 9700
= 29943 28328
refl 29942
law 29945
subst 29944 70 7360 10262 29946
= 1 29943
spec 9711 7383 10267
subst 29948 29942 29906 29949 29946
subst 29919 29942 29940 29947 29950
subst 29919 29940 29921 29941 29951
subst 29919 29921 29555 29939 29952
refl 29907
law 29954
subst 29918 29906 29555 29953 29955
subst 29910 29911 29569 29916 29956
+ 29892 1
* 112 29958
+ 29908 328
= 29959 29960
spec 9757 29888 9758
spec 29961 5 29962
subst 29905 29907 29569 29957 29963
refl 29902
law 29965
subst 29904 29897 29569 29964 29966
+ 1 29899
= 29900 29968
refl 29898
law 29970
subst 29969 70 7360 10262 29971
subst 29901 29902 29575 29967 29972
spec 9784 29889 10281
subst 29896 29898 29575 29973 29974
subst 29896 29575 29557 29590 29975
= 29550 328
= 29549 1
+ 29889 1
+ 29893 5
= 29980 1
+ 29888 13
+ 29892 8
+ 5 29958
= 29983 29984
* 17 11837
+ 29986 8
+ 29986 1
+ 5 29988
= 29987 29989
all 29990
spec 34 29888 4115
spec 29991 1 29992
spec 29985 5 29993
+ 29888 8
+ 29892 18
= 29996 29958
refl 29995
law 29998
subst 29997 8 13 27938 29999
+ 29893 1
+ 29892 25
= 30001 30002
+ 29986 5
+ 30004 1
= 30005 29987
all 30006
spec 23 29888 4115
spec 30007 5 30008
spec 30003 1 30009
subst 29981 29995 29982 30000 30010
subst 29981 29982 29890 29994 30011
= 29549 13
= 29548 1
* 5 29564
* 17 15759
= 30016 1
+ 5 29888
spec 7378 29888 7379
* 5 7360
+ 9769 30020
* 17 2464
+ 9771 30022
= 30023 1
+ 5 30020
+ 17 30022
= 30026 25
= 30022 1
* 64 17
spec 21385 17 21386
* 59 17
* 69 112
= 30032 2401
refl 30031
law 30034
subst 30033 59 64 21421 30035
= 1 30032
spec 84 17 21426
subst 30037 30031 30020 30038 30035
subst 30028 30031 30029 30036 30039
subst 30028 30029 29888 30030 30040
refl 30025
law 30042
subst 30027 30020 29888 30041 30043
+ 1 30022
= 30023 30045
refl 30021
law 30047
subst 30046 9769 5 9775 30048
subst 30024 30025 30018 30044 30049
spec 9781 7360 9787
subst 30017 30021 30018 30050 30051
subst 30017 30018 29889 30019 30052
= 29548 70
refl 475
law 30055
subst 30054 474 29564 29764 30056
subst 30014 30015 29889 30053 30057
refl 476
law 30059
subst 30013 475 29889 30058 30060
subst 29978 29979 29890 30012 30061
refl 477
law 30063
subst 29977 476 29890 30062 30064
subst 29887 29891 29557 29976 30065
refl 478
law 30067
subst 29886 477 29557 30066 30068
subst 29552 29868 29805 29885 30069
subst 29552 29805 29558 29867 30070
subst 29552 29558 480 29804 30071
gen 30072
gen 30073
gen 30074
mp 484 29547 30075
intro 30076
* 24042 5
* 25218 1
s 30079
= 30078 30080
imp 30081 89
all 30082
imp 30083 89
imp 30084 89
all 30085
imp 30086 89
= 58 274
imp 30088 89
all 30089
spec 25946 193 4115
spec 314 1 4115
mp 314 30091 30092
imp 707 186
imp 14898 30094
spec 29225 17 29226
spec 30095 112 30096
+ 193 5
= 30098 17
spec 493 5 4115
+ 6 17
= 30101 1
+ 51 13
+ 168 5
= 1 30104
= 30104 1
+ 8956 5
= 30107 1
+ 51 18
= 30109 231
refl 12789
law 30111
subst 30110 8 13 27938 30112
+ 8956 1
+ 51 25
= 30114 30115
spec 12791 5 12792
spec 30116 1 30117
subst 30108 12789 30103 30113 30118
= 30104 13
= 168 1
spec 7378 51 7379
= 1 3163
= 3163 1
= 8983 193
refl 7415
law 30126
subst 30125 7414 5 19019 30127
addS 5 0
law 30129
subst 30124 7415 6 30128 30130
refl 7361
law 30132
subst 30123 7361 6 30131 30133
subst 30121 7361 7374 30122 30134
refl 7
law 30136
subst 30120 6 7374 30135 30137
subst 30106 12788 30103 30119 30138
subst 30105 7 30103 30139 30137
+ 231 5
spec 12791 1 12792
spec 12790 5 30142
= 30101 42
refl 30098
law 30145
subst 30144 193 231 7428 30146
subst 30102 30141 30103 30143 30147
subst 30102 30103 7 30140 30148
subst 30102 7 17 4115 30149
mp 30099 30100 30150
intro 30151
mp 495 30097 30152
mp 1880 30153 4115
mp 2654 30093 30154
* 26084 5
s 29470
= 30156 30157
imp 30158 89
all 30159
imp 30160 89
imp 30161 89
all 30162
imp 30163 89
* 24042 1
* 24041 24041
* 24041 30166
s 30167
= 30165 30168
imp 30169 89
all 30170
= 231 24041
imp 30172 89
all 30173
imp 30174 89
spec 419 452 4115
spec 19373 274 19374
mp 19363 30177 8780
mp 4045 30178 4115
mp 30175 30176 30179
* 635 762
s 30181
* 30182 5
s 29455
= 30183 30184
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
* 633 26083
* 10986 30192
+ 30193 5
* 26084 30194
= 30195 30157
imp 30196 89
all 30197
imp 30198 89
* 373 24041
* 3037 30200
+ 30201 1
spec 30189 30202 4115
* 24042 30202
* 25218 30201
s 30205
= 30204 30206
spec 30197 30201 4115
= 30195 1
* 24042 30201
+ 30210 30165
* 26084 30193
+ 30212 30156
= 30213 1
+ 30210 30168
* 26083 26083
* 26083 30216
s 30217
+ 30212 30218
= 30219 1
* 585 30201
s 30221
+ 30210 30222
* 25156 30193
s 30224
+ 30212 30225
= 30226 1
+ 24042 585
* 30228 30201
s 30229
+ 26084 25156
* 30231 30193
s 30232
* 1 30193
s 30234
= 30233 30235
= 1 25247
= 25247 1
+ 373 168
* 30239 584
s 30240
+ 633 373
* 30242 591
s 30243
= 30244 1
+ 24041 585
s 30246
= 1 30231
+ 26084 1
+ 26083 1
s 30250
= 30249 30251
spec 11 24041 4115
spec 30252 585 30253
refl 30228
law 30255
subst 30248 30228 30247 30254 30256
= 30244 193
* 30242 1
+ 643 378
= 30259 30260
+ 635 5
* 30262 1
+ 19500 59
= 30263 30264
all 30265
spec 80 373 4115
spec 30266 168 30267
spec 30261 584 30268
refl 30241
law 30270
subst 30258 30240 30246 30269 30271
subst 30245 30247 30228 30257 30272
s 9718
= 25247 30274
s 1565
= 1 30242
addS 373 17
law 30278
refl 30239
law 30280
subst 30277 30239 30276 30279 30281
= 635 193
+ 633 112
= 1 30284
refl 1565
law 30286
subst 30285 1565 127 4115 30287
refl 633
law 30289
subst 30283 127 1565 30288 30290
subst 4156 30276 30239 30282 30291
refl 25218
law 30293
subst 30275 633 30239 30292 30294
subst 30238 30241 30228 30273 30295
subst 30237 25218 30228 30296 30294
refl 30230
law 30298
subst 30236 30228 25218 30297 30299
+ 30210 30221
s 30301
+ 30212 30224
s 30303
= 30304 193
= 1 30232
* 30231 1
* 26084 1
* 25156 1
+ 30308 30309
= 30307 30310
+ 30182 5
* 30312 1
* 30182 1
+ 30314 59
= 30313 30315
all 30316
spec 80 24042 4115
spec 30317 585 30318
spec 30311 30201 30319
refl 30229
law 30321
subst 30306 30229 30301 30320 30322
refl 30302
law 30324
subst 30305 30301 30229 30323 30325
addS 30210 30221
law 30327
subst 30227 30302 30230 30326 30328
subst 30227 30230 30206 30300 30329
+ 30212 193
= 30219 30331
= 1 30224
= 30224 1
* 168 3037
* 584 30200
* 30335 30336
* 591 30192
* 1 30338
= 30339 30217
* 373 10986
= 1 30341
= 30341 1
* 373 909
* 633 23806
= 30345 643
refl 30344
law 30347
subst 30346 909 584 4115 30348
+ 29892 2464
+ 7383 30350
+ 5 30351
= 1 30345
= 30345 1
+ 5 7383
* 8049 30355
* 4218 28332
= 30357 1
+ 30355 30350
+ 28332 1
+ 17 9702
= 30360 30361
spec 27690 7383 27691
spec 30362 30350 30363
* 51 30355
* 112 30355
+ 30365 30366
* 51 28332
* 127 28332
+ 30368 30369
= 30370 1
+ 30355 30366
+ 28332 30369
= 30373 30360
= 30369 1
+ 2464 29892
spec 15766 29892 15767
* 112 7383
+ 148 30378
* 127 9700
+ 146 30380
= 30381 1
+ 2464 30378
+ 15763 30380
= 30384 15764
= 30380 1
* 5 421
* 17 14494
= 30388 70
refl 30387
law 30390
subst 30389 421 9700 28669 30391
* 2464 17
* 15763 1
* 17 9754
= 30394 30395
spec 9712 112 9713
spec 30396 17 30397
* 148 17
* 146 112
= 30400 2401
refl 30399
law 30402
subst 30401 148 2464 11333 30403
= 1 30400
* 146 1
* 127 70
= 30406 30407
spec 21164 5 21165
spec 30408 17 30409
subst 30405 30399 30378 30410 30403
subst 30386 30399 30393 30404 30411
subst 30386 30393 30387 30398 30412
subst 30386 30387 29892 30392 30413
refl 30383
law 30415
subst 30385 30378 29892 30414 30416
+ 1 30380
= 30381 30418
refl 30379
law 30420
subst 30419 148 2464 11333 30421
subst 30382 30383 30376 30417 30422
* 127 25
+ 146 9754
= 30424 30425
* 274 8
+ 6030 10302
= 30427 30428
all 30429
spec 74 112 4115
spec 30430 5 30431
spec 30426 7383 30432
subst 30375 30379 30376 30423 30433
subst 30375 30376 30350 30377 30434
refl 30372
law 30436
subst 30374 30366 30350 30435 30437
+ 1 30369
= 30370 30439
= 30368 1
+ 240 9807
+ 7382 9810
= 30443 1
+ 5 9807
+ 17 9810
= 30446 25
refl 30445
law 30448
subst 30447 9807 7383 9864 30449
+ 1 9810
= 30443 30451
refl 30442
law 30453
subst 30452 240 5 7387 30454
subst 30444 30445 30355 30450 30455
spec 29063 7383 29064
subst 30441 30442 30355 30456 30457
refl 30367
law 30459
subst 30440 30365 30355 30458 30460
subst 30371 30372 30359 30438 30461
spec 11345 30355 11346
subst 30358 30367 30359 30462 30463
subst 30358 30359 30352 30364 30464
* 8049 909
* 4218 23806
= 30467 11343
= 23806 1
* 8956 5
* 8049 17
= 30471 1
+ 240 69
+ 7382 421
= 30474 1
+ 5 69
+ 17 421
= 30477 25
refl 30476
law 30479
subst 30478 69 7383 9722 30480
= 30474 29917
refl 30473
law 30483
subst 30482 240 5 7387 30484
subst 30475 30476 30355 30481 30485
= 29137 29140
spec 7394 17 7395
spec 30487 5 30488
subst 30472 30473 30355 30486 30489
= 23806 7360
refl 909
law 30492
subst 30491 168 8956 8996 30493
subst 30469 30470 30355 30490 30494
refl 30466
law 30496
subst 30468 909 30355 30495 30497
* 1 23806
= 30345 30499
subst 30500 373 8049 8066 30348
subst 30354 30466 30356 30498 30501
subst 30354 30356 30352 30465 30502
subst 30353 30344 30352 30503 30348
* 8956 11319
+ 17 15763
* 8049 30506
= 30507 1
+ 7383 29892
+ 11319 30509
+ 9700 29986
+ 30506 30511
= 30512 1
+ 2464 30509
+ 5 30514
+ 15763 30511
+ 17 30516
= 30517 25
= 30516 1
+ 7383 30376
+ 15763 29986
+ 9700 30521
= 30522 9702
refl 30520
law 30524
subst 30523 30376 30350 30377 30525
+ 15763 9702
+ 9700 15764
= 30527 30528
+ 869 8
+ 869 1
+ 5 30531
= 30530 30532
all 30533
spec 34 2464 4115
spec 30534 7383 30535
spec 30529 29892 30536
subst 30519 30520 30351 30526 30537
refl 30515
law 30539
subst 30518 30514 30351 30538 30540
+ 30506 1
+ 17 15764
= 30542 30543
spec 27690 2464 27691
spec 30544 30509 30545
subst 30513 30515 30352 30541 30546
* 51 11319
* 17 11319
+ 30548 30549
* 51 30506
* 112 30506
+ 30551 30552
= 30553 1
+ 11319 30549
+ 30506 30552
= 30556 30542
= 30552 1
+ 69 30022
* 112 15763
+ 421 30560
= 30561 1
+ 7383 30022
+ 9700 30560
= 30564 9702
= 30560 1
* 7383 112
spec 9708 112 9714
* 421 127
= 30569 11330
refl 30032
law 30571
subst 30570 69 7383 9722 30572
= 1 30569
spec 9729 112 9736
subst 30574 30032 30022 30575 30572
subst 30566 30032 30567 30573 30576
subst 30566 30567 29892 30568 30577
refl 30563
law 30579
subst 30565 30022 29892 30578 30580
+ 1 30560
= 30561 30582
refl 30559
law 30584
subst 30583 69 7383 9722 30585
subst 30562 30563 30509 30581 30586
spec 9752 2464 9759
subst 30558 30559 30509 30587 30588
refl 30555
law 30590
subst 30557 30549 30509 30589 30591
+ 1 30552
= 30553 30593
= 30551 1
+ 240 29701
* 51 15763
+ 7382 30597
= 30598 1
+ 5 29701
+ 17 30597
= 30601 25
spec 56 2464 4115
refl 30600
law 30604
subst 30602 29701 2464 30603 30605
+ 1 30597
= 30598 30607
refl 30596
law 30609
subst 30608 240 5 7387 30610
subst 30599 30600 11319 30606 30611
spec 29063 2464 29064
subst 30595 30596 11319 30612 30613
refl 30550
law 30615
subst 30594 30548 11319 30614 30616
subst 30554 30555 30510 30592 30617
spec 30487 11319 30488
subst 30508 30550 30510 30618 30619
subst 30508 30510 30352 30547 30620
* 8956 3037
* 8049 10986
= 30623 29137
refl 30622
law 30625
subst 30624 3037 11319 11353 30626
* 1 10986
= 30341 30628
refl 30335
law 30630
subst 30629 168 8956 8996 30631
subst 30343 30622 30505 30627 30632
subst 30343 30505 30352 30621 30633
subst 30343 30352 30344 30504 30634
subst 30343 30344 24041 30349 30635
subst 30342 30335 24041 30636 30631
* 26083 1
= 30638 30217
= 1 30338
= 30338 1
* 584 373
* 30642 24041
* 591 633
* 30644 26083
* 1 26083
= 30645 30646
spec 9822 373 9823
refl 30643
law 30649
subst 30647 30642 24041 30648 30650
= 1 30645
* 30644 1
* 591 643
= 30653 30654
spec 9851 373 9852
spec 30655 24041 30656
subst 30652 30643 30336 30657 30650
subst 30641 30643 30166 30651 30658
refl 30336
law 30660
subst 30640 30336 30166 30659 30661
refl 30167
law 30663
subst 30639 30166 30336 30662 30664
subst 30340 24041 30335 30637 30665
* 10986 1
* 25156 30667
* 30341 9821
= 30668 30669
* 25202 59
* 640 11623
= 30671 30672
all 30673
* 9395 59
* 1486 70
= 30675 30676
all 30677
all 30678
spec 427 168 4115
spec 30679 584 30680
spec 30674 3037 30681
spec 30670 30200 30682
subst 30334 30337 30167 30666 30683
refl 30221
law 30685
subst 30333 30221 30167 30684 30686
refl 30215
law 30688
subst 30332 30167 30221 30687 30689
subst 30220 30223 30206 30330 30690
+ 30212 1
= 30213 30692
refl 30211
law 30694
subst 30693 30165 30168 4115 30695
subst 30214 30215 30206 30691 30696
+ 30193 1
* 26084 30698
+ 30212 30308
= 30699 30700
* 30182 8
+ 30183 30314
= 30702 30703
all 30704
spec 74 24042 4115
spec 30705 30201 30706
spec 30701 1 30707
subst 30209 30211 30206 30697 30708
mp 30207 30208 30709
intro 30710
mp 30199 30203 30711
intro 30712
mp 30191 4115 30713
intro 30714
gen 30715
mp 30171 30180 30716
intro 30717
dne 30718
mp 30164 4115 30719
intro 30720
gen 30721
mp 30090 30155 30722
intro 30723
dne 30724
mp 30087 4115 30725
intro 30726
gen 30727
mp 450 4115 30728
intro 30729
dne 30730
intro 30731
intro 30732
intro 30733
intro 30734
gen 30735
gen 30736
gen 30737
gen 30738
mp 473 30077 30739
intro 30740
* 14494 69
= 30742 1
* 112 83
* 112 69
* 127 30745
= 30746 1
* 112 21384
* 146 148
= 1 30749
spec 30408 70 30409
refl 423
law 30752
subst 30750 423 30748 30751 30753
= 30746 9754
= 30745 1
* 17 148
= 1 30757
= 30757 1
= 30757 70
refl 21384
law 30761
subst 30760 70 7360 10262 30762
subst 30759 30020 29888 30041 30763
subst 30758 21384 29888 30764 30762
* 17 64
= 30378 1
* 1 69
= 30387 59
refl 30768
law 30770
subst 30769 69 7383 9722 30771
* 7360 5
spec 10255 5 10257
* 70 5
= 30399 7360
refl 30775
law 30777
subst 30776 70 7360 10262 30778
= 1 30399
spec 9711 5 10267
subst 30780 30775 30766 30781 30778
subst 30767 30775 30773 30779 30782
subst 30767 30773 30768 30774 30783
subst 30767 30768 29888 30772 30784
= 30745 328
refl 83
law 30787
subst 30786 59 64 21421 30788
subst 30756 30766 29888 30785 30789
subst 30756 29888 21384 30765 30790
refl 30744
law 30792
subst 30755 83 21384 30791 30793
subst 30747 30748 423 30754 30794
spec 28977 59 28978
subst 30743 30744 423 30795 30796
gen 30797
gen 30798
gen 30799
gen 30800
mp 428 30741 30801
intro 30802
spec 236 1 4115
mp 235 30804 4115
* 17 29553
s 30806
= 1513 30807
imp 30808 89
all 30809
imp 30810 89
s 59
* 6 30812
= 30813 414
spec 30809 30812 4115
s 64
* 193 30816
* 1 1
* 1 30818
s 30819
= 30817 30820
subst 13739 5 193 4115 13778
* 6 5
s 30823
* 24277 30824
= 30825 1
+ 30818 30819
+ 30818 30827
+ 30818 30828
+ 1 30829
+ 1 30830
+ 1 30831
+ 51 30832
+ 51 30833
* 193 193
* 193 30835
s 30836
* 6 6
* 6 30838
s 30839
= 1 30840
= 30840 1
+ 30833 51
+ 412 413
+ 412 30844
+ 412 30845
+ 5 30846
+ 5 30847
+ 5 30848
+ 51 30849
+ 30850 51
= 30851 1
+ 30832 51
+ 51 30853
+ 30849 51
+ 51 30855
= 30856 231
= 30855 1
+ 51 30831
+ 1 30859
spec 29093 30831 29095
+ 30831 51
+ 1 30862
+ 30848 51
+ 5 30864
= 30865 8
= 30864 1
+ 51 30830
+ 1 30868
spec 29093 30830 29095
+ 30830 51
+ 1 30871
+ 30847 51
+ 5 30873
= 30874 8
= 30873 1
+ 51 30829
+ 1 30877
spec 29093 30829 29095
+ 30829 51
+ 1 30880
+ 30846 51
+ 5 30882
= 30883 8
= 30882 1
+ 51 30828
+ 30818 30886
+ 412 231
+ 412 1
+ 51 30889
= 30888 30890
+ 29553 8
+ 29553 1
+ 5 30893
= 30892 30894
all 30895
spec 34 30818 4115
spec 30896 51 30897
spec 30891 30828 30898
+ 30828 51
+ 30818 30900
+ 30845 51
+ 412 30902
= 30903 30889
= 30902 1
+ 51 30827
+ 30818 30906
spec 30891 30827 30898
+ 30827 51
+ 30818 30909
+ 30844 51
+ 412 30911
= 30912 30889
= 30911 1
+ 51 30819
+ 30818 30915
spec 30891 30819 30898
+ 30819 51
+ 30818 30918
+ 413 51
+ 412 30920
= 30921 30889
+ 413 1
+ 1 413
= 30923 30924
spec 15 30819 4115
spec 30925 51 30926
refl 30919
law 30928
subst 30922 30918 30915 30927 30929
+ 30844 1
+ 412 30923
= 30931 30932
+ 29553 5
+ 30934 1
= 30935 30892
all 30936
spec 23 30818 4115
spec 30937 30819 30938
spec 30933 51 30939
subst 30914 30919 30916 30930 30940
subst 30914 30916 30906 30917 30941
refl 30910
law 30943
subst 30913 30909 30906 30942 30944
+ 30845 1
+ 412 30931
= 30946 30947
spec 30937 30827 30938
spec 30948 51 30949
subst 30905 30910 30907 30945 30950
subst 30905 30907 30886 30908 30951
refl 30901
law 30953
subst 30904 30900 30886 30952 30954
+ 30846 1
+ 412 30946
= 30956 30957
spec 30937 30828 30938
spec 30958 51 30959
subst 30885 30901 30887 30955 30960
subst 30885 30887 30877 30899 30961
refl 30881
law 30963
subst 30884 30880 30877 30962 30964
+ 30847 1
+ 5 30956
= 30966 30967
spec 22 30829 27731
spec 30968 51 30969
subst 30876 30881 30878 30965 30970
subst 30876 30878 30868 30879 30971
refl 30872
law 30973
subst 30875 30871 30868 30972 30974
+ 30848 1
+ 5 30966
= 30976 30977
spec 22 30830 27731
spec 30978 51 30979
subst 30867 30872 30869 30975 30980
subst 30867 30869 30859 30870 30981
refl 30863
law 30983
subst 30866 30862 30859 30982 30984
+ 30849 1
+ 5 30976
= 30986 30987
spec 22 30831 27731
spec 30988 51 30989
subst 30858 30863 30860 30985 30990
subst 30858 30860 30833 30861 30991
refl 30854
law 30993
subst 30857 30853 30833 30992 30994
+ 30850 1
+ 51 30986
= 30996 30997
spec 12791 30832 12792
spec 30998 51 30999
subst 30852 30854 30834 30995 31000
s 30833
= 1 30851
+ 30833 0
s 31004
+ 30850 0
s 31006
= 31007 193
add0 30833
law 31009
refl 31005
law 31011
subst 31008 31004 30833 31010 31012
addS 30833 0
law 31014
subst 30852 31005 31002 31013 31015
refl 30843
law 31017
subst 31003 30843 31002 31016 31018
= 30840 193
= 30839 1
+ 1 30818
+ 1 31022
+ 51 31023
* 231 31024
+ 5 412
+ 5 31026
+ 51 31027
* 7374 31028
= 31029 1
+ 1 30828
+ 31024 31031
+ 5 30845
+ 31028 31033
= 31034 1
+ 31023 31031
+ 51 31036
+ 31027 31033
+ 51 31038
= 31039 231
= 31038 1
+ 31022 31031
+ 1 31042
+ 31026 31033
+ 5 31044
= 31045 8
= 31044 1
+ 30818 31031
+ 1 31048
+ 412 31033
+ 5 31050
= 31051 8
+ 412 8
+ 5 30889
= 31053 31054
spec 30896 1 30897
spec 31055 30828 31056
refl 31049
law 31058
subst 31052 31048 30830 31057 31059
+ 31026 1
= 31061 31054
spec 22 30818 27731
spec 31062 31031 31063
subst 31047 31049 30831 31060 31064
refl 31043
law 31066
subst 31046 31042 30831 31065 31067
+ 31027 1
+ 5 31061
= 31069 31070
spec 22 31022 27731
spec 31071 31031 31072
subst 31041 31043 30832 31068 31073
refl 31037
law 31075
subst 31040 31036 30832 31074 31076
+ 31028 1
+ 51 31069
= 31078 31079
spec 12791 31023 12792
spec 31080 31031 31081
subst 31035 31037 30833 31077 31082
* 51 31024
* 1 31024
+ 31084 31085
* 51 31028
* 5 31028
+ 31087 31088
= 31089 1
+ 31024 31085
+ 31028 31088
= 31092 31078
= 31088 1
* 1 31023
+ 52 31095
* 5 31027
+ 9769 31097
= 31098 1
+ 1 31095
+ 5 31097
= 31101 8
= 31097 1
* 1 31022
+ 30818 31104
* 5 31026
+ 412 31106
= 31107 30889
* 5 8
+ 412 59
= 31109 31110
spec 73 1 10214
spec 31111 30818 31112
refl 31105
law 31114
subst 31108 31104 30827 31113 31115
spec 31111 31022 31112
subst 31103 31105 30828 31116 31117
refl 31100
law 31119
subst 31102 31095 30828 31118 31120
+ 1 31097
= 31098 31122
refl 31096
law 31124
subst 31123 52 1 10207 31125
subst 31099 31100 31031 31121 31126
spec 10213 31023 10215
subst 31094 31096 31031 31127 31128
refl 31091
law 31130
subst 31093 31085 31031 31129 31131
+ 1 31088
= 31089 31133
= 31087 1
* 51 31023
+ 15073 31136
* 51 31027
+ 15073 31138
= 31139 1
+ 51 31136
+ 51 31138
= 31142 231
= 31138 1
* 51 31022
+ 55 31145
* 51 31026
+ 240 31147
= 31148 1
+ 1 31145
+ 5 31147
= 31151 8
= 31147 1
* 51 30818
+ 55 31154
* 51 412
+ 240 31156
= 31157 1
+ 1 31154
+ 5 31156
= 31160 8
spec 56 30818 4115
refl 31159
law 31163
subst 31161 31154 30818 31162 31164
+ 1 31156
= 31157 31166
refl 31155
law 31168
subst 31167 55 1 21820 31169
subst 31158 31159 31022 31165 31170
spec 21321 1 21322
spec 21320 30818 31172
subst 31153 31155 31022 31171 31173
refl 31150
law 31175
subst 31152 31145 31022 31174 31176
+ 1 31147
= 31148 31178
refl 31146
law 31180
subst 31179 55 1 21820 31181
subst 31149 31150 31023 31177 31182
spec 21320 31022 31172
subst 31144 31146 31023 31183 31184
refl 31141
law 31186
subst 31143 31136 31023 31185 31187
+ 1 31138
= 31139 31189
refl 31137
law 31191
subst 31190 15073 51 15074 31192
subst 31140 31141 31024 31188 31193
spec 29719 31023 29720
subst 31135 31137 31024 31194 31195
refl 31086
law 31197
subst 31134 31084 31024 31196 31198
subst 31090 31091 31032 31132 31199
spec 7393 31024 7396
subst 31030 31086 31032 31200 31201
subst 31030 31032 30833 31083 31202
* 231 30835
* 7374 30838
= 31205 7391
= 30838 1
* 231 231
* 7374 7374
= 31209 1
+ 231 31022
spec 12790 31022 30142
* 1 231
+ 29717 31213
* 51 7374
* 5 7374
+ 31215 31216
= 31217 1
+ 231 31213
+ 7374 31216
= 31220 12788
= 31216 1
+ 52 30818
+ 9769 412
+ 1 412
= 31224 31225
refl 31223
law 31227
subst 31226 52 1 10207 31228
spec 10213 1 10215
subst 31222 31223 31022 31229 31230
refl 31219
law 31232
subst 31221 31213 31022 31231 31233
+ 1 31216
= 31217 31235
= 31215 1
+ 15073 240
= 31238 1
+ 51 55
+ 51 240
= 31241 231
refl 31240
law 31243
subst 31242 55 1 21820 31244
+ 1 240
= 31238 31246
refl 29718
law 31248
subst 31247 15073 51 15074 31249
subst 31239 31240 231 31245 31250
spec 29719 1 29720
subst 31237 29718 231 31251 31252
refl 31214
law 31254
subst 31236 29717 231 31253 31255
subst 31218 31219 31211 31234 31256
spec 7393 231 7396
subst 31210 31214 31211 31257 31258
subst 31210 31211 31024 31212 31259
* 231 193
* 7374 6
= 31262 7391
refl 31261
law 31264
subst 31263 193 231 7428 31265
* 1 6
= 30838 31267
refl 30835
law 31269
subst 31268 193 231 7428 31270
subst 31207 31261 31208 31266 31271
subst 31207 31208 31024 31260 31272
refl 31204
law 31274
subst 31206 30835 31024 31273 31275
* 1 30838
= 30839 31277
refl 30836
law 31279
subst 31278 193 231 7428 31280
subst 31021 31204 31025 31276 31281
subst 31021 31025 30833 31203 31282
refl 30837
law 31284
subst 31020 30836 30833 31283 31285
subst 30842 31002 30843 31019 31286
subst 30842 30843 30834 31001 31287
subst 30841 30837 30834 31288 31285
+ 51 231
+ 51 31022
* 31290 31291
+ 51 7374
+ 51 31026
* 31293 31294
= 31295 1
+ 1 31031
+ 51 31297
+ 31291 31298
+ 5 31033
+ 51 31300
+ 31294 31301
= 31302 1
+ 31022 31298
+ 51 31304
+ 31026 31301
+ 51 31306
= 31307 231
= 31306 1
+ 30818 31298
+ 1 31310
+ 412 31301
+ 5 31312
= 31313 8
= 31312 1
+ 30818 31297
+ 51 31316
+ 412 31300
+ 51 31318
= 31319 231
= 31318 1
spec 31055 31031 31056
subst 31321 31049 30831 31060 31322
refl 31317
law 31324
subst 31320 31316 30831 31323 31325
spec 30891 31297 30898
subst 31315 31317 30859 31326 31327
refl 31311
law 31329
subst 31314 31310 30859 31328 31330
spec 31062 31298 31063
subst 31309 31311 30860 31331 31332
subst 31309 30860 30833 30861 31333
refl 31305
law 31335
subst 31308 31304 30833 31334 31336
+ 31294 1
+ 51 31061
= 31338 31339
spec 12791 31022 12792
spec 31340 31298 31341
subst 31303 31305 30834 31337 31342
* 51 31291
* 231 31291
+ 31344 31345
* 51 31294
* 7374 31294
+ 31347 31348
= 31349 1
+ 31291 31345
+ 31294 31348
= 31352 31338
= 31348 1
+ 1 30827
+ 31291 31355
+ 5 30844
+ 31294 31357
= 31358 1
+ 31022 31355
+ 51 31360
+ 31026 31357
+ 51 31362
= 31363 231
= 31362 1
+ 30818 31355
+ 1 31366
+ 412 31357
+ 5 31368
= 31369 8
spec 31055 30827 31056
refl 31367
law 31372
subst 31370 31366 31031 31371 31373
spec 31062 31355 31063
subst 31365 31367 31297 31374 31375
refl 31361
law 31377
subst 31364 31360 31297 31376 31378
spec 31340 31355 31341
subst 31359 31361 31298 31379 31380
* 1 31291
+ 31344 31382
* 5 31294
+ 31347 31384
= 31385 1
+ 31291 31382
+ 31294 31384
= 31388 31338
= 31384 1
+ 52 31104
+ 9769 31106
= 31392 1
+ 1 31104
+ 5 31106
= 31395 8
refl 31394
law 31397
subst 31396 31104 30827 31113 31398
+ 1 31106
= 31392 31400
refl 31391
law 31402
subst 31401 52 1 10207 31403
subst 31393 31394 31355 31399 31404
spec 10213 31022 10215
subst 31390 31391 31355 31405 31406
refl 31387
law 31408
subst 31389 31382 31355 31407 31409
+ 1 31384
= 31385 31411
= 31347 1
+ 15073 31145
+ 15073 31147
= 31415 1
+ 51 31145
+ 51 31147
= 31418 231
refl 31417
law 31420
subst 31419 31145 31022 31174 31421
= 31415 31178
refl 31414
law 31424
subst 31423 15073 51 15074 31425
subst 31416 31417 31291 31422 31426
spec 29719 31022 29720
subst 31413 31414 31291 31427 31428
refl 31383
law 31430
subst 31412 31344 31291 31429 31431
subst 31386 31387 31356 31410 31432
spec 7393 31291 7396
subst 31354 31383 31356 31433 31434
subst 31354 31356 31298 31381 31435
refl 31351
law 31437
subst 31353 31345 31298 31436 31438
+ 1 31348
= 31349 31440
refl 31346
law 31442
subst 31441 31344 31291 31429 31443
subst 31350 31351 31299 31439 31444
* 31293 1
+ 55 7391
= 31446 31447
spec 7394 231 7395
spec 31448 31291 31449
subst 31296 31346 31299 31445 31450
subst 31296 31299 30834 31343 31451
* 193 1
s 31453
* 31290 31454
* 31293 30824
= 31456 31446
= 30824 1
+ 31022 51
+ 31026 51
= 31460 1
+ 51 30818
+ 1 31462
spec 29093 30818 29095
+ 30818 51
+ 1 31465
+ 412 51
+ 5 31467
= 31468 8
= 30889 31225
spec 15 30818 4115
spec 31470 51 31471
refl 31466
law 31473
subst 31469 31465 31462 31472 31474
spec 31062 51 31063
subst 31461 31466 31463 31475 31476
subst 31461 31463 31291 31464 31477
s 31022
= 1 31460
+ 31022 0
s 31481
+ 31026 0
s 31483
= 31484 193
add0 31022
law 31486
refl 31482
law 31488
subst 31485 31481 31022 31487 31489
addS 31022 0
law 31491
subst 31461 31482 31479 31490 31492
refl 31459
law 31494
subst 31480 31459 31479 31493 31495
= 30824 193
= 30823 1
* 231 1
* 7374 5
= 31500 1
+ 55 30818
+ 240 412
= 31503 31225
refl 31502
law 31505
subst 31504 55 1 21820 31506
spec 7393 1 7396
subst 31501 31502 31022 31507 31508
= 30823 64
refl 31453
law 31511
subst 31510 193 231 7428 31512
subst 31498 31499 31022 31509 31513
refl 31454
law 31515
subst 31497 31453 31022 31514 31516
subst 31458 31479 31459 31496 31517
subst 31458 31459 31291 31478 31518
refl 31455
law 31520
subst 31457 31454 31291 31519 31521
* 1 30824
= 30825 31523
s 193
= 24277 1
+ 231 51
+ 7374 51
= 31528 1
+ 51 7356
+ 51 7361
= 31531 231
refl 31530
law 31533
subst 31532 7356 231 7402 31534
spec 12790 51 30142
subst 31529 31530 31290 31535 31536
s 231
= 1 31528
+ 231 0
s 31540
+ 7374 0
s 31542
= 31543 193
add0 231
law 31545
refl 31541
law 31547
subst 31544 31540 231 31546 31548
addS 231 0
law 31550
subst 31529 31541 31538 31549 31551
refl 31527
law 31553
subst 31539 31527 31538 31552 31554
= 24277 193
refl 31525
law 31557
subst 31556 193 231 7428 31558
subst 31526 31538 31527 31555 31559
subst 31526 31527 31290 31537 31560
* 31525 31454
refl 31562
law 31563
subst 31524 31525 31290 31561 31564
subst 30826 31455 31292 31522 31565
subst 30826 31292 30834 31452 31566
subst 30826 30834 30837 31289 31567
subst 30821 193 5 30822 31568
mp 30814 30815 31569
intro 31570
mp 30811 4115 31571
intro 31572
gen 31573
mp 196 30805 31574
intro 31575
dne 31576
intro 31577
gen 31578
mp 420 30803 31579
intro 31580
imp 400 89
all 31582
= 26466 17
imp 31584 89
all 31585
imp 31586 89
imp 31587 89
imp 688 31588
imp 31589 89
imp 31590 89
all 31591
imp 31592 89
spec 390 7429 4115
spec 31593 17 31594
imp 696 89
all 31596
imp 31597 89
spec 31596 1 4115
imp 26473 696
* 453 1
+ 31601 5
= 31602 584
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
imp 23771 31607
imp 31608 89
imp 31609 23780
all 31610
= 393 591
imp 31612 89
all 31613
imp 31614 89
imp 31615 89
imp 264 31616
imp 31617 89
= 591 266
imp 31619 89
all 31620
imp 31621 89
imp 31622 89
imp 264 31623
imp 31624 89
imp 31618 31625
all 31626
all 31627
spec 404 112 4115
spec 31628 17 31629
spec 31611 5 31630
spec 31600 1 31631
mp 400 31632 4115
mp 273 31599 31633
intro 31634
mp 31598 4115 31635
intro 31636
gen 31637
mp 31583 31595 31638
intro 31639
dne 31640
gen 31641
gen 31642
gen 31643
mp 411 31581 31644
intro 31645
mp 399 4115 26612
intro 31647
dne 31648
mp 264 4115 31649
mp 397 4115 4115
intro 31651
intro 31652
mp 399 4115 31653
intro 31654
dne 31655
spec 536 1 4115
= 1 26625
subst 31658 393 127 4115 26633
subst 9394 393 266 26634 31659
mp 267 31657 31660
intro 31661
mp 538 4115 31662
intro 31663
gen 31664
mp 396 31656 31665
intro 31666
dne 31667
mp 270 31650 31668
intro 31669
intro 31670
gen 31671
gen 31672
gen 31673
gen 31674
mp 405 31646 31675
intro 31676
= 379 168
imp 31678 89
all 31679
imp 31680 89
imp 31681 89
imp 377 31682
imp 31683 89
imp 31684 89
all 31685
imp 31686 89
imp 389 31687
all 31688
= 7 168
imp 31690 89
all 31691
imp 31692 89
+ 1513 5
= 31694 0
imp 31695 89
all 31696
imp 31697 89
imp 31698 89
imp 31693 31699
imp 31700 89
imp 31701 89
all 31702
imp 31703 89
ind 389
+ 58 0
= 31706 0
imp 31707 89
all 31708
imp 31709 89
imp 31710 89
imp 314 31711
imp 31712 89
spec 31702 0 4115
mp 314 4115 30092
* 193 0
+ 31716 0
= 31717 0
spec 31708 0 4115
* 6 0
+ 31720 0
= 31721 1
mul0 193
law 31723
add0 31716
law 31725
subst 31722 31716 0 31724 31726
mp 31718 31719 31727
intro 31728
mp 31710 31715 31729
intro 31730
mp 31713 31714 31731
intro 31732
mp 31704 31705 31733
+ 643 5
= 31735 373
imp 31736 89
all 31737
imp 31738 89
imp 31739 89
imp 5416 31740
imp 31741 89
imp 31742 89
all 31743
imp 31744 89
mp 383 4115 4115
intro 31746
intro 31747
mp 385 4115 31748
intro 31749
dne 31750
+ 19500 5
= 31752 633
imp 31753 89
all 31754
imp 31755 89
imp 31756 89
imp 5579 31757
imp 31758 89
imp 31759 89
all 31760
imp 31761 89
= 6 373
imp 31763 89
= 17936 633
imp 31765 89
all 31766
imp 31767 89
+ 643 168
= 31769 373
imp 31770 89
all 31771
imp 31772 89
imp 31773 89
imp 31768 31774
imp 31775 89
spec 31760 6 4115
imp 30121 89
imp 31778 17996
imp 3890 31779
spec 210 6 4115
spec 31780 373 31781
mp 25849 31782 4115
mp 31764 31783 4115
mp 31768 4115 31784
+ 378 6
= 31786 168
spec 31771 1 4115
+ 640 168
= 31789 1
s 379
s 26655
= 31792 193
refl 31791
law 31794
subst 31793 379 17 4115 31795
addS 378 5
law 31797
subst 31790 31791 168 31796 31798
mp 31787 31788 31799
intro 31800
mp 31773 31785 31801
intro 31802
mp 31776 31777 31803
intro 31804
mp 31762 4115 31805
intro 31806
+ 643 0
= 31808 373
imp 31809 89
all 31810
imp 31811 89
imp 31812 89
imp 19367 31813
imp 31814 89
spec 31760 0 4115
spec 314 112 4115
mp 19367 4115 31817
* 373 193
+ 31819 0
= 31820 168
spec 31810 193 4115
+ 27057 0
= 31823 1
+ 378 373
= 26903 1
+ 64 1
+ 64 168
= 31827 31828
= 1 168
refl 6
law 31831
subst 31830 6 373 4115 31832
subst 11312 373 6 31833 6246
+ 58 6
refl 31835
law 31836
subst 31829 6 373 31834 31837
subst 31826 31786 168 31799 31838
mulS 373 1
law 31840
add0 31819
law 31842
subst 31824 31819 31825 31841 31843
subst 31824 31825 168 31839 31844
mp 31821 31822 31845
intro 31846
mp 31812 31818 31847
intro 31848
mp 31815 31816 31849
intro 31850
mp 31762 4115 31851
intro 31852
mp 31764 31807 31853
intro 31854
dne 31855
mp 31762 4115 31856
intro 31857
gen 31858
mp 382 31751 31859
intro 31860
dne 31861
intro 31862
mp 385 4115 26794
intro 31864
dne 31865
mp 377 31863 31866
mp 31745 4115 31867
intro 31868
gen 31869
mp 388 4115 31870
intro 31871
dne 31872
intro 31873
gen 31874
mp 31689 31734 31875
gen 31876
mp 391 31677 31877
intro 31878
imp 18001 358
imp 235 31880
all 31881
imp 31882 362
imp 31883 89
imp 31884 89
imp 235 31885
imp 31886 89
imp 31887 89
all 31888
imp 31889 89
imp 370 31890
all 31891
imp 17274 358
imp 235 31893
all 31894
imp 31895 200
imp 31896 89
imp 31897 89
imp 235 31898
imp 31899 89
imp 31900 89
all 31901
imp 31902 89
ind 370
= 59 168
imp 31905 89
all 31906
imp 31907 89
imp 17274 31908
imp 235 31909
all 31910
imp 102 89
imp 31911 31912
imp 31913 89
imp 31914 89
imp 314 31915
imp 31916 89
spec 31901 193 4115
= 231 0
imp 31919 89
all 31920
imp 31921 89
spec 181 0 4115
spec 5374 1 5375
spec 5373 0 31924
mp 235 31925 4115
mp 17274 31926 4115
mp 31922 31923 31927
intro 31928
dne 31929
intro 31930
intro 31931
gen 31932
mp 31911 4115 31933
mp 102 31934 26448
intro 31935
mp 31914 31715 31936
intro 31937
mp 31917 31918 31938
intro 31939
mp 31903 31904 31940
= 8 633
imp 31942 89
all 31943
imp 31944 89
imp 31945 358
imp 235 31946
all 31947
imp 707 89
imp 31948 31949
imp 31950 89
imp 31951 89
imp 235 31952
imp 31953 89
imp 31954 89
all 31955
imp 31956 89
* 5 168
= 231 31958
imp 31959 89
all 31960
imp 31961 89
* 17 373
= 59 31963
imp 31964 89
all 31965
imp 31966 89
imp 18001 31967
imp 235 31968
all 31969
= 113 31958
imp 31971 89
all 31972
imp 31973 89
imp 31974 89
imp 31970 31975
imp 31976 89
imp 31977 89
imp 31962 31978
imp 31979 89
spec 31955 31267 4115
= 231 168
imp 31982 89
all 31983
imp 31984 89
spec 325 6 15554
mp 235 31986 4115
spec 314 5 4115
mp 31985 31987 31988
mp 31962 4115 31989
imp 31830 89
= 70 112
imp 31992 89
all 31993
imp 31994 89
= 70 148
imp 31996 89
all 31997
imp 31998 89
imp 31995 31999
spec 339 1 4115
spec 338 5 32001
spec 32000 168 32002
imp 436 488
imp 235 32004
spec 32005 1 4115
mp 235 32006 4115
spec 341 17 29436
spec 209 168 27144
mp 18001 32009 4115
mp 31991 32010 4115
mp 377 32008 32011
mp 354 32007 32012
mp 358 32003 32013
mp 31967 4115 32014
intro 32015
= 64 31958
spec 31965 5 4115
= 7360 31963
subst 7151 1 168 4115 7188
= 378 11062
spec 66 168 4115
spec 32021 5 32022
subst 32019 168 1 32020 32023
mp 32017 32018 32024
intro 32025
mp 31967 4115 32026
intro 32027
mp 31991 32016 32028
intro 32029
dne 32030
intro 32031
intro 32032
gen 32033
mp 31970 4115 32034
= 8 31958
imp 32036 89
all 32037
imp 32038 89
spec 25646 1 25647
spec 27286 31267 32040
mp 121 32041 4115
spec 349 1 4115
spec 348 6 32043
mp 31985 32044 31988
mp 32039 32042 32045
mp 31974 32035 32046
intro 32047
mp 31977 31990 32048
intro 32049
mp 31980 31981 32050
intro 32051
intro 32052
mp 121 4115 4115
intro 32054
intro 32055
mp 363 4115 32056
intro 32057
dne 32058
mp 121 32053 32059
intro 32060
mp 361 4115 4115
intro 32062
intro 32063
mp 363 4115 32064
intro 32065
dne 32066
mp 361 32061 32067
intro 32068
mp 364 4115 4115
intro 32070
intro 32071
mp 366 4115 32072
intro 32073
dne 32074
mp 364 32069 32075
intro 32076
mp 366 4115 25814
intro 32078
dne 32079
mp 235 32077 32080
intro 32081
mp 367 32082 4115
mp 31957 4115 32083
intro 32084
gen 32085
mp 369 4115 32086
intro 32087
dne 32088
intro 32089
gen 32090
mp 31892 31941 32091
gen 32092
mp 372 31879 32093
intro 32094
+ 9771 1
= 32096 69
imp 32097 89
all 32098
imp 32099 89
= 25 9771
imp 32101 89
all 32102
imp 32103 89
= 113 28514
imp 32105 89
all 32106
imp 32107 89
+ 28514 1
= 32109 5
imp 32110 89
all 32111
imp 32112 89
imp 32113 121
imp 32108 32114
spec 27287 9769 27288
spec 32115 59 32116
= 5 9769
spec 7148 9769 7149
= 1 9771
refl 9769
law 32121
subst 32120 9769 5 9775 32122
mp 32118 32119 32123
mp 32104 32117 32124
= 32109 148
imp 32126 89
all 32127
imp 32128 89
imp 235 32129
imp 18457 32130
= 147 9730
imp 32132 89
all 32133
imp 32134 89
imp 108 32135
imp 18512 32136
all 32137
+ 10343 1
= 32139 148
imp 32140 89
all 32141
imp 32142 89
imp 108 32143
imp 2910 32144
all 32145
all 32146
spec 157 5 4115
spec 32147 5 32148
spec 32138 51 32149
spec 32131 1 32150
mp 18797 32151 25843
mp 235 32152 4115
mp 32100 32125 32153
intro 32154
gen 32155
gen 32156
mp 350 32095 32157
intro 32158
+ 3163 1
= 32160 7361
imp 32161 89
all 32162
imp 32163 89
= 20217 18
imp 32165 89
all 32166
imp 32167 89
imp 32168 13889
all 32169
spec 166 5 4115
spec 32170 1 32171
spec 164 51 32172
= 169 7361
imp 32174 89
all 32175
imp 32176 89
= 32160 168
imp 32178 89
all 32179
imp 32180 89
= 3055 373
imp 32182 89
all 32183
imp 32184 89
= 3055 5
imp 32186 89
all 32187
imp 32188 89
imp 3890 32189
imp 32185 32190
= 3668 17
imp 32192 89
all 32193
imp 32194 89
imp 108 11285
imp 32195 32196
all 32197
spec 125 7361 4115
spec 32198 6 32199
spec 32191 7356 32200
= 7361 6
imp 30124 32189
spec 110 7361 4115
spec 32203 6 32204
subst 31830 6 7374 30135 31832
subst 30124 7374 6 32206 30122
mp 32202 32205 32207
mp 32181 32201 32208
= 7 7361
imp 32210 89
all 32211
imp 32212 89
= 737 168
imp 32214 89
all 32215
imp 32216 89
imp 186 3890
imp 32217 32218
spec 16553 193 16554
spec 32219 7356 32220
mp 173 32221 4115
= 193 7356
imp 7409 186
spec 110 193 4115
spec 32224 7356 32225
mp 32223 32226 7966
mp 32213 32222 32227
mp 32177 32209 32228
mp 32164 32173 32229
intro 32230
gen 32231
gen 32232
mp 343 32159 32233
intro 32234
= 9754 421
imp 32236 89
all 32237
imp 32238 89
* 112 64
= 32240 69
spec 32237 64 4115
* 127 7383
= 32243 1
* 328 5
* 9730 17
= 32246 7360
refl 32245
law 32248
subst 32247 328 17 4115 32249
= 1 32246
spec 21164 1 21165
spec 9733 5 32252
subst 32251 32245 32240 32253 32249
subst 32244 32245 69 32250 32254
mp 32241 32242 32255
intro 32256
mp 32239 4115 32257
intro 32258
gen 32259
mp 331 4115 32260
intro 32261
dne 32262
intro 32263
gen 32264
gen 32265
gen 32266
mp 340 32235 32267
intro 32268
+ 15073 1
= 32270 69
imp 32271 89
all 32272
imp 32273 89
= 231 15073
imp 32275 89
all 32276
imp 32277 89
= 32270 5
imp 32279 89
all 32280
imp 32281 89
imp 32282 235
imp 32278 32283
spec 5374 15073 5375
spec 32284 59 32285
= 51 15073
= 51 1
imp 32288 235
spec 110 51 4115
spec 32289 15073 32290
= 1 15073
refl 15073
law 32293
subst 32292 15073 51 15074 32294
mp 32287 32291 32295
mp 32278 32286 32296
= 32270 148
imp 32298 89
all 32299
imp 32300 89
imp 235 32301
imp 565 32302
= 27334 9730
imp 32304 89
all 32305
imp 32306 89
imp 108 32307
imp 432 32308
all 32309
spec 27349 5 27350
spec 32310 51 32311
spec 32303 1 32312
mp 319 32313 4115
mp 235 32314 4115
mp 32274 32297 32315
intro 32316
intro 32317
gen 32318
gen 32319
mp 327 32269 32320
intro 32321
imp 97 314
spec 175 0 4115
spec 32323 1 32324
mp 97 32325 17301
gen 32326
mp 315 32322 32327
intro 32328
s 20685
+ 32330 1
= 32331 280
imp 32332 89
all 32333
imp 32334 89
+ 285 20685
= 51 32336
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
imp 32335 32341
imp 32342 89
imp 24598 32343
imp 258 32344
all 32345
all 32346
imp 32347 24610
imp 32348 89
imp 32349 89
imp 24591 32350
imp 32351 89
imp 32352 89
all 32353
imp 32354 89
spec 307 51 4115
+ 15775 1
= 32357 24650
imp 32358 89
all 32359
imp 32360 89
+ 24655 2464
= 51 32362
imp 32363 89
all 32364
imp 32365 89
imp 32366 89
imp 32361 32367
imp 32368 89
imp 24648 32369
imp 258 32370
all 32371
all 32372
imp 32373 24668
imp 32374 89
imp 32375 89
imp 24633 32376
imp 32377 89
spec 32353 51 4115
mp 32373 4115 24754
mp 24633 32380 24739
intro 32381
mp 32375 24740 32382
intro 32383
mp 32378 32379 32384
intro 32385
mp 32355 32356 32386
intro 32387
gen 32388
mp 310 32329 32389
intro 32390
spec 11407 1 11408
mp 235 32392 4115
mp 4126 32393 17335
intro 32394
mp 192 17347 32395
intro 32396
gen 32397
mp 237 32391 32398
intro 32399
imp 117 89
= 221 220
* 112 193
= 220 32403
imp 32404 18040
imp 1880 32405
= 32403 221
imp 32407 15016
imp 13889 32408
all 32409
spec 226 5 4115
spec 32410 17 32411
spec 32406 1 32412
imp 31949 436
spec 206 17 4115
spec 32414 5 32415
mp 32401 32416 4115
mp 447 32413 32417
* 112 6
= 1 32419
refl 220
law 32421
subst 32420 220 221 4115 32422
mp 32402 32418 32423
subst 13739 5 17 32424 13778
mp 37 4115 32425
intro 32426
= 32403 220
imp 32428 4969
imp 132 32429
* 127 193
= 32431 221
= 127 5
imp 32432 32433
imp 9213 32434
all 32435
spec 226 17 4115
spec 32436 5 32437
spec 32430 1 32438
mp 117 32439 4115
mp 222 32440 4115
mp 37 4115 32441
intro 32442
mp 32401 32427 32443
intro 32444
dne 32445
intro 32446
gen 32447
gen 32448
gen 32449
mp 230 32400 32450
intro 32451
= 31267 0
= 127 128
= 1 2958
refl 8056
law 32456
subst 32455 8056 112 4167 32457
subst 32454 0 1 17335 32458
subst 4970 113 17 4115 32459
intro 32460
= 31827 0
= 21411 0
imp 32463 191
spec 218 64 4115
spec 32464 1 32465
+ 7383 5
= 32467 1
= 1 31958
mulS 1 5
law 32470
refl 31267
law 32472
subst 32469 31267 31827 32471 32473
subst 32468 31267 0 4115 32474
mp 32462 32466 32475
mp 191 32461 32476
intro 32477
+ 32419 31267
+ 32419 0
= 32479 32480
+ 1 31958
= 32482 7412
= 31958 0
imp 32483 32484
+ 1 31963
= 32486 13
= 31963 5
imp 32487 32488
all 32489
spec 46 31267 4115
spec 32490 0 32491
spec 32485 32419 32492
* 127 168
+ 32494 31958
= 32495 1
* 113 6
* 10329 168
= 32498 1
* 17 6
* 112 168
= 32501 1
+ 32494 0
= 1 32503
add0 32419
law 32505
refl 32480
law 32507
subst 32504 32480 32419 32506 32508
= 1 32494
refl 32419
law 32511
subst 32510 32419 32500 4115 32512
subst 32502 32419 32480 32509 32513
= 32498 3038
refl 32497
law 32516
subst 32515 113 17 4115 32517
subst 32499 32500 32480 32514 32518
+ 2464 112
+ 64 32520
+ 1 32521
= 1 32498
* 8976 7374
+ 5 127
* 32525 8956
= 32526 1
+ 1 64
+ 32528 32520
+ 30355 1
+ 5 21411
= 32530 32531
spec 22 64 27731
spec 32532 32520 32533
* 1 7374
* 112 7374
+ 32535 32536
* 5 8956
* 127 8956
+ 32538 32539
= 32540 1
+ 32528 32536
+ 30355 32539
= 32543 32530
= 32539 1
+ 112 2464
spec 4907 2464 4908
+ 28514 148
* 127 51
+ 32549 146
= 32550 1
+ 112 148
+ 127 146
= 32553 128
refl 32552
law 32555
subst 32554 148 2464 11333 32556
= 32550 11337
spec 53 112 4115
refl 32548
law 32560
subst 32558 28514 112 32559 32561
subst 32551 32552 32546 32557 32562
* 127 231
+ 32549 9754
= 32564 32565
spec 30430 51 30431
spec 32566 5 32567
subst 32545 32548 32546 32563 32568
subst 32545 32546 32520 32547 32569
refl 32542
law 32571
subst 32544 32536 32520 32570 32572
+ 1 32539
= 32540 32574
= 32538 1
+ 52 64
+ 9769 7383
= 32578 7385
refl 32577
law 32580
subst 32579 52 1 10207 32581
spec 10213 5 10215
subst 32576 32577 32528 32582 32583
refl 32537
law 32585
subst 32575 32535 32528 32584 32586
subst 32541 32542 32529 32573 32587
* 32525 1
+ 59 9754
= 32589 32590
spec 79 112 27844
spec 32591 7374 32592
subst 32527 32537 32529 32588 32593
subst 32527 32529 32522 32534 32594
* 8976 6
* 32525 168
= 32597 32589
refl 32596
law 32599
subst 32598 6 7374 30135 32600
spec 4907 1 4908
subst 32515 113 8976 32602 32517
subst 32499 32596 32524 32601 32603
subst 32499 32524 32522 32595 32604
subst 32523 32497 32522 32605 32517
+ 32520 32528
+ 15763 127
+ 32608 30355
= 32609 1
+ 64 112
+ 1 32611
+ 2464 32612
+ 7383 127
+ 5 32614
+ 15763 32615
= 32616 1
+ 2464 32611
+ 1 32618
+ 15763 32614
+ 5 32620
= 32621 8
+ 15763 21411
+ 7383 15764
= 32623 32624
spec 30534 64 30535
spec 32625 112 32626
refl 32619
law 32628
subst 32622 32618 32521 32627 32629
spec 30534 1 30535
spec 29586 32611 32631
subst 32617 32619 32522 32630 32632
+ 112 32528
+ 2464 32634
+ 127 30355
+ 15763 32636
= 32637 15764
= 32636 1
+ 112 64
+ 1 32640
+ 127 7383
+ 5 32642
= 32643 8
spec 4907 64 4908
refl 32641
law 32646
subst 32644 32640 32611 32645 32647
spec 28139 64 28140
subst 32639 32641 32612 32648 32649
refl 32635
law 32651
subst 32638 32634 32612 32650 32652
+ 32608 1
+ 15763 128
= 32654 32655
+ 869 5
+ 32657 1
= 32658 30530
all 32659
spec 23 2464 4115
spec 32660 112 32661
spec 32656 32528 32662
subst 32610 32635 32613 32653 32663
subst 32610 32613 32522 32633 32664
+ 32520 31267
+ 32608 31958
= 32667 32654
= 31958 1
= 31958 59
subst 32670 6 7374 30135 32473
subst 32669 32535 32528 32584 32671
refl 32666
law 32673
subst 32668 31267 32528 32672 32674
= 32495 32482
= 32494 1
= 32494 9754
subst 32678 6 7374 30135 32512
subst 32677 32536 32520 32570 32679
refl 32479
law 32681
subst 32676 32419 32520 32680 32682
subst 32496 32666 32607 32675 32683
subst 32496 32607 32522 32665 32684
subst 32496 32522 32497 32606 32685
subst 32496 32497 32480 32519 32686
mp 32481 32493 32687
mp 32453 32478 32688
mp 4969 4115 32689
intro 32690
gen 32691
mp 116 4115 32692
intro 32693
dne 32694
intro 32695
intro 32696
gen 32697
gen 32698
gen 32699
mp 227 32452 32700
intro 32701
+ 5 193
= 32703 0
= 193 0
imp 32704 32705
imp 217 32706
all 32707
= 7412 0
imp 32709 1000
ind 217
mp 32710 32711 23582
= 9 0
nz 8
law 32714
s 18
= 32716 1
+ 17 6
= 1 32718
addS 5 1
law 32720
refl 32703
law 32722
subst 32719 32703 9 32721 32723
subst 32717 32703 0 4115 32724
mp 32713 32715 32725
intro 32726
dne 32727
intro 32728
intro 32729
gen 32730
mp 32708 32712 32731
gen 32732
mp 219 32702 32733
intro 32734
spec 24259 1 24260
mp 108 32736 4115
mp 187 32737 4115
mp 186 23588 32738
mp 204 32739 4115
mp 18792 23584 32740
intro 32741
dne 32742
intro 32743
intro 32744
gen 32745
gen 32746
mp 215 32735 32747
intro 32748
spec 1873 1 4115
= 18099 1
= 1 133
refl 135
law 32753
subst 32752 135 17 4115 32754
subst 4162 17 135 32755 4164
= 18099 128
+ 51 8976
+ 112 193
+ 127 6
= 1 32760
= 32760 1
+ 112 231
+ 127 7374
= 32764 1
+ 51 113
+ 51 10329
= 32767 231
refl 32766
law 32769
subst 32768 113 8976 32602 32770
spec 8965 1 8971
subst 32765 32766 32758 32771 32772
= 32760 128
refl 32759
law 32775
subst 32774 193 231 7428 32776
subst 32762 32763 32758 32773 32777
subst 32761 32759 32758 32778 32776
+ 8049 1
+ 4218 5
= 32781 1
+ 4218 1
= 32783 8964
spec 12791 112 12792
spec 32784 1 32785
subst 32782 32766 32758 32771 32786
= 18099 13
refl 737
law 32789
subst 32788 373 8049 8066 32790
subst 32751 32780 32758 32787 32791
subst 32751 32758 32759 32779 32792
subst 32757 193 5 30822 32793
subst 32751 135 17 32756 32794
mp 1838 32750 32795
intro 32796
mp 1875 4115 32797
intro 32798
gen 32799
mp 196 17348 32800
intro 32801
dne 32802
mp 1841 4115 32803
intro 32804
= 112 113
subst 32806 0 1 17335 14052
subst 7355 25 5 4115 32807
mp 37 4115 32808
intro 32809
dne 32810
mp 1841 4115 32811
intro 32812
mp 192 32805 32813
intro 32814
dne 32815
mp 1841 4115 32816
intro 32817
gen 32818
mp 107 4115 32819
intro 32820
dne 32821
intro 32822
intro 32823
gen 32824
gen 32825
mp 211 32749 32826
intro 32827
imp 1424 17945
all 32829
imp 206 32830
all 32831
imp 97 89
imp 32833 17274
all 32834
ind 206
mp 97 4115 17301
intro 32837
dne 32838
intro 32839
gen 32840
mp 32835 32836 32841
spec 175 1 4115
spec 174 17 32843
spec 32414 1 4115
= 634 6
imp 32846 89
all 32847
imp 32848 89
imp 707 32849
spec 175 17 4115
spec 32850 1 32851
mp 121 32852 4115
subst 5421 193 5 30822 32853
mp 1841 4115 32854
intro 32855
mp 362 32845 32856
mp 354 32844 32857
subst 31945 193 5 30822 32858
mp 17162 4115 32859
intro 32860
gen 32861
mp 196 17348 32862
intro 32863
dne 32864
mp 17945 4115 32865
intro 32866
spec 97 6 4115
subst 18001 0 1 17335 32868
mp 17945 4115 32869
intro 32870
mp 192 32867 32871
intro 32872
dne 32873
intro 32874
gen 32875
intro 32876
gen 32877
mp 32832 32842 32878
mp 207 32828 32879
intro 32880
imp 32705 89
= 6 193
imp 32883 89
all 32884
imp 32885 89
imp 32882 32886
imp 198 32887
all 32888
imp 1000 89
= 0 193
imp 32891 89
all 32892
imp 32893 89
imp 32890 32894
ind 198
mp 1000 4115 4246
intro 32897
dne 32898
intro 32899
mp 32895 32896 32900
= 193 193
spec 32884 1 4115
refl 193
law 32904
mp 32902 32903 32905
intro 32906
intro 32907
intro 32908
gen 32909
mp 32889 32901 32910
mp 199 32881 32911
intro 32912
spec 110 1 4115
spec 109 5 32914
subst 13739 5 1 4115 13778
mp 7151 32915 32916
mp 204 23589 32917
mp 18792 23584 32918
intro 32919
intro 32920
gen 32921
gen 32922
mp 190 32913 32923
intro 32924
nz 1
law 32926
= 32703 7414
+ 1 6
= 32929 7412
= 6 0
imp 32930 32931
+ 1 168
= 32933 13
= 168 5
imp 32934 32935
all 32936
spec 46 193 4115
spec 32937 0 32938
spec 32932 5 32939
= 32718 1
= 1 8982
refl 7414
law 32943
subst 32942 7414 5 19019 32944
subst 30106 5 7414 32945 4115
+ 17 7374
= 32947 1
+ 17 231
= 32949 30115
spec 27980 51 27981
spec 32950 1 32951
subst 32948 12789 30103 30113 32952
= 32718 25
subst 32954 193 231 7428 32723
subst 32941 29092 30103 32953 32955
subst 32941 30103 7 30140 32956
subst 32941 7 7414 32946 32957
mp 32928 32940 32958
mp 32705 32927 32959
mp 89 4115 32960
intro 32961
gen 32962
mp 179 4115 32963
intro 32964
dne 32965
intro 32966
gen 32967
mp 182 32925 32968
intro 32969
spec 32215 1 4115
= 15624 193
subst 15023 25 5 4115 15031
subst 13739 5 25 32973 13778
= 15624 1
+ 51 42
s 25
= 1 15625
= 15625 1
+ 42 51
+ 5 112
+ 32981 51
= 32982 1
+ 1 8956
spec 29093 17 29095
+ 1 3163
+ 5 3049
= 32987 8
refl 32986
law 32989
subst 32988 3163 8956 8979 32990
+ 32981 1
= 32992 27978
spec 22 17 27731
spec 32993 51 32994
subst 32983 32986 32984 32991 32995
subst 32983 32984 32976 32985 32996
s 42
= 1 32982
+ 42 0
s 33000
+ 32981 0
s 33002
= 33003 193
add0 42
law 33005
refl 33001
law 33007
subst 33004 33000 42 33006 33008
addS 42 0
law 33010
subst 32983 33001 32998 33009 33011
refl 32980
law 33013
subst 32999 32980 32998 33012 33014
= 15625 193
spec 8977 1 8978
refl 32977
law 33018
subst 33016 25 42 33017 33019
subst 32979 32998 32980 33015 33020
subst 32979 32980 32976 32997 33021
subst 32978 32977 32976 33022 33019
+ 8049 5
= 33024 1
+ 51 135
= 33026 231
refl 30115
law 33028
subst 33027 25 42 33017 33029
= 32780 32766
spec 12791 17 12792
spec 33031 1 33032
subst 33025 30115 32976 33030 33033
= 15624 13
refl 169
law 33036
subst 33035 168 8956 8996 33037
subst 32975 30114 32976 33034 33038
subst 32975 32976 32977 33023 33039
subst 32972 25 5 32974 33040
mp 170 32971 33041
intro 33042
mp 32217 4115 33043
intro 33044
gen 33045
mp 107 4115 33046
intro 33047
dne 33048
intro 33049
gen 33050
gen 33051
mp 176 32970 33052
intro 33053
spec 130 1 4115
+ 113 5
= 33056 18
= 20217 113
= 10329 112
imp 33058 33059
= 25363 8
= 4863 5
imp 33061 33062
all 33063
spec 40 113 4115
spec 33064 17 33065
spec 33060 5 33066
+ 10329 17
= 33068 1
+ 1 32981
+ 133 5
= 1 33071
= 33071 1
+ 17 127
+ 33074 5
= 33075 1
+ 5 8976
spec 32 112 27996
+ 17 10329
= 33079 25
refl 27978
law 33081
subst 33080 113 8976 32602 33082
+ 33074 1
+ 17 128
= 33084 33085
spec 27690 112 27691
spec 33086 1 33087
subst 33076 27978 33077 33083 33088
subst 33076 33077 33070 33078 33089
= 33071 13
spec 4907 5 4908
refl 159
law 33093
subst 33091 135 32981 33092 33094
subst 33073 32992 33070 33090 33095
subst 33072 159 33070 33096 33094
+ 8976 5
+ 32525 17
= 33099 1
+ 1 135
+ 5 133
= 33102 8
refl 33101
law 33104
subst 33103 135 32981 33092 33105
+ 32525 1
= 33107 28138
spec 22 112 27731
spec 33108 5 33109
subst 33100 33101 33070 33106 33110
= 33068 42
refl 33056
law 33113
subst 33112 113 8976 32602 33114
subst 33069 33098 33070 33111 33115
subst 33069 33070 159 33097 33116
subst 33069 159 18 4115 33117
mp 33057 33067 33118
mp 114 33055 33119
intro 33120
mp 132 4115 33121
intro 33122
gen 33123
mp 162 4115 33124
intro 33125
dne 33126
intro 33127
gen 33128
gen 33129
gen 33130
mp 167 33054 33131
intro 33132
= 15847 146
imp 33134 89
all 33135
imp 33136 89
= 15859 15693
imp 33138 89
all 33139
imp 33140 89
+ 2464 9754
+ 15693 33142
= 33143 146
spec 33139 33142 4115
+ 15763 64
+ 15711 33146
= 33147 2401
= 1 8911
refl 547
law 33150
subst 33149 547 127 4115 33151
subst 22627 127 547 33152 22732
* 8911 5
+ 15763 33154
+ 15711 33155
* 8911 1
= 33156 33157
= 1 10329
refl 113
law 33160
subst 33159 113 17 4115 33161
subst 4162 17 113 33162 4164
= 33156 1
+ 2464 869
+ 10199 33165
+ 64 33166
* 547 113
* 8911 10329
= 1 33169
= 33169 1
+ 5 274
* 33172 8976
+ 17 584
* 33174 32525
= 33175 1
+ 64 2464
+ 10199 869
+ 33177 33178
+ 7383 15763
+ 2327 15954
+ 33180 33181
= 33182 1
+ 2464 33178
+ 64 33184
+ 15763 33181
+ 7383 33186
= 33187 21411
+ 15763 27662
+ 2327 15764
= 33189 33190
spec 30534 10199 30535
spec 33191 869 33192
refl 33185
law 33194
subst 33188 33184 33166 33193 33195
+ 33180 1
= 33197 32624
spec 22270 2464 22271
spec 33198 33178 33199
subst 33183 33185 33167 33196 33200
* 5 8976
* 274 8976
+ 33202 33203
* 17 32525
* 584 32525
+ 33205 33206
= 33207 1
+ 33177 33203
+ 33180 33206
= 33210 33197
= 33206 1
+ 10302 15693
+ 9834 15711
= 33214 1
+ 10199 15693
+ 2327 15711
= 33217 27662
refl 33216
law 33219
subst 33218 15693 869 21171 33220
+ 1 15711
= 33214 33222
refl 33213
law 33224
subst 33223 10302 10199 10306 33225
subst 33215 33216 33178 33221 33226
* 584 8
+ 9834 6042
= 33228 33229
spec 11739 1 11740
spec 33230 112 33231
subst 33212 33213 33178 33227 33232
refl 33209
law 33234
subst 33211 33203 33178 33233 33235
+ 1 33206
= 33207 33237
= 33205 1
+ 59 2464
+ 69 15763
= 33241 15765
refl 33240
law 33243
subst 33242 59 64 21421 33244
spec 72 112 21804
subst 33239 33240 33177 33245 33246
refl 33204
law 33248
subst 33238 33202 33177 33247 33249
subst 33208 33209 33179 33236 33250
* 33174 1
+ 70 6042
= 33252 33253
spec 21454 274 21455
spec 33254 8976 33255
subst 33176 33204 33179 33251 33256
subst 33176 33179 33167 33201 33257
* 33172 113
* 33174 10329
= 33260 33252
refl 33259
law 33262
subst 33261 113 8976 32602 33263
* 1 10329
= 33169 33265
spec 6390 5 6391
refl 33168
law 33268
subst 33266 547 33172 33267 33269
subst 33171 33259 33173 33264 33270
subst 33171 33173 33167 33258 33271
subst 33170 33168 33167 33272 33269
+ 10199 2464
+ 64 33274
+ 869 33275
+ 2327 15763
+ 7383 33277
+ 15954 33278
= 33279 1
+ 869 33274
+ 64 33281
+ 15954 33277
+ 7383 33283
= 33284 21411
= 33283 1
+ 869 2464
+ 10199 33287
+ 15954 15763
+ 2327 33289
= 33290 27662
+ 15954 1
+ 1 15954
= 33292 33293
spec 15 869 4115
spec 33294 2464 33295
refl 33288
law 33297
subst 33291 33287 33165 33296 33298
+ 15954 27662
+ 2327 33292
= 33300 33301
+ 11525 8
+ 11525 1
+ 5 33304
= 33303 33305
all 33306
spec 34 869 4115
spec 33307 10199 33308
spec 33302 2464 33309
subst 33286 33288 33166 33299 33310
refl 33282
law 33312
subst 33285 33281 33166 33311 33313
+ 15954 21411
+ 7383 33292
= 33315 33316
spec 33307 64 33308
spec 33317 33274 33318
subst 33280 33282 33167 33314 33319
* 547 1
+ 2464 33321
+ 869 33322
+ 15954 33155
= 33324 33292
= 33155 1
+ 64 10199
+ 2464 33327
+ 7383 2327
+ 15763 33329
= 33330 1
+ 2464 10199
+ 64 33332
+ 15763 2327
+ 7383 33334
= 33335 21411
spec 15766 10199 15767
refl 33333
law 33338
subst 33336 33332 33274 33337 33339
spec 32625 10199 32626
subst 33331 33333 33275 33340 33341
= 33155 15764
= 33154 1
* 33172 1
* 33174 5
= 33346 1
+ 59 10302
+ 69 9834
= 33349 1
+ 64 10302
+ 7383 9834
= 33352 21411
refl 33351
law 33354
subst 33353 10302 10199 10306 33355
= 33349 21818
refl 33348
law 33358
subst 33357 59 64 21421 33359
subst 33350 33351 33327 33356 33360
spec 33254 1 33255
subst 33347 33348 33327 33361 33362
= 33154 64
refl 33321
law 33365
subst 33364 547 33172 33267 33366
subst 33344 33345 33327 33363 33367
refl 33322
law 33369
subst 33343 33321 33327 33368 33370
subst 33326 33328 33275 33342 33371
refl 33323
law 33373
subst 33325 33322 33275 33372 33374
+ 1 33155
= 33156 33376
+ 15693 33322
refl 33378
law 33379
subst 33377 15693 869 21171 33380
subst 33164 33323 33276 33375 33381
subst 33164 33276 33167 33320 33382
subst 33164 33167 33168 33273 33383
subst 33158 113 17 33163 33384
subst 33148 547 127 33153 33385
mp 33144 33145 33386
intro 33387
mp 33141 4115 33388
intro 33389
gen 33390
mp 116 4115 33391
intro 33392
dne 33393
mp 33137 4115 33394
intro 33395
gen 33396
mp 131 4115 33397
intro 33398
dne 33399
intro 33400
intro 33401
gen 33402
gen 33403
gen 33404
gen 33405
mp 158 33133 33406
intro 33407
+ 1143 1
= 33409 133
imp 33410 89
all 33411
imp 33412 89
+ 4606 1
= 33414 1143
imp 33415 89
all 33416
imp 33417 89
+ 1143 8
= 33419 133
spec 33416 8 4115
+ 4606 18
= 33422 8976
+ 8911 1
= 33422 33424
= 33422 1
+ 112 274
+ 5 33427
+ 1 33428
+ 547 113
+ 8911 10329
= 1 33431
= 33431 1
+ 33172 8976
+ 33174 32525
= 33435 1
+ 1 33427
+ 5 33437
spec 32 33427 27996
+ 274 8976
+ 5 33440
+ 584 32525
+ 17 33442
= 33443 25
= 33442 1
+ 1 1143
+ 5 4606
= 33447 8
spec 6390 112 6391
refl 33446
law 33450
subst 33448 1143 33427 33449 33451
spec 19894 1 19895
spec 8433 112 33453
subst 33445 33446 33437 33452 33454
refl 33441
law 33456
subst 33444 33440 33437 33455 33457
+ 33174 1
+ 17 1214
= 33459 33460
spec 27690 274 27691
spec 33461 8976 33462
subst 33436 33441 33438 33458 33463
subst 33436 33438 33429 33439 33464
+ 33172 113
+ 33174 10329
= 33467 33459
refl 33466
law 33469
subst 33468 113 8976 32602 33470
+ 1 10329
= 33431 33472
refl 33430
law 33474
subst 33473 547 33172 33267 33475
subst 33433 33466 33434 33471 33476
subst 33433 33434 33429 33465 33477
subst 33432 33430 33429 33478 33475
+ 33427 13
+ 127 584
+ 33481 27740
= 33482 1
+ 1 33172
+ 112 33484
+ 5 33174
+ 127 33486
= 33487 1
+ 112 33172
+ 1 33489
+ 127 33174
+ 5 33491
= 33492 8
+ 127 25
= 33494 33085
spec 8969 5 8970
spec 33495 274 33496
refl 33490
law 33498
subst 33493 33489 33428 33497 33499
spec 28139 33172 28140
subst 33488 33490 33429 33500 33501
+ 274 13
+ 112 33503
+ 584 27740
+ 127 33505
= 33506 128
= 33505 1
+ 1 547
+ 5 8911
= 33510 8
refl 33509
law 33512
subst 33511 547 33172 33267 33513
spec 8433 5 33453
subst 33508 33509 33484 33514 33515
refl 33504
law 33517
subst 33507 33503 33484 33516 33518
+ 33481 1
+ 127 1214
= 33520 33521
+ 547 1
= 33523 8966
all 33524
spec 23 112 4115
spec 33525 274 33526
spec 33522 13 33527
subst 33483 33504 33485 33519 33528
subst 33483 33485 33429 33502 33529
+ 33427 8
+ 33481 18
= 33532 33520
refl 33531
law 33534
subst 33533 8 13 27938 33535
+ 1 18
= 33422 33537
refl 33419
law 33539
subst 33538 1143 33427 33449 33540
subst 33426 33531 33480 33536 33541
subst 33426 33480 33429 33530 33542
subst 33426 33429 33430 33479 33543
subst 33425 113 17 33163 33544
subst 33423 547 127 33153 33545
mp 33420 33421 33546
intro 33547
mp 33418 4115 33548
intro 33549
gen 33550
mp 116 4115 33551
intro 33552
dne 33553
mp 33413 4115 33554
intro 33555
gen 33556
mp 131 4115 33557
intro 33558
dne 33559
intro 33560
intro 33561
gen 33562
gen 33563
gen 33564
gen 33565
mp 145 33408 33566
intro 33567
= 20218 17
spec 2908 8 4115
+ 274 18
= 33571 1
= 33571 13
= 1 4863
subst 33574 10329 112 4115 25482
subst 9413 112 10329 33575 9680
+ 1 32525
+ 4863 5
= 1 33578
= 33578 1
+ 25650 5
= 33581 1
+ 5 4906
spec 32 127 27996
+ 17 547
= 33585 25
spec 4221 1 4222
refl 28138
law 33588
subst 33586 128 4906 33587 33589
+ 25650 1
+ 17 2248
= 33591 33592
spec 27690 127 27691
spec 33593 1 33594
subst 33582 28138 33583 33590 33595
subst 33582 33583 33577 33584 33596
= 33578 13
spec 4221 5 4222
refl 20217
law 33600
subst 33598 10329 32525 33599 33601
subst 33580 33107 33577 33597 33602
subst 33579 20217 33577 33603 33601
+ 127 13
+ 274 27740
= 33606 1
+ 5 4863
= 33608 8
refl 33472
law 33610
subst 33609 10329 32525 33599 33611
spec 8434 1 8435
spec 8968 5 33613
subst 33607 33472 33577 33612 33614
= 33571 2248
refl 20218
law 33617
subst 33616 8 13 27938 33618
subst 33572 33605 33577 33615 33619
subst 33572 33577 20217 33604 33620
subst 33573 10329 112 33576 33621
subst 33572 113 17 33163 33622
mp 33569 33570 33623
intro 33624
mp 2910 4115 33625
intro 33626
gen 33627
mp 116 4115 33628
intro 33629
dne 33630
mp 13889 4115 33631
intro 33632
gen 33633
mp 116 4115 33634
intro 33635
dne 33636
intro 33637
intro 33638
gen 33639
gen 33640
gen 33641
mp 126 33568 33642
intro 33643
spec 106 0 4115
= 8982 1
subst 33646 5 1 4115 19019
mp 23633 33645 33647
intro 33648
intro 33649
gen 33650
gen 33651
mp 111 33644 33652
intro 33653
= 7356 193
spec 100 51 4115
= 1 6
subst 33657 193 231 7428 32905
subst 7411 231 193 33658 7402
mp 33655 33656 33659
intro 33660
gen 33661
mp 103 33654 33662
intro 33663
spec 95 1 4115
spec 3 1 4115
mp 3 33665 33666
intro 33667
gen 33668
mp 98 33664 33669
intro 33670
= 7412 1
spec 90 0 4115
mp 33672 33673 7418
intro 33674
gen 33675
mp 93 33671 33676
intro 33677
* 69 193
* 17 221
= 33679 33680
imp 84 33681
all 33682
* 5 9023
= 1110 33684
ind 84
* 69 0
= 33687 1
* 5 0
* 17 0
= 33690 70
= 1 33689
refl 9023
law 33693
subst 33692 9023 0 9025 33694
refl 33689
law 33696
subst 33691 0 9023 33695 33697
= 1 33690
mul0 5
law 33700
subst 33699 33689 0 33701 33697
subst 4126 33689 33684 33698 33702
mul0 59
law 33704
subst 33688 0 33684 33703 33705
mp 33685 33686 33706
* 421 6
= 33708 1
+ 82 69
* 421 5
+ 33711 421
= 33712 1
+ 83 69
+ 30745 421
= 33715 1
+ 59 5
* 17 33717
+ 69 17
* 112 33719
= 33720 328
= 1 32500
mulS 5 1
law 33723
refl 221
law 33725
subst 33722 221 33717 33724 33726
refl 33718
law 33728
subst 33721 33717 221 33727 33729
= 1 33720
+ 69 1
* 112 33732
+ 30745 328
= 33733 33734
spec 9757 59 9758
spec 33735 5 33736
subst 33731 33718 33714 33737 33729
subst 33716 33718 33680 33730 33738
= 33712 29917
refl 33710
law 33741
subst 33740 82 83 4115 33742
subst 33713 33714 33680 33739 33743
mulS 69 1
law 33745
subst 33709 33710 33680 33744 33746
intro 33747
gen 33748
mp 33683 33707 33749
gen 33750
gen 33751
mp 87 33678 33752
intro 33753
* 2157 5
= 33755 1
* 1 18
* 5 2157
= 33758 1
+ 7360 64
+ 2464 7383
= 33761 1
+ 70 64
+ 148 7383
+ 148 1
= 33764 33765
spec 66 1 4115
spec 65 5 33767
refl 33763
law 33769
subst 33766 64 59 33768 33770
= 33761 7385
spec 65 17 33767
refl 33760
law 33774
subst 33772 7360 70 33773 33775
subst 33762 33763 77 33771 33776
* 5 113
+ 2464 59
= 33778 33779
spec 73 17 10214
spec 33780 5 33781
subst 33759 33760 77 33777 33782
* 1 2157
= 3576 33784
spec 66 18 4115
spec 33785 1 33786
subst 33756 33757 77 33783 33787
gen 33788
gen 33789
gen 33790
mp 81 33754 33791
intro 33792
* 17 32703
+ 69 220
= 33794 33795
imp 72 33796
all 33797
* 5 7412
+ 59 33689
= 33799 33800
ind 72
* 17 7414
= 33803 1
= 69 1
+ 59 0
+ 69 0
= 33807 33732
refl 33806
law 33809
subst 33808 0 33689 33702 33810
= 1 33807
add0 59
law 33813
subst 33812 33806 59 33814 33810
subst 33805 33806 33800 33811 33815
= 33803 70
refl 33799
law 33818
subst 33817 7412 1 7418 33819
subst 33804 59 33800 33816 33820
mp 33801 33802 33821
* 112 32718
= 33823 1
* 17 9
* 112 32716
= 33826 1
+ 68 17
* 112 18
+ 33829 112
= 33830 1
+ 71 17
+ 421 148
+ 33833 112
= 33834 1
+ 70 17
+ 69 33836
+ 148 112
+ 421 33838
+ 421 1
= 33839 33840
mulS 17 1
law 33842
subst 32420 220 33836 33843 32422
refl 33837
law 33845
subst 33841 33836 220 33844 33846
+ 33833 1
+ 421 33765
= 33848 33849
+ 14494 5
+ 33851 1
+ 14494 8
= 33852 33853
all 33854
spec 23 69 4115
spec 33855 70 33856
spec 33850 17 33857
subst 33835 33837 33795 33847 33858
= 33830 8976
refl 33828
law 33861
subst 33860 68 71 4115 33862
subst 33831 33832 33795 33859 33863
mulS 17 8
law 33865
subst 33827 33828 33795 33864 33866
= 33823 328
refl 33794
law 33869
subst 33868 32703 9 32721 33870
subst 33824 33825 33795 33867 33871
intro 33872
gen 33873
mp 33798 33822 33874
gen 33875
gen 33876
mp 75 33793 33877
intro 33878
= 221 7429
imp 65 33880
all 33881
= 9023 48
ind 65
= 33689 1
* 0 5
= 1 33886
refl 48
law 33888
subst 33887 48 0 8542 33889
subst 33885 0 48 33890 9025
mp 33883 33884 33891
= 32500 1
= 33719 1
= 1 7368
spec 62 1 4115
spec 61 5 33896
subst 33895 7429 7370 33897 7431
= 33719 42
refl 33717
law 33900
subst 33899 59 64 4115 33901
subst 33894 7370 7429 33898 33902
subst 33893 33717 7429 33903 33724
intro 33904
gen 33905
mp 33882 33892 33906
gen 33907
mp 67 33879 33908
intro 33909
* 6 193
+ 221 193
= 33911 33912
imp 61 33913
all 33914
+ 9023 0
= 31716 33916
ind 61
= 31720 1
+ 33689 0
= 1 33920
add0 9023
law 33922
refl 33916
law 33924
subst 33921 33916 9023 33923 33925
subst 4126 9023 33916 33926 33695
subst 33919 0 33916 33927 31724
mp 33917 33918 33928
* 168 6
= 33930 1
+ 909 168
= 33932 1
+ 60 6
+ 69 5
+ 33935 168
= 33936 1
+ 60 5
s 33938
+ 33935 17
s 33940
= 33941 1
+ 33717 1
s 33943
+ 33719 5
s 33945
= 33946 1
+ 33717 193
+ 33719 6
= 33949 32929
refl 33948
law 33951
subst 33950 33717 221 33727 33952
= 1 33949
addS 33717 1
law 33955
subst 33954 33948 33944 33956 33952
subst 33947 33948 33912 33953 33957
= 33941 193
+ 33935 1
+ 33732 5
= 33960 33961
+ 517 1
+ 33840 5
= 33963 33964
all 33965
spec 29 59 4115
spec 33966 1 33967
spec 33962 5 33968
refl 33939
law 33970
subst 33959 33938 33943 33969 33971
subst 33942 33944 33912 33958 33972
addS 60 5
law 33974
subst 33937 33939 33912 33973 33975
= 33932 32933
subst 33977 58 60 4115 31837
subst 33933 33934 33912 33976 33978
mulS 6 1
law 33980
subst 33931 31835 33912 33979 33981
intro 33982
gen 33983
mp 33915 33929 33984
gen 33985
mp 63 33910 33986
intro 33987
* 51 193
= 33989 193
imp 56 33990
all 33991
* 51 0
= 33993 0
ind 56
mul0 51
law 33996
mp 33994 33995 33997
* 51 6
= 33999 1
+ 55 51
+ 240 51
= 34002 1
+ 55 0
s 34004
+ 240 0
s 34006
= 34007 1
s 55
= 241 193
refl 34009
law 34011
subst 34010 55 1 4115 34012
= 34007 193
add0 55
law 34015
refl 34005
law 34017
subst 34014 34004 55 34016 34018
subst 34008 34009 193 34013 34019
addS 55 0
law 34021
subst 34003 34005 193 34020 34022
mulS 51 1
law 34024
subst 34000 34001 193 34023 34025
intro 34026
gen 34027
mp 33992 33998 34028
mp 57 33988 34029
intro 34030
= 9769 1
+ 9023 1
+ 33689 5
= 34034 1
= 34034 13
refl 34033
law 34037
subst 34036 9023 0 9025 34038
subst 34035 2 1 33666 34039
mulS 1 0
law 34041
subst 34032 34033 1 34040 34042
gen 34043
mp 54 34031 34044
intro 34045
* 0 193
= 34047 0
imp 49 34048
all 34049
* 0 0
= 34051 0
ind 49
mul0 0
law 34054
mp 34052 34053 34055
* 0 6
= 34057 1
+ 48 0
+ 33886 0
= 34060 1
add0 48
law 34062
subst 34061 48 0 4115 34063
mulS 0 1
law 34065
subst 34058 34059 0 34064 34066
intro 34067
gen 34068
mp 34050 34056 34069
mp 50 34046 34070
intro 34071
= 113 25
imp 34073 4969
= 128 8
imp 34075 32433
all 34076
spec 40 17 4115
spec 34077 5 34078
spec 34074 1 34079
= 32981 1
spec 14 5 7401
subst 34081 13 8 34082 4115
subst 9239 42 8 34083 33017
mp 36 34080 34084
intro 34085
gen 34086
gen 34087
gen 34088
mp 47 34072 34089
intro 34090
+ 17 193
= 34092 32703
imp 34093 37
imp 38 34094
all 34095
= 7414 7412
imp 34097 104
ind 38
subst 33646 7412 1 7418 4115
subst 7147 7414 1 34100 32945
intro 34101
mp 34098 34099 34102
= 32977 9
inj 25 8
law 34105
+ 112 6
= 34107 1
subst 34108 32703 9 32721 4115
= 1 34107
addS 17 1
law 34111
refl 34092
law 34113
subst 34110 34092 32977 34112 34114
subst 32979 34092 9 34109 34115
mp 34104 34106 34116
mp 36 4115 34117
intro 34118
intro 34119
gen 34120
mp 34096 34103 34121
gen 34122
gen 34123
mp 41 34091 34124
intro 34125
+ 112 18
= 34127 1
+ 2157 5
= 34129 1
+ 27740 1
+ 4712 1
= 34132 28389
spec 27690 17 27691
spec 34133 1 34134
= 34129 13
spec 8977 5 8978
refl 19
law 34138
subst 34136 18 27740 34137 34139
subst 34130 34131 31 34135 34140
= 1 34129
= 17059 28388
spec 20220 5 20221
spec 34143 1 34144
subst 34142 19 20 34145 34139
subst 34128 19 31 34141 34146
gen 34147
gen 34148
gen 34149
mp 35 34126 34150
intro 34151
+ 17 13
+ 135 17
= 1 34154
spec 20220 1 20221
spec 27689 5 34156
refl 26
law 34158
subst 34155 26 34153 34157 34159
= 34127 113
refl 20
law 34162
subst 34161 8 13 27938 34163
subst 34128 34153 26 34160 34164
subst 34130 20 26 34165 34145
gen 34166
gen 34167
gen 34168
mp 30 34152 34169
intro 34170
+ 18 193
+ 17 32703
= 34172 34173
imp 21 34174
all 34175
+ 8 0
+ 5 7412
= 34177 34178
ind 21
+ 18 0
= 34181 1
= 1 7414
refl 7412
law 34184
subst 34183 7412 1 7418 34185
subst 15014 1 7412 34186 18689
add0 8
law 34188
subst 34182 8 34178 34187 34189
mp 34179 34180 34190
+ 2157 6
= 34192 1
s 19
s 34129
= 34195 1
s 20
s 34127
= 34198 1
+ 17 9
+ 112 32716
= 34201 113
refl 34200
law 34203
subst 34202 9 32703 32724 34204
= 1 34201
addS 17 8
law 34207
subst 34206 34200 34197 34208 34204
subst 34199 34200 34173 34205 34209
= 34195 193
refl 34194
law 34212
subst 34211 19 20 4115 34213
subst 34196 34197 34173 34210 34214
addS 18 1
law 34216
subst 34193 34194 34173 34215 34217
intro 34218
gen 34219
mp 34176 34191 34220
gen 34221
gen 34222
mp 24 34171 34223
intro 34224
= 32703 30098
imp 14 34226
all 34227
= 7412 2
ind 14
= 1 23235
refl 2
law 34232
subst 34231 2 1 33666 34233
subst 23633 1 2 34234 7418
mp 34229 34230 34235
s 13
= 1 30101
spec 11 1 4115
spec 10 5 34239
subst 34238 30098 34237 34240 30146
= 32716 193
refl 9
law 34243
subst 34242 8 13 4115 34244
subst 32717 34237 30098 34241 34245
subst 32941 9 30098 34246 32721
intro 34247
gen 34248
mp 34228 34236 34249
gen 34250
mp 16 34225 34251
intro 34252
+ 6 193
s 32703
= 34254 34255
imp 10 34256
all 34257
+ 193 0
= 34259 7413
ind 10
+ 6 0
= 34262 1
subst 32883 1 7412 34186 32905
add0 193
law 34265
subst 34263 193 7413 34264 34266
mp 34260 34261 34267
+ 168 6
= 34269 1
s 7
s 30104
= 34272 1
s 9
s 32716
= 34275 193
refl 34274
law 34277
subst 34276 9 32703 32724 34278
= 34272 193
refl 34271
law 34281
subst 34280 7 9 4115 34282
subst 34273 34274 34255 34279 34283
addS 6 1
law 34285
subst 34270 34271 34255 34284 34286
intro 34287
gen 34288
mp 34258 34268 34289
gen 34290
mp 12 34253 34291
intro 34292
+ 0 193
= 34294 193
imp 3 34295
all 34296
+ 0 0
= 34298 0
ind 3
mp 34299 34300 18745
+ 0 6
= 34302 1
s 2
s 23235
= 34305 193
refl 34304
law 34307
subst 34306 2 1 4115 34308
addS 0 1
law 34310
subst 34303 34304 193 34309 34311
intro 34312
gen 34313
mp 34297 34301 34314
mp 4 34293 34315"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 6 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, ((n1 + n5) = n0)) → ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))))) :=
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
