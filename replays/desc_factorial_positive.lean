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
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n1
* 10 13
s 14
= 12 15
imp 16 5
all 17
imp 18 5
* 1 15
+ 20 10
= 0 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 19 26
imp 27 5
s 0
+ 29 1
v n8
= 30 31
imp 32 5
all 33
imp 34 5
s 13
+ 36 1
* 29 3
s 38
= 37 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 13
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 29 13
s 54
+ 55 1
s 29
* 57 3
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 54
= 44 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
imp 53 72
imp 35 73
all 74
all 75
s 44
+ 77 1
v n6
s 79
* 80 13
s 81
= 78 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 44
= 0 88
imp 89 5
all 90
imp 91 5
imp 92 5
imp 86 93
imp 94 5
imp 95 5
imp 76 96
imp 97 5
imp 98 5
imp 28 99
imp 100 5
imp 101 5
all 102
imp 103 5
imp 104 5
all 105
imp 106 5
v n5
s 108
+ 109 1
= 110 44
imp 111 5
all 112
imp 113 5
= 1 9
imp 114 115
+ 44 1
= 117 108
imp 118 5
all 119
imp 120 5
v n7
+ 122 3
= 123 31
v n13
= 30 125
imp 126 5
all 127
imp 128 5
imp 129 73
all 130
all 131
v n11
s 133
* 134 13
s 135
= 110 136
imp 137 5
all 138
imp 139 5
* 1 136
+ 141 108
= 0 142
imp 143 5
all 144
imp 145 5
imp 146 5
imp 140 147
imp 148 5
imp 149 5
imp 132 150
imp 151 5
imp 152 5
imp 28 153
imp 154 5
imp 155 5
all 156
imp 157 5
imp 158 5
all 159
imp 160 5
v n12
= 30 162
imp 163 5
all 164
imp 165 5
imp 166 73
all 167
all 168
v n10
s 170
* 171 13
s 172
= 78 173
imp 174 5
all 175
imp 176 5
* 1 173
+ 178 44
= 0 179
imp 180 5
all 181
imp 182 5
imp 183 5
imp 177 184
imp 185 5
imp 186 5
imp 169 187
imp 188 5
imp 189 5
imp 28 190
imp 191 5
imp 192 5
all 193
imp 194 5
imp 195 5
all 196
imp 197 5
s 3
+ 199 1
= 200 82
imp 201 5
all 202
imp 203 5
+ 87 3
= 0 205
imp 206 5
all 207
imp 208 5
imp 209 5
imp 204 210
imp 211 5
imp 212 5
imp 76 213
imp 214 5
imp 215 5
imp 28 216
imp 217 5
imp 218 5
all 219
imp 220 5
imp 221 5
all 222
imp 223 5
* 13 1
* 225 44
= 226 0
imp 227 5
imp 224 228
imp 229 5
imp 230 5
imp 198 231
imp 232 5
imp 233 5
imp 161 234
imp 235 5
imp 236 5
imp 124 237
imp 238 5
imp 239 5
all 240
imp 241 5
imp 242 5
all 243
imp 244 5
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 121 251
imp 252 5
imp 116 253
imp 254 5
= 0 225
imp 256 5
imp 255 257
imp 258 5
imp 259 5
imp 107 260
imp 261 5
imp 262 5
all 263
imp 264 5
imp 265 5
all 266
imp 267 5
+ 10 1
= 269 13
imp 270 5
all 271
imp 272 5
imp 268 273
imp 8 274
all 275
all 276
all 277"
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
= 0 0
imp 186 231
+ 127 112
v n5
= 233 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
v n10
= 169 253
imp 254 89
all 255
imp 256 89
* 168 112
s 258
= 7 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 5
= 127 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
* 168 5
s 273
+ 274 1
s 168
* 276 112
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 127 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 272 291
imp 257 292
all 293
all 294
s 234
+ 296 1
v n8
s 298
* 299 5
s 300
= 297 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 234
= 17 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 314 89
imp 295 315
imp 316 89
imp 317 89
imp 252 318
imp 319 89
imp 320 89
all 321
imp 322 89
imp 323 89
all 324
imp 325 89
v n9
= 169 327
imp 328 89
all 329
imp 330 89
imp 331 292
all 332
all 333
s 127
+ 335 1
v n7
s 337
* 338 5
s 339
= 336 340
imp 341 89
all 342
imp 343 89
* 1 340
+ 345 127
= 17 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 344 351
imp 352 89
imp 353 89
imp 334 354
imp 355 89
imp 356 89
imp 252 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
= 169 298
imp 366 89
all 367
imp 368 89
imp 369 292
all 370
all 371
s 112
+ 373 1
v n6
s 375
* 376 5
s 377
= 374 378
imp 379 89
all 380
imp 381 89
* 1 378
+ 383 112
= 17 384
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
imp 391 89
imp 372 392
imp 393 89
imp 394 89
imp 252 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
* 59 0
= 404 17
imp 405 89
imp 403 406
imp 407 89
imp 408 89
imp 365 409
imp 410 89
imp 411 89
imp 326 412
imp 413 89
imp 414 89
imp 235 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 204 429
imp 430 89
imp 232 431
imp 432 89
imp 186 433
all 434
all 435
= 169 0
imp 437 89
all 438
imp 439 89
imp 440 292
all 441
all 442
imp 252 89
imp 443 444
imp 445 89
imp 446 89
imp 252 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
+ 51 1
= 456 6
imp 457 89
all 458
imp 459 89
all 460
= 456 17
imp 462 89
all 463
imp 464 89
= 456 5
imp 466 89
all 467
imp 468 89
= 456 69
imp 470 89
all 471
imp 472 89
imp 469 473
imp 465 474
all 475
all 476
* 112 1
= 478 17
imp 479 89
all 480
imp 481 89
= 478 69
imp 483 89
all 484
imp 485 89
imp 482 486
all 487
all 488
all 489
imp 173 108
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 469 497
all 498
all 499
= 8 112
imp 501 89
all 502
imp 503 89
= 59 17
imp 505 89
all 506
imp 507 89
imp 504 508
imp 469 509
all 510
imp 121 89
imp 511 512
imp 513 89
imp 514 89
imp 469 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 373
imp 523 89
all 524
imp 525 89
* 373 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 259 1
+ 541 5
= 542 127
imp 543 89
all 544
imp 545 89
imp 546 89
imp 263 547
imp 548 89
imp 549 272
all 550
all 551
all 552
all 553
imp 272 89
all 555
imp 556 89
all 557
all 558
all 559
imp 469 197
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 469 569
all 570
* 112 17
* 572 59
* 148 70
= 573 574
all 575
all 576
all 577
all 578
= 456 127
imp 580 89
all 581
imp 582 89
= 8 127
imp 584 89
all 585
imp 586 89
= 59 234
imp 588 89
all 589
imp 590 89
imp 587 591
imp 469 592
all 593
= 25 112
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 168 234
s 603
* 604 5
* 373 234
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
= 59 112
imp 636 89
all 637
imp 638 89
imp 204 639
imp 469 640
all 641
= 7 112
imp 643 89
all 644
imp 645 89
* 6 127
s 647
* 648 1
* 373 127
s 650
* 651 17
s 652
= 649 653
imp 654 89
all 655
imp 656 89
imp 646 657
all 658
imp 659 89
all 660
imp 661 89
imp 642 662
imp 465 663
all 664
all 665
s 527
+ 572 5
* 667 668
+ 17 669
* 1 668
+ 671 17
* 672 373
+ 673 5
= 670 674
all 675
all 676
all 677
all 678
= 169 651
imp 680 89
all 681
imp 682 89
* 1 651
+ 684 17
= 234 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 683 690
imp 691 89
* 651 1
= 693 5
imp 694 89
all 695
imp 696 89
+ 234 5
= 698 685
imp 699 89
all 700
imp 701 89
imp 702 89
imp 683 703
imp 704 89
imp 697 705
imp 692 706
all 707
all 708
all 709
all 710
all 711
= 456 112
imp 713 89
all 714
imp 715 89
= 59 127
imp 717 89
all 718
imp 719 89
imp 504 720
imp 469 721
all 722
= 5 685
imp 724 89
all 725
imp 726 89
imp 727 89
imp 683 728
imp 729 89
= 169 234
imp 731 89
all 732
imp 733 89
* 168 375
s 735
= 7 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 5
= 337 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
= 112 742
imp 750 89
all 751
imp 752 89
imp 753 89
imp 740 754
imp 755 89
imp 749 756
imp 734 757
all 758
all 759
imp 760 89
imp 730 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 504 766
imp 723 767
imp 716 768
all 769
all 770
all 771
all 772
imp 272 587
all 774
all 775
all 776
all 777
imp 200 602
all 779
all 780
= 336 296
imp 782 89
all 783
imp 784 89
* 335 5
+ 786 112
= 787 234
* 335 1
+ 789 17
= 790 234
imp 791 204
imp 788 792
imp 785 793
all 794
all 795
all 796
all 797
all 798
all 799
= 169 373
imp 801 89
all 802
imp 803 89
+ 527 17
= 805 127
imp 806 89
all 807
imp 808 89
imp 809 89
imp 804 810
imp 811 89
= 528 127
imp 813 89
all 814
imp 815 89
imp 816 89
imp 526 817
imp 818 89
imp 819 104
imp 812 820
all 821
all 822
all 823
all 824
imp 272 549
all 826
all 827
all 828
all 829
= 7 651
imp 831 89
all 832
imp 833 89
+ 684 5
= 234 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 104
imp 692 843
all 844
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 749 868
imp 734 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 511 876
imp 469 877
all 878
all 879
all 880
all 881
s 786
= 374 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 375
imp 897 89
all 898
imp 899 89
* 168 337
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 298 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 272
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 298
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 327 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 749
imp 734 948
all 949
all 950
= 169 112
imp 952 89
all 953
imp 954 89
= 234 861
imp 956 89
all 957
imp 958 89
imp 959 89
imp 859 960
imp 961 89
imp 962 749
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
imp 900 292
all 973
all 974
imp 896 89
imp 975 976
imp 977 89
imp 978 89
imp 252 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
= 169 376
imp 988 89
all 989
imp 990 89
imp 991 292
all 992
all 993
* 335 112
s 995
+ 996 1
s 335
* 998 5
s 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 995
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
imp 1013 89
imp 994 1014
imp 1015 89
imp 1016 89
imp 252 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 987 1025
all 1026
all 1027
imp 987 89
all 1029
imp 1030 89
all 1031
+ 234 112
= 1033 375
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 292
all 1040
all 1041
s 327
* 1043 5
s 1044
= 297 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 234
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
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 336 301
imp 1071 89
all 1072
imp 1073 89
+ 306 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 295 1083
imp 1084 89
imp 1085 89
imp 252 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 338 1
= 1097 375
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 375 1
= 1104 337
imp 1105 89
all 1106
imp 1107 89
+ 327 112
= 1109 253
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 292
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 297 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 234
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
imp 252 1139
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
imp 1152 292
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 336 1159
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
imp 252 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 298
= 1185 17
imp 1186 89
imp 403 1187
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
imp 403 1215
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
= 297 340
imp 1235 89
all 1236
imp 1237 89
+ 345 234
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 334 1247
imp 1248 89
imp 1249 89
imp 252 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 336 239
imp 1259 89
all 1260
imp 1261 89
+ 244 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 443 1271
imp 1272 89
imp 1273 89
imp 252 1274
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
imp 403 1285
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
= 374 239
imp 1318 89
all 1319
imp 1320 89
+ 244 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 443 1330
imp 1331 89
imp 1332 89
imp 252 1333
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
= 374 1000
imp 1345 89
all 1346
imp 1347 89
+ 1005 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 994 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 337
imp 1369 89
all 1370
imp 1371 89
imp 1372 292
all 1373
all 1374
* 296 5
s 1376
= 374 1377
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
imp 252 1394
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
= 336 1377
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
imp 252 1429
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
imp 403 1096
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
+ 373 17
= 1455 127
= 297 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 234
imp 1463 89
all 1464
imp 1465 89
+ 337 112
= 1467 298
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 292
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 297 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 234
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
imp 252 1495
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
imp 1507 292
all 1508
all 1509
s 253
* 1511 5
s 1512
= 336 1513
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
imp 252 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 234
= 1539 17
imp 1540 89
imp 403 1541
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
= 297 335
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 336 234
imp 1574 89
all 1575
imp 1576 89
+ 338 112
= 1578 298
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 292
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 336 1589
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
imp 252 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 403 1615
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
s 296
+ 1643 1
= 1644 335
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 299
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 292
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 297 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 234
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
imp 252 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 234 127
* 59 1686
= 1687 17
imp 1688 89
imp 403 1689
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
imp 785 1712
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
imp 987 469
all 1725
all 1726
= 374 17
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
imp 598 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 336 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 375 112
= 1771 337
= 297 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 234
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
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 336 1045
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
imp 252 1812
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
= 233 127
imp 365 1288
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
= 336 373
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 374 127
imp 1908 89
all 1909
imp 1910 89
+ 376 112
= 1912 337
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 292
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 336 1923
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
imp 252 1940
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
+ 998 1
= 1973 373
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 374 335
imp 1979 89
all 1980
imp 1981 89
= 1912 338
= 297 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 234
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
imp 252 1999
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
imp 1756 469
imp 598 2043
all 2044
all 2045
all 2046
imp 1101 191
imp 1184 1618
imp 2049 89
imp 2050 89
imp 1147 2051
imp 2052 89
imp 2053 89
imp 1110 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 1108 2068
imp 2069 89
imp 2048 2070
imp 2071 89
= 127 59
imp 2073 89
imp 2072 2074
imp 2075 89
imp 2076 89
imp 1094 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
= 336 378
imp 2086 89
all 2087
imp 2088 89
+ 383 127
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
imp 2097 89
imp 372 2098
imp 2099 89
imp 2100 89
imp 252 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 1460 191
imp 1538 1618
imp 2111 89
imp 2112 89
imp 1503 2113
imp 2114 89
imp 2115 89
imp 1468 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1466 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 17 59
imp 2134 2135
imp 2109 2136
imp 2085 2137
all 2138
all 2139
all 2140
all 2141
all 2142
+ 376 1
= 2144 234
imp 2145 89
all 2146
imp 2147 89
imp 2148 191
+ 234 1
= 2150 375
imp 2151 89
all 2152
imp 2153 89
+ 298 112
= 2155 327
= 297 1159
imp 2157 89
all 2158
imp 2159 89
+ 1164 234
= 17 2161
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 2160 2166
imp 2167 89
imp 2168 89
imp 1155 2169
imp 2170 89
imp 2171 89
imp 252 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 336 1478
imp 2181 89
all 2182
imp 2183 89
+ 1483 127
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 1475 2193
imp 2194 89
imp 2195 89
imp 252 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 1618
imp 2205 89
imp 2206 89
imp 2180 2207
imp 2208 89
imp 2209 89
imp 2156 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2154 2224
imp 2225 89
imp 2149 2226
imp 2227 89
imp 2135 89
imp 2228 2229
imp 2230 89
imp 2231 89
imp 365 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 108
imp 1844 2241
all 2242
all 2243
all 2244
all 2245
imp 1869 89
all 2247
= 297 17
imp 2249 89
all 2250
imp 2251 89
imp 2252 191
= 25 234
imp 2254 89
all 2255
imp 2256 89
= 1033 298
imp 1503 1735
imp 2259 89
imp 2260 89
imp 2258 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2257 2275
imp 2276 89
imp 2253 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
hyp
spec 2041 17 2283
spec 2282 5 2284
imp 108 469
imp 465 2286
all 2287
spec 125 51 2283
spec 2288 1 2289
spec 2287 5 2290
imp 2134 469
imp 1466 2292
= 25 375
imp 2294 89
all 2295
imp 2296 89
= 2144 17
imp 2298 89
all 2299
imp 2300 89
imp 2301 191
= 1033 327
imp 2180 1735
imp 2304 89
imp 2305 89
imp 2303 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2297 2320
imp 2321 89
imp 2302 2322
imp 2323 89
imp 2324 469
imp 2297 2325
all 2326
spec 2046 112 2283
spec 2327 17 2328
spec 2293 1 2329
mp 1770 2330 2283
mp 1869 2331 2283
mp 469 2291 2332
= 112 59
imp 2334 89
imp 2228 2335
imp 2336 89
imp 2337 89
imp 365 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2072 2229
imp 2347 89
imp 2348 89
imp 1094 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 108
imp 1568 2358
imp 2148 1461
imp 2204 1544
imp 2361 89
imp 2362 89
imp 2180 2363
imp 2364 89
imp 2365 89
imp 2156 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2154 2380
imp 2381 89
imp 2360 2382
imp 2383 89
+ 299 1
= 2385 337
imp 2386 89
all 2387
imp 2388 89
imp 2389 191
+ 337 1
= 2391 298
imp 2392 89
all 2393
imp 2394 89
+ 253 112
= 2396 1035
v n16
= 169 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 292
all 2403
all 2404
s 1148
* 2406 5
s 2407
= 297 2408
imp 2409 89
all 2410
imp 2411 89
* 1 2408
+ 2413 234
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2412 2419
imp 2420 89
imp 2421 89
imp 2405 2422
imp 2423 89
imp 2424 89
imp 252 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
= 336 1122
imp 2434 89
all 2435
imp 2436 89
+ 1127 127
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 2445 89
imp 1118 2446
imp 2447 89
imp 2448 89
imp 252 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 1618
imp 2458 89
imp 2459 89
imp 2433 2460
imp 2461 89
imp 2462 89
imp 2397 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2395 2477
imp 2478 89
imp 2390 2479
imp 2480 89
imp 2481 2229
imp 2482 89
imp 2483 89
imp 1820 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 108
imp 2384 2493
all 2494
= 1097 112
imp 2496 89
all 2497
imp 2498 89
imp 2499 1461
= 113 337
imp 2501 89
all 2502
imp 2503 89
= 1771 253
imp 1147 1823
imp 2506 89
imp 2507 89
imp 2505 2508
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
imp 2504 2522
imp 2523 89
imp 2500 2524
imp 2525 89
+ 1043 1
= 2527 234
imp 2528 89
all 2529
imp 2530 89
imp 2531 191
= 2150 327
imp 2533 89
all 2534
imp 2535 89
= 2155 1156
v n17
= 169 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 292
all 2543
all 2544
s 1111
* 2546 5
s 2547
= 297 2548
imp 2549 89
all 2550
imp 2551 89
* 1 2548
+ 2553 234
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2561 89
imp 2545 2562
imp 2563 89
imp 2564 89
imp 252 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 2207
imp 2574 89
imp 2575 89
imp 2537 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2536 2590
imp 2591 89
imp 2532 2592
imp 2593 89
imp 2594 2229
imp 2595 89
imp 2596 89
imp 365 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 108
imp 2526 2606
all 2607
all 2608
spec 2245 112 2283
spec 2609 17 2610
spec 2495 1 2611
spec 2359 5 2612
mp 1869 2613 2283
mp 2346 2614 2283
mp 204 2333 2615
mp 465 2283 2616
intro 2617
gen 2618
mp 2248 2285 2619
intro 2620
dne 2621
intro 2622
intro 2623
gen 2624
gen 2625
gen 2626
intro 2627
imp 403 89
all 2629
spec 1031 17 2283
* 51 112
+ 2632 1
= 2633 17
imp 2634 89
all 2635
imp 2636 89
= 113 2632
imp 2638 89
all 2639
imp 2640 89
* 51 127
= 128 2642
imp 2643 89
all 2644
imp 2645 89
+ 2642 1
= 2647 5
imp 2648 89
all 2649
imp 2650 89
imp 2651 853
imp 2646 2652
= 2150 17
imp 2654 89
all 2655
imp 2656 89
= 2150 5
imp 2658 89
all 2659
imp 2660 89
imp 108 2661
imp 2657 2662
all 2663
* 51 17
spec 125 17 2283
spec 2664 2665 2666
spec 2653 5 2667
= 17 2665
= 112 1
imp 2670 853
spec 110 17 2283
spec 2671 2665 2672
= 1 2632
spec 56 17 2283
refl 2665
law 2676
subst 2674 2665 17 2675 2677
mp 2669 2673 2678
mp 2641 2668 2679
* 5 112
+ 2681 1
= 2682 17
imp 2683 89
all 2684
imp 2685 89
= 2633 2681
imp 2687 89
all 2688
imp 2689 89
* 17 127
= 2647 2691
imp 2692 89
all 2693
imp 2694 89
+ 2691 1
= 2696 5
imp 2697 89
all 2698
imp 2699 89
imp 2700 2651
imp 2695 2701
* 51 234
+ 2703 1
= 2704 17
imp 2705 89
all 2706
imp 2707 89
= 2704 5
imp 2709 89
all 2710
imp 2711 89
imp 108 2712
imp 2708 2713
all 2714
* 1 17
spec 125 2665 2283
spec 2715 2716 2717
spec 2702 5 2718
= 113 112
imp 2720 89
all 2721
imp 2722 89
= 2647 69
imp 2724 89
all 2725
imp 2726 89
imp 853 2727
imp 465 2728
+ 2665 1
= 2730 148
imp 2731 89
all 2732
imp 2733 89
imp 108 2734
imp 716 2735
all 2736
all 2737
spec 157 51 2283
spec 2738 1 2739
spec 2737 17 2740
spec 2729 17 2741
= 374 340
imp 2743 89
all 2744
imp 2745 89
+ 345 112
= 17 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 2746 2752
imp 2753 89
imp 2754 89
imp 334 2755
imp 2756 89
imp 2757 89
imp 252 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 469
spec 1726 112 2283
spec 2767 1 2768
mp 403 2769 2283
mp 469 2742 2770
spec 92 17 2283
mp 2723 2771 2772
mp 2690 2719 2773
= 2716 5
= 2681 1
imp 2776 2700
spec 110 2716 2283
spec 2777 5 2778
= 1 17
= 17 0
imp 1460 2781
* 59 375
= 2783 17
imp 2784 89
imp 403 2785
imp 2786 89
imp 2787 89
imp 1538 2788
imp 2789 89
imp 2790 89
imp 1503 2791
imp 2792 89
imp 2793 89
imp 1468 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 1466 2808
imp 2809 89
imp 2782 2810
imp 2811 89
imp 2072 2335
imp 2813 89
imp 2814 89
imp 1094 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2481 2074
imp 2824 89
imp 2825 89
imp 1820 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2228 2135
imp 365 2835
imp 2834 2836
= 2527 298
imp 2838 89
all 2839
imp 2840 89
imp 2841 191
+ 298 1
= 2843 327
imp 2844 89
all 2845
imp 2846 89
+ 1035 112
= 2848 1156
= 336 2408
imp 2850 89
all 2851
imp 2852 89
+ 2413 127
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2853 2859
imp 2860 89
imp 2861 89
imp 2405 2862
imp 2863 89
imp 2864 89
imp 252 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 1618
imp 2874 89
imp 2875 89
imp 2573 2876
imp 2877 89
imp 2878 89
imp 2849 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2847 2893
imp 2894 89
imp 2842 2895
imp 2896 89
= 234 59
imp 2898 89
imp 2897 2899
imp 2900 89
imp 2901 89
imp 1538 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2072 2334
imp 1094 2911
imp 2910 2912
all 2913
+ 1511 1
= 2915 327
imp 2916 89
all 2917
imp 2918 89
imp 2919 191
+ 327 1
= 2921 253
imp 2922 89
all 2923
imp 2924 89
+ 1156 112
= 2926 1119
v n18
= 169 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 292
all 2933
all 2934
s 2398
* 2936 5
s 2937
= 297 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 234
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 2935 2952
imp 2953 89
imp 2954 89
imp 252 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
= 336 2548
imp 2964 89
all 2965
imp 2966 89
+ 2553 127
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
imp 2545 2976
imp 2977 89
imp 2978 89
imp 252 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 1618
imp 2988 89
imp 2989 89
imp 2963 2990
imp 2991 89
imp 2992 89
imp 2927 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 2925 3007
imp 3008 89
imp 2920 3009
imp 3010 89
imp 3011 2074
imp 3012 89
imp 3013 89
imp 2204 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2481 2135
imp 1820 3023
imp 3022 3024
all 3025
all 3026
+ 1476 1
= 3028 375
imp 3029 89
all 3030
imp 3031 89
imp 3032 191
= 1104 1035
imp 3034 89
all 3035
imp 3036 89
= 1109 1148
v n19
= 169 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 292
all 3044
all 3045
s 2538
* 3047 5
s 3048
= 297 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 234
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3046 3063
imp 3064 89
imp 3065 89
imp 252 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 2051
imp 3075 89
imp 3076 89
imp 3038 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3037 3091
imp 3092 89
imp 3033 3093
imp 3094 89
imp 3095 2074
imp 3096 89
imp 3097 89
imp 1094 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
= 2527 127
imp 3107 89
all 3108
imp 3109 89
imp 3110 191
= 128 327
imp 3112 89
all 3113
imp 3114 89
= 1467 1156
imp 2573 2113
imp 3117 89
imp 3118 89
imp 3116 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3115 3133
imp 3134 89
imp 3111 3135
imp 3136 89
imp 3137 2135
imp 2109 3138
imp 3106 3139
all 3140
all 3141
all 3142
spec 2142 127 2283
spec 3143 112 3144
spec 3027 5 3145
spec 2914 1 3146
spec 2837 17 3147
mp 2823 3148 2283
mp 403 3149 2283
mp 2812 3150 2283
refl 5
law 3152
subst 2780 5 2716 3151 3153
mp 2775 2779 3154
mp 2686 2774 3155
mp 2637 2680 3156
mp 117 2283 3157
intro 3158
gen 3159
mp 2630 2631 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
gen 3166
gen 3167
gen 3168
mp 2246 2628 3169
intro 3170
= 112 69
= 127 572
= 234 1
* 127 112
= 64 3175
= 2144 301
imp 3177 89
all 3178
imp 3179 89
+ 306 375
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
imp 3188 89
imp 295 3189
imp 3190 89
imp 3191 89
imp 252 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 374 1045
imp 3201 89
all 3202
imp 3203 89
+ 1050 112
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 1042 3213
imp 3214 89
imp 3215 89
imp 252 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
= 17 1
imp 3224 3225
imp 1070 3226
= 374 1513
imp 3228 89
all 3229
imp 3230 89
+ 1518 112
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 1510 3240
imp 3241 89
imp 3242 89
imp 252 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 104
imp 1538 3252
all 3253
spec 1441 234 2283
spec 3254 5 3255
spec 3227 112 3256
mp 1094 3257 2283
mp 3200 3258 2283
subst 2780 5 112 3259 3153
* 127 1
= 3261 3175
= 1 5
imp 1101 2781
imp 1184 2788
imp 3265 89
imp 3266 89
imp 1147 3267
imp 3268 89
imp 3269 89
imp 1110 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 1108 3284
imp 3285 89
imp 3264 3286
imp 3287 89
imp 2389 1461
imp 2457 1544
imp 3290 89
imp 3291 89
imp 2433 3292
imp 3293 89
imp 3294 89
imp 2397 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 2395 3309
imp 3310 89
imp 3289 3311
imp 3312 89
imp 2481 104
imp 3313 3314
imp 2841 1461
imp 2873 1544
imp 3317 89
imp 3318 89
imp 2573 3319
imp 3320 89
imp 3321 89
imp 2849 3322
imp 3323 89
imp 3324 89
all 3325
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
imp 2847 3336
imp 3337 89
imp 3316 3338
imp 3339 89
imp 2897 104
imp 3340 3341
all 3342
= 2915 112
imp 3344 89
all 3345
imp 3346 89
imp 3347 1461
= 113 253
imp 3349 89
all 3350
imp 3351 89
= 1771 1119
imp 2963 1823
imp 3354 89
imp 3355 89
imp 3353 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3352 3370
imp 3371 89
imp 3348 3372
imp 3373 89
imp 3347 191
imp 2963 1848
imp 3376 89
imp 3377 89
imp 3353 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3352 3392
imp 3393 89
imp 3375 3394
imp 3395 89
imp 3396 104
imp 3374 3397
all 3398
all 3399
spec 1874 375 2283
spec 3400 234 3401
spec 3343 1 3402
spec 3315 17 3403
mp 2072 3404 2283
mp 3288 3405 2283
refl 1
law 3407
subst 3263 1 17 3406 3408
refl 572
law 3410
subst 3262 17 1 3409 3411
subst 3176 112 5 3260 3412
subst 3174 59 572 3413 2283
intro 3414
mp 2073 2283 2283
intro 3416
intro 3417
mp 2075 2283 3418
intro 3419
dne 3420
mp 2073 3415 3421
intro 3422
mp 2072 2283 2283
intro 3424
intro 3425
mp 2075 2283 3426
intro 3427
dne 3428
mp 2072 3423 3429
intro 3430
mp 2076 2283 2283
intro 3432
intro 3433
mp 2078 2283 3434
intro 3435
dne 3436
mp 2076 3431 3437
intro 3438
mp 1094 2283 2283
intro 3440
intro 3441
mp 2078 2283 3442
intro 3443
dne 3444
mp 1094 3439 3445
intro 3446
mp 2079 3447 2283
mp 3173 2283 3448
intro 3449
gen 3450
mp 2081 2283 3451
intro 3452
dne 3453
mp 3172 2283 3454
intro 3455
gen 3456
mp 2084 2283 3457
intro 3458
dne 3459
intro 3460
intro 3461
intro 3462
gen 3463
gen 3464
gen 3465
gen 3466
gen 3467
mp 2143 3171 3468
intro 3469
imp 2766 89
all 3471
spec 1031 112 2283
= 456 234
imp 3474 89
all 3475
imp 3476 89
= 0 127
imp 3478 89
= 2 234
imp 3480 89
all 3481
imp 3482 89
= 0 1
imp 3484 89
imp 3485 469
imp 97 3486
spec 210 0 2283
spec 3487 127 3488
spec 97 127 2283
mp 3483 3489 3490
= 0 17
imp 469 3485
spec 189 0 2283
spec 3493 17 3494
imp 3251 469
spec 1726 375 2283
spec 3496 17 3497
mp 1070 3498 2283
mp 716 3495 3499
= 1 112
refl 17
law 3502
subst 3501 17 0 2283 3503
mp 3492 3500 3504
intro 3505
= 82 0
= 1 234
refl 127
law 3509
subst 3508 127 0 2283 3510
* 69 0
= 3512 1
* 64 0
mul0 64
law 3515
* 1 0
= 3512 3517
= 70 2716
spec 66 5 2283
spec 3519 1 3520
refl 404
law 3522
subst 3518 59 64 3521 3523
subst 3513 3514 0 3516 3524
subst 3507 0 127 3511 3525
* 69 234
= 1 3527
= 234 0
imp 2389 3529
* 59 327
= 3531 17
imp 3532 89
imp 403 3533
imp 3534 89
imp 3535 89
imp 2457 3536
imp 3537 89
imp 3538 89
imp 2433 3539
imp 3540 89
imp 3541 89
imp 2397 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 2395 3556
imp 3557 89
imp 3530 3558
imp 3559 89
+ 375 127
= 3561 337
= 2144 1513
imp 3563 89
all 3564
imp 3565 89
+ 1518 375
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 3574 89
imp 1510 3575
imp 3576 89
imp 3577 89
imp 252 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
* 70 234
= 3587 112
imp 2766 3588
imp 1070 3589
imp 3586 3590
imp 3562 3591
imp 3560 3592
= 375 0
imp 2841 3594
* 59 253
= 3596 17
imp 3597 89
imp 403 3598
imp 3599 89
imp 3600 89
imp 2873 3601
imp 3602 89
imp 3603 89
imp 2573 3604
imp 3605 89
imp 3606 89
imp 2849 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 2847 3621
imp 3622 89
imp 3595 3623
imp 3624 89
+ 337 234
= 3626 298
= 1097 1478
imp 3628 89
all 3629
imp 3630 89
+ 1483 337
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3631 3637
imp 3638 89
imp 3639 89
imp 1475 3640
imp 3641 89
imp 3642 89
imp 252 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
= 374 301
imp 3652 89
all 3653
imp 3654 89
+ 306 112
= 17 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 3663 89
imp 295 3664
imp 3665 89
imp 3666 89
imp 252 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
= 2783 127
imp 3675 3676
imp 1538 3677
imp 3651 3678
imp 3627 3679
imp 3625 3680
all 3681
= 337 0
imp 2919 3683
* 59 1035
= 3685 17
imp 3686 89
imp 403 3687
imp 3688 89
imp 3689 89
imp 2987 3690
imp 3691 89
imp 3692 89
imp 2963 3693
imp 3694 89
imp 3695 89
imp 2927 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 2925 3710
imp 3711 89
imp 3684 3712
imp 3713 89
+ 298 375
= 3715 327
* 59 337
= 3717 17
imp 3224 3718
imp 2204 3719
imp 2180 3720
imp 3716 3721
imp 3714 3722
all 3723
all 3724
= 3028 253
imp 3726 89
all 3727
imp 3728 89
= 298 0
imp 3729 3730
+ 253 1
= 3732 1035
imp 3733 89
all 3734
imp 3735 89
+ 1119 112
= 3737 1148
= 336 2938
imp 3739 89
all 3740
imp 3741 89
+ 2943 127
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 89
imp 2935 3751
imp 3752 89
imp 3753 89
imp 252 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
* 59 1156
= 3763 17
imp 3764 89
imp 403 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
imp 3770 89
imp 3074 3771
imp 3772 89
imp 3773 89
imp 3738 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3736 3788
imp 3789 89
imp 3731 3790
imp 3791 89
imp 403 1186
imp 1184 3793
imp 1147 3794
imp 1110 3795
imp 3792 3796
all 3797
all 3798
all 3799
+ 1157 1
= 3801 1035
imp 3802 89
all 3803
imp 3804 89
imp 3805 1102
+ 1035 1
= 3807 1156
imp 3808 89
all 3809
imp 3810 89
+ 1148 112
= 3812 1111
v n20
= 169 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 292
all 3819
all 3820
s 2928
* 3822 5
s 3823
= 297 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 234
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3821 3838
imp 3839 89
imp 3840 89
imp 252 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
= 336 3049
imp 3850 89
all 3851
imp 3852 89
+ 3054 127
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3853 3859
imp 3860 89
imp 3861 89
imp 3046 3862
imp 3863 89
imp 3864 89
imp 252 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 1190
imp 3874 89
imp 3875 89
imp 3849 3876
imp 3877 89
imp 3878 89
imp 3813 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3811 3893
imp 3894 89
imp 3806 3895
imp 3896 89
imp 2457 1443
imp 2433 3898
imp 2397 3899
imp 3897 3900
all 3901
all 3902
all 3903
all 3904
+ 1120 1
= 3906 375
imp 3907 89
all 3908
imp 3909 89
imp 3910 1102
= 1104 1119
imp 3912 89
all 3913
imp 3914 89
= 1109 2398
v n21
= 169 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 292
all 3922
all 3923
s 3039
* 3925 5
s 3926
= 297 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 234
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
imp 3940 89
imp 3924 3941
imp 3942 89
imp 3943 89
imp 252 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 1193
imp 3953 89
imp 3954 89
imp 3916 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3915 3969
imp 3970 89
imp 3911 3971
imp 3972 89
= 1033 1156
imp 2573 1444
imp 3974 3975
imp 3973 3976
all 3977
all 3978
all 3979
all 3980
all 3981
spec 1453 375 2283
spec 3982 234 3983
spec 3905 127 3984
spec 3800 112 3985
spec 3725 17 3986
spec 3682 5 3987
spec 3593 1 3988
mp 1214 3989 2283
mp 1034 3990 2283
mp 1070 3991 2283
mp 1094 3992 2283
mp 403 3993 2283
refl 1095
law 3995
subst 3528 1095 17 3994 3996
subst 2670 1095 0 3526 3997
mp 2781 3506 3998
intro 3999
refl 0
law 4001
subst 191 0 127 2283 4002
mp 1102 4000 4003
intro 4004
mp 3479 3491 4005
mp 3477 2283 4006
intro 4007
gen 4008
mp 2630 2631 4009
intro 4010
dne 4011
mp 583 2283 4012
intro 4013
gen 4014
mp 3472 3473 4015
intro 4016
dne 4017
mp 716 2283 4018
intro 4019
gen 4020
mp 3472 3473 4021
intro 4022
dne 4023
mp 465 2283 4024
intro 4025
gen 4026
mp 597 2283 4027
intro 4028
dne 4029
intro 4030
intro 4031
gen 4032
gen 4033
gen 4034
mp 2047 3470 4035
intro 4036
s 373
+ 4038 1
= 4039 17
imp 4040 89
all 4041
imp 4042 89
imp 4043 191
= 25 373
imp 4045 89
all 4046
imp 4047 89
= 1033 376
= 297 1923
imp 4050 89
all 4051
imp 4052 89
+ 1928 234
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 1920 4062
imp 4063 89
imp 4064 89
imp 252 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 1735
imp 4074 89
imp 4075 89
imp 4049 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4048 4090
imp 4091 89
imp 4044 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
all 4097
imp 2041 4098
all 4099
imp 465 191
= 25 0
imp 4102 89
all 4103
imp 4104 89
= 1033 0
= 297 239
imp 4107 89
all 4108
imp 4109 89
+ 244 234
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 89
imp 443 4119
imp 4120 89
imp 4121 89
imp 252 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 1735
imp 4131 89
imp 4132 89
imp 4106 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4105 4147
imp 4148 89
imp 4101 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
all 4154
ind 2041
imp 469 231
imp 216 89
all 4158
imp 4159 89
= 233 0
imp 4130 412
imp 4162 89
imp 4163 89
imp 4161 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4160 4178
imp 4179 89
imp 4157 4180
imp 4181 89
spec 4152 0 2283
imp 469 4182
spec 435 0 2283
spec 4184 1 4185
spec 3487 1 3488
spec 97 1 2283
mp 97 4187 4188
subst 191 0 1 2283 4002
mp 191 2283 4190
intro 4191
mp 3485 4189 4192
mp 469 4186 4193
mp 4182 4183 4194
intro 4195
mp 4154 2283 4196
intro 4197
imp 469 1231
imp 4130 1880
imp 4200 89
imp 4201 89
imp 4161 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4160 4216
imp 4217 89
imp 4199 4218
imp 4219 89
spec 4152 51 2283
subst 3263 1 0 2283 3408
spec 1312 0 2283
subst 4220 0 1 4222 4223
mp 4220 4221 4224
intro 4225
mp 4154 2283 4226
intro 4227
mp 192 4198 4228
intro 4229
dne 4230
gen 4231
mp 4155 4156 4232
spec 198 1 2283
mp 192 4234 2283
= 1973 112
imp 4236 89
all 4237
imp 4238 89
imp 4239 191
= 113 335
imp 4241 89
all 4242
imp 4243 89
= 1771 338
imp 2007 1848
imp 4246 89
imp 4247 89
imp 4245 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4244 4262
imp 4263 89
imp 4240 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
= 336 17
imp 4270 89
all 4271
imp 4272 89
imp 4273 191
= 25 127
imp 4275 89
all 4276
imp 4277 89
= 1033 337
imp 1796 1735
imp 4280 89
imp 4281 89
imp 4279 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4278 4296
imp 4297 89
imp 4274 4298
imp 4299 89
imp 4300 89
all 4301
spec 2282 1 2283
= 1644 127
imp 4304 89
all 4305
imp 4306 89
imp 4307 191
= 128 296
imp 4309 89
all 4310
imp 4311 89
= 1467 299
imp 1685 2113
imp 4314 89
imp 4315 89
imp 4313 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4312 4330
imp 4331 89
imp 4308 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
= 297 373
imp 4338 89
all 4339
imp 4340 89
imp 4341 191
= 374 234
imp 4343 89
all 4344
imp 4345 89
= 1912 298
imp 1503 1951
imp 4348 89
imp 4349 89
imp 4347 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4346 4364
imp 4365 89
imp 4342 4366
imp 4367 89
imp 4368 89
all 4369
imp 2324 89
all 4371
imp 4372 89
spec 4373 6 2283
s 376
+ 4375 1
= 4376 234
imp 4377 89
all 4378
imp 4379 89
imp 4380 191
= 2150 376
imp 4382 89
all 4383
imp 4384 89
= 2155 1043
= 169 2406
imp 4387 89
all 4388
imp 4389 89
imp 4390 292
all 4391
all 4392
s 1157
* 4394 5
s 4395
= 297 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 234
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4409 89
imp 4393 4410
imp 4411 89
imp 4412 89
imp 252 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 2207
imp 4422 89
imp 4423 89
imp 4386 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4385 4438
imp 4439 89
imp 4381 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4307 216
imp 1538 1692
imp 4447 89
imp 4448 89
imp 1685 4449
imp 4450 89
imp 4451 89
imp 4313 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4312 4466
imp 4467 89
imp 4446 4468
imp 4469 89
spec 4443 8 2283
= 4376 5
imp 4472 89
all 4473
imp 4474 89
= 18 0
imp 4475 4476
= 8 376
imp 4478 89
all 4479
imp 4480 89
= 233 1043
+ 375 234
* 59 4483
= 4484 17
imp 4485 89
imp 403 4486
imp 4487 89
imp 4488 89
imp 365 4489
imp 4490 89
imp 4491 89
imp 4421 4492
imp 4493 89
imp 4494 89
imp 4482 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4481 4509
imp 4510 89
imp 4477 4511
imp 4512 89
= 1 127
refl 112
law 4515
subst 4514 112 168 2283 4516
= 297 112
imp 4518 89
all 4519
imp 4520 89
imp 4521 1461
= 113 234
imp 4523 89
all 4524
imp 4525 89
= 1771 298
imp 1503 1823
imp 4528 89
imp 4529 89
imp 4527 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4526 4544
imp 4545 89
imp 4522 4546
imp 4547 89
= 2144 127
imp 4549 89
all 4550
imp 4551 89
imp 4552 2781
= 128 375
imp 4554 89
all 4555
imp 4556 89
= 1467 327
imp 2180 2791
imp 4559 89
imp 4560 89
imp 4558 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4557 4575
imp 4576 89
imp 4553 4577
imp 4578 89
= 2144 335
imp 4580 89
all 4581
imp 4582 89
imp 4583 191
= 336 375
imp 4585 89
all 4586
imp 4587 89
= 1578 327
imp 2180 1621
imp 4590 89
imp 4591 89
imp 4589 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4588 4606
imp 4607 89
imp 4584 4608
imp 4609 89
= 4376 335
imp 4611 89
all 4612
imp 4613 89
imp 4614 4102
= 336 376
imp 4616 89
all 4617
imp 4618 89
= 1578 1043
* 59 3561
= 4621 17
imp 4622 89
imp 403 4623
imp 4624 89
imp 4625 89
imp 1614 4626
imp 4627 89
imp 4628 89
imp 4421 4629
imp 4630 89
imp 4631 89
imp 4620 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4619 4646
imp 4647 89
imp 4615 4648
imp 4649 89
imp 4610 4650
imp 4579 4651
= 1097 234
imp 4653 89
all 4654
imp 4655 89
imp 4656 1461
= 2150 337
imp 4658 89
all 4659
imp 4660 89
= 2155 253
imp 1147 2363
imp 4663 89
imp 4664 89
imp 4662 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4661 4679
imp 4680 89
imp 4657 4681
imp 4682 89
= 1097 296
imp 4684 89
all 4685
imp 4686 89
imp 4687 191
= 297 337
imp 4689 89
all 4690
imp 4691 89
+ 299 112
= 4693 253
= 336 1660
imp 4695 89
all 4696
imp 4697 89
+ 1665 127
= 17 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
imp 4706 89
imp 1657 4707
imp 4708 89
imp 4709 89
imp 252 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 1618
imp 4719 89
imp 4720 89
imp 1147 4721
imp 4722 89
imp 4723 89
imp 4694 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4692 4738
imp 4739 89
imp 4688 4740
imp 4741 89
s 338
+ 4743 1
= 4744 296
imp 4745 89
all 4746
imp 4747 89
imp 4748 216
= 297 338
imp 4750 89
all 4751
imp 4752 89
= 4693 1511
= 169 2546
imp 4755 89
all 4756
imp 4757 89
imp 4758 292
all 4759
all 4760
s 1120
* 4762 5
s 4763
= 297 4764
imp 4765 89
all 4766
imp 4767 89
* 1 4764
+ 4769 234
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4768 4775
imp 4776 89
imp 4777 89
imp 4761 4778
imp 4779 89
imp 4780 89
imp 252 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4718 1692
imp 4790 89
imp 4791 89
imp 4789 4792
imp 4793 89
imp 4794 89
imp 4754 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4753 4809
imp 4810 89
imp 4749 4811
imp 4812 89
imp 4742 4813
imp 4683 4814
all 4815
= 2385 112
imp 4817 89
all 4818
imp 4819 89
imp 4820 1461
= 113 298
imp 4822 89
all 4823
imp 4824 89
= 1771 1035
imp 2433 1823
imp 4827 89
imp 4828 89
imp 4826 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4825 4843
imp 4844 89
imp 4821 4845
imp 4846 89
= 2385 373
imp 4848 89
all 4849
imp 4850 89
imp 4851 191
= 374 298
imp 4853 89
all 4854
imp 4855 89
= 1912 1035
imp 2433 1951
imp 4858 89
imp 4859 89
imp 4857 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4856 4874
imp 4875 89
imp 4852 4876
imp 4877 89
s 299
+ 4879 1
= 4880 373
imp 4881 89
all 4882
imp 4883 89
imp 4884 216
= 374 299
imp 4886 89
all 4887
imp 4888 89
= 1912 1476
= 169 2936
imp 4891 89
all 4892
imp 4893 89
imp 4894 292
all 4895
all 4896
s 2406
* 4898 5
s 4899
= 297 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 234
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
imp 4913 89
imp 4897 4914
imp 4915 89
imp 4916 89
imp 252 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 2010
imp 4926 89
imp 4927 89
imp 4890 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4889 4942
imp 4943 89
imp 4885 4944
imp 4945 89
imp 4878 4946
imp 4847 4947
all 4948
all 4949
spec 2036 127 2283
spec 4950 17 4951
spec 4816 5 4952
spec 4652 1 4953
mp 4548 4954 2283
mp 4368 4955 2283
subst 4513 168 112 4517 4956
mp 4470 4471 4957
intro 4958
mp 4445 2283 4959
intro 4960
gen 4961
mp 4370 4374 4962
intro 4963
dne 4964
mp 4337 2283 4965
intro 4966
gen 4967
mp 4302 4303 4968
intro 4969
dne 4970
mp 4269 2283 4971
intro 4972
gen 4973
mp 196 4235 4974
intro 4975
dne 4976
mp 4097 2283 4977
intro 4978
+ 276 1
= 4980 5
imp 4981 89
all 4982
imp 4983 89
imp 4984 1231
= 8 168
imp 4986 89
all 4987
imp 4988 89
= 233 296
= 169 1511
imp 4991 89
all 4992
imp 4993 89
imp 4994 292
all 4995
all 4996
* 4879 5
s 4998
= 297 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 234
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
imp 5012 89
imp 4997 5013
imp 5014 89
imp 5015 89
imp 252 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 1880
imp 5025 89
imp 5026 89
imp 4990 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 4989 5041
imp 5042 89
imp 4985 5043
imp 5044 89
spec 4095 51 2283
= 4039 5
imp 5047 89
all 5048
imp 5049 89
imp 5050 1231
= 8 373
imp 5052 89
all 5053
imp 5054 89
= 233 376
imp 4073 1880
imp 5057 89
imp 5058 89
imp 5056 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5055 5073
imp 5074 89
imp 5051 5075
imp 5076 89
spec 1312 6 2283
subst 5077 0 1 4222 5078
mp 5045 5046 5079
intro 5080
mp 4097 2283 5081
intro 5082
mp 192 4979 5083
intro 5084
dne 5085
gen 5086
intro 5087
gen 5088
mp 4100 4233 5089
mp 2042 4037 5090
intro 5091
imp 1765 89
= 112 17
imp 5094 89
= 17 112
imp 5096 89
imp 2670 89
= 336 5
imp 5099 89
all 5100
imp 5101 89
imp 5098 5102
imp 853 5103
spec 210 17 2283
spec 5104 112 5105
= 297 5
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
= 8 234
imp 5112 89
all 5113
imp 5114 89
imp 5111 5115
spec 1316 112 2283
spec 5116 17 5117
mp 5093 5118 2283
mp 1770 5106 5119
subst 3501 17 112 2283 3503
mp 5094 2283 5121
intro 5122
mp 5097 5120 5123
imp 1648 4476
imp 1614 4489
imp 5126 89
imp 5127 89
imp 1685 5128
imp 5129 89
imp 5130 89
imp 1650 5131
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
imp 5142 89
all 5143
imp 5144 89
imp 785 5145
imp 5146 89
imp 5125 5147
imp 5148 89
imp 1572 1461
imp 1614 1544
imp 5151 89
imp 5152 89
imp 1503 5153
imp 5154 89
imp 5155 89
imp 1579 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 1577 5170
imp 5171 89
imp 5150 5172
imp 5173 89
+ 335 5
= 5175 234
= 112 0
imp 2148 5177
imp 3718 89
imp 403 5179
imp 5180 89
imp 5181 89
imp 2204 5182
imp 5183 89
imp 5184 89
imp 2180 5185
imp 5186 89
imp 5187 89
imp 2156 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 2154 5202
imp 5203 89
imp 5178 5204
imp 5205 89
= 2144 296
imp 5207 89
all 5208
imp 5209 89
imp 5210 191
= 297 375
imp 5212 89
all 5213
imp 5214 89
= 4693 327
imp 2180 4721
imp 5217 89
imp 5218 89
imp 5216 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5215 5233
imp 5234 89
imp 5211 5235
imp 5236 89
= 4376 296
imp 5238 89
all 5239
imp 5240 89
= 113 0
imp 5241 5242
= 297 376
imp 5244 89
all 5245
imp 5246 89
= 4693 1043
+ 337 127
* 59 5249
= 5250 17
imp 5251 89
imp 403 5252
imp 5253 89
imp 5254 89
imp 4718 5255
imp 5256 89
imp 5257 89
imp 4421 5258
imp 5259 89
imp 5260 89
imp 5248 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5247 5275
imp 5276 89
imp 5243 5277
imp 5278 89
imp 5237 5279
imp 5206 5280
imp 5176 5281
+ 296 17
= 5283 375
imp 1101 1461
imp 1184 1544
imp 5286 89
imp 5287 89
imp 1147 5288
imp 5289 89
imp 5290 89
imp 1110 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 1108 5305
imp 5306 89
imp 5285 5307
imp 5308 89
= 1097 376
imp 5310 89
all 5311
imp 5312 89
imp 5313 191
= 2144 337
imp 5315 89
all 5316
imp 5317 89
+ 1043 112
= 5319 253
= 336 4396
imp 5321 89
all 5322
imp 5323 89
+ 4401 127
= 17 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
imp 5332 89
imp 4393 5333
imp 5334 89
imp 5335 89
imp 252 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 1618
imp 5345 89
imp 5346 89
imp 1147 5347
imp 5348 89
imp 5349 89
imp 5320 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5318 5364
imp 5365 89
imp 5314 5366
imp 5367 89
= 4744 376
imp 5369 89
all 5370
imp 5371 89
imp 5372 216
= 2144 338
imp 5374 89
all 5375
imp 5376 89
= 5319 1511
imp 5344 1692
imp 5379 89
imp 5380 89
imp 4789 5381
imp 5382 89
imp 5383 89
imp 5378 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5377 5398
imp 5399 89
imp 5373 5400
imp 5401 89
imp 5368 5402
imp 5309 5403
imp 5284 5404
all 5405
+ 376 17
= 5407 337
= 2385 338
imp 5409 89
all 5410
imp 5411 89
imp 5412 191
= 1097 298
imp 5414 89
all 5415
imp 5416 89
+ 1511 112
= 5418 1035
= 336 4764
imp 5420 89
all 5421
imp 5422 89
+ 4769 127
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 89
imp 4761 5432
imp 5433 89
imp 5434 89
imp 252 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 1618
imp 5444 89
imp 5445 89
imp 2433 5446
imp 5447 89
imp 5448 89
imp 5419 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5417 5463
imp 5464 89
imp 5413 5465
imp 5466 89
= 4880 338
imp 5468 89
all 5469
imp 5470 89
imp 5471 216
= 1097 299
imp 5473 89
all 5474
imp 5475 89
= 5418 1476
imp 5443 1692
imp 5478 89
imp 5479 89
imp 4925 5480
imp 5481 89
imp 5482 89
imp 5477 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5476 5497
imp 5498 89
imp 5472 5499
imp 5500 89
imp 5467 5501
imp 3313 5502
imp 5408 5503
all 5504
all 5505
= 1455 298
imp 3110 1461
imp 2573 1547
imp 5509 89
imp 5510 89
imp 3116 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 3115 5525
imp 5526 89
imp 5508 5527
imp 5528 89
= 2527 335
imp 5530 89
all 5531
imp 5532 89
imp 5533 191
= 336 327
imp 5535 89
all 5536
imp 5537 89
= 1578 1156
imp 2573 1621
imp 5540 89
imp 5541 89
imp 5539 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5538 5556
imp 5557 89
imp 5534 5558
imp 5559 89
+ 1921 1
= 5561 335
imp 5562 89
all 5563
imp 5564 89
imp 5565 216
= 336 1043
imp 5567 89
all 5568
imp 5569 89
= 1578 1157
= 169 3047
imp 5572 89
all 5573
imp 5574 89
imp 5575 292
all 5576
all 5577
s 2546
* 5579 5
s 5580
= 297 5581
imp 5582 89
all 5583
imp 5584 89
* 1 5581
+ 5586 234
= 17 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5585 5592
imp 5593 89
imp 5594 89
imp 5578 5595
imp 5596 89
imp 5597 89
imp 252 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 1695
imp 5607 89
imp 5608 89
imp 5571 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5570 5623
imp 5624 89
imp 5566 5625
imp 5626 89
imp 5560 5627
imp 5529 5628
imp 5507 5629
all 5630
all 5631
all 5632
spec 1723 127 2283
spec 5633 112 5634
spec 5506 1 5635
spec 5406 17 5636
spec 5282 5 5637
mp 1908 5638 2283
mp 2812 5639 2283
mp 5174 5640 2283
mp 5149 2283 5641
intro 5642
gen 5643
mp 1910 5124 5644
intro 5645
dne 5646
mp 2031 2283 5647
intro 5648
imp 1648 191
imp 1685 1621
imp 5651 89
imp 5652 89
imp 1650 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 785 5667
imp 5668 89
imp 5650 5669
imp 5670 89
= 1 18
= 13 51
= 374 112
imp 5674 89
all 5675
imp 5676 89
imp 5677 1231
= 1771 375
imp 1820 1288
imp 5680 89
imp 5681 89
imp 1070 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 2723 5699
imp 5700 89
imp 5678 5701
imp 5702 89
imp 5677 1461
imp 1070 1823
imp 5705 89
imp 5706 89
imp 5679 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 2723 5721
imp 5722 89
imp 5704 5723
imp 5724 89
= 336 127
imp 5726 89
all 5727
imp 5728 89
imp 5729 2781
= 128 127
imp 5731 89
all 5732
imp 5733 89
= 1467 337
imp 1796 2791
imp 5736 89
imp 5737 89
imp 5735 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5734 5752
imp 5753 89
imp 5730 5754
imp 5755 89
imp 5729 191
imp 1796 2113
imp 5758 89
imp 5759 89
imp 5735 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5734 5774
imp 5775 89
imp 5757 5776
imp 5777 89
imp 5778 3225
imp 5756 5779
= 297 234
imp 5781 89
all 5782
imp 5783 89
imp 5784 1461
= 2150 234
imp 5786 89
all 5787
imp 5788 89
= 2155 298
imp 1503 2363
imp 5791 89
imp 5792 89
imp 5790 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5789 5807
imp 5808 89
imp 5785 5809
imp 5810 89
imp 5784 191
imp 1503 2207
imp 5813 89
imp 5814 89
imp 5790 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5789 5829
imp 5830 89
imp 5812 5831
imp 5832 89
imp 5833 104
imp 5811 5834
all 5835
= 2144 112
imp 5837 89
all 5838
imp 5839 89
imp 5840 1461
= 113 375
imp 5842 89
all 5843
imp 5844 89
= 1771 327
imp 2180 1823
imp 5847 89
imp 5848 89
imp 5846 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5845 5863
imp 5864 89
imp 5841 5865
imp 5866 89
imp 5840 191
imp 2180 1848
imp 5869 89
imp 5870 89
imp 5846 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5845 5885
imp 5886 89
imp 5868 5887
imp 5888 89
imp 5889 104
imp 5867 5890
all 5891
all 5892
spec 1874 17 2283
spec 5893 17 5894
spec 5836 5 5895
spec 5780 51 5896
= 7 127
imp 5898 89
all 5899
imp 5900 89
imp 5901 2781
= 1467 127
imp 1258 2791
imp 5904 89
imp 5905 89
imp 5903 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 853 5920
imp 5921 89
imp 5902 5922
imp 5923 89
subst 5924 112 17 2283 2283
mp 5725 5897 5925
spec 1901 17 2283
mp 5703 5926 5927
subst 2780 5 51 5928 3153
= 456 51
imp 1642 191
imp 1572 5931
imp 2324 191
imp 2301 5933
all 5934
spec 1760 112 2283
spec 5935 168 5936
spec 5932 1 5937
= 7 335
imp 5939 89
all 5940
imp 5941 89
subst 4514 112 17 2283 4516
spec 92 168 2283
subst 5942 17 112 5943 5944
mp 1906 5938 5945
mp 1972 5946 2283
subst 3263 1 0 5947 3408
add0 51
law 5949
subst 5930 0 1 5948 5950
subst 5673 51 5 5929 5951
refl 8
law 5953
subst 5672 8 51 5952 5954
imp 5942 1231
= 1578 127
imp 1614 1288
imp 5958 89
imp 5959 89
imp 1258 5960
imp 5961 89
imp 5962 89
imp 5957 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5102 5977
imp 5978 89
imp 5956 5979
imp 5980 89
= 373 193
refl 168
law 5983
subst 5982 17 112 5943 5984
spec 1901 168 2283
subst 5981 168 373 5985 5986
subst 5671 51 8 5955 5987
mp 2031 2283 5988
intro 5989
mp 5095 5649 5990
intro 5991
dne 5992
mp 2031 2283 5993
intro 5994
= 13 0
imp 2134 191
imp 1460 5997
spec 5935 17 5936
spec 5998 5 5999
mp 1765 6000 2283
mp 1844 6001 2283
subst 2780 5 0 6002 3153
= 2 0
= 113 373
imp 6005 89
all 6006
imp 6007 89
imp 853 5110
imp 1460 6009
= 2144 5
imp 6011 89
all 6012
imp 6013 89
imp 108 6014
imp 2301 6015
all 6016
spec 125 373 2283
spec 6017 17 6018
spec 6010 168 6019
mp 1765 6020 2283
spec 102 17 2283
mp 6008 6021 6022
mp 1906 5938 6023
mp 1972 6024 2283
subst 3263 1 0 6025 3408
add0 0
law 6027
subst 6004 0 1 6026 6028
subst 5996 0 5 6003 6029
subst 5672 8 0 6030 5954
= 1644 5
imp 6032 89
all 6033
imp 6034 89
imp 6035 231
= 8 296
imp 6037 89
all 6038
imp 6039 89
= 233 299
imp 1685 412
imp 6042 89
imp 6043 89
imp 6041 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6040 6058
imp 6059 89
imp 6036 6060
imp 6061 89
imp 6035 6062
spec 435 373 2283
spec 6063 168 6064
= 1644 6
imp 6066 89
all 6067
imp 6068 89
imp 5110 6069
spec 175 373 2283
spec 6070 17 6071
mp 1765 6072 2283
mp 1977 6065 6073
subst 5671 0 8 6031 6074
mp 2031 2283 6075
intro 6076
mp 5093 5995 6077
intro 6078
dne 6079
intro 6080
intro 6081
gen 6082
gen 6083
gen 6084
gen 6085
mp 2037 5092 6086
intro 6087
spec 1031 1 2283
= 169 17
imp 6090 89
all 6091
imp 6092 89
imp 6093 1231
= 25 17
imp 6095 89
all 6096
imp 6097 89
= 1033 234
imp 1094 1288
imp 6100 89
imp 6101 89
imp 326 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6098 6119
imp 6120 89
imp 6094 6121
imp 6122 89
* 52 51
= 6124 1
+ 5 0
= 6126 5
+ 17 0
= 6128 17
= 1283 5
imp 6130 5703
imp 1341 6131
imp 1437 6132
imp 1437 6133
imp 6129 6134
+ 112 0
= 6136 112
= 297 378
imp 6138 89
all 6139
imp 6140 89
+ 383 234
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
imp 6149 89
imp 372 6150
imp 6151 89
imp 6152 89
imp 252 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 5729 1231
imp 1538 1288
imp 6163 89
imp 6164 89
imp 1796 6165
imp 6166 89
imp 6167 89
imp 5735 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 5734 6182
imp 6183 89
imp 6162 6184
imp 6185 89
imp 1284 6186
imp 1341 6187
imp 2109 6188
imp 6161 6189
imp 6137 6190
all 6191
+ 127 0
= 6193 127
imp 5784 1231
imp 2204 1288
imp 6196 89
imp 6197 89
imp 1503 6198
imp 6199 89
imp 6200 89
imp 5790 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 5789 6215
imp 6216 89
imp 6195 6217
imp 6218 89
imp 1284 6219
imp 1341 6220
imp 365 6221
imp 1258 6222
imp 6194 6223
all 6224
all 6225
= 2144 375
imp 6227 89
all 6228
imp 6229 89
imp 6230 1231
= 1104 375
imp 6232 89
all 6233
imp 6234 89
= 1109 327
imp 1184 1288
imp 6237 89
imp 6238 89
imp 2180 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6235 6256
imp 6257 89
imp 6231 6258
imp 6259 89
imp 1284 6260
imp 403 6261
imp 1094 6262
imp 326 6263
imp 6099 6264
all 6265
all 6266
all 6267
= 1097 337
imp 6269 89
all 6270
imp 6271 89
imp 6272 1102
= 2391 337
imp 6274 89
all 6275
imp 6276 89
= 2396 253
imp 2457 1190
imp 6279 89
imp 6280 89
imp 1147 6281
imp 6282 89
imp 6283 89
imp 6278 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6277 6298
imp 6299 89
imp 6273 6300
imp 6301 89
imp 1096 6302
imp 403 6303
imp 1820 6304
imp 1070 6305
imp 5679 6306
all 6307
all 6308
all 6309
all 6310
= 2385 375
imp 6312 89
all 6313
imp 6314 89
imp 6315 1102
= 1104 298
imp 6317 89
all 6318
imp 6319 89
= 1109 1035
imp 2433 1193
imp 6322 89
imp 6323 89
imp 6321 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6320 6338
imp 6339 89
imp 6316 6340
imp 6341 89
imp 1096 6342
imp 403 6343
imp 1094 6344
imp 1796 6345
imp 4279 6346
all 6347
all 6348
all 6349
all 6350
all 6351
spec 1225 5 2283
spec 6352 5 6353
spec 6311 51 6354
spec 6268 0 6355
spec 6226 1 6356
spec 6192 1 6357
spec 6135 51 6358
add0 5
law 6360
mp 6127 6359 6361
mp 987 6362 2283
mp 987 6363 2283
mp 455 6364 2283
* 5 51
* 6366 51
= 6367 1
spec 53 1 2283
= 6367 52
refl 6124
law 6371
subst 6370 52 1 6369 6372
subst 6368 52 1 6369 6373
mp 6125 6365 6374
mp 6123 2283 6375
intro 6376
gen 6377
mp 1030 6089 6378
intro 6379
dne 6380
gen 6381
mp 1902 6088 6382
intro 6383
imp 3675 89
all 6385
spec 1031 127 2283
= 127 112
= 234 127
= 69 193
imp 6390 89
all 6391
= 59 0
imp 6393 89
spec 198 59 2283
= 0 59
spec 3493 59 3494
= 456 148
imp 6398 89
all 6399
imp 6400 89
imp 469 6401
imp 716 6402
spec 476 5 2283
spec 6403 1 6404
spec 3496 5 3497
mp 1820 6406 2283
mp 465 6405 6407
mp 469 6408 2770
mp 473 6397 6409
= 1 69
refl 59
law 6412
subst 6411 59 0 2283 6413
mp 6396 6410 6414
intro 6415
mp 6394 6395 6416
= 375 234
* 375 193
* 234 193
= 6419 6420
* 337 193
= 6422 6419
= 337 375
imp 6423 6424
* 298 193
= 6426 221
= 298 5
imp 6427 6428
all 6429
spec 229 375 2283
spec 6430 234 6431
spec 6425 1 6432
* 337 1
* 375 1
= 6434 6435
* 337 572
= 6437 1
* 69 375
* 234 69
* 572 337
= 6441 1
= 127 1
* 572 375
= 6444 1
* 17 234
* 5 6446
* 375 572
= 1 6448
= 6448 1
* 5 17
* 234 6451
* 17 112
* 375 6453
= 6454 1
* 234 17
* 5 6456
* 375 112
* 17 6458
= 6459 70
* 1 375
= 6435 6461
spec 66 234 2283
spec 6462 17 6463
refl 6457
law 6465
subst 6460 6456 6446 6464 6466
* 5 234
* 6468 17
* 17 375
* 6470 1
* 17 6435
= 6471 6472
* 148 1
* 112 59
= 6474 6475
all 6476
spec 86 5 2283
spec 6477 234 6478
spec 6473 17 6479
* 234 5
* 6481 17
* 375 17
* 6483 112
* 1 112
= 6484 6485
spec 6462 5 6463
refl 6482
law 6488
subst 6486 6481 6468 6487 6489
= 1 6484
* 6483 1
* 375 70
= 6492 6493
* 337 5
* 6495 1
* 337 59
= 6496 6497
all 6498
spec 86 234 2283
spec 6499 5 6500
spec 6494 17 6501
subst 6491 6482 6452 6502 6489
subst 6455 6482 6469 6490 6503
subst 6455 6469 6457 6480 6504
subst 6455 6457 6447 6467 6505
= 6448 6435
= 478 6485
spec 66 17 2283
spec 6508 5 6509
refl 6440
law 6511
subst 6507 69 6451 6510 6512
subst 6450 6452 6447 6506 6513
subst 6449 6440 6447 6514 6512
* 6451 234
* 6453 1
* 17 478
= 6517 6518
spec 6477 17 6478
spec 6519 234 6520
= 6444 6461
refl 3527
law 6523
subst 6522 69 6451 6510 6524
subst 6445 6516 6447 6521 6525
subst 6445 6447 6440 6515 6526
= 1 6444
= 2144 1478
imp 6529 89
all 6530
imp 6531 89
+ 1483 375
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 1475 6541
imp 6542 89
imp 6543 89
imp 252 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 5249 298
imp 2841 3529
imp 2873 3536
imp 6555 89
imp 6556 89
imp 2573 6557
imp 6558 89
imp 6559 89
imp 2849 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 2847 6574
imp 6575 89
imp 6554 6576
imp 6577 89
imp 2919 3594
imp 2987 3601
imp 6580 89
imp 6581 89
imp 2963 6582
imp 6583 89
imp 6584 89
imp 2927 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 2925 6599
imp 6600 89
imp 6579 6601
imp 6602 89
+ 298 234
= 6604 327
= 1097 1159
imp 6606 89
all 6607
imp 6608 89
+ 1164 337
= 17 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6609 6615
imp 6616 89
imp 6617 89
imp 1155 6618
imp 6619 89
imp 6620 89
imp 252 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
* 478 375
= 6630 127
imp 3675 6631
imp 6552 6632
imp 6629 6633
imp 6605 6634
imp 6603 6635
imp 3729 3683
imp 3762 3690
imp 6638 89
imp 6639 89
imp 3074 6640
imp 6641 89
imp 6642 89
imp 3738 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 3736 6657
imp 6658 89
imp 6637 6659
imp 6660 89
+ 327 375
= 6662 253
= 2385 1122
imp 6664 89
all 6665
imp 6666 89
+ 1127 298
= 17 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6667 6673
imp 6674 89
imp 6675 89
imp 1118 6676
imp 6677 89
imp 6678 89
imp 252 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
= 3717 234
imp 3224 6688
imp 1184 6689
imp 6687 6690
imp 6663 6691
imp 6661 6692
all 6693
imp 3805 3730
imp 3873 3768
imp 6696 89
imp 6697 89
imp 3849 6698
imp 6699 89
imp 6700 89
imp 3813 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 3811 6715
imp 6716 89
imp 6695 6717
imp 6718 89
+ 253 337
= 6720 1035
imp 3251 1186
imp 2457 6722
imp 2433 6723
imp 6721 6724
imp 6719 6725
all 6726
all 6727
= 3906 1156
imp 6729 89
all 6730
imp 6731 89
= 327 0
imp 6732 6733
+ 1156 1
= 6735 1119
imp 6736 89
all 6737
imp 6738 89
+ 1111 112
= 6740 2398
= 336 3824
imp 6742 89
all 6743
imp 6744 89
+ 3829 127
= 17 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6745 6751
imp 6752 89
imp 6753 89
imp 3821 6754
imp 6755 89
imp 6756 89
imp 252 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
* 59 1119
= 6766 17
imp 6767 89
imp 403 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 6773 89
imp 3952 6774
imp 6775 89
imp 6776 89
imp 6741 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6739 6791
imp 6792 89
imp 6734 6793
imp 6794 89
imp 403 3532
imp 2873 6796
imp 2573 6797
imp 2849 6798
imp 6795 6799
all 6800
all 6801
all 6802
+ 2406 1
= 6804 1119
imp 6805 89
all 6806
imp 6807 89
imp 6808 1102
+ 1119 1
= 6810 1148
imp 6811 89
all 6812
imp 6813 89
+ 2398 112
= 6815 2538
v n22
= 169 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 292
all 6822
all 6823
s 3814
* 6825 5
s 6826
= 297 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 234
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6840 89
imp 6824 6841
imp 6842 89
imp 6843 89
imp 252 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
= 336 3927
imp 6853 89
all 6854
imp 6855 89
+ 3932 127
= 17 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6856 6862
imp 6863 89
imp 6864 89
imp 3924 6865
imp 6866 89
imp 6867 89
imp 252 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 1190
imp 6877 89
imp 6878 89
imp 6852 6879
imp 6880 89
imp 6881 89
imp 6816 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6814 6896
imp 6897 89
imp 6809 6898
imp 6899 89
imp 2987 1443
imp 2963 6901
imp 2927 6902
imp 6900 6903
all 6904
all 6905
all 6906
all 6907
+ 2546 1
= 6909 375
imp 6910 89
all 6911
imp 6912 89
imp 6913 1102
= 1104 1111
imp 6915 89
all 6916
imp 6917 89
= 1109 2928
v n23
= 169 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 292
all 6925
all 6926
s 3917
* 6928 5
s 6929
= 297 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 234
= 17 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
imp 6943 89
imp 6927 6944
imp 6945 89
imp 6946 89
imp 252 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 1193
imp 6956 89
imp 6957 89
imp 6919 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6918 6972
imp 6973 89
imp 6914 6974
imp 6975 89
= 1033 1148
imp 3074 1444
imp 6977 6978
imp 6976 6979
all 6980
all 6981
all 6982
all 6983
all 6984
spec 1453 298 2283
spec 6985 337 6986
spec 6908 234 6987
spec 6803 127 6988
spec 6728 112 6989
spec 6694 17 6990
spec 6636 5 6991
mp 6578 6992 2283
mp 6553 6993 2283
mp 6552 6994 2283
mp 1796 6995 2283
mp 365 6996 2283
subst 6528 3527 112 6997 6524
subst 6443 3527 6440 6527 6998
* 478 337
= 7000 127
imp 3675 7001
imp 6552 7002
imp 6629 7003
imp 6605 7004
imp 3714 7005
= 1185 234
imp 3224 7007
imp 1184 7008
imp 6687 7009
imp 6663 7010
imp 3792 7011
all 7012
imp 3805 6733
imp 3873 6771
imp 7015 89
imp 7016 89
imp 3849 7017
imp 7018 89
imp 7019 89
imp 3813 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 3811 7034
imp 7035 89
imp 7014 7036
imp 7037 89
imp 3251 3532
imp 2457 7039
imp 2433 7040
imp 6721 7041
imp 7038 7042
all 7043
all 7044
= 253 0
imp 6732 7046
* 59 1148
= 7048 17
imp 7049 89
imp 403 7050
imp 7051 89
imp 7052 89
imp 6765 7053
imp 7054 89
imp 7055 89
imp 3952 7056
imp 7057 89
imp 7058 89
imp 6741 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 6739 7073
imp 7074 89
imp 7047 7075
imp 7076 89
imp 403 3597
imp 2873 7078
imp 2573 7079
imp 2849 7080
imp 7077 7081
all 7082
all 7083
all 7084
spec 6908 375 6987
spec 7085 127 7086
spec 7045 112 7087
spec 7013 17 7088
spec 7006 5 7089
mp 3625 7090 2283
mp 6553 7091 2283
mp 6552 7092 2283
mp 1796 7093 2283
mp 365 7094 2283
subst 6442 112 6440 6999 7095
* 5 6470
= 1 6441
* 6451 375
spec 6519 375 6520
* 1 337
= 6441 7101
refl 6439
law 7103
subst 7102 69 6451 6510 7104
subst 6442 7099 7097 7100 7105
subst 7098 6439 7097 7106 7104
* 375 6451
* 337 6453
= 7109 1
* 5 6483
* 337 112
* 17 7112
= 7113 70
= 6434 7101
spec 66 375 2283
spec 7115 17 7116
refl 7111
law 7118
subst 7114 6483 6470 7117 7119
* 5 375
* 7121 17
* 17 337
* 7123 1
* 17 6434
= 7124 7125
spec 6477 375 6478
spec 7126 17 7127
* 375 5
* 7129 17
* 337 17
* 7131 112
= 7132 6485
spec 7115 5 7116
refl 7130
law 7135
subst 7133 7129 7121 7134 7136
= 1 7132
* 7131 1
* 337 70
= 7139 7140
* 298 5
* 7142 1
* 298 59
= 7143 7144
all 7145
spec 86 375 2283
spec 7146 5 7147
spec 7141 17 7148
subst 7138 7130 7108 7149 7136
subst 7110 7130 7122 7137 7150
subst 7110 7122 7111 7128 7151
subst 7110 7111 7097 7120 7152
= 6437 6434
* 375 69
refl 7155
law 7156
subst 7154 69 6451 6510 7157
subst 6438 7108 7097 7153 7158
subst 6438 7097 6439 7107 7159
subst 6438 6439 6440 7096 7160
subst 6436 69 193 2283 7161
mp 6421 6433 7162
mp 6418 2283 7163
intro 7164
gen 7165
mp 6392 6417 7166
intro 7167
dne 7168
mp 6389 2283 7169
intro 7170
gen 7171
mp 2630 2631 7172
intro 7173
dne 7174
mp 6388 2283 7175
intro 7176
gen 7177
mp 6386 6387 7178
intro 7179
dne 7180
mp 5094 2283 7181
intro 7182
gen 7183
mp 6386 6387 7184
intro 7185
dne 7186
mp 37 2283 7187
intro 7188
gen 7189
mp 1769 5119 7190
intro 7191
dne 7192
mp 104 2283 7193
intro 7194
spec 5998 1 5999
mp 1765 7196 2283
mp 1869 7197 2283
subst 3263 1 0 7198 3408
subst 3225 0 1 7199 6002
mp 104 2283 7200
intro 7201
mp 5093 7195 7202
intro 7203
dne 7204
intro 7205
intro 7206
gen 7207
gen 7208
gen 7209
gen 7210
mp 1875 6384 7211
intro 7212
mp 1732 2283 2283
intro 7214
intro 7215
mp 1755 2283 7216
intro 7217
dne 7218
mp 1731 7219 2283
intro 7220
intro 7221
gen 7222
gen 7223
gen 7224
mp 1761 7213 7225
intro 7226
imp 1368 469
all 7228
imp 1726 7229
all 7230
imp 1341 469
all 7232
ind 1726
spec 1343 1 2283
mp 1341 7235 2283
subst 3263 1 51 7236 3408
spec 460 0 2283
subst 469 51 1 7237 7238
intro 7239
gen 7240
mp 7233 7234 7241
= 169 338
imp 7243 89
all 7244
imp 7245 89
imp 7246 292
all 7247
all 7248
* 1643 5
s 7250
= 374 7251
imp 7252 89
all 7253
imp 7254 89
* 1 7251
+ 7256 112
= 17 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7255 7262
imp 7263 89
imp 7264 89
imp 7249 7265
imp 7266 89
imp 7267 89
imp 252 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
= 5 527
imp 7277 89
imp 403 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7276 7283
spec 1412 5 2283
spec 7284 1 7285
mp 1368 7286 2283
subst 2780 5 1403 2283 3153
= 456 373
imp 7289 89
all 7290
imp 7291 89
= 456 335
imp 7293 89
all 7294
imp 7295 89
= 456 786
imp 7297 89
all 7298
imp 7299 89
imp 469 7300
imp 7296 7301
spec 476 168 2283
spec 7302 1 7303
spec 460 17 2283
mp 7292 7304 7305
imp 403 469
spec 7307 1 2283
mp 1402 7308 2283
mp 469 7306 7309
subst 469 1403 5 7288 7310
intro 7311
mp 1404 2283 2283
intro 7313
intro 7314
mp 1406 2283 7315
intro 7316
dne 7317
mp 1404 7312 7318
intro 7319
mp 1402 2283 2283
intro 7321
intro 7322
mp 1406 2283 7323
intro 7324
dne 7325
mp 1402 7320 7326
intro 7327
mp 1407 7328 2283
mp 465 2283 7329
intro 7330
gen 7331
mp 1409 7287 7332
intro 7333
dne 7334
intro 7335
gen 7336
intro 7337
gen 7338
mp 7231 7242 7339
mp 1727 7227 7340
intro 7341
imp 5241 4476
imp 4718 4489
imp 7344 89
imp 7345 89
imp 4421 7346
imp 7347 89
imp 7348 89
imp 5248 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 5247 7363
imp 7364 89
imp 7343 7365
imp 7366 89
+ 112 17
= 7368 0
imp 5372 7369
+ 337 375
* 59 7371
= 7372 17
imp 7373 89
imp 403 7374
imp 7375 89
imp 7376 89
imp 5344 7377
imp 7378 89
imp 7379 89
imp 4789 7380
imp 7381 89
imp 7382 89
imp 5378 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 5377 7397
imp 7398 89
imp 7370 7399
imp 7400 89
imp 5471 4161
+ 298 337
* 59 7403
= 7404 17
imp 7405 89
imp 403 7406
imp 7407 89
imp 7408 89
imp 5443 7409
imp 7410 89
imp 7411 89
imp 4925 7412
imp 7413 89
imp 7414 89
imp 5477 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 5476 7429
imp 7430 89
imp 7402 7431
imp 7432 89
* 296 1
* 377 7434
* 7435 233
* 338 17
= 7436 7437
* 299 112
s 7439
+ 7440 1
= 7441 4999
imp 7442 89
all 7443
imp 7444 89
+ 5004 7439
= 17 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7445 7451
imp 7452 89
imp 7453 89
imp 4997 7454
imp 7455 89
imp 7456 89
imp 252 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
* 1043 127
s 7466
+ 7467 1
= 7468 1923
imp 7469 89
all 7470
imp 7471 89
+ 1928 7466
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
imp 7480 89
imp 1920 7481
imp 7482 89
imp 7483 89
imp 252 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
* 1511 234
s 7493
+ 7494 1
= 7495 1589
imp 7496 89
all 7497
imp 7498 89
+ 1594 7493
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7499 7505
imp 7506 89
imp 7507 89
imp 1586 7508
imp 7509 89
imp 7510 89
imp 252 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
+ 376 296
= 7520 338
+ 338 376
= 7522 299
* 1476 375
s 7524
+ 7525 1
= 7526 1660
imp 7527 89
all 7528
imp 7529 89
+ 1665 7524
= 17 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7530 7536
imp 7537 89
imp 7538 89
imp 1657 7539
imp 7540 89
imp 7541 89
imp 252 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
= 374 1923
imp 7551 89
all 7552
imp 7553 89
+ 1928 112
= 17 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 89
imp 1920 7563
imp 7564 89
imp 7565 89
imp 252 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
* 7437 1
* 7575 1686
= 7576 7439
= 5561 299
imp 7578 89
all 7579
imp 7580 89
= 1686 0
imp 7581 7582
= 2385 1043
imp 7584 89
all 7585
imp 7586 89
+ 1476 112
= 7588 1157
= 336 4900
imp 7590 89
all 7591
imp 7592 89
+ 4905 127
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 89
imp 4897 7602
imp 7603 89
imp 7604 89
imp 252 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
+ 327 298
* 59 7614
= 7615 17
imp 7616 89
imp 403 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
imp 7622 89
imp 5606 7623
imp 7624 89
imp 7625 89
imp 7589 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7587 7640
imp 7641 89
imp 7583 7642
imp 7643 89
imp 7577 7644
imp 7574 7645
imp 7519 7646
imp 7550 7647
imp 7523 7648
+ 299 338
= 7650 1043
* 1157 337
s 7652
+ 7653 1
= 7654 4396
imp 7655 89
all 7656
imp 7657 89
+ 4401 7652
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7658 7664
imp 7665 89
imp 7666 89
imp 4393 7667
imp 7668 89
imp 7669 89
imp 252 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
= 374 1589
imp 7679 89
all 7680
imp 7681 89
+ 1594 112
= 17 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
imp 7690 89
imp 1586 7691
imp 7692 89
imp 7693 89
imp 252 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
= 4484 7466
+ 1587 1
= 7704 1043
imp 7705 89
all 7706
imp 7707 89
= 4483 0
imp 7708 7709
= 2527 1511
imp 7711 89
all 7712
imp 7713 89
+ 1157 112
= 7715 1120
= 169 3822
imp 7717 89
all 7718
imp 7719 89
imp 7720 292
all 7721
all 7722
s 2936
* 7724 5
s 7725
= 297 7726
imp 7727 89
all 7728
imp 7729 89
* 1 7726
+ 7731 234
= 17 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7730 7737
imp 7738 89
imp 7739 89
imp 7723 7740
imp 7741 89
imp 7742 89
imp 252 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
= 336 5581
imp 7752 89
all 7753
imp 7754 89
+ 5586 127
= 17 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7755 7761
imp 7762 89
imp 7763 89
imp 5578 7764
imp 7765 89
imp 7766 89
imp 252 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
+ 253 327
* 59 7776
= 7777 17
imp 7778 89
imp 403 7779
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
imp 7784 89
imp 7751 7785
imp 7786 89
imp 7787 89
imp 7716 7788
imp 7789 89
imp 7790 89
all 7791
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
imp 7714 7802
imp 7803 89
imp 7710 7804
imp 7805 89
imp 7703 7806
imp 7702 7807
imp 4718 7808
imp 7678 7809
imp 7651 7810
all 7811
+ 1043 299
= 7813 1511
= 374 1660
imp 7815 89
all 7816
imp 7817 89
+ 1665 112
= 17 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7818 7824
imp 7825 89
imp 7826 89
imp 1657 7827
imp 7828 89
imp 7829 89
imp 252 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
+ 1658 1
= 7839 1511
imp 7840 89
all 7841
imp 7842 89
= 7371 0
imp 7843 7844
= 2915 1476
imp 7846 89
all 7847
imp 7848 89
+ 1120 112
= 7850 2406
= 169 3925
imp 7852 89
all 7853
imp 7854 89
imp 7855 292
all 7856
all 7857
s 3047
* 7859 5
s 7860
= 297 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 234
= 17 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
imp 7874 89
imp 7858 7875
imp 7876 89
imp 7877 89
imp 252 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
= 336 7726
imp 7887 89
all 7888
imp 7889 89
+ 7731 127
= 17 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 7723 7899
imp 7900 89
imp 7901 89
imp 252 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
+ 1035 253
* 59 7911
= 7912 17
imp 7913 89
imp 403 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
imp 7919 89
imp 7886 7920
imp 7921 89
imp 7922 89
imp 7851 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7849 7937
imp 7938 89
imp 7845 7939
imp 7940 89
imp 7373 7941
imp 7838 7942
imp 5344 7943
imp 4789 7944
imp 7814 7945
all 7946
all 7947
+ 4394 1
= 7949 1476
imp 7950 89
all 7951
imp 7952 89
= 7403 0
imp 7953 7954
= 3028 1157
imp 7956 89
all 7957
imp 7958 89
+ 2406 112
= 7960 2546
= 169 6825
imp 7962 89
all 7963
imp 7964 89
imp 7965 292
all 7966
all 7967
s 3822
* 7969 5
s 7970
= 297 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 234
= 17 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 89
imp 7968 7985
imp 7986 89
imp 7987 89
imp 252 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
= 336 7861
imp 7997 89
all 7998
imp 7999 89
+ 7866 127
= 17 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 8000 8006
imp 8007 89
imp 8008 89
imp 7858 8009
imp 8010 89
imp 8011 89
imp 252 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
+ 1156 1035
* 59 8021
= 8022 17
imp 8023 89
imp 403 8024
imp 8025 89
imp 8026 89
imp 8020 8027
imp 8028 89
imp 8029 89
imp 7996 8030
imp 8031 89
imp 8032 89
imp 7961 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 7959 8047
imp 8048 89
imp 7955 8049
imp 8050 89
imp 7405 8051
imp 403 8052
imp 5443 8053
imp 4925 8054
imp 5477 8055
all 8056
all 8057
all 8058
+ 4762 1
= 8060 1157
imp 8061 89
all 8062
imp 8063 89
imp 8064 1102
= 3801 1120
imp 8066 89
all 8067
imp 8068 89
+ 2546 112
= 8070 2936
= 169 6928
imp 8072 89
all 8073
imp 8074 89
imp 8075 292
all 8076
all 8077
s 3925
* 8079 5
s 8080
= 297 8081
imp 8082 89
all 8083
imp 8084 89
* 1 8081
+ 8086 234
= 17 8087
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 8085 8092
imp 8093 89
imp 8094 89
imp 8078 8095
imp 8096 89
imp 8097 89
imp 252 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
= 336 7971
imp 8107 89
all 8108
imp 8109 89
+ 7976 127
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8110 8116
imp 8117 89
imp 8118 89
imp 7968 8119
imp 8120 89
imp 8121 89
imp 252 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 1190
imp 8131 89
imp 8132 89
imp 8106 8133
imp 8134 89
imp 8135 89
imp 8071 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8069 8150
imp 8151 89
imp 8065 8152
imp 8153 89
imp 1096 8154
imp 403 8155
imp 7613 8156
imp 5606 8157
imp 7589 8158
all 8159
all 8160
all 8161
all 8162
= 1033 1120
+ 4898 1
= 8165 375
imp 8166 89
all 8167
imp 8168 89
imp 8169 1102
= 1104 2406
imp 8171 89
all 8172
imp 8173 89
= 1109 3047
s 6817
= 169 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 292
all 8181
all 8182
s 6825
* 8184 5
s 8185
= 297 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 234
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
imp 8199 89
imp 8183 8200
imp 8201 89
imp 8202 89
imp 252 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 1193
imp 8212 89
imp 8213 89
imp 8175 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8174 8228
imp 8229 89
imp 8170 8230
imp 8231 89
imp 1096 8232
imp 403 8233
imp 1094 8234
imp 7751 8235
imp 8164 8236
all 8237
all 8238
all 8239
all 8240
all 8241
spec 1225 338 2283
spec 8242 376 8243
spec 8163 233 8244
spec 8059 296 8245
spec 7948 7437 8246
spec 7812 377 8247
spec 7649 7434 8248
= 7522 1
+ 376 234
s 8251
+ 338 375
s 8253
= 8254 193
refl 8252
law 8256
subst 8255 8251 337 2283 8257
+ 234 375
+ 51 8259
+ 51 8260
= 1 8254
= 8254 1
+ 8260 51
+ 375 337
+ 51 8265
+ 8266 51
= 8267 1
+ 8259 51
+ 51 8269
+ 8265 51
+ 51 8271
= 8272 456
= 8271 1
+ 51 375
+ 234 8275
+ 375 456
+ 51 1104
= 8277 8278
+ 337 8
+ 5 2391
= 8280 8281
all 8282
spec 34 234 2283
spec 8283 51 8284
spec 8279 375 8285
+ 375 51
+ 234 8287
+ 337 51
+ 375 8289
= 8290 1104
+ 1 337
= 2391 8292
spec 15 375 2283
spec 8293 51 8294
refl 8288
law 8296
subst 8291 8287 8275 8295 8297
+ 8265 1
+ 375 2391
= 8299 8300
+ 337 5
+ 8302 1
= 8303 8280
all 8304
spec 23 234 2283
spec 8305 375 8306
spec 8301 51 8307
subst 8274 8288 8276 8298 8308
subst 8274 8276 8260 8286 8309
refl 8270
law 8311
subst 8273 8269 8260 8310 8312
+ 8266 1
+ 51 8299
= 8314 8315
+ 51 5
+ 8317 1
+ 51 8
= 8318 8319
all 8320
spec 23 51 2283
spec 8321 8259 8322
spec 8316 51 8323
subst 8268 8270 8261 8313 8324
s 8260
= 1 8267
+ 8260 0
s 8328
+ 8266 0
s 8330
= 8331 193
add0 8260
law 8333
refl 8329
law 8335
subst 8332 8328 8260 8334 8336
addS 8260 0
law 8338
subst 8268 8329 8326 8337 8339
refl 8264
law 8341
subst 8327 8264 8326 8340 8342
= 8253 1
+ 8275 234
+ 51 337
+ 8346 375
= 8347 1
+ 51 4483
+ 51 7371
= 8350 456
spec 8293 234 8294
refl 8349
law 8353
subst 8351 4483 8259 8352 8354
+ 8346 1
+ 51 2391
= 8356 8357
spec 8321 375 8322
spec 8358 234 8359
subst 8348 8349 8260 8355 8360
+ 1 375
= 8253 8362
= 338 1
= 1 8289
= 8289 1
+ 375 0
s 8367
+ 337 0
s 8369
= 8370 193
add0 375
law 8372
refl 8368
law 8374
subst 8371 8367 375 8373 8375
addS 375 0
law 8377
subst 8366 8368 376 8376 8378
refl 8287
law 8380
subst 8365 8287 376 8379 8381
subst 8364 8287 8275 8295 8382
refl 8251
law 8384
subst 8363 376 8275 8383 8385
subst 8344 8345 8260 8361 8386
subst 8255 8251 8260 8387 8257
subst 8263 8326 8264 8343 8388
subst 8263 8264 8261 8325 8389
subst 8262 8252 8261 8390 8257
+ 51 234
+ 8275 8392
+ 8346 8275
= 8394 1
+ 375 8392
+ 51 8396
+ 337 8275
+ 51 8398
= 8399 456
= 8398 1
+ 337 456
= 8402 8357
+ 298 8
+ 5 2843
= 8404 8405
all 8406
spec 34 375 2283
spec 8407 51 8408
spec 8403 234 8409
subst 8401 8349 8260 8355 8410
refl 8397
law 8412
subst 8400 8396 8260 8411 8413
spec 8358 8392 8359
subst 8395 8397 8261 8414 8415
+ 8275 296
+ 8346 376
= 8418 8356
= 376 1
+ 234 51
= 1104 8362
spec 15 234 2283
spec 8422 51 8423
= 1 8287
= 8287 1
+ 234 0
s 8427
= 8368 193
add0 234
law 8430
refl 8428
law 8432
subst 8429 8427 234 8431 8433
addS 234 0
law 8435
subst 8426 8428 296 8434 8436
refl 8421
law 8438
subst 8425 8421 296 8437 8439
subst 8420 8421 8392 8424 8440
refl 8417
law 8442
subst 8419 296 8392 8441 8443
+ 1 376
= 7522 8445
refl 7520
law 8447
subst 8446 376 8275 8383 8448
subst 8250 8417 8393 8444 8449
subst 8250 8393 8261 8416 8450
subst 8250 8261 8252 8391 8451
subst 8250 8252 338 8258 8452
mp 7521 8249 8453
= 374 1478
imp 8455 89
all 8456
imp 8457 89
+ 1483 112
= 17 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8458 8464
imp 8465 89
imp 8466 89
imp 1475 8467
imp 8468 89
imp 8469 89
imp 252 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
* 1476 112
s 8479
+ 8480 1
= 8481 1660
imp 8482 89
all 8483
imp 8484 89
+ 1665 8479
= 17 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 89
imp 1657 8494
imp 8495 89
imp 8496 89
imp 252 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8478 8505
spec 1027 337 2283
spec 8506 17 8507
mp 1796 8508 2283
mp 7519 8454 8509
* 1511 112
s 8511
+ 8512 1
= 8513 1589
imp 8514 89
all 8515
imp 8516 89
+ 1594 8511
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8517 8523
imp 8524 89
imp 8525 89
imp 1586 8526
imp 8527 89
imp 8528 89
imp 252 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 3251 8537
spec 1027 375 2283
spec 8538 5 8539
mp 1820 8540 2283
mp 7492 8510 8541
* 1043 112
s 8543
+ 8544 1
= 8545 1923
imp 8546 89
all 8547
imp 8548 89
+ 1928 8543
= 17 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8549 8555
imp 8556 89
imp 8557 89
imp 1920 8558
imp 8559 89
imp 8560 89
imp 252 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 3224 8569
spec 1027 234 2283
spec 8570 1 8571
mp 3675 8572 2283
mp 7465 8542 8573
* 7437 377
* 8575 1686
= 8576 1
* 5 7434
* 8578 127
* 376 8579
* 377 1
* 8581 112
* 296 8582
+ 8580 8583
* 17 377
* 8585 234
* 338 8586
* 7437 5
* 8588 127
* 376 8589
+ 8587 8590
= 8591 1
* 376 17
* 296 17
+ 8593 8594
* 338 112
* 376 112
+ 8596 8597
* 193 112
= 8598 8599
= 1 298
= 1 8253
subst 8602 8251 337 2283 8385
refl 337
law 8604
subst 8601 337 8251 8603 8605
= 8598 1
+ 6446 6470
+ 17 8608
+ 17 8609
* 8252 17
* 8254 112
= 1 8612
= 8612 1
* 8261 17
+ 51 8266
* 8616 112
= 8617 1
* 8260 17
+ 2665 8619
* 8266 112
+ 2632 8621
= 8622 1
+ 17 8619
+ 112 8621
= 8625 113
= 8621 1
* 8259 17
+ 2665 8628
* 8265 112
+ 2632 8630
= 8631 1
+ 17 8628
+ 112 8630
= 8634 113
= 8630 1
+ 6456 6483
+ 6458 7112
= 8638 1
+ 6446 6483
* 112 375
+ 8641 7112
+ 8641 1
= 8642 8643
refl 8640
law 8645
subst 8644 6483 6470 7117 8646
+ 1 7112
= 8638 8648
refl 8637
law 8650
subst 8649 6456 6446 6464 8651
subst 8639 8640 8608 8647 8652
* 8265 1
+ 6435 6434
= 8654 8655
* 8302 1
+ 6434 59
= 8657 8658
all 8659
spec 80 234 2283
spec 8660 375 8661
spec 8656 17 8662
subst 8636 8637 8608 8653 8663
refl 8633
law 8665
subst 8635 8628 8608 8664 8666
+ 1 8630
= 8631 8668
refl 8629
law 8670
subst 8669 2665 17 2675 8671
subst 8632 8633 8609 8667 8672
* 8266 1
+ 55 8654
= 8674 8675
* 8317 1
+ 55 59
= 8677 8678
all 8679
spec 80 51 2283
spec 8680 8259 8681
spec 8676 17 8682
subst 8627 8629 8609 8673 8683
refl 8624
law 8685
subst 8626 8619 8609 8684 8686
+ 1 8621
= 8622 8688
refl 8620
law 8690
subst 8689 2665 17 2675 8691
subst 8623 8624 8610 8687 8692
* 8616 1
+ 55 8674
= 8694 8695
spec 8680 8260 8681
spec 8696 17 8697
subst 8618 8620 8610 8693 8698
= 8612 6485
refl 8611
law 8701
subst 8700 8252 8261 8390 8702
subst 8614 8615 8610 8699 8703
subst 8613 8611 8610 8704 8702
+ 17 6470
+ 17 6446
+ 8706 8707
* 112 337
+ 112 8709
+ 112 8641
+ 8710 8711
= 8712 1
+ 6470 8707
+ 17 8714
+ 8709 8711
+ 112 8716
= 8717 113
= 8716 1
+ 6470 6446
+ 17 8720
+ 8709 8641
+ 112 8722
= 8723 113
+ 8709 1
+ 1 8709
= 8725 8726
spec 15 6470 2283
spec 8727 6446 8728
refl 8721
law 8730
subst 8724 8720 8608 8729 8731
+ 8709 113
+ 112 8725
= 8733 8734
* 127 298
+ 8736 8
+ 8736 1
+ 5 8738
= 8737 8739
all 8740
spec 34 6470 2283
spec 8741 17 8742
spec 8735 6446 8743
subst 8719 8721 8609 8732 8744
refl 8715
law 8746
subst 8718 8714 8609 8745 8747
+ 8710 1
= 8749 8734
+ 127 5
+ 8751 1
+ 127 8
= 8752 8753
all 8754
spec 23 17 2283
spec 8755 6470 8756
spec 8750 8707 8757
subst 8713 8715 8610 8748 8758
+ 8706 8594
+ 8710 8597
= 8761 8749
= 8597 1
* 8392 17
* 8275 112
= 8765 1
+ 2665 6456
+ 2632 6458
= 8768 1
+ 17 6456
+ 112 6458
= 8771 113
refl 8770
law 8773
subst 8772 6456 6446 6464 8774
+ 1 6458
= 8768 8776
refl 8767
law 8778
subst 8777 2665 17 2675 8779
subst 8769 8770 8707 8775 8780
* 8275 1
+ 55 6435
= 8782 8783
spec 8680 234 8681
spec 8784 17 8785
subst 8766 8767 8707 8781 8786
= 8597 6485
refl 8594
law 8789
subst 8788 296 8392 8441 8790
subst 8763 8764 8707 8787 8791
refl 8760
law 8793
subst 8762 8594 8707 8792 8794
+ 1 8597
= 8598 8796
= 8596 1
* 8275 17
* 8346 112
= 8800 1
+ 2665 6483
+ 2632 7112
= 8803 1
+ 17 6483
+ 112 7112
= 8806 113
refl 8805
law 8808
subst 8807 6483 6470 7117 8809
= 8803 8648
refl 8802
law 8812
subst 8811 2665 17 2675 8813
subst 8804 8805 8706 8810 8814
* 8346 1
+ 55 6434
= 8816 8817
spec 8680 375 8681
spec 8818 17 8819
subst 8801 8802 8706 8815 8820
= 8596 6485
refl 8593
law 8823
subst 8822 376 8275 8383 8824
subst 8798 8799 8706 8821 8825
refl 8595
law 8827
subst 8797 8593 8706 8826 8828
subst 8607 8760 8708 8795 8829
subst 8607 8708 8610 8759 8830
subst 8607 8610 8611 8705 8831
subst 8600 8251 337 8606 8832
* 338 1
+ 8834 8590
= 8835 8598
= 1 8586
+ 375 296
= 8838 337
imp 2389 1102
imp 2433 6281
imp 8841 89
imp 8842 89
imp 2397 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 2395 8857
imp 8858 89
imp 8840 8859
imp 8860 89
+ 337 376
= 8862 298
imp 7574 3588
imp 1796 8864
imp 6552 8865
imp 8863 8866
imp 6578 8867
+ 298 338
= 8869 327
imp 7702 3676
imp 2204 8871
imp 6629 8872
imp 8870 8873
imp 6603 8874
all 8875
+ 327 299
= 8877 253
imp 7838 3718
imp 1184 8879
imp 1147 8880
imp 8878 8881
imp 6661 8882
all 8883
all 8884
imp 2457 3793
imp 2433 8886
imp 2397 8887
imp 6719 8888
all 8889
all 8890
all 8891
imp 6732 1102
imp 6765 1190
imp 8894 89
imp 8895 89
imp 3952 8896
imp 8897 89
imp 8898 89
imp 6741 8899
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
imp 8910 89
all 8911
imp 8912 89
imp 6739 8913
imp 8914 89
imp 8893 8915
imp 8916 89
imp 2873 1443
imp 2573 8918
imp 2849 8919
imp 8917 8920
all 8921
all 8922
all 8923
all 8924
= 6804 375
imp 8926 89
all 8927
imp 8928 89
imp 8929 1102
= 1104 1148
imp 8931 89
all 8932
imp 8933 89
= 1109 2538
imp 6852 1193
imp 8936 89
imp 8937 89
imp 8935 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8934 8952
imp 8953 89
imp 8930 8954
imp 8955 89
= 1033 1119
imp 2963 1444
imp 8957 8958
imp 8956 8959
all 8960
all 8961
all 8962
all 8963
all 8964
spec 1453 337 2283
spec 8965 375 8966
spec 8925 127 8967
spec 8892 296 8968
spec 8885 17 8969
spec 8876 5 8970
spec 8868 7434 8971
mp 8861 8972 2283
= 8862 1
subst 8602 8251 8260 8387 8385
= 8862 2391
refl 8838
law 8977
subst 8976 296 8392 8441 8978
subst 8974 8396 8260 8411 8979
subst 8974 8260 8251 8975 8980
subst 8974 8251 337 2283 8981
mp 8839 8973 8982
mp 1796 8983 2283
mp 1820 8984 2283
mp 7465 8985 8573
refl 8579
law 8987
subst 8837 8579 17 8986 8988
* 376 1
+ 8596 8990
= 8991 8598
= 1 8589
= 8251 337
imp 5412 5177
imp 5443 5182
imp 8996 89
imp 8997 89
imp 2433 8998
imp 8999 89
imp 9000 89
imp 5419 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 5417 9015
imp 9016 89
imp 8995 9017
imp 9018 89
= 2527 299
imp 9020 89
all 9021
imp 9022 89
imp 9023 1102
= 2385 327
imp 9025 89
all 9026
imp 9027 89
= 7588 1156
imp 7613 1190
imp 9030 89
imp 9031 89
imp 2573 9032
imp 9033 89
imp 9034 89
imp 9029 9035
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
imp 9046 89
all 9047
imp 9048 89
imp 9028 9049
imp 9050 89
imp 9024 9051
imp 9052 89
= 8253 298
* 7575 127
= 9055 112
imp 3224 9056
imp 7519 9057
imp 6552 9058
imp 9054 9059
imp 9053 9060
= 2915 1043
imp 9062 89
all 9063
imp 9064 89
imp 9065 3529
= 2527 253
imp 9067 89
all 9068
imp 9069 89
= 7715 1119
imp 7775 3536
imp 9072 89
imp 9073 89
imp 2963 9074
imp 9075 89
imp 9076 89
imp 9071 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9070 9091
imp 9092 89
imp 9066 9093
imp 9094 89
+ 299 337
= 9096 327
= 1539 127
imp 3251 9098
imp 4718 9099
imp 6629 9100
imp 9097 9101
imp 9095 9102
all 9103
= 3028 1511
imp 9105 89
all 9106
imp 9107 89
imp 9108 3594
= 2915 1035
imp 9110 89
all 9111
imp 9112 89
= 7850 1148
imp 7910 3601
imp 9115 89
imp 9116 89
imp 3074 9117
imp 9118 89
imp 9119 89
imp 9114 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9113 9134
imp 9135 89
imp 9109 9136
imp 9137 89
+ 1043 298
= 9139 253
imp 8478 2784
imp 5344 9141
imp 1147 9142
imp 9140 9143
imp 9138 9144
all 9145
all 9146
= 3801 1476
imp 9148 89
all 9149
imp 9150 89
imp 9151 3683
= 3028 1156
imp 9153 89
all 9154
imp 9155 89
= 7960 1111
imp 8020 3690
imp 9158 89
imp 9159 89
imp 3849 9160
imp 9161 89
imp 9162 89
imp 9157 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9156 9177
imp 9178 89
imp 9152 9179
imp 9180 89
imp 403 3718
imp 5443 9182
imp 2433 9183
imp 5419 9184
imp 9181 9185
all 9186
all 9187
all 9188
= 3906 1157
imp 9190 89
all 9191
imp 9192 89
imp 9193 1102
= 3801 1119
imp 9195 89
all 9196
imp 9197 89
= 8070 2398
imp 3952 8133
imp 9200 89
imp 9201 89
imp 9199 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9198 9216
imp 9217 89
imp 9194 9218
imp 9219 89
imp 7613 1443
imp 2573 9221
imp 9029 9222
imp 9220 9223
all 9224
all 9225
all 9226
all 9227
spec 8965 376 8966
spec 9228 112 9229
spec 9189 234 9230
spec 9147 17 9231
spec 9104 377 9232
spec 9061 1 9233
mp 9019 9234 2283
mp 8994 9235 2283
mp 1796 9236 2283
mp 7492 9237 8541
mp 3675 9238 2283
refl 8582
law 9240
subst 8993 8582 17 9239 9241
subst 8992 17 8582 9242 8828
subst 8836 17 8579 8989 9243
subst 8592 8595 7437 8833 9244
* 1 2681
* 112 234
* 5 9247
* 1 9248
* 234 375
* 112 9250
* 5 9251
* 1 9252
* 5 8641
* 1 9254
* 5 127
* 1 9256
* 127 234
* 5 9258
* 1 9259
* 127 9250
* 5 9261
* 1 9262
* 127 375
* 5 9264
* 1 9265
+ 9263 9266
+ 9260 9267
+ 9257 9268
+ 9255 9269
+ 9253 9270
+ 9249 9271
+ 9246 9272
= 1 8591
+ 9253 9255
+ 9249 9275
+ 9246 9276
+ 9269 9277
* 17 9250
* 5 9279
* 375 337
* 234 9281
* 17 9282
* 5 9283
* 234 337
* 17 9285
* 5 9286
+ 9284 9287
+ 9280 9288
+ 6447 9289
* 5 2691
* 17 9264
* 5 9292
* 127 9281
* 17 9294
* 5 9295
* 127 337
* 17 9297
* 5 9298
+ 9296 9299
+ 9293 9300
+ 9291 9301
+ 9290 9302
= 9303 1
+ 9255 9268
+ 9253 9305
+ 9249 9306
+ 9246 9307
+ 9257 9308
+ 9299 9289
+ 9296 9310
+ 9293 9311
+ 9291 9312
+ 6447 9313
= 9314 1
+ 9257 9307
+ 9246 9316
+ 6447 9312
+ 9291 9318
+ 9291 1
= 9319 9320
= 9318 1
+ 9257 9306
+ 9249 9323
+ 6447 9311
+ 9293 9325
+ 9293 1
= 9326 9327
= 9325 1
+ 9257 9305
+ 9253 9330
+ 6447 9310
+ 9296 9332
+ 9296 1
= 9333 9334
+ 9299 1
+ 6447 9336
+ 6447 1
+ 9299 9338
= 9337 9339
* 17 8641
+ 9341 8
+ 9341 1
+ 5 9343
= 9342 9344
all 9345
spec 34 9257 2283
spec 9346 9255 9347
spec 9340 9268 9348
refl 9331
law 9350
subst 9335 9330 9270 9349 9351
+ 6447 9334
+ 9296 9338
= 9353 9354
spec 9346 9253 9347
spec 9355 9305 9356
subst 9329 9331 9271 9352 9357
refl 9324
law 9359
subst 9328 9323 9271 9358 9360
+ 6447 9327
+ 9293 9338
= 9362 9363
spec 9346 9249 9347
spec 9364 9306 9365
subst 9322 9324 9272 9361 9366
refl 9317
law 9368
subst 9321 9316 9272 9367 9369
+ 6447 9320
+ 9291 9338
= 9371 9372
spec 9346 9246 9347
spec 9373 9307 9374
subst 9315 9317 9273 9370 9375
+ 9268 9277
+ 9257 9377
+ 9289 9302
+ 6447 9379
= 9380 9338
= 9379 1
+ 9255 9267
+ 9253 9383
+ 9249 9384
+ 9246 9385
+ 9260 9386
+ 9299 9288
+ 9296 9388
+ 9293 9389
+ 9291 9390
+ 9280 9391
= 9392 1
+ 9260 9385
+ 9246 9394
+ 9280 9390
+ 9291 9396
= 9397 9320
= 9396 1
+ 9260 9384
+ 9249 9400
+ 9280 9389
+ 9293 9402
= 9403 9327
= 9402 1
+ 9260 9383
+ 9253 9406
+ 9280 9388
+ 9296 9408
= 9409 9334
+ 9280 9336
+ 9280 1
+ 9299 9412
= 9411 9413
* 112 9281
* 17 9415
+ 9416 8
+ 9416 1
+ 5 9418
= 9417 9419
all 9420
spec 34 9260 2283
spec 9421 9255 9422
spec 9414 9267 9423
refl 9407
law 9425
subst 9410 9406 9305 9424 9426
+ 9280 9334
+ 9296 9412
= 9428 9429
spec 9421 9253 9422
spec 9430 9383 9431
subst 9405 9407 9306 9427 9432
refl 9401
law 9434
subst 9404 9400 9306 9433 9435
+ 9280 9327
+ 9293 9412
= 9437 9438
spec 9421 9249 9422
spec 9439 9384 9440
subst 9399 9401 9307 9436 9441
refl 9395
law 9443
subst 9398 9394 9307 9442 9444
+ 9280 9320
+ 9291 9412
= 9446 9447
spec 9421 9246 9422
spec 9448 9385 9449
subst 9393 9395 9308 9445 9450
+ 9267 9277
+ 9260 9452
+ 9288 9302
+ 9280 9454
= 9455 9412
= 9454 1
+ 9255 9266
+ 9253 9458
+ 9249 9459
+ 9246 9460
+ 9263 9461
+ 9299 9287
+ 9296 9463
+ 9293 9464
+ 9291 9465
+ 9284 9466
= 9467 1
+ 9263 9460
+ 9246 9469
+ 9284 9465
+ 9291 9471
= 9472 9320
= 9471 1
+ 9263 9459
+ 9249 9475
+ 9284 9464
+ 9293 9477
= 9478 9327
= 9477 1
+ 9263 9458
+ 9253 9481
+ 9284 9463
+ 9296 9483
= 9484 9334
+ 9284 9336
+ 9284 1
+ 9299 9487
= 9486 9488
* 337 298
* 375 9490
* 112 9491
* 17 9492
+ 9493 8
+ 9493 1
+ 5 9495
= 9494 9496
all 9497
spec 34 9263 2283
spec 9498 9255 9499
spec 9489 9266 9500
refl 9482
law 9502
subst 9485 9481 9383 9501 9503
+ 9284 9334
+ 9296 9487
= 9505 9506
spec 9498 9253 9499
spec 9507 9458 9508
subst 9480 9482 9384 9504 9509
refl 9476
law 9511
subst 9479 9475 9384 9510 9512
+ 9284 9327
+ 9293 9487
= 9514 9515
spec 9498 9249 9499
spec 9516 9459 9517
subst 9474 9476 9385 9513 9518
refl 9470
law 9520
subst 9473 9469 9385 9519 9521
+ 9284 9320
+ 9291 9487
= 9523 9524
spec 9498 9246 9499
spec 9525 9460 9526
subst 9468 9470 9386 9522 9527
+ 9266 9277
+ 9263 9529
+ 9287 9302
+ 9284 9531
= 9532 9487
= 9531 1
+ 9266 9276
+ 9246 9535
+ 9287 9301
+ 9291 9537
= 9538 9320
= 9537 1
+ 9266 9275
+ 9249 9541
+ 9287 9300
+ 9293 9543
= 9544 9327
= 9543 1
+ 9266 9255
+ 9253 9547
+ 9287 9299
+ 9296 9549
= 9550 9334
+ 9287 1
+ 1 9287
= 9552 9553
spec 15 9266 2283
spec 9554 9255 9555
refl 9548
law 9557
subst 9551 9547 9458 9556 9558
+ 9287 9334
+ 9296 9552
= 9560 9561
* 375 298
* 112 9563
* 17 9564
+ 9565 8
+ 9565 1
+ 5 9567
= 9566 9568
all 9569
spec 34 9266 2283
spec 9570 9253 9571
spec 9562 9255 9572
subst 9546 9548 9459 9559 9573
refl 9542
law 9575
subst 9545 9541 9459 9574 9576
+ 9287 9327
+ 9293 9552
= 9578 9579
spec 9570 9249 9571
spec 9580 9275 9581
subst 9540 9542 9460 9577 9582
refl 9536
law 9584
subst 9539 9535 9460 9583 9585
+ 9287 9320
+ 9291 9552
= 9587 9588
spec 9570 9246 9571
spec 9589 9276 9590
subst 9534 9536 9461 9586 9591
refl 9530
law 9593
subst 9533 9529 9461 9592 9594
+ 9288 1
+ 9284 9552
= 9596 9597
+ 9493 5
+ 9599 1
= 9600 9494
all 9601
spec 23 9263 2283
spec 9602 9266 9603
spec 9598 9277 9604
subst 9457 9530 9462 9595 9605
subst 9457 9462 9386 9528 9606
refl 9453
law 9608
subst 9456 9452 9386 9607 9609
+ 9289 1
+ 9280 9596
= 9611 9612
+ 9416 5
+ 9614 1
= 9615 9417
all 9616
spec 23 9260 2283
spec 9617 9267 9618
spec 9613 9277 9619
subst 9382 9453 9387 9610 9620
subst 9382 9387 9308 9451 9621
refl 9378
law 9623
subst 9381 9377 9308 9622 9624
+ 9290 1
+ 6447 9611
= 9626 9627
+ 9341 5
+ 9629 1
= 9630 9342
all 9631
spec 23 9257 2283
spec 9632 9268 9633
spec 9628 9277 9634
subst 9304 9378 9309 9625 9635
subst 9304 9309 9273 9376 9636
+ 9269 8583
+ 9290 8590
= 9639 9626
= 8590 1
+ 9246 9255
* 8392 9642
+ 9291 9299
* 8275 9644
= 9645 1
+ 9249 9253
+ 9642 9647
+ 9293 9296
+ 9644 9649
= 9650 1
+ 9255 9647
+ 9246 9652
+ 9299 9649
+ 9291 9654
= 9655 9320
= 9654 1
+ 9255 9253
+ 9249 9658
+ 9299 9296
+ 9293 9660
= 9661 9327
+ 1 9299
= 9336 9663
spec 15 9255 2283
spec 9664 9253 9665
refl 9659
law 9667
subst 9662 9658 9275 9666 9668
+ 9299 9327
+ 9293 9336
= 9670 9671
* 234 298
* 112 9673
* 17 9674
+ 9675 8
+ 9675 1
+ 5 9677
= 9676 9678
all 9679
spec 34 9255 2283
spec 9680 9249 9681
spec 9672 9253 9682
subst 9657 9659 9276 9669 9683
refl 9653
law 9685
subst 9656 9652 9276 9684 9686
+ 9644 1
+ 9291 9336
= 9688 9689
* 17 9247
+ 9691 5
+ 9692 1
+ 9691 8
= 9693 9694
all 9695
spec 23 9246 2283
spec 9696 9255 9697
spec 9690 9647 9698
subst 9651 9653 9277 9687 9699
* 51 9642
* 234 9642
+ 9701 9702
* 51 9644
* 375 9644
+ 9704 9705
= 9706 1
+ 9642 9702
+ 9644 9705
= 9709 9688
= 9705 1
* 234 9246
* 234 9255
+ 9712 9713
* 375 9291
* 375 9299
+ 9715 9716
= 9717 1
+ 9249 9713
+ 9293 9716
= 9720 9327
= 9716 1
* 234 9254
* 1 9723
* 375 9298
* 5 9725
= 9726 59
= 9725 1
* 234 8641
* 5 9729
* 375 9297
* 17 9731
= 9732 70
= 9731 1
* 9247 375
* 9264 1
* 127 6435
= 9736 9737
* 6481 1
* 234 59
= 9739 9740
all 9741
spec 86 112 2283
spec 9742 234 9743
spec 9738 375 9744
* 234 112
* 9746 375
* 375 127
* 9748 337
= 9749 7101
spec 6462 112 6463
refl 9747
law 9752
subst 9750 9746 9247 9751 9753
= 1 9749
* 9748 1
* 375 3261
= 9756 9757
spec 6499 112 6500
spec 9758 375 9759
subst 9755 9747 9729 9760 9753
subst 9734 9747 9735 9754 9761
subst 9734 9735 9251 9745 9762
refl 9730
law 9764
subst 9733 9729 9251 9763 9765
* 6468 8641
spec 6473 8641 6479
* 6481 8641
* 6483 9297
* 1 9297
= 9770 9771
refl 9769
law 9773
subst 9772 6481 6468 6487 9774
= 1 9770
spec 6494 8641 6501
subst 9776 9769 9723 9777 9774
subst 9728 9769 9767 9775 9778
subst 9728 9767 9730 9768 9779
subst 9728 9730 9252 9766 9780
refl 9724
law 9782
subst 9727 9723 9252 9781 9783
* 1 234
* 9785 9254
* 7121 1
* 5 6435
= 9787 9788
spec 86 1 2283
spec 85 234 9790
spec 9789 9254 9791
* 234 1
* 9793 9254
* 7129 9298
* 1 9298
= 9795 9796
spec 6462 1 6463
refl 9794
law 9799
subst 9797 9793 9785 9798 9800
= 1 9795
* 7129 1
* 375 59
= 9803 9804
spec 6499 1 6500
spec 9805 9254 9806
subst 9802 9794 9713 9807 9800
subst 9722 9794 9786 9801 9808
subst 9722 9786 9724 9792 9809
subst 9722 9724 9253 9784 9810
refl 9719
law 9812
subst 9721 9713 9253 9811 9813
+ 1 9716
= 9717 9815
= 9715 1
* 234 2681
* 1 9818
* 375 2691
* 5 9820
= 9821 59
= 9820 1
* 5 9746
* 17 9748
= 9825 70
refl 9824
law 9827
subst 9826 9746 9247 9751 9828
* 6468 112
spec 6473 112 6479
* 6481 112
* 6483 127
* 1 127
= 9833 9834
refl 9832
law 9836
subst 9835 6481 6468 6487 9837
= 1 9833
spec 6494 112 6501
subst 9839 9832 9818 9840 9837
subst 9823 9832 9830 9838 9841
subst 9823 9830 9824 9831 9842
subst 9823 9824 9248 9829 9843
refl 9819
law 9845
subst 9822 9818 9248 9844 9846
* 9785 2681
spec 9789 2681 9791
* 9793 2681
* 7129 2691
* 1 2691
= 9851 9852
refl 9850
law 9854
subst 9853 9793 9785 9798 9855
= 1 9851
spec 9805 2681 9806
subst 9857 9850 9712 9858 9855
subst 9817 9850 9848 9856 9859
subst 9817 9848 9819 9849 9860
subst 9817 9819 9249 9847 9861
refl 9714
law 9863
subst 9816 9712 9249 9862 9864
subst 9718 9719 9647 9814 9865
* 375 9320
+ 9715 6435
= 9867 9868
* 337 8
+ 6495 6434
= 9870 9871
all 9872
spec 74 234 2283
spec 9873 9246 9874
spec 9869 9255 9875
subst 9711 9714 9647 9866 9876
refl 9708
law 9878
subst 9710 9702 9647 9877 9879
+ 1 9705
= 9706 9881
= 9704 1
* 51 9246
* 51 9255
+ 9884 9885
* 51 9291
* 51 9299
+ 9887 9888
= 9889 1
+ 9246 9885
+ 9291 9888
= 9892 9320
spec 56 9255 2283
refl 9891
law 9895
subst 9893 9885 9255 9894 9896
+ 1 9888
= 9889 9898
spec 56 9246 2283
refl 9886
law 9901
subst 9899 9884 9246 9900 9902
subst 9890 9891 9642 9897 9903
* 51 9320
+ 9887 55
= 9905 9906
* 51 8
+ 238 55
= 9908 9909
all 9910
spec 74 51 2283
spec 9911 9246 9912
spec 9907 9255 9913
subst 9883 9886 9642 9904 9914
refl 9703
law 9916
subst 9882 9701 9642 9915 9917
subst 9707 9708 9648 9880 9918
spec 8784 9642 8785
subst 9646 9703 9648 9919 9920
subst 9646 9648 9277 9700 9921
* 8392 8582
* 8275 8589
= 9924 8782
= 8589 1
* 1 7121
+ 64 9927
* 9928 112
* 5 7123
+ 6451 9930
* 9931 127
= 9932 1
* 64 112
* 9927 112
+ 9934 9935
* 6451 127
* 9930 127
+ 9937 9938
= 9939 1
+ 9246 9935
+ 9291 9938
= 9942 9320
= 9938 1
* 7121 112
* 1 9945
* 7123 127
* 5 9947
= 9948 59
= 9947 1
* 5 6458
* 337 127
* 17 9952
= 9953 70
spec 7115 112 7116
refl 9951
law 9956
subst 9954 6458 8641 9955 9957
spec 7126 112 7127
subst 9950 9951 9254 9958 9959
refl 9946
law 9961
subst 9949 9945 9254 9960 9962
* 9930 1
* 5 7124
= 9964 9965
spec 85 7121 9790
spec 9966 112 9967
subst 9944 9946 9255 9963 9968
refl 9941
law 9970
subst 9943 9935 9255 9969 9971
+ 1 9938
= 9939 9973
* 6451 1
* 5 70
= 9975 9976
spec 85 5 9790
spec 9977 112 9978
refl 9936
law 9980
subst 9974 9934 9246 9979 9981
subst 9940 9941 9642 9972 9982
* 9931 1
+ 9975 9964
= 9984 9985
+ 6453 5
* 9987 1
+ 6517 59
= 9988 9989
all 9990
spec 80 64 2283
spec 9991 9927 9992
spec 9986 112 9993
subst 9933 9936 9642 9983 9994
= 8589 9834
= 8588 1
+ 5 7121
* 9998 1
+ 17 7123
* 10000 5
= 10001 1
+ 59 9787
* 7123 5
+ 69 10004
= 10005 1
+ 64 9787
+ 6451 10004
+ 6451 1
= 10008 10009
= 10004 1
* 5 6461
* 5 337
* 17 10013
= 10014 1
* 64 375
spec 9977 375 9978
* 69 337
= 10018 7101
refl 2783
law 10020
subst 10019 59 64 3521 10021
= 1 10018
spec 6477 1 6478
spec 84 375 10024
subst 10023 2783 10012 10025 10021
subst 10015 2783 10016 10022 10026
subst 10015 10016 9927 10017 10027
* 17 6495
= 10029 70
spec 7115 1 7116
refl 9788
law 10032
subst 10030 6435 6461 10031 10033
spec 7126 1 7127
subst 10011 9788 10012 10034 10035
subst 10011 10012 9927 10028 10036
refl 10007
law 10038
subst 10010 9787 9927 10037 10039
+ 1 10004
= 10005 10041
refl 10003
law 10043
subst 10042 59 64 3521 10044
subst 10006 10007 9928 10040 10045
* 10000 1
+ 70 7124
= 10047 10048
* 135 1
+ 478 59
= 10050 10051
all 10052
spec 80 5 2283
spec 10053 7121 10054
spec 10049 1 10055
subst 10002 10003 9928 10046 10056
= 8588 64
= 7437 1
* 8275 5
* 8346 17
= 10061 1
+ 238 7129
+ 2665 7131
= 10064 1
+ 5 7129
+ 17 7131
= 10067 25
refl 10066
law 10069
subst 10068 7129 7121 7134 10070
+ 1 7131
= 10064 10072
spec 56 5 2283
refl 10063
law 10075
subst 10073 238 5 10074 10076
subst 10065 10066 9998 10071 10077
spec 8818 5 8819
subst 10062 10063 9998 10078 10079
= 7437 2716
refl 377
law 10082
subst 10081 376 8275 8383 10083
subst 10059 10060 9998 10080 10084
refl 8581
law 10086
subst 10058 377 9998 10085 10087
subst 9997 9999 9928 10057 10088
subst 9996 8581 9928 10089 9241
subst 9926 9929 9642 9995 10090
refl 9923
law 10092
subst 9925 8582 9642 10091 10093
* 1 8589
= 8590 10095
refl 8583
law 10097
subst 10096 296 8392 8441 10098
subst 9641 9923 9643 10094 10099
subst 9641 9643 9277 9922 10100
refl 9638
law 10102
subst 9640 8583 9277 10101 10103
+ 1 8590
= 8591 10105
= 8587 1
+ 9257 9260
* 8275 10108
+ 6447 9280
* 8346 10110
= 10111 1
+ 10108 9267
+ 10110 1
+ 6447 9412
= 10114 10115
spec 9632 9260 9633
spec 10116 9267 10117
* 51 10108
* 375 10108
+ 10119 10120
* 51 10110
* 337 10110
+ 10122 10123
= 10124 1
+ 10108 10120
+ 10110 10123
= 10127 10114
= 10123 1
+ 9266 9263
spec 9554 9263 9555
* 375 9257
* 375 9260
+ 10132 10133
* 337 6447
* 337 9280
+ 10135 10136
= 10137 1
+ 9266 10133
+ 9287 10136
= 10140 9552
= 10136 1
* 375 9259
* 1 10143
* 337 9279
* 5 10145
= 10146 59
= 10145 1
* 375 9258
* 5 10149
* 337 9250
* 17 10151
= 10152 70
= 10151 1
* 375 234
* 127 10155
* 337 375
* 234 10157
= 10158 9793
spec 7115 234 7116
refl 10156
law 10161
subst 10159 10155 9250 10160 10162
* 9264 234
* 9285 1
* 234 6434
= 10165 10166
all 9805
spec 86 127 2283
spec 10168 375 10169
spec 10167 234 10170
* 9748 234
* 337 234
* 10173 375
= 10174 6461
spec 7115 127 7116
refl 10172
law 10177
subst 10175 9748 9264 10176 10178
= 1 10174
* 10173 1
* 337 9793
= 10181 10182
spec 7146 127 7147
spec 10183 234 10184
subst 10180 10172 10149 10185 10178
subst 10154 10172 10164 10179 10186
subst 10154 10164 10156 10171 10187
subst 10154 10156 9261 10163 10188
refl 10150
law 10190
subst 10153 10149 9261 10189 10191
* 7121 9258
spec 7126 9258 7127
* 7129 9258
* 7131 9250
* 1 9250
= 10196 10197
refl 10195
law 10199
subst 10198 7129 7121 7134 10200
= 1 10196
spec 7141 9258 7148
subst 10202 10195 10143 10203 10200
subst 10148 10195 10193 10201 10204
subst 10148 10193 10150 10194 10205
subst 10148 10150 9262 10192 10206
refl 10144
law 10208
subst 10147 10143 9262 10207 10209
* 6461 9259
* 10013 1
* 5 6434
= 10212 10213
spec 85 375 9790
spec 10214 9259 10215
* 6435 9259
* 6495 9279
* 1 9279
= 10218 10219
refl 10217
law 10221
subst 10220 6435 6461 10031 10222
= 1 10218
spec 7146 1 7147
spec 6498 9259 10225
subst 10224 10217 10133 10226 10222
subst 10142 10217 10211 10223 10227
subst 10142 10211 10144 10216 10228
subst 10142 10144 9263 10210 10229
refl 10139
law 10231
subst 10141 10133 9263 10230 10232
+ 1 10136
= 10137 10234
= 10135 1
* 375 9256
* 1 10237
* 337 6446
* 5 10239
= 10240 59
= 10239 1
* 5 9748
* 17 10173
= 10244 70
refl 10243
law 10246
subst 10245 9748 9264 10176 10247
* 7121 127
spec 7126 127 7127
* 7129 127
* 7131 234
= 10252 9785
refl 10251
law 10254
subst 10253 7129 7121 7134 10255
= 1 10252
spec 7141 127 7148
subst 10257 10251 10237 10258 10255
subst 10242 10251 10249 10256 10259
subst 10242 10249 10243 10250 10260
subst 10242 10243 9265 10248 10261
refl 10238
law 10263
subst 10241 10237 9265 10262 10264
* 6461 9256
spec 10214 9256 10215
* 6435 9256
* 6495 6446
* 1 6446
= 10269 10270
refl 10268
law 10272
subst 10271 6435 6461 10031 10273
= 1 10269
spec 6498 9256 10225
subst 10275 10268 10132 10276 10273
subst 10236 10268 10266 10274 10277
subst 10236 10266 10238 10267 10278
subst 10236 10238 9266 10265 10279
refl 10134
law 10281
subst 10235 10132 9266 10280 10282
subst 10138 10139 10130 10233 10283
* 337 9338
+ 10135 6434
= 10285 10286
* 298 8
* 298 1
+ 7142 10289
= 10288 10290
all 10291
spec 74 375 2283
spec 10292 9257 10293
spec 10287 9260 10294
subst 10129 10134 10130 10284 10295
subst 10129 10130 9267 10131 10296
refl 10126
law 10298
subst 10128 10120 9267 10297 10299
+ 1 10123
= 10124 10301
= 10122 1
* 51 9257
* 51 9260
+ 10304 10305
* 51 6447
* 51 9280
+ 10307 10308
= 10309 1
+ 9257 10305
+ 6447 10308
= 10312 9338
spec 56 9260 2283
refl 10311
law 10315
subst 10313 10305 9260 10314 10316
+ 1 10308
= 10309 10318
spec 56 9257 2283
refl 10306
law 10321
subst 10319 10304 9257 10320 10322
subst 10310 10311 10108 10317 10323
* 51 9338
+ 10307 55
= 10325 10326
spec 9911 9257 9912
spec 10327 9260 10328
subst 10303 10306 10108 10324 10329
refl 10121
law 10331
subst 10302 10119 10108 10330 10332
subst 10125 10126 10113 10300 10333
spec 8818 10108 8819
subst 10112 10121 10113 10334 10335
subst 10112 10113 9269 10118 10336
* 8275 8579
* 8346 8586
= 10339 8816
= 8586 1
* 1 6468
+ 64 10342
* 10343 127
+ 6451 7097
* 10345 234
= 10346 1
* 64 127
* 10342 127
+ 10348 10349
* 7097 234
+ 6516 10351
= 10352 1
+ 9257 10349
+ 6447 10351
= 10355 9338
= 10351 1
* 6468 127
* 1 10358
* 6470 234
* 5 10360
= 10361 59
= 10360 1
* 234 127
* 5 10364
* 17 10155
= 10366 70
spec 6462 127 6463
refl 10365
law 10369
subst 10367 10364 9258 10368 10370
spec 6473 127 6479
subst 10363 10365 9259 10371 10372
refl 10359
law 10374
subst 10362 10358 9259 10373 10375
* 7097 1
* 5 6471
= 10377 10378
spec 85 6468 9790
spec 10379 127 10380
subst 10357 10359 9260 10376 10381
refl 10354
law 10383
subst 10356 10349 9260 10382 10384
+ 1 10351
= 10352 10386
spec 9977 127 9978
refl 10350
law 10389
subst 10387 10348 9257 10388 10390
subst 10353 10354 10108 10385 10391
* 10345 1
+ 9975 10377
= 10393 10394
spec 9991 10342 9992
spec 10395 127 10396
subst 10347 10350 10108 10392 10397
= 8586 9785
= 8585 1
+ 1 9785
* 5 10401
* 17 9998
= 10403 1
* 5 9785
+ 59 10405
* 17 7121
+ 69 10407
= 10408 1
+ 64 10405
+ 6451 10407
= 10411 10009
= 10407 1
* 64 234
spec 9977 234 9978
= 6439 6461
refl 1539
law 10417
subst 10416 59 64 3521 10418
= 1 6439
spec 84 234 10024
subst 10420 1539 10405 10421 10418
subst 10413 1539 10414 10419 10422
subst 10413 10414 10342 10415 10423
refl 10410
law 10425
subst 10412 10405 10342 10424 10426
+ 1 10407
= 10408 10428
refl 10406
law 10430
subst 10429 59 64 3521 10431
subst 10409 10410 10343 10427 10432
* 112 8
+ 148 478
= 10434 10435
all 10436
spec 74 5 2283
spec 10437 1 10438
spec 72 9785 10439
subst 10404 10406 10343 10433 10440
= 8585 70
= 377 1
* 8392 1
= 10060 1
+ 55 9793
= 10063 1
+ 1 9793
= 10066 8
refl 10448
law 10450
subst 10449 9793 9785 9798 10451
+ 1 7129
= 10063 10453
spec 56 1 2283
refl 10446
law 10456
subst 10454 55 1 10455 10457
subst 10447 10448 10401 10452 10458
spec 8784 1 8785
subst 10445 10446 10401 10459 10460
= 377 64
refl 7434
law 10463
subst 10462 296 8392 8441 10464
subst 10443 10444 10401 10461 10465
refl 8578
law 10467
subst 10442 7434 10401 10466 10468
subst 10400 10402 10343 10441 10469
subst 10399 8578 10343 10470 8988
subst 10341 10344 10108 10398 10471
refl 10338
law 10473
subst 10340 8579 10108 10472 10474
* 1 8586
= 8587 10476
refl 8580
law 10478
subst 10477 376 8275 8383 10479
subst 10107 10338 10109 10475 10480
subst 10107 10109 9269 10337 10481
refl 8584
law 10483
subst 10106 8580 9269 10482 10484
subst 8592 9638 9278 10104 10485
subst 8592 9278 9273 9637 10486
subst 9274 8584 9273 10487 10484
* 5 9250
* 1 10489
+ 10490 9927
+ 10342 10491
+ 64 10492
+ 112 127
* 10493 10494
* 17 9281
* 5 10496
+ 10497 9930
+ 7097 10498
+ 6451 10499
+ 127 234
* 10500 10501
= 10502 1
+ 9246 9257
+ 10504 9307
+ 9291 6447
+ 10506 9312
= 10507 1
+ 10506 1
= 10509 9372
spec 9696 9257 9697
spec 10510 9307 10511
subst 10508 9317 9273 9370 10512
* 64 10494
* 10492 10494
+ 10514 10515
* 6451 10501
* 10499 10501
+ 10517 10518
= 10519 1
+ 10504 10515
+ 10506 10518
= 10522 10509
= 10518 1
+ 9249 9260
+ 10525 9384
+ 9293 9280
+ 10527 9389
= 10528 1
+ 10527 1
= 10530 9438
* 112 9285
* 17 10532
+ 10533 5
+ 10534 1
+ 10533 8
= 10535 10536
all 10537
spec 23 9249 2283
spec 10538 9260 10539
spec 10531 9384 10540
subst 10529 9401 9307 9436 10541
* 10342 10494
* 10491 10494
+ 10543 10544
* 7097 10501
* 10498 10501
+ 10546 10547
= 10548 1
+ 10525 10544
+ 10527 10547
= 10551 10530
= 10547 1
+ 9253 9263
+ 10554 9458
+ 9296 9284
+ 10556 9463
= 10557 1
+ 10556 1
= 10559 9506
* 234 9490
* 112 10561
* 17 10562
+ 10563 5
+ 10564 1
+ 10563 8
= 10565 10566
all 10567
spec 23 9253 2283
spec 10568 9263 10569
spec 10560 9458 10570
subst 10558 9482 9384 9504 10571
* 10490 10494
* 9927 10494
+ 10573 10574
* 10497 10501
* 9930 10501
+ 10576 10577
= 10578 1
+ 10554 10574
+ 10556 10577
= 10581 10559
= 10577 1
* 9927 127
+ 9935 10584
* 9930 234
+ 9938 10586
= 10587 1
+ 9255 10584
+ 9299 10586
= 10590 9336
= 10586 1
* 1 10249
* 7123 234
* 5 10594
= 10595 59
= 10594 1
subst 10597 10243 9265 10248 10250
refl 10593
law 10599
subst 10596 10249 9265 10598 10600
spec 9966 127 9967
subst 10592 10593 9266 10601 10602
refl 10589
law 10604
subst 10591 10584 9266 10603 10605
+ 1 10586
= 10587 10607
refl 10585
law 10609
subst 10608 9935 9255 9969 10610
subst 10588 10589 9458 10606 10611
* 9930 128
+ 9938 9964
= 10613 10614
* 112 298
* 17 10616
* 10617 8
* 10617 5
* 10617 1
+ 10619 10620
= 10618 10621
all 10622
spec 74 9927 2283
spec 10623 112 10624
spec 10615 127 10625
subst 10583 10585 9458 10612 10626
refl 10580
law 10628
subst 10582 10574 9458 10627 10629
+ 1 10577
= 10578 10631
= 10576 1
* 10490 112
* 10490 127
+ 10634 10635
* 10497 127
* 10497 234
+ 10637 10638
= 10639 1
+ 9253 10635
+ 9296 10638
= 10642 9334
= 10638 1
* 10489 127
* 1 10645
* 10496 234
* 5 10647
= 10648 59
= 10647 1
* 9250 127
* 5 10651
* 9281 234
* 17 10653
= 10654 70
= 10653 1
* 234 9264
* 375 9285
= 10658 1
* 9258 375
* 9250 1
* 234 6435
= 10661 10662
spec 10168 234 10169
spec 10663 375 10664
* 10364 375
* 10155 337
= 10667 7101
refl 10666
law 10669
subst 10668 10364 9258 10368 10670
= 1 10667
* 10155 1
* 375 9793
= 10673 10674
spec 6499 127 6500
spec 10675 375 10676
subst 10672 10666 10657 10677 10670
subst 10659 10666 10660 10671 10678
subst 10659 10660 9261 10665 10679
* 234 9748
* 375 10173
= 10682 6435
refl 10681
law 10684
subst 10683 9748 9264 10176 10685
* 9281 1
* 375 6434
= 10687 10688
spec 6499 375 6500
spec 10689 127 10690
subst 10656 10681 10657 10686 10691
subst 10656 10657 9261 10680 10692
refl 10652
law 10694
subst 10655 10651 9261 10693 10695
* 10496 1
* 17 10687
= 10697 10698
spec 6477 9250 6478
spec 10699 127 10700
subst 10650 10652 9262 10696 10701
refl 10646
law 10703
subst 10649 10645 9262 10702 10704
* 10497 1
* 5 10697
= 10706 10707
spec 85 10489 9790
spec 10708 127 10709
subst 10644 10646 9263 10705 10710
refl 10641
law 10712
subst 10643 10635 9263 10711 10713
+ 1 10638
= 10639 10715
= 10637 1
* 10489 112
* 1 10718
* 10496 127
* 5 10720
= 10721 59
= 10720 1
* 9250 112
* 5 10724
* 9281 127
* 17 10726
= 10727 70
= 10726 1
* 234 6458
* 375 9952
= 10731 6435
refl 10730
law 10733
subst 10732 6458 8641 9955 10734
spec 10689 112 10690
subst 10729 10730 9729 10735 10736
subst 10729 9729 9251 9763 10737
refl 10725
law 10739
subst 10728 10724 9251 10738 10740
spec 10699 112 10700
subst 10723 10725 9252 10741 10742
refl 10719
law 10744
subst 10722 10718 9252 10743 10745
spec 10708 112 10709
subst 10717 10719 9253 10746 10747
refl 10636
law 10749
subst 10716 10634 9253 10748 10750
subst 10640 10641 10554 10714 10751
* 10497 128
+ 10637 10706
= 10753 10754
* 112 9490
* 17 10756
* 10757 8
* 10757 5
* 10757 1
+ 10759 10760
= 10758 10761
all 10762
spec 74 10490 2283
spec 10763 112 10764
spec 10755 127 10765
subst 10633 10636 10554 10752 10766
refl 10575
law 10768
subst 10632 10573 10554 10767 10769
subst 10579 10580 10555 10630 10770
* 10498 1
+ 10706 9964
= 10772 10773
+ 10757 5
* 10775 1
+ 10760 59
= 10776 10777
all 10778
spec 80 10490 2283
spec 10779 9927 10780
spec 10774 10494 10781
subst 10553 10575 10555 10771 10782
subst 10553 10555 9384 10572 10783
refl 10550
law 10785
subst 10552 10544 9384 10784 10786
+ 1 10547
= 10548 10788
= 10546 1
* 10342 112
+ 10791 10349
* 7097 127
+ 10793 10351
= 10794 1
+ 9249 10349
+ 9293 10351
= 10797 9327
refl 10796
law 10799
subst 10798 10349 9260 10382 10800
= 10794 10386
= 10793 1
* 1 9830
* 6470 127
* 5 10805
= 10806 59
= 10805 1
subst 10808 9824 9248 9829 9831
refl 10804
law 10810
subst 10807 9830 9248 10809 10811
spec 10379 112 10380
subst 10803 10804 9249 10812 10813
refl 10792
law 10815
subst 10802 10791 9249 10814 10816
subst 10795 10796 10525 10801 10817
* 7097 128
+ 10793 10377
= 10819 10820
* 17 8709
* 10822 8
* 10822 5
* 10822 1
+ 10824 10825
= 10823 10826
all 10827
spec 74 10342 2283
spec 10828 112 10829
spec 10821 127 10830
subst 10790 10792 10525 10818 10831
refl 10545
law 10833
subst 10789 10543 10525 10832 10834
subst 10549 10550 10526 10787 10835
* 10499 1
+ 10377 10772
= 10837 10838
+ 10822 5
* 10840 1
+ 10825 59
= 10841 10842
all 10843
spec 80 10342 2283
spec 10844 10491 10845
spec 10839 10494 10846
subst 10524 10545 10526 10836 10847
subst 10524 10526 9307 10542 10848
refl 10521
law 10850
subst 10523 10515 9307 10849 10851
+ 1 10518
= 10519 10853
= 10517 1
+ 9934 10348
+ 9937 6516
= 10857 1
+ 9246 10348
+ 9291 6516
= 10860 9320
refl 10859
law 10862
subst 10861 10348 9257 10388 10863
+ 1 6516
= 10857 10865
refl 10856
law 10867
subst 10866 9934 9246 9979 10868
subst 10858 10859 10504 10864 10869
* 6451 128
+ 9937 9975
= 10871 10872
* 6453 8
* 6453 5
+ 10875 6517
= 10874 10876
all 10877
spec 74 64 2283
spec 10878 112 10879
spec 10873 127 10880
subst 10855 10856 10504 10870 10881
refl 10516
law 10883
subst 10854 10514 10504 10882 10884
subst 10520 10521 10505 10852 10885
* 10500 1
+ 9975 10837
= 10887 10888
spec 9991 10492 9992
spec 10889 10494 10890
subst 10503 10516 10505 10886 10891
subst 10503 10505 9273 10513 10892
* 10493 233
* 10500 1686
= 10895 10887
+ 1 234
= 2150 10897
spec 15 127 2283
spec 10898 112 10899
refl 10894
law 10901
subst 10896 233 10494 10900 10902
* 1 1686
= 8576 10904
= 8575 1
* 9998 10401
* 10000 9998
= 10908 1
+ 10343 10491
+ 10345 1
+ 7097 1
+ 6451 10912
= 10911 10913
+ 9987 1
+ 6453 8
= 10915 10916
all 10917
spec 23 64 2283
spec 10918 10342 10919
spec 10914 10491 10920
* 7121 10401
+ 10402 10922
* 7123 9998
+ 10403 10924
= 10925 1
+ 10343 10922
+ 10345 10924
= 10928 10911
= 10924 1
+ 9927 10490
+ 9930 1
+ 1 9930
= 10932 10933
spec 15 9927 2283
spec 10934 10490 10935
* 7121 9785
+ 9787 10937
* 7123 7121
+ 10004 10939
= 10940 1
+ 9927 10937
+ 9930 10939
= 10943 10932
= 10939 1
* 5 10197
* 5 9281
* 17 10947
= 10948 1
* 64 9250
spec 9977 9250 9978
* 59 9250
* 69 9281
* 1 9281
= 10953 10954
refl 10952
law 10956
subst 10955 59 64 3521 10957
= 1 10953
spec 84 9250 10024
subst 10959 10952 10946 10960 10957
subst 10949 10952 10950 10958 10961
subst 10949 10950 10490 10951 10962
* 375 9785
* 5 10964
* 337 7121
* 17 10966
= 10967 70
= 10966 1
* 1 10155
* 5 10157
= 10971 59
refl 10970
law 10973
subst 10972 10155 9250 10160 10974
* 6461 234
spec 10214 234 10215
* 6435 234
* 6495 375
= 10979 6461
refl 10978
law 10981
subst 10980 6435 6461 10031 10982
= 1 10979
spec 6498 234 10225
subst 10984 10978 10964 10985 10982
subst 10969 10978 10976 10983 10986
subst 10969 10976 10970 10977 10987
subst 10969 10970 10197 10975 10988
refl 10965
law 10990
subst 10968 10964 10197 10989 10991
spec 7126 9785 7127
subst 10945 10965 10946 10992 10993
subst 10945 10946 10490 10963 10994
refl 10942
law 10996
subst 10944 10937 10490 10995 10997
+ 1 10939
= 10940 10999
refl 10938
law 11001
subst 11000 9787 9927 10037 11002
subst 10941 10942 10931 10998 11003
* 7123 8
+ 10004 7124
= 11005 11006
* 10616 8
* 10616 5
* 10616 1
+ 11009 11010
= 11008 11011
all 11012
spec 74 7121 2283
spec 11013 1 11014
spec 11007 9785 11015
subst 10930 10938 10931 11004 11016
subst 10930 10931 10491 10936 11017
refl 10927
law 11019
subst 10929 10922 10491 11018 11020
+ 1 10924
= 10925 11022
refl 10923
law 11024
subst 11023 10402 10343 10441 11025
subst 10926 10927 10910 11021 11026
spec 10049 10401 10055
subst 10909 10923 10910 11027 11028
subst 10909 10910 10493 10921 11029
* 9998 7434
* 10000 377
= 11032 10047
refl 11031
law 11034
subst 11033 7434 10401 10466 11035
* 1 377
= 8575 11037
refl 7435
law 11039
subst 11038 377 9998 10085 11040
subst 10906 11031 10907 11036 11041
subst 10906 10907 10493 11030 11042
refl 7436
law 11044
subst 10905 7435 10493 11043 11045
subst 8577 10894 10495 10903 11046
subst 8577 10495 9273 10893 11047
subst 8577 9273 8584 10488 11048
subst 8577 8584 7437 9245 11049
mp 7438 8574 11050
mp 7433 2283 11051
intro 11052
gen 11053
mp 6386 6387 11054
intro 11055
dne 11056
mp 7401 2283 11057
intro 11058
gen 11059
mp 6386 6387 11060
intro 11061
dne 11062
mp 7367 2283 11063
intro 11064
gen 11065
mp 6386 6387 11066
intro 11067
dne 11068
intro 11069
intro 11070
intro 11071
gen 11072
gen 11073
gen 11074
gen 11075
gen 11076
mp 1724 7342 11077
intro 11078
mp 1211 2283 2283
intro 11080
intro 11081
mp 1213 2283 11082
intro 11083
dne 11084
spec 1106 112 2283
mp 1034 11086 2283
intro 11087
mp 1108 11085 11088
= 3527 112
= 6444 127
* 3175 337
= 11092 234
* 10364 298
= 11094 375
* 10155 327
= 11096 1
= 1 337
= 2527 1122
imp 11099 89
all 11100
imp 11101 89
+ 1127 327
= 17 11103
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
imp 11102 11108
imp 11109 89
imp 11110 89
imp 1118 11111
imp 11112 89
imp 11113 89
imp 252 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
all 11120
imp 11121 89
= 2915 2408
imp 11123 89
all 11124
imp 11125 89
+ 2413 253
= 17 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 11134 89
imp 2405 11135
imp 11136 89
imp 11137 89
imp 252 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
= 374 2408
imp 11147 89
all 11148
imp 11149 89
+ 2413 112
= 17 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
imp 11158 89
imp 2405 11159
imp 11160 89
imp 11161 89
imp 252 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
= 337 1
imp 11170 11171
imp 11146 11172
= 374 2548
imp 11174 89
all 11175
imp 11176 89
+ 2553 112
= 17 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
imp 11185 89
imp 2545 11186
imp 11187 89
imp 11188 89
imp 252 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 104
imp 2987 11198
all 11199
spec 1441 253 2283
spec 11200 375 11201
spec 11173 17 11202
mp 11122 11203 2283
mp 1147 11204 2283
refl 375
law 11206
subst 11098 375 17 11205 11207
* 9785 327
= 11209 112
= 1 375
= 2385 1159
imp 11212 89
all 11213
imp 11214 89
+ 1164 298
= 17 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11215 11221
imp 11222 89
imp 11223 89
imp 1155 11224
imp 11225 89
imp 11226 89
imp 252 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
= 374 1122
imp 11236 89
all 11237
imp 11238 89
+ 1127 112
= 17 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11239 11245
imp 11246 89
imp 11247 89
imp 1118 11248
imp 11249 89
imp 11250 89
imp 252 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
= 375 1
imp 11259 11260
imp 11122 11261
imp 11170 104
imp 2873 11263
all 11264
spec 1441 327 2283
spec 11265 234 11266
spec 11262 5 11267
mp 11235 11268 2283
mp 1184 11269 2283
refl 234
law 11271
subst 11211 234 5 11270 11272
* 70 327
= 11274 112
= 1097 1513
imp 11276 89
all 11277
imp 11278 89
+ 1518 337
= 17 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11279 11285
imp 11286 89
imp 11287 89
imp 1510 11288
imp 11289 89
imp 11290 89
imp 252 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
= 2385 1478
imp 11300 89
all 11301
imp 11302 89
+ 1483 298
= 17 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11303 11309
imp 11310 89
imp 11311 89
imp 1475 11312
imp 11313 89
imp 11314 89
imp 252 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 8478 3174
imp 11323 11324
= 374 1159
imp 11326 89
all 11327
imp 11328 89
+ 1164 112
= 17 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11329 11335
imp 11336 89
imp 11337 89
imp 1155 11338
imp 11339 89
imp 11340 89
imp 252 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 104
imp 1184 11350
all 11351
spec 1441 337 2283
spec 11352 127 11353
spec 11325 1 11354
mp 11299 11355 2283
imp 734 292
all 11357
all 11358
* 373 5
s 11360
= 336 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 127
= 17 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
imp 11374 89
imp 11359 11375
imp 11376 89
imp 11377 89
imp 252 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
+ 327 337
= 1109 11387
+ 1 127
+ 1 298
= 11389 11390
= 127 298
imp 11391 11392
= 10897 13
= 234 5
imp 11394 11395
all 11396
spec 46 112 2283
spec 11397 337 11398
spec 11393 327 11399
+ 253 127
= 11401 1
+ 253 298
= 1 11403
refl 11387
law 11405
subst 11404 11387 253 2283 11406
subst 11402 253 11387 11407 2283
mp 11388 11400 11408
subst 11386 112 337 11409 2283
mp 3251 11356 11410
subst 3508 127 1 11411 3510
subst 11275 1 127 11412 2283
subst 11210 5 234 11273 11413
subst 11097 17 375 11208 11414
intro 11415
mp 1186 2283 2283
intro 11417
intro 11418
mp 1188 2283 11419
intro 11420
dne 11421
mp 1186 11416 11422
intro 11423
mp 403 2283 2283
intro 11425
intro 11426
mp 1188 2283 11427
intro 11428
dne 11429
mp 403 11424 11430
intro 11431
mp 1189 2283 2283
intro 11433
intro 11434
mp 1191 2283 11435
intro 11436
dne 11437
mp 1189 11432 11438
intro 11439
mp 1184 2283 2283
intro 11441
intro 11442
mp 1191 2283 11443
intro 11444
dne 11445
mp 1184 11440 11446
intro 11447
mp 1192 2283 2283
intro 11449
intro 11450
mp 1194 2283 11451
intro 11452
dne 11453
mp 1192 11448 11454
intro 11455
mp 1147 2283 2283
intro 11457
intro 11458
mp 1194 2283 11459
intro 11460
dne 11461
mp 1147 11456 11462
intro 11463
mp 1195 2283 2283
intro 11465
intro 11466
mp 1197 2283 11467
intro 11468
dne 11469
mp 1195 11464 11470
intro 11471
mp 1110 2283 2283
intro 11473
intro 11474
mp 1197 2283 11475
intro 11476
dne 11477
mp 1110 11472 11478
intro 11479
mp 1198 11480 2283
mp 11095 2283 11481
intro 11482
gen 11483
mp 1200 2283 11484
intro 11485
dne 11486
mp 11093 2283 11487
intro 11488
gen 11489
mp 1203 2283 11490
intro 11491
dne 11492
mp 11091 2283 11493
intro 11494
gen 11495
mp 1206 2283 11496
intro 11497
dne 11498
mp 11090 2283 11499
intro 11500
gen 11501
mp 1209 11089 11502
intro 11503
dne 11504
intro 11505
intro 11506
intro 11507
intro 11508
intro 11509
gen 11510
gen 11511
gen 11512
gen 11513
gen 11514
gen 11515
gen 11516
mp 1454 11079 11517
intro 11518
= 336 7251
imp 11520 89
all 11521
imp 11522 89
+ 7256 127
= 17 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11523 11529
imp 11530 89
imp 11531 89
imp 7249 11532
imp 11533 89
imp 11534 89
imp 252 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 7276 104
imp 11543 11544
all 11545
all 11546
imp 1441 11547
all 11548
imp 1341 104
imp 1282 11550
all 11551
all 11552
ind 1441
spec 1343 5 2283
mp 1282 11555 2283
subst 3225 51 1 7237 11556
intro 11557
intro 11558
gen 11559
gen 11560
mp 11553 11554 11561
= 17 527
imp 11563 89
imp 403 11564
imp 11565 89
imp 11566 89
all 11567
= 169 299
imp 11569 89
all 11570
imp 11571 89
imp 11572 292
all 11573
all 11574
* 4375 5
s 11576
= 374 11577
imp 11578 89
all 11579
imp 11580 89
* 1 11577
+ 11582 112
= 17 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11581 11588
imp 11589 89
imp 11590 89
imp 11575 11591
imp 11592 89
imp 11593 89
imp 252 11594
imp 11595 89
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
= 5 789
imp 11603 89
imp 2766 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11602 11609
spec 1412 17 2283
spec 11610 5 11611
mp 11543 11612 2283
= 17 789
imp 11614 89
imp 2766 11615
imp 11616 89
imp 11617 89
all 11618
= 336 11577
imp 11620 89
all 11621
imp 11622 89
+ 11582 127
= 17 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11623 11629
imp 11630 89
imp 11631 89
imp 11575 11632
imp 11633 89
imp 11634 89
imp 252 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
= 169 1043
imp 11644 89
all 11645
imp 11646 89
imp 11647 292
all 11648
all 11649
* 4743 5
s 11651
= 374 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 112
= 17 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
imp 11665 89
imp 11650 11666
imp 11667 89
imp 11668 89
imp 252 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
= 5 7434
imp 11678 89
imp 3675 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 11677 11684
spec 1412 112 2283
spec 11685 5 11686
mp 11643 11687 2283
= 8594 1
mp 11614 2283 2283
intro 11690
intro 11691
mp 11616 2283 11692
intro 11693
dne 11694
subst 3501 17 789 11695 3503
= 8594 7434
imp 3675 3225
imp 326 11698
imp 3224 104
imp 1820 11700
all 11701
spec 11702 5 2283
spec 11699 1 11703
= 112 786
imp 11705 89
imp 365 11706
mp 365 2283 2283
intro 11708
intro 11709
mp 11707 2283 11710
intro 11711
dne 11712
mp 365 11704 11713
mp 2766 2283 2283
intro 11715
intro 11716
mp 11616 2283 11717
intro 11718
dne 11719
mp 2766 11714 11720
refl 786
law 11722
subst 11697 5 1 11721 11723
subst 11689 789 17 11696 11724
mp 11705 2283 2283
intro 11726
intro 11727
mp 11707 2283 11728
intro 11729
dne 11730
subst 6443 786 17 11725 11731
mp 5094 2283 11732
intro 11733
gen 11734
mp 11619 11688 11735
intro 11736
dne 11737
mp 37 2283 11738
intro 11739
gen 11740
mp 11568 11613 11741
intro 11742
dne 11743
intro 11744
intro 11745
gen 11746
gen 11747
intro 11748
gen 11749
mp 11549 11562 11750
mp 1442 11519 11751
intro 11752
imp 11568 89
= 112 789
imp 11755 89
imp 2766 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
s 8594
= 7 11762
imp 11763 89
all 11764
imp 11765 89
* 1 11762
+ 11767 5
= 112 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11766 11773
imp 11774 89
imp 11775 89
all 11776
= 234 265
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 263 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
all 11787
spec 559 5 2283
spec 11788 1 11789
spec 557 112 11790
= 127 7434
imp 11792 89
imp 3675 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
spec 11796 1 2283
= 127 245
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 243 11804
imp 11805 89
= 375 265
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 263 11811
imp 11812 89
= 375 284
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 282 11818
imp 11819 89
imp 11813 11820
imp 369 11821
all 11822
all 11823
= 169 378
imp 11825 89
all 11826
imp 11827 89
+ 383 17
= 127 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11828 11834
imp 11835 89
imp 11836 89
imp 11824 11837
imp 11838 89
imp 11839 89
imp 11806 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
spec 2764 17 2283
s 2665
= 237 11847
imp 11848 89
all 11849
imp 11850 89
* 1 11847
+ 11852 51
= 112 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11851 11858
imp 11859 89
* 276 127
s 11861
= 275 11862
imp 11863 89
all 11864
imp 11865 89
* 1 11862
+ 11867 273
= 234 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11866 11873
imp 11874 89
imp 962 11875
imp 1372 11876
all 11877
all 11878
imp 11879 11776
imp 11880 89
imp 11881 89
imp 11860 11882
imp 11883 89
spec 11843 5 2283
mp 11860 2283 2283
= 7 607
imp 11887 89
all 11888
imp 11889 89
* 1 607
+ 11891 5
= 375 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11890 11897
imp 11898 89
+ 11361 1
* 4038 234
s 11901
= 11900 11902
imp 11903 89
all 11904
imp 11905 89
* 1 11902
+ 11907 11360
= 375 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11906 11913
imp 11914 89
imp 11899 11915
imp 4889 11916
* 276 375
s 11918
= 275 11919
imp 11920 89
all 11921
imp 11922 89
* 1 11919
+ 11924 273
= 337 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11923 11930
imp 11931 89
imp 749 11932
imp 11647 11933
all 11934
spec 11935 5 2283
spec 11917 1 11936
= 2391 338
imp 11938 89
all 11939
imp 11940 89
= 2843 5
imp 11942 89
all 11943
imp 11944 89
= 374 5
imp 11946 89
all 11947
imp 11948 89
imp 11945 11949
imp 4856 11950
imp 108 5102
imp 4273 11952
all 11953
spec 125 6 2283
spec 11954 375 11955
spec 11951 376 11956
mp 1372 11957 2283
spec 102 375 2283
mp 11941 11958 11959
mp 7246 11937 11960
mp 962 11961 2283
intro 11962
intro 11963
gen 11964
gen 11965
mp 11879 2283 11966
mp 11775 11967 2283
intro 11968
mp 11881 11886 11969
intro 11970
mp 11884 11885 11971
intro 11972
mp 11845 11846 11973
intro 11974
mp 2766 2283 11975
+ 1377 1
* 1643 17
s 11978
= 11977 11979
imp 11980 89
all 11981
imp 11982 89
* 1 11979
+ 11984 1376
= 112 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11983 11990
imp 11991 89
= 336 11979
imp 11993 89
all 11994
imp 11995 89
+ 11984 127
= 112 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11996 12002
imp 12003 89
* 4375 112
s 12005
= 297 12006
imp 12007 89
all 12008
imp 12009 89
* 1 12006
+ 12011 234
= 127 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12010 12017
imp 12018 89
= 7 12006
imp 12020 89
all 12021
imp 12022 89
+ 12011 5
= 127 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 12023 12029
imp 12030 89
imp 12031 6443
imp 12019 12032
* 4743 127
s 12034
= 169 12035
imp 12036 89
all 12037
imp 12038 89
* 1 12035
+ 12040 17
= 234 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12039 12046
imp 12047 89
= 7 12035
imp 12049 89
all 12050
imp 12051 89
+ 12040 5
= 234 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12052 12058
imp 12059 89
imp 12060 104
imp 12048 12061
all 12062
= 169 607
imp 12064 89
all 12065
imp 12066 89
+ 11891 17
= 375 12068
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
imp 12067 12073
imp 12074 89
imp 11899 104
imp 12075 12076
all 12077
all 12078
= 337 685
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 683 12084
imp 12085 89
= 337 835
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 834 12091
imp 12092 89
imp 12093 104
imp 12086 12094
all 12095
all 12096
all 12097
spec 848 17 2283
spec 12098 5 12099
spec 12079 335 12100
spec 12063 112 12101
spec 12033 789 12102
mp 12004 12103 2283
= 297 296
imp 12105 89
all 12106
imp 12107 89
= 2144 376
imp 12109 89
all 12110
imp 12111 89
s 8597
= 7 12113
imp 12114 89
all 12115
imp 12116 89
* 1 12113
+ 12118 5
= 127 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12117 12124
imp 12125 89
+ 378 1
= 12127 12006
imp 12128 89
all 12129
imp 12130 89
+ 12011 377
= 127 12132
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
imp 12131 12137
imp 12138 89
imp 12126 12139
imp 12112 12140
imp 7246 11876
all 12142
spec 12143 127 2283
spec 12141 1 12144
spec 92 335 2283
mp 12108 12145 12146
mp 11775 12147 2283
mp 11992 12104 12148
mp 11755 11976 12149
intro 12150
mp 11758 11799 12151
intro 12152
mp 11798 2283 12153
intro 12154
gen 12155
mp 11777 11791 12156
intro 12157
dne 12158
intro 12159
mp 1356 2283 2283
intro 12161
intro 12162
mp 1358 2283 12163
intro 12164
dne 12165
mp 1356 12160 12166
intro 12167
mp 994 2283 2283
intro 12169
intro 12170
mp 1358 2283 12171
intro 12172
dne 12173
mp 994 12168 12174
intro 12175
mp 1359 2283 2283
intro 12177
intro 12178
mp 1361 2283 12179
intro 12180
dne 12181
mp 1359 12176 12182
intro 12183
mp 252 2283 2283
intro 12185
intro 12186
mp 1361 2283 12187
intro 12188
dne 12189
mp 252 12184 12190
intro 12191
mp 1362 12192 2283
mp 11761 2283 12193
intro 12194
gen 12195
mp 1364 2283 12196
intro 12197
dne 12198
mp 11754 2283 12199
intro 12200
gen 12201
mp 1367 2283 12202
intro 12203
dne 12204
intro 12205
gen 12206
gen 12207
mp 1413 11753 12208
intro 12209
= 5 51
= 17 51
= 336 11847
imp 12213 89
all 12214
imp 12215 89
+ 11852 127
= 112 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12216 12222
imp 12223 89
= 7 11847
imp 12225 89
all 12226
imp 12227 89
+ 11852 5
= 112 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
imp 12236 2670
imp 12224 12237
s 2632
= 169 12239
imp 12240 89
all 12241
imp 12242 89
* 1 12239
+ 12244 17
= 127 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12243 12250
imp 12251 89
= 7 12239
imp 12253 89
all 12254
imp 12255 89
+ 12244 5
= 127 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12256 12262
imp 12263 89
imp 12264 104
imp 12252 12265
all 12266
= 375 685
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 683 12272
imp 12273 89
= 375 835
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 834 12279
imp 12280 89
imp 12281 104
imp 12274 12282
all 12283
all 12284
all 12285
spec 848 5 2283
spec 12286 1 12287
spec 846 0 12288
spec 12267 17 12289
spec 12238 51 12290
mp 1329 12291 2283
mp 252 12292 2283
intro 12293
mp 1329 2283 2283
intro 12295
intro 12296
mp 1331 2283 12297
intro 12298
dne 12299
mp 1329 12294 12300
intro 12301
mp 443 2283 2283
intro 12303
intro 12304
mp 1331 2283 12305
intro 12306
dne 12307
mp 443 12302 12308
intro 12309
mp 1332 2283 2283
intro 12311
intro 12312
mp 1334 2283 12313
intro 12314
dne 12315
mp 1332 12310 12316
intro 12317
mp 1334 2283 12187
intro 12319
dne 12320
mp 252 12318 12321
intro 12322
mp 1335 12323 2283
mp 12212 2283 12324
intro 12325
gen 12326
mp 1337 2283 12327
intro 12328
dne 12329
mp 12211 2283 12330
intro 12331
gen 12332
mp 1340 2283 12333
intro 12334
dne 12335
intro 12336
gen 12337
mp 1344 12210 12338
intro 12339
imp 204 89
spec 780 1 2283
spec 779 5 12342
mp 12341 12343 2283
mp 186 2283 12344
intro 12345
dne 12346
intro 12347
gen 12348
gen 12349
mp 1317 12340 12350
intro 12351
imp 440 1231
= 2 17
imp 12354 89
all 12355
imp 12356 89
= 1233 234
imp 326 1291
imp 12359 89
imp 12360 89
imp 12358 12361
imp 12362 89
imp 12363 89
all 12364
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
imp 12357 12375
imp 12376 89
imp 12353 12377
imp 12378 89
* 55 51
= 12380 1
+ 0 5
= 12382 5
+ 0 17
= 12384 17
= 12380 5
= 374 0
imp 12387 89
all 12388
imp 12389 89
imp 12390 1231
= 2 112
imp 12392 89
all 12393
imp 12394 89
= 1233 375
imp 1070 1291
imp 12397 89
imp 12398 89
imp 12396 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12395 12413
imp 12414 89
imp 12391 12415
imp 12416 89
imp 12386 12417
imp 1402 12418
imp 455 12419
imp 1437 12420
imp 12385 12421
= 1233 112
= 336 0
imp 12424 89
all 12425
imp 12426 89
imp 12427 1231
= 2 127
imp 12429 89
all 12430
imp 12431 89
= 1233 337
imp 1796 1291
imp 12434 89
imp 12435 89
imp 12433 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 12432 12450
imp 12451 89
imp 12428 12452
imp 12453 89
imp 1284 12454
imp 403 12455
imp 1282 12456
imp 6161 12457
imp 12423 12458
all 12459
+ 0 127
= 12461 127
= 297 0
imp 12463 89
all 12464
imp 12465 89
imp 12466 1231
= 1233 298
imp 1503 1291
imp 12469 89
imp 12470 89
imp 12468 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 3483 12485
imp 12486 89
imp 12467 12487
imp 12488 89
imp 1284 12489
imp 2766 12490
imp 1282 12491
imp 1258 12492
imp 12462 12493
all 12494
all 12495
= 2144 0
imp 12497 89
all 12498
imp 12499 89
imp 12500 1231
= 2 375
imp 12502 89
all 12503
imp 12504 89
= 1233 327
imp 2180 1291
imp 12507 89
imp 12508 89
imp 12506 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12505 12523
imp 12524 89
imp 12501 12525
imp 12526 89
imp 1284 12527
imp 403 12528
imp 1282 12529
imp 326 12530
imp 12358 12531
all 12532
all 12533
all 12534
= 1097 0
imp 12536 89
all 12537
imp 12538 89
imp 12539 1102
= 2 337
imp 12541 89
all 12542
imp 12543 89
= 1233 253
imp 1282 1190
imp 12546 89
imp 12547 89
imp 1147 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12544 12565
imp 12566 89
imp 12540 12567
imp 12568 89
imp 1096 12569
imp 403 12570
imp 1282 12571
imp 1070 12572
imp 12396 12573
all 12574
all 12575
all 12576
all 12577
spec 6352 0 6353
spec 12578 51 12579
spec 12535 5 12580
spec 12496 1 12581
spec 12460 51 12582
spec 12422 1 12583
spec 3 5 2283
mp 12383 12584 12585
mp 987 12586 2283
mp 455 12587 2283
mp 987 12588 2283
* 238 51
= 12590 1
= 12590 52
refl 12380
law 12593
subst 12592 55 1 10455 12594
subst 12591 52 1 6369 12595
mp 12381 12589 12596
mp 12379 2283 12597
intro 12598
gen 12599
mp 1030 6089 12600
intro 12601
dne 12602
gen 12603
mp 1313 12352 12604
intro 12605
spec 181 375 2283
= 2391 5
imp 12608 89
all 12609
imp 12610 89
= 2385 5
imp 12612 89
all 12613
imp 12614 89
imp 12611 12615
imp 2389 12616
= 2527 17
imp 12618 89
all 12619
imp 12620 89
= 2527 5
imp 12622 89
all 12623
imp 12624 89
imp 108 12625
imp 12621 12626
all 12627
spec 125 376 2283
spec 12628 234 12629
spec 12617 375 12630
mp 1101 12631 2283
mp 1108 12632 11088
mp 6272 12607 12633
intro 12634
dne 12635
intro 12636
mp 1103 2283 12637
imp 3224 5179
imp 12639 89
imp 12640 89
imp 2204 12641
imp 12642 89
imp 12643 89
imp 2180 12644
imp 12645 89
imp 12646 89
imp 3716 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
spec 1208 112 2283
imp 3676 89
imp 3675 12660
imp 12661 89
imp 12662 89
imp 1538 12663
imp 12664 89
imp 12665 89
imp 3651 12666
imp 12667 89
imp 12668 89
imp 3627 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
spec 12656 17 2283
imp 3588 89
imp 2766 12679
imp 12680 89
imp 12681 89
imp 1070 12682
imp 12683 89
imp 12684 89
imp 3586 12685
imp 12686 89
imp 12687 89
imp 3562 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
spec 12675 5 2283
spec 12691 1 2283
mp 1034 2283 2283
mp 1070 2283 2283
mp 1096 11425 2283
intro 12698
mp 1617 3440 12699
intro 12700
mp 1734 12697 12701
intro 12702
mp 1737 12696 12703
intro 12704
mp 1740 12695 12705
intro 12706
mp 12693 12694 12707
intro 12708
mp 12677 12678 12709
intro 12710
mp 12658 12659 12711
intro 12712
intro 12713
mp 1211 12638 12714
intro 12715
intro 12716
intro 12717
intro 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
gen 12724
gen 12725
gen 12726
gen 12727
mp 1226 12606 12728
intro 12729
imp 1368 89
all 12731
imp 12732 89
imp 1031 12733
all 12734
imp 1341 89
all 12736
imp 12737 89
ind 1031
spec 12736 51 2283
mp 455 12740 2283
intro 12741
mp 12738 12739 12742
imp 7276 89
all 12744
imp 12745 89
spec 12744 58 2283
* 296 112
s 12748
+ 12749 1
= 12750 7251
imp 12751 89
all 12752
imp 12753 89
+ 7256 12748
= 17 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12754 12760
imp 12761 89
imp 12762 89
imp 7249 12763
imp 12764 89
imp 12765 89
imp 252 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 1402 12774
spec 1027 5 2283
spec 12775 1 12776
mp 987 12777 2283
mp 1025 12747 12778
intro 12779
mp 12746 2283 12780
intro 12781
gen 12782
mp 1030 2283 12783
intro 12784
dne 12785
intro 12786
gen 12787
mp 12735 12743 12788
mp 1032 12730 12789
intro 12790
* 296 127
s 12792
+ 12793 1
= 12794 7251
imp 12795 89
all 12796
imp 12797 89
+ 7256 12792
= 17 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 89
imp 7249 12807
imp 12808 89
imp 12809 89
imp 252 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
* 376 234
s 12819
+ 12820 1
= 12821 11577
imp 12822 89
all 12823
imp 12824 89
+ 11582 12819
= 17 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12825 12831
imp 12832 89
imp 12833 89
imp 11575 12834
imp 12835 89
imp 12836 89
imp 252 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
= 7 604
imp 12846 89
all 12847
imp 12848 89
* 1 604
+ 12850 5
= 375 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12849 12856
imp 12857 89
imp 12858 272
imp 11572 12859
all 12860
all 12861
imp 12862 89
imp 12833 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 749 272
imp 11647 12871
all 12872
all 12873
imp 12874 89
imp 11665 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
* 373 17
= 327 908
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 906 12889
imp 12890 89
imp 12891 272
imp 900 12892
all 12893
all 12894
imp 12895 89
imp 896 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
all 12904
all 12905
spec 931 5 2283
spec 12906 1 12907
spec 929 373 12908
spec 12883 12884 12909
* 338 375
s 12911
+ 12912 1
= 12913 11652
imp 12914 89
all 12915
imp 12916 89
+ 11657 12911
= 17 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12917 12923
imp 12924 89
imp 12925 89
imp 11650 12926
imp 12927 89
imp 12928 89
imp 252 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
* 299 337
s 12938
+ 12939 1
= 12940 4999
imp 12941 89
all 12942
imp 12943 89
+ 5004 12938
= 17 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12944 12950
imp 12951 89
imp 12952 89
imp 4997 12953
imp 12954 89
imp 12955 89
imp 252 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
= 112 245
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
imp 243 12969
imp 12970 89
= 234 284
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 282 12976
imp 12977 89
imp 11784 12978
imp 11647 12979
all 12980
all 12981
= 112 12918
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12917 12987
imp 12988 89
imp 12989 89
imp 12982 12990
imp 12991 89
imp 12992 89
imp 12971 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
spec 12962 5 2283
spec 12996 1 2283
= 237 12239
imp 13001 89
all 13002
imp 13003 89
+ 12244 51
= 127 13005
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 13004 13010
imp 13011 89
= 456 376
imp 13013 89
all 13014
imp 13015 89
= 456 338
imp 13017 89
all 13018
imp 13019 89
s 2642
= 7 13021
imp 13022 89
all 13023
imp 13024 89
* 1 13021
+ 13026 5
= 234 13027
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 13025 13032
imp 13033 89
imp 13034 12236
imp 13020 13035
spec 12861 0 2283
spec 13036 51 13037
spec 460 234 2283
mp 13016 13038 13039
mp 13012 13040 2283
mp 252 2283 13041
= 5 337
imp 13043 89
* 276 234
s 13045
= 275 13046
imp 13047 89
all 13048
imp 13049 89
* 1 13046
+ 13051 273
= 375 13052
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 13050 13057
imp 13058 89
= 4980 299
imp 13060 89
all 13061
imp 13062 89
= 4039 1043
imp 13064 89
all 13065
imp 13066 89
* 4038 375
s 13068
= 7 13069
imp 13070 89
all 13071
imp 13072 89
* 1 13069
+ 13074 5
= 337 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13073 13080
imp 13081 89
* 4038 127
s 13083
= 7 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 5
= 234 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
imp 13082 13097
imp 13067 13098
imp 915 12858
imp 4994 13100
all 13101
spec 13102 6 2283
spec 13099 58 13103
= 4039 6
imp 13105 89
all 13106
imp 13107 89
imp 11949 13108
spec 175 6 2283
spec 13109 337 13110
mp 369 13111 2283
mp 13063 13104 13112
= 374 327
imp 13114 89
all 13115
imp 13116 89
* 373 375
s 13118
= 7 13119
imp 13120 89
all 13121
imp 13122 89
* 1 13119
+ 13124 5
= 337 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13123 13130
imp 13131 89
= 11900 13069
imp 13133 89
all 13134
imp 13135 89
+ 13074 11360
= 337 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
imp 13132 13144
imp 13117 13145
* 276 337
s 13147
= 275 13148
imp 13149 89
all 13150
imp 13151 89
* 1 13148
+ 13153 273
= 298 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13152 13159
imp 13160 89
imp 915 13161
imp 257 13162
all 13163
spec 13164 5 2283
spec 13146 1 13165
mp 369 13166 2283
all 13102
imp 1917 948
all 13169
all 13170
= 374 1043
imp 13172 89
all 13173
imp 13174 89
imp 842 13132
imp 13175 13176
imp 13171 13177
* 168 327
s 13179
= 7 13180
imp 13181 89
all 13182
imp 13183 89
* 1 13180
+ 13185 5
= 253 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13184 13191
imp 13192 89
imp 13193 915
imp 1583 13194
all 13195
all 13196
imp 12858 915
imp 4994 13198
imp 13197 13199
all 13200
* 168 253
s 13202
= 7 13203
imp 13204 89
all 13205
imp 13206 89
* 1 13203
+ 13208 5
= 1035 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13207 13214
imp 13215 89
imp 13216 947
imp 734 13217
all 13218
all 13219
imp 749 947
imp 955 13221
imp 13220 13222
all 13223
all 13224
* 168 1035
s 13226
= 7 13227
imp 13228 89
all 13229
imp 13230 89
* 1 13227
+ 13232 5
= 1156 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13231 13238
imp 13239 89
= 253 742
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 740 13245
imp 13246 89
imp 13240 13247
imp 734 13248
all 13249
all 13250
= 298 861
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 859 13256
imp 13257 89
imp 13258 13193
imp 955 13259
imp 13251 13260
all 13261
all 13262
all 13263
* 168 1156
s 13265
= 7 13266
imp 13267 89
all 13268
imp 13269 89
* 1 13266
+ 13271 5
= 1119 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13270 13277
imp 13278 89
imp 13279 749
imp 734 13280
all 13281
all 13282
imp 962 13216
imp 955 13284
imp 13283 13285
all 13286
all 13287
all 13288
all 13289
= 1148 940
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 938 13295
imp 13296 89
imp 13297 749
imp 734 13298
all 13299
all 13300
= 1156 742
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 740 13306
imp 13307 89
imp 962 13308
imp 955 13309
imp 13301 13310
all 13311
all 13312
all 13313
all 13314
all 13315
spec 971 234 2283
spec 13316 127 13317
spec 13290 112 13318
spec 13264 17 13319
spec 13225 338 13320
spec 13201 5 13321
spec 13178 1 13322
mp 13168 13323 2283
mp 11572 13324 2283
mp 272 13325 2283
mp 12858 13167 13326
mp 13059 13113 13327
intro 13328
= 25 298
imp 13330 89
all 13331
imp 13332 89
imp 3225 89
imp 13334 11949
imp 121 13335
spec 210 5 2283
spec 13336 337 13337
= 374 6
imp 13339 89
all 13340
imp 13341 89
imp 13342 121
spec 492 5 2283
spec 13343 337 13344
mp 11572 13345 2283
mp 13333 13338 13346
mp 13044 13347 2283
mp 369 13329 13348
mp 291 2283 13349
intro 13350
* 6 17
s 13352
+ 13353 1
s 6
* 13355 127
s 13356
= 13354 13357
imp 13358 89
all 13359
imp 13360 89
* 1 13357
+ 13362 13352
= 234 13363
imp 13364 89
all 13365
imp 13366 89
imp 13367 89
imp 13361 13368
imp 13369 89
subst 2780 5 337 2283 3153
+ 1045 1
* 1921 127
s 13373
= 13372 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 1044
= 234 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
= 7 7440
imp 13388 89
all 13389
imp 13390 89
* 1 7440
+ 13392 5
= 127 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13391 13398
imp 13399 89
= 1097 7440
imp 13401 89
all 13402
imp 13403 89
+ 13392 337
= 127 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13404 13410
imp 13411 89
= 2385 7467
imp 13413 89
all 13414
imp 13415 89
* 1 7467
+ 13417 298
= 234 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
imp 13416 13423
imp 13424 89
= 7 7467
imp 13426 89
all 13427
imp 13428 89
+ 13417 5
= 234 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13429 13435
imp 13436 89
imp 13437 11171
imp 13425 13438
= 169 7494
imp 13440 89
all 13441
imp 13442 89
* 1 7494
+ 13444 17
= 375 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 13443 13450
imp 13451 89
= 7 7494
imp 13453 89
all 13454
imp 13455 89
+ 13444 5
= 375 13457
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13456 13462
imp 13463 89
imp 13464 104
imp 13452 13465
all 13466
= 169 13119
imp 13468 89
all 13469
imp 13470 89
+ 13124 17
= 337 13472
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
imp 13471 13477
imp 13478 89
imp 13132 104
imp 13479 13480
all 13481
all 13482
= 298 685
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 683 13488
imp 13489 89
= 298 835
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 834 13495
imp 13496 89
imp 13497 104
imp 13490 13498
all 13499
all 13500
all 13501
spec 848 112 2283
spec 13502 17 13503
spec 13483 337 13504
spec 13467 375 13505
spec 13439 1 13506
* 299 234
s 13508
= 1097 13509
imp 13510 89
all 13511
imp 13512 89
* 1 13509
+ 13514 337
= 375 13515
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 13513 13520
imp 13521 89
= 2385 299
imp 13523 89
all 13524
imp 13525 89
= 2527 1043
imp 13527 89
all 13528
imp 13529 89
* 1043 375
s 13531
= 7 13532
imp 13533 89
all 13534
imp 13535 89
* 1 13532
+ 13537 5
= 337 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13536 13543
imp 13544 89
imp 13545 13437
imp 13530 13546
spec 13102 337 2283
spec 13547 375 13548
spec 92 338 2283
mp 13526 13549 13550
mp 13522 13551 2283
mp 13412 13507 13552
= 169 648
imp 13554 89
all 13555
imp 13556 89
* 1 648
+ 13558 17
= 234 13559
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13557 13564
imp 13565 89
subst 13566 5 337 2283 2283
mp 13400 13553 13567
subst 13387 375 1 13568 2283
subst 13370 337 5 13371 13569
mp 291 2283 13570
intro 13571
mp 13044 13351 13572
intro 13573
dne 13574
intro 13575
intro 13576
gen 13577
gen 13578
mp 11575 2283 13579
mp 12833 13580 2283
intro 13581
mp 12836 13042 13582
intro 13583
mp 12839 13000 13584
intro 13585
mp 12998 12999 13586
intro 13587
intro 13588
mp 12862 2283 2283
intro 13590
intro 13591
mp 12864 2283 13592
intro 13593
dne 13594
mp 12862 13589 13595
intro 13596
mp 12833 2283 2283
intro 13598
intro 13599
mp 12864 2283 13600
intro 13601
dne 13602
mp 12833 13597 13603
intro 13604
mp 12865 13605 2283
mp 12964 2283 13606
intro 13607
gen 13608
mp 12867 2283 13609
intro 13610
dne 13611
mp 12937 2283 13612
intro 13613
gen 13614
mp 12870 12910 13615
intro 13616
dne 13617
intro 13618
mp 896 2283 2283
intro 13620
intro 13621
mp 977 2283 13622
intro 13623
dne 13624
mp 896 13619 13625
intro 13626
mp 975 2283 2283
intro 13628
intro 13629
mp 977 2283 13630
intro 13631
dne 13632
mp 975 13627 13633
intro 13634
mp 978 2283 2283
intro 13636
intro 13637
mp 980 2283 13638
intro 13639
dne 13640
mp 978 13635 13641
intro 13642
mp 980 2283 12187
intro 13644
dne 13645
mp 252 13643 13646
intro 13647
mp 981 13648 2283
mp 12845 2283 13649
intro 13650
gen 13651
mp 983 2283 13652
intro 13653
dne 13654
mp 12818 2283 13655
intro 13656
gen 13657
mp 986 2283 13658
intro 13659
dne 13660
intro 13661
gen 13662
gen 13663
mp 1028 12791 13664
intro 13665
* 373 337
s 13667
= 7 13668
imp 13669 89
all 13670
imp 13671 89
* 1 13668
+ 13673 5
= 298 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 13672 13679
imp 13680 89
imp 13681 89
all 13682
imp 947 89
all 13684
imp 13685 89
= 253 265
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 263 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
all 13696
spec 559 375 2283
spec 13697 234 13698
spec 13686 5 13699
= 169 13668
imp 13701 89
all 13702
imp 13703 89
+ 13673 17
= 298 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13704 13710
imp 13711 89
* 335 298
s 13713
= 7 13714
imp 13715 89
all 13716
imp 13717 89
* 1 13714
+ 13719 5
= 327 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13718 13725
imp 13726 89
* 335 375
s 13728
= 169 13729
imp 13730 89
all 13731
imp 13732 89
* 1 13729
+ 13734 17
= 337 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13733 13740
imp 13741 89
= 7 13729
imp 13743 89
all 13744
imp 13745 89
+ 13734 5
= 337 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
imp 13754 104
imp 13742 13755
* 296 337
s 13757
= 169 13758
imp 13759 89
all 13760
imp 13761 89
* 1 13758
+ 13763 17
= 298 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13762 13769
imp 13770 89
= 7 13758
imp 13772 89
all 13773
imp 13774 89
+ 13763 5
= 298 13776
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13775 13781
imp 13782 89
imp 13783 104
imp 13771 13784
all 13785
* 373 298
s 13787
= 169 13788
imp 13789 89
all 13790
imp 13791 89
* 1 13788
+ 13793 17
= 327 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13792 13799
imp 13800 89
= 7 13788
imp 13802 89
all 13803
imp 13804 89
+ 13793 5
= 327 13806
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13805 13811
imp 13812 89
imp 13813 104
imp 13801 13814
all 13815
all 13816
= 253 685
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 683 13822
imp 13823 89
= 253 835
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 834 13829
imp 13830 89
imp 13831 104
imp 13824 13832
all 13833
all 13834
all 13835
spec 848 234 2283
spec 13836 127 13837
spec 13817 17 13838
spec 13786 1 13839
spec 13756 5 13840
imp 13727 13754
imp 1577 13842
imp 900 13194
all 13844
spec 13845 17 2283
spec 13843 1 13846
mp 1911 13847 2283
mp 13681 13848 2283
mp 11899 13841 13849
mp 12075 13850 2283
subst 13727 1 5 13851 2283
mp 13712 2283 13852
intro 13853
gen 13854
mp 13683 13700 13855
intro 13856
dne 13857
intro 13858
intro 13859
intro 13860
gen 13861
gen 13862
gen 13863
gen 13864
gen 13865
gen 13866
gen 13867
mp 972 13666 13868
intro 13869
imp 587 508
imp 469 13871
all 13872
+ 234 17
+ 13874 1
= 13875 5
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13873 13880
imp 13881 89
imp 13882 89
imp 469 13883
imp 13884 89
imp 13885 89
all 13886
+ 1771 1
= 13888 5
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 511 13893
imp 13894 89
imp 13895 89
imp 469 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
spec 521 113 2283
spec 13901 5 13902
imp 947 272
imp 1372 13904
all 13905
all 13906
imp 13907 89
imp 1425 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 915 868
imp 900 13917
all 13918
all 13919
imp 13920 89
all 13921
imp 5115 508
imp 469 13923
all 13924
= 1104 5
imp 13926 89
all 13927
imp 13928 89
imp 947 868
imp 1372 13930
all 13931
all 13932
imp 13933 89
all 13934
imp 13935 89
imp 13929 13936
imp 13925 13937
imp 469 13938
imp 13193 868
imp 734 13940
all 13941
all 13942
imp 13943 89
all 13944
imp 13945 89
imp 12611 13946
imp 511 13947
imp 469 13948
all 13949
= 1035 742
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 740 13955
imp 13956 89
imp 13957 868
imp 734 13958
all 13959
all 13960
imp 13961 89
all 13962
imp 13963 89
imp 11945 13964
imp 511 13965
imp 469 13966
all 13967
all 13968
spec 881 127 2283
spec 13969 112 13970
spec 13950 17 13971
spec 13939 1 13972
mp 469 13973 2283
mp 13873 13974 2283
= 2150 13874
imp 13976 89
all 13977
imp 13978 89
= 1104 1771
imp 13980 89
all 13981
imp 13982 89
imp 13892 13929
imp 13983 13984
= 2391 17
imp 13986 89
all 13987
imp 13988 89
imp 108 12611
imp 13989 13990
all 13991
spec 125 127 2283
spec 13992 8751 13993
spec 13985 1 13994
= 8751 8751
spec 13977 5 2283
refl 8751
law 13998
mp 13996 13997 13999
intro 14000
mp 13979 13995 14001
mp 13879 14002 2283
mp 2661 13975 14003
imp 13193 272
imp 369 14005
all 14006
all 14007
imp 14008 89
imp 6149 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
= 336 12749
imp 14018 89
all 14019
imp 14020 89
* 1 12749
+ 14022 127
= 5 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 14021 14028
imp 14029 89
= 127 12851
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 12849 14035
imp 14036 89
= 112 12851
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 12849 14042
imp 14043 89
imp 14037 14044
imp 1372 14045
all 14046
all 14047
imp 14048 89
imp 14030 14049
imp 14050 89
imp 14051 89
all 14052
imp 5115 639
imp 469 14054
all 14055
= 8 375
imp 14057 89
all 14058
imp 14059 89
imp 14060 720
imp 469 14061
all 14062
* 376 127
s 14064
= 169 14065
imp 14066 89
all 14067
imp 14068 89
* 1 14065
+ 14070 17
= 5 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14069 14076
imp 14077 89
= 234 742
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
imp 740 14083
imp 14084 89
imp 14085 756
imp 369 14086
all 14087
all 14088
imp 14089 89
imp 14078 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 504 14095
imp 14063 14096
imp 716 14097
imp 504 591
imp 469 14099
all 14100
= 5 12068
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 12067 14106
imp 14107 89
= 375 908
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 906 14113
imp 14114 89
= 112 908
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 906 14120
imp 14121 89
imp 14115 14122
imp 734 14123
all 14124
all 14125
imp 14126 89
imp 14108 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 587 14132
imp 14101 14133
imp 583 14134
all 14135
spec 772 1 2283
spec 771 5 14137
spec 14136 112 14138
spec 14098 17 14139
mp 465 14140 2283
mp 14056 14141 2283
= 13888 17
imp 14143 89
all 14144
imp 14145 89
= 113 1771
imp 14147 89
all 14148
imp 14149 89
= 128 5249
imp 14151 89
all 14152
imp 14153 89
+ 5249 1
= 14155 5
imp 14156 89
all 14157
imp 14158 89
imp 14159 853
imp 14154 14160
spec 2664 13874 2666
spec 14161 5 14162
+ 17 234
= 14164 13874
spec 14148 234 2283
+ 1 112
= 113 14167
spec 15 17 2283
spec 14168 234 14169
mp 14165 14166 14170
intro 14171
mp 14150 14163 14172
mp 14146 14173 2283
mp 117 14142 14174
= 2144 340
imp 14176 89
all 14177
imp 14178 89
+ 345 375
= 17 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 14179 14185
imp 14186 89
imp 13216 272
imp 331 14188
all 14189
all 14190
imp 14191 89
imp 14187 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
spec 14198 1 2283
imp 947 14044
imp 1372 14202
all 14203
all 14204
imp 14205 89
imp 14030 14206
imp 14207 89
spec 14012 17 2283
mp 14030 2283 2283
= 234 13125
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 13123 14215
imp 14216 89
= 127 13125
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 13123 14222
imp 14223 89
imp 14217 14224
imp 4856 14225
= 234 908
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 906 14231
imp 14232 89
imp 14115 14233
imp 331 14234
all 14235
spec 14236 5 2283
spec 14226 1 14237
mp 1372 14238 2283
* 373 327
s 14240
= 7 14241
imp 14242 89
all 14243
imp 14244 89
* 1 14241
+ 14246 5
= 253 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14245 14252
imp 14253 89
imp 14254 14217
imp 4856 14255
imp 13216 14115
imp 331 14257
all 14258
spec 14259 5 2283
spec 14256 1 14260
mp 1372 14261 2283
mp 947 14262 2283
mp 14037 14239 14263
intro 14264
intro 14265
gen 14266
gen 14267
mp 14205 14210 14268
intro 14269
mp 14208 14209 14270
intro 14271
mp 14014 14201 14272
intro 14273
intro 14274
mp 14048 2283 2283
intro 14276
intro 14277
mp 14050 2283 14278
intro 14279
dne 14280
mp 14048 14275 14281
intro 14282
intro 14210
intro 14284
mp 14050 2283 14285
intro 14286
dne 14287
mp 14030 14283 14288
intro 14289
mp 14051 14290 2283
mp 14200 2283 14291
intro 14292
gen 14293
mp 14053 14175 14294
intro 14295
dne 14296
mp 14017 2283 14297
intro 14298
gen 14299
mp 13922 14004 14300
intro 14301
dne 14302
intro 14303
mp 13879 2283 2283
intro 14305
intro 14306
mp 13881 2283 14307
intro 14308
dne 14309
mp 13879 14304 14310
intro 14311
mp 13873 2283 2283
intro 14313
intro 14314
mp 13881 2283 14315
intro 14316
dne 14317
mp 13873 14312 14318
intro 14319
mp 13882 2283 2283
intro 14321
intro 14322
mp 13884 2283 14323
intro 14324
dne 14325
mp 13882 14320 14326
intro 14327
mp 469 2283 2283
intro 14329
intro 14330
mp 13884 2283 14331
intro 14332
dne 14333
mp 469 14328 14334
intro 14335
mp 13885 14336 2283
mp 13916 2283 14337
intro 14338
gen 14339
mp 13887 13903 14340
intro 14341
dne 14342
gen 14343
gen 14344
gen 14345
gen 14346
mp 932 13870 14347
intro 14348
= 169 127
imp 14350 89
all 14351
imp 14352 89
imp 915 14044
imp 14353 14354
all 14355
all 14356
imp 14357 89
all 14358
imp 14359 89
imp 504 14360
all 14361
spec 14361 5 2283
spec 92 5 2283
mp 6098 14363 14364
intro 14365
= 169 335
imp 14367 89
all 14368
imp 14369 89
imp 14370 14354
all 14371
all 14372
imp 14373 89
all 14374
imp 14375 89
imp 646 14376
imp 14361 14377
all 14378
imp 440 869
all 14380
all 14381
imp 14382 89
all 14383
imp 14384 89
imp 12357 14385
ind 14361
= 0 265
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 263 14392
imp 14393 89
imp 12858 14394
imp 440 14395
all 14396
all 14397
spec 14383 0 2283
spec 181 5 2283
imp 97 11949
imp 12390 14401
spec 11954 0 11955
spec 14402 5 14403
mp 440 14404 2283
spec 97 5 2283
mp 12357 14405 14406
mp 6093 14400 14407
intro 14408
dne 14409
intro 14410
intro 14411
gen 14412
gen 14413
mp 14398 14399 14414
intro 14415
intro 14416
mp 14386 14387 14417
mp 504 2283 2283
= 169 296
imp 14420 89
all 14421
imp 14422 89
imp 947 756
imp 14423 14424
all 14425
all 14426
imp 14427 89
all 14428
imp 14429 89
imp 13132 89
all 14431
imp 915 89
all 14433
imp 14434 89
= 327 265
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
imp 263 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
all 14445
spec 559 234 2283
spec 14446 127 14447
spec 14435 5 14448
imp 13193 14122
imp 991 14450
all 14451
all 14452
imp 14453 89
all 14454
imp 14455 89
* 335 234
s 14457
= 169 14458
imp 14459 89
all 14460
imp 14461 89
* 1 14458
+ 14463 17
= 5 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14462 14469
imp 14470 89
imp 14233 14122
imp 900 14472
all 14473
all 14474
imp 14475 89
imp 14471 14476
imp 14477 89
imp 14478 89
all 14479
= 59 375
imp 14481 89
all 14482
imp 14483 89
imp 5115 14484
imp 469 14485
all 14486
* 296 375
s 14488
= 169 14489
imp 14490 89
all 14491
imp 14492 89
* 1 14489
+ 14494 17
= 5 14495
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 14493 14500
imp 14501 89
= 375 940
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 938 14507
imp 14508 89
= 112 940
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 938 14514
imp 14515 89
imp 14509 14516
imp 1372 14517
all 14518
all 14519
imp 14520 89
imp 14502 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 5115 14526
imp 14487 14527
imp 3477 14528
= 456 375
imp 14530 89
all 14531
imp 14532 89
= 59 337
imp 14534 89
all 14535
imp 14536 89
imp 504 14537
imp 469 14538
all 14539
= 5 13705
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 13704 14545
imp 14546 89
= 337 13186
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 13184 14552
imp 14553 89
= 112 13186
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
imp 13184 14559
imp 14560 89
imp 14554 14561
imp 734 14562
all 14563
all 14564
imp 14565 89
imp 14547 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14060 14571
imp 14540 14572
imp 14533 14573
all 14574
= 298 742
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 740 14580
imp 14581 89
imp 14582 756
imp 734 14583
all 14584
all 14585
imp 14586 89
imp 730 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 504 14592
imp 723 14593
imp 716 14594
all 14595
all 14596
spec 772 5 2283
spec 14597 112 14598
spec 14575 17 14599
spec 14529 1 14600
mp 583 14601 2283
= 8 337
imp 14603 89
all 14604
imp 14605 89
imp 14606 14484
imp 469 14607
spec 14608 1 2283
mp 469 14609 2283
imp 2661 108
imp 2257 14611
spec 125 1 2283
spec 124 112 14613
spec 14612 234 14614
mp 587 14615 2283
mp 4557 14616 2283
mp 14060 14610 14617
intro 14618
intro 14619
gen 14620
mp 594 14602 14621
= 2391 127
imp 14623 89
all 14624
imp 14625 89
imp 11945 108
imp 13333 14627
spec 124 375 14613
spec 14628 112 14629
* 335 337
s 14631
= 7 14632
imp 14633 89
all 14634
imp 14635 89
* 1 14632
+ 14637 5
= 298 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 14636 14643
imp 14644 89
= 8 298
imp 14646 89
all 14647
imp 14648 89
imp 14645 14649
= 8 327
imp 14651 89
all 14652
imp 14653 89
imp 947 14654
all 14655
= 8 253
imp 14657 89
all 14658
imp 14659 89
imp 13693 14660
all 14661
all 14662
spec 777 375 2283
spec 14663 234 14664
spec 14656 17 14665
spec 14650 1 14666
mp 13132 14667 2283
mp 14606 14630 14668
mp 14626 14669 2283
mp 587 14622 14670
imp 13216 14516
imp 7246 14672
all 14673
all 14674
imp 14675 89
all 14676
imp 14677 89
spec 14676 1 2283
= 5 234
imp 14680 89
= 374 337
imp 14682 89
all 14683
imp 14684 89
= 375 13806
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 13805 14690
imp 14691 89
= 127 13806
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 13805 14697
imp 14698 89
imp 14692 14699
imp 14685 14700
= 234 13186
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 13184 14706
imp 14707 89
imp 14554 14708
imp 369 14709
all 14710
spec 14711 5 2283
spec 14701 1 14712
mp 900 14713 2283
* 373 253
s 14715
= 7 14716
imp 14717 89
all 14718
imp 14719 89
* 1 14716
+ 14721 5
= 1035 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14720 14727
imp 14728 89
imp 14729 14692
imp 14685 14730
imp 13240 14554
imp 369 14732
all 14733
spec 14734 5 2283
spec 14731 1 14735
mp 900 14736 2283
mp 13193 14737 2283
mp 14233 14714 14738
intro 14739
spec 13336 234 13337
spec 13343 234 13344
mp 991 14742 2283
mp 2297 14741 14743
mp 14681 14744 2283
mp 900 14740 14745
mp 14122 2283 14746
intro 14747
* 6 298
s 14749
= 169 14750
imp 14751 89
all 14752
imp 14753 89
* 1 14750
+ 14755 17
= 127 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14754 14761
imp 14762 89
subst 2780 5 234 2283 3153
* 376 327
s 14765
= 7 14766
imp 14767 89
all 14768
imp 14769 89
* 1 14766
+ 14771 5
= 253 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14770 14777
imp 14778 89
* 338 298
s 14780
= 7 14781
imp 14782 89
all 14783
imp 14784 89
* 1 14781
+ 14786 5
= 127 14787
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 14785 14792
imp 14793 89
= 336 14766
imp 14795 89
all 14796
imp 14797 89
+ 14771 127
= 253 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14798 14804
imp 14805 89
* 338 253
s 14807
= 297 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 234
= 1035 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
= 7 14808
imp 14822 89
all 14823
imp 14824 89
+ 14813 5
= 1035 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
imp 14833 6443
imp 14821 14834
* 299 1035
s 14836
= 169 14837
imp 14838 89
all 14839
imp 14840 89
* 1 14837
+ 14842 17
= 1156 14843
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 14841 14848
imp 14849 89
= 7 14837
imp 14851 89
all 14852
imp 14853 89
+ 14842 5
= 1156 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14862 104
imp 14850 14863
all 14864
* 373 1156
s 14866
= 169 14867
imp 14868 89
all 14869
imp 14870 89
* 1 14867
+ 14872 17
= 1119 14873
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
imp 14871 14878
imp 14879 89
= 7 14867
imp 14881 89
all 14882
imp 14883 89
+ 14872 5
= 1119 14885
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 14884 14890
imp 14891 89
imp 14892 104
imp 14880 14893
all 14894
all 14895
= 1148 685
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
imp 683 14901
imp 14902 89
= 1148 835
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
imp 834 14908
imp 14909 89
imp 14910 104
imp 14903 14911
all 14912
all 14913
all 14914
spec 848 327 2283
spec 14915 298 14916
spec 14896 234 14917
spec 14865 112 14918
spec 14835 1 14919
mp 14806 14920 2283
mp 14779 14921 2283
subst 14794 112 1 14922 2283
intro 14923
* 6 253
s 14925
= 169 14926
imp 14927 89
all 14928
imp 14929 89
* 1 14926
+ 14931 17
= 1035 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14930 14937
imp 14938 89
subst 11211 234 5 14764 11272
subst 14939 5 234 14940 2283
mp 14779 14924 14941
subst 14763 234 5 14764 14942
mp 14122 2283 14943
intro 14944
mp 14681 14748 14945
intro 14946
dne 14947
intro 14948
intro 14949
gen 14950
gen 14951
mp 14453 14679 14952
intro 14953
intro 14954
mp 14475 2283 2283
intro 14956
intro 14957
mp 14477 2283 14958
intro 14959
dne 14960
mp 14475 14955 14961
intro 14962
mp 14471 2283 2283
intro 14964
intro 14965
mp 14477 2283 14966
intro 14967
dne 14968
mp 14471 14963 14969
intro 14970
mp 14478 14971 2283
mp 14678 2283 14972
intro 14973
gen 14974
mp 14480 14671 14975
intro 14976
dne 14977
mp 14456 2283 14978
intro 14979
gen 14980
mp 14432 14449 14981
intro 14982
dne 14983
mp 14430 2283 14984
intro 14985
gen 14986
mp 14359 14419 14987
intro 14988
dne 14989
intro 14990
= 25 168
imp 14992 89
all 14993
imp 14994 89
imp 186 108
imp 14995 14996
spec 124 193 14613
spec 14997 17 14998
spec 102 1 2283
mp 102 14999 15000
mp 646 15001 2283
mp 504 14991 15002
intro 15003
intro 15004
gen 15005
mp 14379 14418 15006
mp 14362 14366 15007
intro 15008
intro 15009
intro 15010
gen 15011
gen 15012
gen 15013
gen 15014
mp 882 14349 15015
intro 15016
+ 693 5
= 15018 234
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 834 15023
imp 15024 89
+ 693 17
= 15026 234
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 683 15031
imp 15032 89
= 374 14458
imp 15034 89
all 15035
imp 15036 89
* 14458 1
+ 15038 112
= 15039 375
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 15037 15044
imp 15045 89
= 7 14458
imp 15047 89
all 15048
imp 15049 89
+ 15038 5
= 15051 375
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
imp 15050 15056
imp 15057 89
imp 15058 3225
imp 15046 15059
* 14489 1
+ 15061 17
= 15062 337
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 14493 15067
imp 15068 89
= 7 14489
imp 15070 89
all 15071
imp 15072 89
+ 15061 5
= 15074 337
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
imp 15081 104
imp 15069 15082
all 15083
= 805 298
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
imp 804 15089
imp 15090 89
= 528 298
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 526 15096
imp 15097 89
imp 15098 104
imp 15091 15099
all 15100
all 15101
spec 824 127 2283
spec 15102 258 15103
spec 15084 5 15104
spec 15060 1 15105
+ 14463 5
= 375 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15050 15112
imp 15113 89
imp 15114 15058
* 736 1
+ 15116 5
= 15117 337
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 740 15122
imp 15123 89
imp 749 15124
all 15125
= 298 265
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 263 15131
imp 15132 89
= 542 298
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 263 15138
imp 15139 89
imp 15133 15140
all 15141
all 15142
spec 829 127 2283
spec 15143 112 15144
spec 15126 17 15145
spec 15115 5 15146
mp 692 15147 2283
mp 15033 15106 15148
spec 15115 1 15146
mp 842 15150 2283
mp 15025 15149 15151
intro 15152
intro 15153
gen 15154
gen 15155
gen 15156
gen 15157
gen 15158
mp 849 15017 15159
intro 15160
mp 263 2283 2283
intro 15162
intro 15163
mp 271 2283 15164
intro 15165
dne 15166
mp 263 2283 15167
mp 269 2283 2283
intro 15169
intro 15170
mp 271 2283 15171
intro 15172
dne 15173
spec 15028 1 2283
* 651 5
+ 15176 17
= 15177 1
subst 3508 127 265 2283 3510
= 15177 42
= 693 684
spec 66 259 2283
spec 15181 1 15182
refl 542
law 15184
subst 15180 541 264 15183 15185
subst 15178 265 127 15179 15186
mp 543 15175 15187
intro 15188
mp 15030 2283 15189
intro 15190
gen 15191
mp 268 15174 15192
intro 15193
dne 15194
mp 546 15168 15195
intro 15196
intro 15197
gen 15198
gen 15199
gen 15200
gen 15201
mp 830 15161 15202
intro 15203
imp 791 89
all 15205
+ 786 17
= 787 15207
= 11389 14167
imp 15209 6388
spec 11397 17 11398
spec 15210 786 15211
+ 8594 127
= 15213 1
+ 7434 112
+ 8594 112
= 15215 15216
imp 504 3225
imp 121 15218
spec 214 5 2283
spec 15219 1 15220
= 374 296
imp 15222 89
all 15223
imp 15224 89
+ 1376 112
= 15226 375
+ 7434 127
= 15228 375
imp 15229 204
imp 15227 15230
imp 4619 15231
+ 377 127
= 15233 337
+ 8990 234
= 15235 337
imp 15236 204
imp 15234 15237
imp 4753 15238
all 15239
= 2144 299
imp 15241 89
all 15242
imp 15243 89
+ 339 234
= 15245 298
+ 8834 17
= 15247 298
imp 15248 204
imp 15246 15249
imp 15244 15250
all 15251
all 15252
+ 300 112
= 15254 327
* 299 1
+ 15256 17
= 15257 327
imp 15258 204
imp 15255 15259
imp 5570 15260
all 15261
all 15262
all 15263
= 787 253
= 790 253
imp 15266 204
imp 15265 15267
imp 785 15268
all 15269
all 15270
all 15271
all 15272
spec 799 234 2283
spec 15273 127 15274
spec 15264 17 15275
spec 15253 112 15276
spec 15240 1 15277
spec 15232 5 15278
mp 15225 15279 2283
mp 791 15280 2283
mp 788 15281 2283
mp 108 15221 15282
= 15213 375
= 15215 375
imp 15285 504
imp 15284 15286
imp 5247 15287
+ 377 234
= 15289 337
+ 8990 127
= 15291 337
imp 15292 204
imp 15290 15293
imp 5377 15294
all 15295
+ 339 375
= 15297 298
imp 15298 15249
imp 5476 15299
all 15300
all 15301
spec 15264 112 15275
spec 15302 17 15303
spec 15296 5 15304
spec 15288 1 15305
mp 785 15306 2283
mp 788 15307 2283
mp 791 15308 2283
mp 204 15283 15309
subst 2780 5 1 15310 3153
subst 3263 1 5 15311 3408
refl 15207
law 15313
subst 15217 5 1 15312 15314
= 1 15226
refl 790
law 15317
subst 15316 790 234 2283 15318
subst 11260 790 15207 15315 15319
subst 15214 234 15207 15320 2283
mp 15208 15212 15321
mp 5094 2283 15322
intro 15323
gen 15324
mp 15206 2283 15325
intro 15326
dne 15327
mp 37 2283 15328
intro 15329
gen 15330
mp 808 2283 15331
intro 15332
dne 15333
intro 15334
mp 816 2283 2283
intro 15336
intro 15337
mp 818 2283 15338
intro 15339
dne 15340
mp 816 15335 15341
intro 15342
mp 526 2283 2283
intro 15344
intro 15345
mp 818 2283 15346
intro 15347
dne 15348
mp 526 15343 15349
intro 15350
mp 819 15351 2283
intro 15352
mp 809 2283 2283
intro 15354
intro 15355
mp 811 2283 15356
intro 15357
dne 15358
mp 809 15353 15359
intro 15360
mp 804 2283 2283
intro 15362
intro 15363
mp 811 2283 15364
intro 15365
dne 15366
mp 804 15361 15367
intro 15368
mp 812 15369 2283
intro 15370
intro 15371
gen 15372
gen 15373
gen 15374
gen 15375
mp 825 15204 15376
intro 15377
s 15213
+ 15379 1
= 15380 15213
imp 15381 89
all 15382
imp 15383 89
spec 181 787 2283
+ 15226 1
= 15386 15213
imp 15387 89
all 15388
imp 15389 89
= 15380 15226
imp 15391 89
all 15392
imp 15393 89
+ 8597 234
s 15395
+ 15396 1
+ 8593 127
= 15397 15398
imp 15399 89
all 15400
imp 15401 89
+ 15398 1
= 15403 5
imp 15404 89
all 15405
imp 15406 89
= 15397 5
imp 15408 89
all 15409
imp 15410 89
imp 15407 15411
imp 15402 15412
* 338 127
+ 15414 375
s 15415
+ 15416 1
= 15417 17
imp 15418 89
all 15419
imp 15420 89
= 15417 5
imp 15422 89
all 15423
imp 15424 89
imp 108 15425
imp 15421 15426
all 15427
s 787
spec 125 15429 2283
spec 15428 790 15430
spec 15413 787 15431
+ 8594 296
+ 15433 1
= 15434 15226
imp 15435 89
all 15436
imp 15437 89
= 15380 15433
imp 15439 89
all 15440
imp 15441 89
+ 8597 376
= 15397 15443
imp 15444 89
all 15445
imp 15446 89
+ 15443 1
= 15448 5
imp 15449 89
all 15450
imp 15451 89
imp 15452 15411
imp 15447 15453
+ 786 335
spec 15428 15455 15430
spec 15454 790 15456
+ 8594 335
+ 15458 1
= 15459 15433
imp 15460 89
all 15461
imp 15462 89
= 15380 15458
imp 15464 89
all 15465
imp 15466 89
+ 8597 296
= 15397 15468
imp 15469 89
all 15470
imp 15471 89
+ 15468 1
= 15473 5
imp 15474 89
all 15475
imp 15476 89
imp 15477 15411
imp 15472 15478
+ 786 373
spec 15428 15480 15430
spec 15479 15455 15481
= 15429 15480
= 15379 1
imp 15484 15411
spec 110 15429 2283
spec 15485 15480 15486
= 1 15458
addS 786 112
law 15489
refl 15480
law 15491
subst 15488 15480 15429 15490 15492
mp 15483 15487 15493
mp 15467 15482 15494
+ 8594 1
= 15496 8594
imp 15497 89
all 15498
imp 15499 89
+ 8597 1
= 15501 8597
imp 15502 89
all 15503
imp 15504 89
+ 8597 5
= 15473 15506
imp 15507 89
all 15508
imp 15509 89
imp 5110 15510
imp 15505 15511
+ 15414 1
= 15513 15414
imp 15514 89
all 15515
imp 15516 89
+ 15414 17
+ 15518 1
+ 15414 5
= 15519 15520
imp 15521 89
all 15522
imp 15523 89
imp 108 15524
imp 15517 15525
all 15526
+ 13508 1
= 15528 112
imp 15529 89
all 15530
imp 15531 89
+ 13508 17
+ 15533 1
= 15534 135
imp 15535 89
all 15536
imp 15537 89
imp 108 15538
imp 15532 15539
all 15540
all 15541
spec 144 786 2283
spec 15542 786 15543
spec 15527 373 15544
spec 15512 335 15545
spec 92 786 2283
mp 15500 15546 15547
mp 785 15548 2283
mp 15463 15495 15549
mp 15442 15457 15550
+ 1376 1
= 15552 15226
imp 15553 89
all 15554
imp 15555 89
= 15434 1376
imp 15557 89
all 15558
imp 15559 89
= 15448 8593
imp 15561 89
all 15562
imp 15563 89
+ 8593 1
= 15565 5
imp 15566 89
all 15567
imp 15568 89
imp 15569 15452
imp 15564 15570
+ 15414 338
+ 15572 1
= 15573 17
imp 15574 89
all 15575
imp 15576 89
= 15573 5
imp 15578 89
all 15579
imp 15580 89
imp 108 15581
imp 15577 15582
all 15583
spec 125 15455 2283
spec 15584 789 15585
spec 15571 790 15586
* 296 168
+ 15588 1
= 15589 1376
imp 15590 89
all 15591
imp 15592 89
= 15434 15588
imp 15594 89
all 15595
imp 15596 89
* 376 373
= 15448 15598
imp 15599 89
all 15600
imp 15601 89
+ 15598 1
= 15603 5
imp 15604 89
all 15605
imp 15606 89
imp 15607 15452
imp 15602 15608
* 335 6
spec 15584 15610 15585
spec 15609 789 15611
= 15455 15610
= 15433 1
imp 15614 15452
spec 110 15455 2283
spec 15615 15610 15616
= 1 15588
mulS 335 5
law 15619
refl 15610
law 15621
subst 15618 15610 15455 15620 15622
mp 15613 15617 15623
mp 15597 15612 15624
= 15603 377
imp 15626 89
all 15627
imp 15628 89
imp 11949 15629
imp 12112 15630
= 1097 338
imp 15632 89
all 15633
imp 15634 89
+ 7437 1
= 15636 339
imp 15637 89
all 15638
imp 15639 89
imp 108 15640
imp 15635 15641
all 15642
* 299 17
+ 15644 1
= 15645 148
imp 15646 89
all 15647
imp 15648 89
imp 108 15649
imp 4820 15650
all 15651
all 15652
spec 157 335 2283
spec 15653 335 15654
spec 15643 6 15655
spec 15631 1 15656
mp 12108 15657 12146
mp 186 15658 2283
mp 15593 15625 15659
mp 15560 15587 15660
= 790 790
spec 15554 17 2283
mp 15662 15663 15318
intro 15664
mp 15556 15661 15665
mp 15438 15551 15666
mp 15394 15432 15667
= 790 787
= 15226 1
imp 15670 15407
spec 110 790 2283
spec 15671 787 15672
= 1 15213
refl 787
law 15675
subst 15674 787 234 2283 15676
subst 15670 234 787 15677 2283
mp 15669 15673 15678
mp 15390 15668 15679
mp 15384 15385 15680
intro 15681
mp 186 15682 12344
intro 15683
dne 15684
intro 15685
intro 15686
intro 15687
gen 15688
gen 15689
gen 15690
gen 15691
gen 15692
gen 15693
mp 800 15378 15694
intro 15695
imp 3263 89
spec 210 1 2283
spec 209 5 15698
imp 512 504
spec 206 5 2283
spec 15700 1 15701
mp 200 15702 2283
mp 204 15699 15703
imp 3225 121
spec 110 5 2283
spec 15705 1 15706
subst 3263 1 5 2283 3408
mp 104 15707 15708
mp 108 2283 15709
intro 15710
mp 15697 15704 15711
intro 15712
gen 15713
gen 15714
mp 781 15696 15715
intro 15716
+ 5 264
= 15718 127
spec 2255 264 2283
* 5 651
+ 17 15721
= 15722 1
= 25 42
spec 15 5 2283
spec 15724 264 15725
subst 15723 265 127 15179 15726
mp 15719 15720 15727
intro 15728
mp 2257 2283 15729
intro 15730
gen 15731
mp 268 15174 15732
intro 15733
dne 15734
intro 15735
gen 15736
gen 15737
gen 15738
gen 15739
mp 778 15717 15740
intro 15741
* 6 234
s 15743
* 15744 1
* 14458 17
s 15746
= 15745 15747
imp 15748 89
all 15749
imp 15750 89
imp 5901 15751
all 15752
imp 15753 89
all 15754
imp 204 591
imp 469 15756
all 15757
* 6 375
s 15759
* 15760 1
* 13119 17
s 15762
= 15761 15763
imp 15764 89
all 15765
imp 15766 89
imp 646 15767
all 15768
imp 15769 89
all 15770
imp 15771 89
imp 15758 15772
imp 583 15773
spec 665 17 2283
spec 15774 5 15775
mp 716 15776 2283
mp 723 15777 2283
+ 14463 112
= 5 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15037 15784
imp 15785 89
imp 915 14122
imp 900 15787
all 15788
all 15789
imp 15790 89
imp 15786 15791
imp 15792 89
imp 15793 89
all 15794
imp 15795 89
s 15176
* 650 234
+ 15798 17
* 15797 15799
+ 234 15800
= 15801 685
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 683 15806
imp 15807 89
* 14489 112
s 15809
* 14488 337
+ 15811 127
* 15810 15812
+ 337 15813
= 15814 742
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 740 15819
imp 15820 89
imp 749 15821
imp 734 15822
all 15823
all 15824
imp 15825 89
imp 15808 15826
imp 15827 89
s 541
* 258 127
+ 15830 5
* 15829 15831
+ 127 15832
spec 15794 15833 2283
= 25 650
imp 15835 89
all 15836
imp 15837 89
imp 121 13342
spec 175 5 2283
spec 15839 258 15840
= 128 650
imp 15842 89
all 15843
imp 15844 89
imp 2661 121
imp 4526 15846
= 128 17
imp 15848 89
all 15849
imp 15850 89
imp 108 853
imp 15851 15852
all 15853
spec 125 5 2283
spec 15854 112 15855
spec 15847 258 15856
mp 4278 15857 2283
= 2647 650
imp 15859 89
all 15860
imp 15861 89
= 2150 2703
imp 15863 89
all 15864
imp 15865 89
imp 2712 2661
imp 15866 15867
= 1104 17
imp 15869 89
all 15870
imp 15871 89
imp 108 13929
imp 15872 15873
all 15874
spec 125 112 2283
spec 15875 2632 15876
spec 15868 258 15877
= 112 2632
imp 6443 2661
spec 110 112 2283
spec 15880 2632 15881
= 1 2642
spec 56 112 2283
refl 2632
law 15885
subst 15883 2632 112 15884 15886
mp 15879 15882 15887
mp 2646 15878 15888
= 2704 786
imp 15890 89
all 15891
imp 15892 89
imp 2661 15893
imp 7296 15894
= 456 296
imp 15896 89
all 15897
imp 15898 89
= 2730 1376
imp 15900 89
all 15901
imp 15902 89
imp 108 15903
imp 15899 15904
all 15905
spec 2738 168 2739
spec 15906 112 15907
spec 15895 112 15908
mp 7292 15909 7305
spec 92 112 2283
mp 5734 15910 15911
mp 15862 15889 15912
mp 15845 15858 15913
mp 15838 15841 15914
mp 683 2283 15915
* 1 15831
+ 15917 127
* 15918 259
+ 15919 5
= 15833 15920
spec 15803 15918 2283
s 693
* 15923 15799
+ 234 15924
* 1 15799
+ 15926 234
* 15927 651
+ 15928 17
= 15925 15929
s 15038
* 14457 375
+ 15932 5
* 15931 15933
+ 375 15934
* 1 15933
+ 15936 375
* 15937 14458
+ 15938 5
= 15935 15939
all 15940
s 15061
* 14488 17
+ 15943 5
* 15942 15944
+ 17 15945
* 1 15944
+ 15947 17
* 15948 14489
+ 15949 5
= 15946 15950
all 15951
all 15952
spec 678 258 2283
spec 15953 127 15954
spec 15941 5 15955
spec 15930 1 15956
mp 15921 15922 15957
intro 15958
mp 15805 15916 15959
intro 15960
mp 15808 2283 15961
= 15116 15813
imp 15963 89
all 15964
imp 15965 89
* 13668 1
= 15967 5
imp 15968 89
all 15969
imp 15970 89
+ 298 5
= 15972 13705
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 13704 15977
imp 15978 89
imp 15971 15979
imp 13712 15980
+ 15932 112
* 15747 15982
= 169 13714
imp 15984 89
all 15985
imp 15986 89
+ 13719 17
= 327 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15987 15993
imp 15994 89
* 13714 1
= 15996 5
imp 15997 89
all 15998
imp 15999 89
+ 327 5
= 16001 15988
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 15987 16006
imp 16007 89
imp 16000 16008
imp 15995 16009
all 16010
= 169 14241
imp 16012 89
all 16013
imp 16014 89
+ 14246 17
= 253 16016
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 16015 16021
imp 16022 89
* 14241 1
= 16024 5
imp 16025 89
all 16026
imp 16027 89
+ 253 5
= 16029 16016
imp 16030 89
all 16031
imp 16032 89
imp 16033 89
imp 16015 16034
imp 16035 89
imp 16028 16036
imp 16023 16037
all 16038
all 16039
= 1035 685
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
imp 683 16045
imp 16046 89
+ 1035 5
= 16048 685
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
imp 683 16053
imp 16054 89
imp 697 16055
imp 16047 16056
all 16057
all 16058
all 16059
spec 711 375 2283
spec 16060 234 16061
spec 16040 5 16062
spec 16011 1 16063
spec 15981 15983 16064
mp 749 16065 2283
= 15116 15810
imp 16067 89
all 16068
imp 16069 89
* 376 337
s 16071
* 16072 127
s 16073
= 15967 16074
imp 16075 89
all 16076
imp 16077 89
* 16074 5
= 15967 16079
imp 16080 89
all 16081
imp 16082 89
imp 16078 16083
= 15996 17
imp 16085 89
all 16086
imp 16087 89
= 15996 69
imp 16089 89
all 16090
imp 16091 89
imp 16088 16092
all 16093
spec 489 15744 2283
spec 16094 15747 16095
spec 16084 15982 16096
= 7 375
imp 16098 89
all 16099
imp 16100 89
* 6 337
s 16102
* 16103 1
= 16104 16074
imp 16105 89
all 16106
imp 16107 89
imp 16101 16108
spec 16109 5 2283
mp 734 16110 2283
mp 16070 16097 16111
mp 15966 16066 16112
intro 16113
intro 16114
gen 16115
gen 16116
mp 15825 15962 16117
intro 16118
mp 15828 15834 16119
intro 16120
mp 15796 2283 16121
intro 16122
gen 16123
mp 15755 15778 16124
intro 16125
dne 16126
intro 16127
intro 16128
intro 16129
gen 16130
gen 16131
gen 16132
gen 16133
mp 773 15742 16134
intro 16135
mp 683 2283 2283
intro 16137
intro 16138
mp 691 2283 16139
intro 16140
dne 16141
mp 683 2283 16142
mp 689 2283 2283
intro 16144
intro 16145
mp 691 2283 16146
intro 16147
dne 16148
+ 375 17
= 16150 15779
imp 16151 89
all 16152
imp 16153 89
= 15038 17
imp 16155 89
all 16156
+ 14494 127
= 1467 16158
imp 16159 89
all 16160
imp 16161 89
* 8 14458
+ 16163 112
= 16150 16164
spec 16160 8 2283
* 18 14489
+ 16167 127
= 14167 16168
* 5 14458
+ 16170 112
subst 11098 375 16171 2283 11207
* 17 14489
+ 16173 127
+ 16174 1
= 16175 16168
* 14489 5
= 1 16177
refl 15038
law 16179
subst 16178 15038 17 2283 16180
subst 3501 17 15038 16181 3503
+ 16174 16177
= 16183 1
* 1 9258
+ 6468 112
+ 9259 16186
+ 5 16187
+ 9785 16188
+ 16185 16189
+ 1 16190
= 1 16168
= 16168 1
+ 9259 6468
+ 5 16194
+ 9785 16195
+ 16185 16196
+ 1 16197
+ 16198 112
+ 9279 6470
+ 17 16200
+ 7121 16201
+ 10489 16202
+ 5 16203
+ 16204 127
= 16205 1
+ 16197 112
+ 1 16207
+ 16203 127
+ 5 16209
= 16210 8
= 16209 1
+ 16196 112
+ 16185 16213
+ 16202 127
+ 10489 16215
+ 10489 1
= 16216 16217
= 16215 1
+ 16195 112
+ 9785 16220
+ 16201 127
+ 7121 16222
+ 7121 1
= 16223 16224
= 16222 1
+ 16194 112
+ 5 16227
+ 16200 127
+ 17 16229
= 16230 25
+ 16200 1
+ 6470 1
+ 9279 16233
= 16232 16234
+ 9415 5
+ 16236 1
+ 9415 8
= 16237 16238
all 16239
spec 23 9259 2283
spec 16240 6468 16241
spec 16235 112 16242
refl 16228
law 16244
subst 16231 16227 16187 16243 16245
+ 16201 1
+ 17 16232
= 16247 16248
+ 112 8
= 159 16250
all 16251
spec 23 5 2283
spec 16252 16194 16253
spec 16249 112 16254
subst 16226 16228 16188 16246 16255
refl 16221
law 16257
subst 16225 16220 16188 16256 16258
+ 16202 1
+ 7121 16247
= 16260 16261
+ 7123 5
+ 16263 1
+ 7123 8
= 16264 16265
all 16266
spec 23 9785 2283
spec 16267 16195 16268
spec 16262 112 16269
subst 16219 16221 16189 16259 16270
refl 16214
law 16272
subst 16218 16213 16189 16271 16273
+ 16203 1
+ 10489 16260
= 16275 16276
+ 10496 5
+ 16278 1
+ 10496 8
= 16279 16280
all 16281
spec 23 16185 2283
spec 16282 16196 16283
spec 16277 112 16284
subst 16212 16214 16190 16274 16285
refl 16208
law 16287
subst 16211 16207 16190 16286 16288
+ 16204 1
+ 5 16275
= 16290 16291
spec 23 1 2283
spec 22 16197 16293
spec 16292 112 16294
subst 16206 16208 16191 16289 16295
= 16168 11389
= 16167 1
+ 9258 234
+ 51 16299
* 13 16300
+ 5 17
+ 9250 375
+ 51 16303
* 16302 16304
= 16305 1
+ 16185 9785
+ 1 16307
+ 16308 16195
+ 10489 7121
+ 5 16310
+ 16311 16201
= 16312 1
+ 16307 16195
+ 1 16314
+ 16310 16201
+ 5 16316
= 16317 8
+ 16310 1
+ 10489 16224
= 16319 16320
spec 16282 9785 16283
spec 16321 16195 16322
refl 16315
law 16324
subst 16318 16314 16197 16323 16325
+ 16311 1
+ 5 16319
= 16327 16328
spec 22 16307 16293
spec 16329 16195 16330
subst 16313 16315 16198 16326 16331
* 1 16300
* 5 16300
+ 16333 16334
* 5 16304
* 17 16304
+ 16336 16337
= 16338 1
+ 16308 16334
+ 16311 16337
= 16341 16327
= 16337 1
* 5 16299
+ 6366 16344
* 17 51
* 17 16303
+ 16346 16347
= 16348 1
+ 5 16344
+ 17 16347
= 16351 25
+ 9250 1
* 17 16353
+ 9279 70
= 16354 16355
spec 10437 9258 10438
spec 16356 234 16357
refl 16350
law 16359
subst 16352 16344 16194 16358 16360
+ 1 16347
= 16348 16362
spec 53 5 2283
refl 16345
law 16365
subst 16363 6366 5 16364 16366
subst 16349 16350 16195 16361 16367
* 17 456
+ 16346 70
= 16369 16370
spec 10437 51 10438
spec 16371 16299 16372
subst 16343 16345 16195 16368 16373
refl 16340
law 16375
subst 16342 16334 16195 16374 16376
+ 1 16337
= 16338 16378
= 16336 1
* 1 16299
+ 52 16381
* 5 16303
+ 6366 16383
= 16384 1
+ 1 16381
+ 5 16383
= 16387 8
* 5 16353
+ 10489 59
= 16389 16390
spec 74 1 2283
spec 73 9258 16392
spec 16391 234 16393
refl 16386
law 16395
subst 16388 16381 16307 16394 16396
+ 1 16383
= 16384 16398
refl 16382
law 16400
subst 16399 52 1 6369 16401
subst 16385 16386 16308 16397 16402
* 5 456
+ 6366 59
= 16404 16405
spec 73 51 16392
spec 16406 16299 16407
subst 16380 16382 16308 16403 16408
refl 16335
law 16410
subst 16379 16333 16308 16409 16411
subst 16339 16340 16309 16377 16412
* 16302 1
+ 59 70
= 16414 16415
spec 80 1 2283
spec 79 5 16417
spec 16416 16300 16418
subst 16306 16335 16309 16413 16419
subst 16306 16309 16198 16332 16420
* 13 14458
* 16302 14489
= 16423 16414
= 14489 1
+ 16299 51
+ 16303 51
= 16427 1
+ 9258 8392
+ 9250 456
+ 51 16353
= 16430 16431
+ 9281 8
+ 9281 1
+ 5 16434
= 16433 16435
all 16436
spec 34 9258 2283
spec 16437 51 16438
spec 16432 234 16439
+ 9258 8421
+ 9250 8287
= 16442 16353
refl 16441
law 16444
subst 16443 8421 8392 8424 16445
+ 16303 1
+ 9250 1104
= 16447 16448
+ 9281 5
+ 16450 1
= 16451 16433
all 16452
spec 23 9258 2283
spec 16453 234 16454
spec 16449 51 16455
subst 16428 16441 16429 16446 16456
subst 16428 16429 16300 16440 16457
s 16299
= 1 16427
+ 16299 0
s 16461
+ 16303 0
s 16463
= 16464 193
add0 16299
law 16466
refl 16462
law 16468
subst 16465 16461 16299 16467 16469
addS 16299 0
law 16471
subst 16428 16462 16459 16470 16472
refl 16426
law 16474
subst 16460 16426 16459 16473 16475
= 14489 193
= 14488 1
+ 51 127
* 16479 234
* 8392 375
= 16481 1
+ 234 9258
spec 8422 9258 8423
+ 2703 9258
* 51 375
+ 16486 9250
+ 1 9250
= 16487 16488
spec 56 234 2283
refl 16485
law 16491
subst 16489 2703 234 16490 16492
= 10444 10446
spec 8680 127 8681
spec 16494 234 16495
subst 16482 16485 16483 16493 16496
subst 16482 16483 16299 16484 16497
= 14488 6461
= 296 1
+ 127 51
spec 10898 51 10899
= 1 8421
= 8421 1
s 6193
= 8428 193
add0 127
law 16507
refl 16505
law 16509
subst 16506 6193 127 16508 16510
addS 127 0
law 16512
subst 16504 16505 335 16511 16513
refl 16501
law 16515
subst 16503 16501 335 16514 16516
subst 16500 16501 16479 16502 16517
refl 14457
law 16519
subst 16499 335 16479 16518 16520
subst 16478 16480 16299 16498 16521
refl 14458
law 16523
subst 16477 14457 16299 16522 16524
subst 16425 16459 16426 16476 16525
subst 16425 16426 16300 16458 16526
refl 16422
law 16528
subst 16424 14458 16300 16527 16529
= 16167 14494
spec 15724 1 15725
refl 16163
law 16533
subst 16531 8 13 16532 16534
subst 16298 16422 16301 16530 16535
subst 16298 16301 16198 16421 16536
refl 16164
law 16538
subst 16297 16163 16198 16537 16539
subst 16193 16199 16191 16296 16540
subst 16192 16164 16191 16541 16539
+ 16188 16308
+ 6470 127
+ 9279 16544
+ 17 16545
+ 16546 16311
= 16547 1
+ 9785 16187
+ 16185 16549
+ 1 16550
+ 5 16551
+ 7121 16545
+ 10489 16553
+ 5 16554
+ 17 16555
= 16556 1
+ 5 16550
+ 1 16558
+ 17 16554
+ 5 16560
= 16561 8
= 16560 1
+ 5 16549
+ 16185 16564
+ 17 16553
+ 10489 16566
= 16567 16217
+ 17 16224
+ 7121 25
= 16569 16570
+ 5 113
= 16250 16572
all 16573
spec 34 5 2283
spec 16574 9785 16575
spec 16571 16187 16576
refl 16565
law 16578
subst 16568 16564 16189 16577 16579
+ 17 16217
+ 10489 25
= 16581 16582
spec 16574 16185 16575
spec 16583 16549 16584
subst 16563 16565 16190 16580 16585
refl 16559
law 16587
subst 16562 16558 16190 16586 16588
spec 16574 1 16575
spec 32 16550 16590
subst 16557 16559 16191 16589 16591
+ 16187 16308
+ 5 16593
+ 16545 16311
+ 17 16595
= 16596 25
= 16595 1
+ 9785 16186
+ 16185 16599
+ 1 16600
+ 9259 16601
+ 7121 16544
+ 10489 16603
+ 5 16604
+ 9279 16605
= 16606 1
+ 9259 16600
+ 1 16608
+ 9279 16604
+ 5 16610
= 16611 8
= 16610 1
+ 9259 16599
+ 16185 16614
+ 9279 16603
+ 10489 16616
= 16617 16217
+ 9279 16224
+ 9279 1
+ 7121 16620
= 16619 16621
+ 9415 1
+ 5 16623
= 16238 16624
all 16625
spec 34 9259 2283
spec 16626 9785 16627
spec 16622 16186 16628
refl 16615
law 16630
subst 16618 16614 16549 16629 16631
+ 9279 16217
+ 10489 16620
= 16633 16634
spec 16626 16185 16627
spec 16635 16599 16636
subst 16613 16615 16550 16632 16637
refl 16609
law 16639
subst 16612 16608 16550 16638 16640
+ 9279 8
+ 5 16620
= 16642 16643
spec 16626 1 16627
spec 16644 16600 16645
subst 16607 16609 16551 16641 16646
+ 16186 16308
+ 9259 16648
+ 16544 16311
+ 9279 16650
= 16651 16620
= 16650 1
+ 9785 112
+ 16185 16654
+ 1 16655
+ 6468 16656
+ 7121 127
+ 10489 16658
+ 5 16659
+ 6470 16660
= 16661 1
+ 6468 16655
+ 1 16663
+ 6470 16659
+ 5 16665
= 16666 8
= 16665 1
+ 6468 16654
+ 16185 16669
+ 6470 16658
+ 10489 16671
= 16672 16217
+ 6470 16224
+ 7121 16233
= 16674 16675
+ 8709 8
+ 5 8725
= 16677 16678
all 16679
spec 34 6468 2283
spec 16680 9785 16681
spec 16676 112 16682
refl 16670
law 16684
subst 16673 16669 16599 16683 16685
+ 6470 16217
+ 10489 16233
= 16687 16688
spec 16680 16185 16681
spec 16689 16654 16690
subst 16668 16670 16600 16686 16691
refl 16664
law 16693
subst 16667 16663 16600 16692 16694
+ 6470 8
+ 5 16233
= 16696 16697
spec 16680 1 16681
spec 16698 16655 16699
subst 16662 16664 16601 16695 16700
+ 112 16308
+ 6468 16702
+ 127 16311
+ 6470 16704
= 16705 16233
= 16704 1
+ 112 16307
+ 1 16708
+ 127 16310
+ 5 16710
= 16711 8
= 16710 1
+ 112 9785
+ 16185 16714
+ 127 7121
+ 10489 16716
= 16717 16217
= 128 11389
spec 15 112 2283
spec 16719 9785 16720
refl 16715
law 16722
subst 16718 16714 16654 16721 16723
+ 127 16217
+ 10489 128
= 16725 16726
+ 234 8
+ 5 2150
= 16728 16729
all 16730
spec 34 112 2283
spec 16731 16185 16732
spec 16727 9785 16733
subst 16713 16715 16655 16724 16734
refl 16709
law 16736
subst 16712 16708 16655 16735 16737
+ 5 128
= 8753 16739
spec 16731 1 16732
spec 16740 16307 16741
subst 16707 16709 16656 16738 16742
refl 16703
law 16744
subst 16706 16702 16656 16743 16745
+ 16544 1
+ 6470 128
= 16747 16748
+ 8709 5
+ 16750 1
= 16751 16677
all 16752
spec 23 6468 2283
spec 16753 112 16754
spec 16749 16308 16755
subst 16653 16703 16657 16746 16756
subst 16653 16657 16601 16701 16757
refl 16649
law 16759
subst 16652 16648 16601 16758 16760
+ 16545 1
+ 9279 16747
= 16762 16763
spec 16240 16186 16241
spec 16764 16308 16765
subst 16598 16649 16602 16761 16766
subst 16598 16602 16551 16647 16767
refl 16594
law 16769
subst 16597 16593 16551 16768 16770
+ 16546 1
+ 17 16762
= 16772 16773
spec 16252 16187 16253
spec 16774 16308 16775
subst 16548 16594 16552 16771 16776
subst 16548 16552 16191 16592 16777
+ 16188 15038
+ 16546 16177
= 16780 16772
= 16177 1
* 16300 1
* 16304 5
= 16784 1
* 16299 1
+ 55 16786
* 16303 5
+ 238 16788
= 16789 1
+ 1 16786
+ 5 16788
= 16792 8
= 16788 1
* 9258 1
+ 16795 9793
* 9250 5
+ 16797 7129
= 16798 1
+ 16185 9793
+ 10489 7129
= 16801 16217
refl 16800
law 16803
subst 16802 9793 9785 9798 16804
= 16798 10453
= 16797 1
* 127 9785
* 234 7121
= 16809 1
* 9834 234
* 6468 1
* 5 9793
= 16812 16813
spec 85 127 9790
spec 16814 234 16815
* 3261 234
* 6481 375
= 16818 6461
= 9793 9785
spec 66 127 2283
spec 16820 1 16821
refl 16817
law 16823
subst 16819 3261 9834 16822 16824
= 1 16818
spec 10168 1 10169
spec 9741 234 16827
subst 16826 16817 16808 16828 16824
subst 16810 16817 16811 16825 16829
subst 16810 16811 16185 16816 16830
* 127 9793
* 234 7129
= 16833 9793
refl 16832
law 16835
subst 16834 9793 9785 9798 16836
spec 10663 1 10664
subst 16807 16832 16808 16837 16838
subst 16807 16808 16185 16831 16839
refl 16796
law 16841
subst 16806 16795 16185 16840 16842
subst 16799 16800 16307 16805 16843
* 16303 1
+ 10661 6435
= 16845 16846
* 16450 1
+ 10687 59
= 16848 16849
all 16850
spec 80 9258 2283
spec 16851 234 16852
spec 16847 1 16853
subst 16794 16796 16307 16844 16854
refl 16791
law 16856
subst 16793 16786 16307 16855 16857
+ 1 16788
= 16789 16859
refl 16787
law 16861
subst 16860 55 1 10455 16862
subst 16790 16791 16308 16858 16863
* 16304 1
+ 55 16845
= 16865 16866
spec 8680 16299 8681
spec 16867 1 16868
subst 16785 16787 16308 16864 16869
= 16177 64
subst 16871 14458 16300 16527 16180
subst 16782 16783 16308 16870 16872
refl 16779
law 16874
subst 16781 15038 16308 16873 16875
+ 1 16177
= 16183 16877
= 16174 1
= 16174 11389
= 16173 1
= 16173 70
refl 16170
law 16883
subst 16882 14458 16300 16527 16884
subst 16881 16334 16195 16374 16885
refl 16171
law 16887
subst 16880 16170 16195 16886 16888
subst 16879 16220 16188 16256 16889
+ 16171 15038
refl 16891
law 16892
subst 16878 16171 16188 16890 16893
subst 16184 16779 16543 16876 16894
subst 16184 16543 16191 16778 16895
subst 16184 16191 16164 16542 16896
subst 16176 15038 17 16182 16897
subst 16169 16171 375 16172 16898
mp 16165 16166 16899
intro 16900
mp 16162 2283 16901
intro 16902
gen 16903
mp 16157 2283 16904
intro 16905
dne 16906
mp 16154 2283 16907
intro 16908
gen 16909
mp 688 16149 16910
intro 16911
dne 16912
mp 702 16143 16913
intro 16914
intro 16915
intro 16916
gen 16917
gen 16918
gen 16919
gen 16920
gen 16921
mp 712 16136 16922
intro 16923
+ 3175 17
* 883 16925
+ 112 16926
= 16927 1
* 1 6453
* 112 112
* 17 16930
* 1 16931
+ 17 6453
+ 5 16933
+ 16932 16934
+ 16929 16935
+ 9246 16936
+ 64 16937
* 5 16925
+ 16939 112
* 16940 335
+ 16941 17
= 1 16942
= 16942 1
+ 16932 16933
+ 16929 16945
+ 9246 16946
+ 64 16947
+ 16948 5
* 112 127
* 5 16950
* 127 127
* 112 16952
* 5 16953
+ 112 16950
+ 16954 16955
+ 16951 16956
+ 9291 16957
+ 6451 16958
+ 16959 17
= 16960 1
+ 16947 5
+ 64 16962
+ 16958 17
+ 6451 16964
= 16965 10009
= 16964 1
+ 16946 5
+ 9246 16968
+ 16957 17
+ 9291 16970
= 16971 9320
= 16970 1
+ 16945 5
+ 16929 16974
+ 16956 17
+ 16951 16976
+ 16951 1
= 16977 16978
= 16976 1
+ 16933 5
+ 16932 16981
+ 16955 17
+ 16954 16983
+ 16954 1
= 16984 16985
= 16983 1
+ 5 6453
+ 17 16988
+ 112 25
+ 17 113
= 16990 16991
all 16740
spec 34 17 2283
spec 16993 5 16994
spec 16992 6453 16995
+ 17 9987
+ 16950 17
+ 112 16998
= 16999 113
+ 16950 1
+ 1 16950
= 17001 17002
spec 15 6453 2283
spec 17003 5 17004
refl 16997
law 17006
subst 17000 9987 16988 17005 17007
+ 16955 1
+ 112 17001
= 17009 17010
spec 8755 6453 8756
spec 17011 5 17012
subst 16987 16997 16989 17008 17013
subst 16987 16989 16934 16996 17014
refl 16982
law 17016
subst 16986 16981 16934 17015 17017
+ 16956 1
+ 16954 17009
= 17019 17020
* 234 234
* 127 17022
* 17 17023
+ 17024 5
+ 17025 1
+ 17024 8
= 17026 17027
all 17028
spec 23 16932 2283
spec 17029 16933 17030
spec 17021 5 17031
subst 16980 16982 16935 17018 17032
refl 16975
law 17034
subst 16979 16974 16935 17033 17035
+ 16957 1
+ 16951 17019
= 17037 17038
* 17 9258
+ 17040 5
+ 17041 1
+ 17040 8
= 17042 17043
all 17044
spec 23 16929 2283
spec 17045 16945 17046
spec 17039 5 17047
subst 16973 16975 16936 17036 17048
refl 16969
law 17050
subst 16972 16968 16936 17049 17051
+ 16958 1
+ 9291 17037
= 17053 17054
spec 9696 16946 9697
spec 17055 5 17056
subst 16967 16969 16937 17052 17057
refl 16963
law 17059
subst 16966 16962 16937 17058 17060
+ 16959 1
+ 6451 17053
= 17062 17063
spec 10918 16947 10919
spec 17064 5 17065
subst 16961 16963 16938 17061 17066
= 16942 42
= 16941 1
+ 16929 17
+ 64 17070
+ 51 112
* 17071 17072
+ 16951 112
+ 6451 17074
* 17075 16479
= 17076 1
+ 64 9246
+ 17078 16946
+ 6451 9291
+ 17080 1
+ 6451 9320
= 17081 17082
spec 10918 9246 10919
spec 17083 16946 17084
* 64 17072
* 17070 17072
+ 17086 17087
* 6451 16479
* 17074 16479
+ 17089 17090
= 17091 1
+ 17078 17087
+ 17080 17090
= 17094 17081
= 17090 1
+ 16929 16932
+ 17097 16933
+ 16951 16954
+ 17099 1
+ 16951 16985
= 17100 17101
spec 17045 16932 17046
spec 17102 16933 17103
* 16929 17072
* 17 17072
+ 17105 17106
* 16951 16479
* 112 16479
+ 17108 17109
= 17110 1
+ 17097 17106
+ 17099 17109
= 17113 17100
= 17109 1
+ 16346 6453
* 112 51
+ 17117 16950
= 17118 17002
spec 53 17 2283
refl 17116
law 17121
subst 17119 16346 17 17120 17122
* 112 456
+ 17117 478
= 17124 17125
* 127 8
* 127 5
+ 17128 3261
= 17127 17129
all 17130
spec 74 17 2283
spec 17131 51 17132
spec 17126 112 17133
subst 17115 17116 16933 17123 17134
refl 17112
law 17136
subst 17114 17106 16933 17135 17137
+ 1 17109
= 17110 17139
= 17108 1
* 16929 51
* 16929 112
+ 17142 17143
* 16951 51
* 16951 127
+ 17145 17146
= 17147 1
+ 16929 17143
+ 16951 17146
= 17150 16978
= 17146 1
* 6453 112
* 1 17153
* 16950 127
* 5 17155
= 17156 59
* 16950 1
* 112 3261
= 17158 17159
* 17128 1
* 127 59
= 17161 17162
all 17163
spec 86 17 2283
spec 17164 112 17165
spec 17160 112 17166
refl 17154
law 17168
subst 17157 17153 16931 17167 17169
* 16951 1
* 5 17158
= 17171 17172
spec 85 6453 9790
spec 17173 112 17174
subst 17152 17154 16932 17170 17175
refl 17149
law 17177
subst 17151 17143 16932 17176 17178
+ 1 17146
= 17147 17180
spec 53 16929 2283
refl 17144
law 17183
subst 17181 17142 16929 17182 17184
subst 17148 17149 17097 17179 17185
* 16951 456
+ 17145 17171
= 17187 17188
* 17040 8
* 17040 5
* 17040 1
+ 17191 17192
= 17190 17193
all 17194
spec 74 16929 2283
spec 17195 51 17196
spec 17189 112 17197
subst 17141 17144 17097 17186 17198
refl 17107
law 17200
subst 17140 17105 17097 17199 17201
subst 17111 17112 17098 17138 17202
* 17074 1
+ 17171 478
= 17204 17205
* 17041 1
+ 17192 59
= 17207 17208
all 17209
spec 80 16929 2283
spec 17210 17 17211
spec 17206 17072 17212
subst 17096 17107 17098 17203 17213
subst 17096 17098 16946 17104 17214
refl 17093
law 17216
subst 17095 17087 16946 17215 17217
+ 1 17090
= 17091 17219
= 17089 1
* 64 51
+ 17222 9934
* 6451 51
+ 17224 9937
= 17225 1
+ 64 9934
+ 6451 9937
= 17228 10009
refl 17227
law 17230
subst 17229 9934 9246 9979 17231
+ 1 9937
= 17225 17233
spec 53 64 2283
refl 17223
law 17236
subst 17234 17222 64 17235 17237
subst 17226 17227 17078 17232 17238
* 6451 456
+ 17224 9975
= 17240 17241
spec 10878 51 10879
spec 17242 112 17243
subst 17221 17223 17078 17239 17244
refl 17088
law 17246
subst 17220 17086 17078 17245 17247
subst 17092 17093 17079 17218 17248
* 17075 1
+ 9975 17204
= 17250 17251
spec 9991 17070 9992
spec 17252 17072 17253
subst 17077 17088 17079 17249 17254
subst 17077 17079 16948 17085 17255
* 17071 373
* 17075 335
= 17258 17250
= 335 1
+ 112 51
spec 16719 51 16720
= 1 16501
= 16501 1
s 6136
= 16505 193
add0 112
law 17267
refl 17265
law 17269
subst 17266 6136 112 17268 17270
addS 112 0
law 17272
subst 17264 17265 373 17271 17273
refl 17261
law 17275
subst 17263 17261 373 17274 17276
subst 17260 17261 17072 17262 17277
refl 17257
law 17279
subst 17259 373 17072 17278 17280
* 1 335
= 16941 17282
= 16940 1
+ 64 16929
+ 17285 17
+ 6451 16951
+ 17287 1
+ 6451 16978
= 17288 17289
spec 10918 16929 10919
spec 17290 17 17291
= 16940 14167
= 16939 1
* 1 16988
* 5 25
+ 6451 59
= 17296 17297
spec 73 5 16392
spec 17298 6453 17299
= 16939 59
= 16925 1
= 16925 42
= 3261 9834
spec 66 112 2283
spec 17304 17 17305
refl 668
law 17307
subst 17303 572 6453 17306 17308
subst 17302 9987 16988 17005 17309
refl 671
law 17311
subst 17301 668 16988 17310 17312
subst 17294 17295 17285 17300 17313
refl 672
law 17315
subst 17293 671 17285 17314 17316
subst 17284 17286 17071 17292 17317
refl 673
law 17319
subst 17283 672 17071 17318 17320
subst 17069 17257 17073 17281 17321
subst 17069 17073 16948 17256 17322
refl 674
law 17324
subst 17068 673 16948 17323 17325
subst 16944 16949 16938 17067 17326
subst 16943 674 16938 17327 17325
+ 16932 16988
+ 16929 17329
+ 9246 17330
+ 64 17331
+ 17 17332
+ 17 16950
+ 16954 17334
+ 16951 17335
+ 9291 17336
+ 6451 17337
+ 112 17338
= 17339 1
+ 17 17331
+ 64 17341
+ 112 17337
+ 6451 17343
= 17344 10009
= 17343 1
+ 17 17330
+ 9246 17347
+ 112 17336
+ 9291 17349
= 17350 9320
= 17349 1
+ 17 17329
+ 16929 17353
+ 112 17335
+ 16951 17355
= 17356 16978
= 17355 1
+ 16932 16989
+ 112 17334
+ 16954 17360
= 17361 16985
refl 17359
law 17363
subst 17362 16989 16934 16996 17364
+ 112 16985
+ 16954 113
= 17366 17367
spec 16993 16932 16994
spec 17368 16988 17369
subst 17358 17359 16935 17365 17370
refl 17354
law 17372
subst 17357 17353 16935 17371 17373
+ 112 16978
+ 16951 113
= 17375 17376
spec 16993 16929 16994
spec 17377 17329 17378
subst 17352 17354 16936 17374 17379
refl 17348
law 17381
subst 17351 17347 16936 17380 17382
+ 112 9320
+ 9291 113
= 17384 17385
spec 16993 9246 16994
spec 17386 17330 17387
subst 17346 17348 16937 17383 17388
refl 17342
law 17390
subst 17345 17341 16937 17389 17391
+ 112 10009
+ 6451 113
= 17393 17394
spec 16993 64 16994
spec 17395 17331 17396
subst 17340 17342 16938 17392 17397
= 16927 113
= 16926 1
+ 1 6485
+ 51 17401
* 17402 16988
+ 5 9256
+ 51 17404
* 17405 17334
= 17406 1
+ 9246 17097
+ 64 17408
+ 16988 17409
+ 9291 17099
+ 6451 17411
+ 17334 17412
= 17413 1
+ 16932 6453
+ 16929 17415
+ 9246 17416
+ 64 17417
+ 5 17418
+ 16954 16950
+ 16951 17420
+ 9291 17421
+ 6451 17422
+ 17 17423
= 17424 1
+ 5 17417
+ 64 17426
+ 17 17422
+ 6451 17428
= 17429 10009
= 17428 1
+ 5 17416
+ 9246 17432
+ 17 17421
+ 9291 17434
= 17435 9320
= 17434 1
+ 5 17415
+ 16929 17438
+ 17 17420
+ 16951 17440
= 17441 16978
+ 17 16985
+ 16954 25
= 17443 17444
spec 16574 16932 16575
spec 17445 6453 17446
refl 17439
law 17448
subst 17442 17438 17329 17447 17449
+ 17 16978
+ 16951 25
= 17451 17452
spec 16574 16929 16575
spec 17453 17415 17454
subst 17437 17439 17330 17450 17455
refl 17433
law 17457
subst 17436 17432 17330 17456 17458
+ 17 9320
+ 9291 25
= 17460 17461
spec 16574 9246 16575
spec 17462 17416 17463
subst 17431 17433 17331 17459 17464
refl 17427
law 17466
subst 17430 17426 17331 17465 17467
+ 17 10009
+ 6451 25
= 17469 17470
spec 16574 64 16575
spec 17471 17417 17472
subst 17425 17427 17332 17468 17473
+ 6453 17409
+ 5 17475
+ 16950 17412
+ 17 17477
= 17478 25
= 17477 1
+ 6453 17408
+ 64 17481
+ 16950 17411
+ 6451 17483
= 17484 10009
= 17483 1
+ 6453 17097
+ 9246 17487
+ 16950 17099
+ 9291 17489
= 17490 9320
= 17489 1
+ 6453 16932
+ 16929 17493
+ 16950 16954
+ 16951 17495
= 17496 16978
spec 17003 16932 17004
refl 17494
law 17499
subst 17497 17493 17415 17498 17500
+ 16950 16978
+ 16951 17001
= 17502 17503
+ 9258 8
+ 9258 1
+ 5 17506
= 17505 17507
all 17508
spec 34 6453 2283
spec 17509 16929 17510
spec 17504 16932 17511
subst 17492 17494 17416 17501 17512
refl 17488
law 17514
subst 17491 17487 17416 17513 17515
+ 16950 9320
+ 9291 17001
= 17517 17518
spec 17509 9246 17510
spec 17519 17097 17520
subst 17486 17488 17417 17516 17521
refl 17482
law 17523
subst 17485 17481 17417 17522 17524
+ 16950 10009
+ 6451 17001
= 17526 17527
spec 17509 64 17510
spec 17528 17408 17529
subst 17480 17482 17418 17525 17530
refl 17476
law 17532
subst 17479 17475 17418 17531 17533
+ 17334 1
+ 17 17001
= 17535 17536
spec 16252 6453 16253
spec 17537 17409 17538
subst 17414 17476 17419 17534 17539
subst 17414 17419 17332 17474 17540
* 51 16988
* 17401 16988
+ 17542 17543
* 51 17334
* 17404 17334
+ 17545 17546
= 17547 1
+ 16988 17543
+ 17334 17546
= 17550 17535
= 17546 1
+ 9246 16932
+ 17285 17553
+ 9291 16954
+ 17287 17555
= 17556 1
+ 16929 17553
+ 64 17558
+ 16951 17555
+ 6451 17560
= 17561 10009
+ 16951 9320
+ 9291 16978
= 17563 17564
+ 17040 1
+ 5 17566
= 17043 17567
all 17568
spec 34 16929 2283
spec 17569 9246 17570
spec 17565 16932 17571
refl 17559
law 17573
subst 17562 17558 17408 17572 17574
spec 17290 17553 17291
subst 17557 17559 17409 17575 17576
* 6485 16988
+ 17295 17578
* 5 17334
* 9256 17334
+ 17580 17581
= 17582 1
+ 17285 17578
+ 17287 17581
= 17585 17288
= 17581 1
* 6485 5
* 6485 6453
+ 17588 17589
* 9256 17
* 9256 16950
+ 17591 17592
= 17593 1
+ 9246 17589
+ 9291 17592
= 17596 9320
= 17592 1
* 112 6453
* 1 17599
* 127 16950
* 5 17601
= 17602 59
= 17601 1
* 572 112
* 3175 127
= 17606 9834
refl 17605
law 17608
subst 17607 572 6453 17306 17609
= 1 17606
* 3175 1
* 127 478
= 17612 17613
spec 9742 17 9743
spec 17614 112 17615
subst 17611 17605 17599 17616 17609
subst 17604 17605 17153 17610 17617
subst 17604 17153 16931 17167 17618
refl 17600
law 17620
subst 17603 17599 16931 17619 17621
* 9256 1
* 5 3261
= 17623 17624
spec 85 112 9790
spec 17625 6453 17626
subst 17598 17600 16932 17622 17627
refl 17595
law 17629
subst 17597 17589 16932 17628 17630
+ 1 17592
= 17593 17632
= 17591 1
* 1 148
* 5 146
= 17636 59
spec 17304 5 17305
refl 17635
law 17639
subst 17637 148 2681 17638 17640
spec 17625 5 17626
subst 17634 17635 9246 17641 17642
refl 17590
law 17644
subst 17633 17588 9246 17643 17645
subst 17594 17595 17553 17631 17646
* 9256 25
+ 17591 17623
= 17648 17649
* 6446 8
* 6446 5
* 6446 1
+ 17652 17653
= 17651 17654
all 17655
spec 74 6485 2283
spec 17656 5 17657
spec 17650 6453 17658
subst 17587 17590 17553 17647 17659
refl 17584
law 17661
subst 17586 17578 17553 17660 17662
+ 1 17581
= 17582 17664
refl 17579
law 17666
subst 17665 17295 17285 17300 17667
subst 17583 17584 17554 17663 17668
* 17404 1
+ 59 17623
= 17670 17671
spec 79 6485 16417
spec 17672 16988 17673
subst 17552 17579 17554 17669 17674
subst 17552 17554 17409 17577 17675
refl 17549
law 17677
subst 17551 17543 17409 17676 17678
+ 1 17546
= 17547 17680
= 17545 1
* 51 6453
+ 238 17683
* 51 16950
+ 2665 17685
= 17686 1
+ 5 17683
+ 17 17685
= 17689 25
spec 56 6453 2283
refl 17688
law 17692
subst 17690 17683 6453 17691 17693
+ 1 17685
= 17686 17695
refl 17684
law 17697
subst 17696 238 5 10074 17698
subst 17687 17688 16988 17694 17699
* 51 25
+ 2665 55
= 17701 17702
spec 9911 5 9912
spec 17703 6453 17704
subst 17682 17684 16988 17700 17705
refl 17544
law 17707
subst 17681 17542 16988 17706 17708
subst 17548 17549 17410 17679 17709
* 17405 1
+ 55 17670
= 17711 17712
spec 8680 17401 8681
spec 17713 16988 17714
subst 17407 17544 17410 17710 17715
subst 17407 17410 17332 17541 17716
* 17402 668
* 17405 16925
= 17719 17711
refl 17718
law 17721
subst 17720 668 16988 17310 17722
* 1 16925
= 16926 17724
= 883 1
+ 17401 51
+ 17404 51
= 17728 1
+ 51 6485
+ 1 17730
+ 5 456
= 17732 8319
spec 34 1 2283
spec 33 51 17734
spec 17733 6485 17735
+ 6485 51
+ 1 17737
+ 9256 51
+ 5 17739
= 17740 8
+ 9256 1
+ 1 9256
= 17742 17743
spec 15 6485 2283
spec 17744 51 17745
refl 17738
law 17747
subst 17741 17737 17730 17746 17748
+ 17404 1
+ 5 17742
= 17750 17751
spec 22 6485 16293
spec 17752 51 17753
subst 17729 17738 17731 17749 17754
subst 17729 17731 17402 17736 17755
s 17401
= 1 17728
+ 17401 0
s 17759
+ 17404 0
s 17761
= 17762 193
add0 17401
law 17764
refl 17760
law 17766
subst 17763 17759 17401 17765 17767
addS 17401 0
law 17769
subst 17729 17760 17757 17768 17770
refl 17727
law 17772
subst 17758 17727 17757 17771 17773
= 883 193
= 786 1
* 17072 1
* 16479 5
= 17778 1
+ 55 478
+ 238 17128
= 17781 1
+ 1 478
+ 5 17128
= 17784 8
spec 17304 1 17305
refl 17783
law 17787
subst 17785 478 6485 17786 17788
+ 1 17128
= 17781 17790
refl 17780
law 17792
subst 17791 55 1 10455 17793
subst 17782 17783 17401 17789 17794
* 16479 1
+ 55 3261
= 17796 17797
spec 8680 112 8681
spec 17798 1 17799
subst 17779 17780 17401 17795 17800
= 786 64
refl 527
law 17803
subst 17802 373 17072 17278 17804
subst 17776 17777 17401 17801 17805
refl 667
law 17807
subst 17775 527 17401 17806 17808
subst 17726 17757 17727 17774 17809
subst 17726 17727 17402 17756 17810
refl 669
law 17812
subst 17725 667 17402 17811 17813
subst 17400 17718 17403 17723 17814
subst 17400 17403 17332 17717 17815
refl 670
law 17817
subst 17399 669 17332 17816 17818
subst 16928 17333 16938 17398 17819
subst 16928 16938 674 17328 17820
gen 17821
gen 17822
gen 17823
gen 17824
mp 679 16924 17825
intro 17826
imp 646 15751
all 17828
imp 17829 89
all 17830
imp 17831 89
imp 204 17832
all 17833
spec 17833 1 2283
spec 92 1 2283
mp 92 17835 17836
intro 17837
imp 526 15751
all 17839
imp 17840 89
all 17841
imp 17842 89
imp 602 17843
imp 17833 17844
all 17845
imp 1230 657
all 17847
imp 17848 89
all 17849
imp 17850 89
imp 97 17851
ind 17833
* 6 112
s 17854
* 17855 1
* 259 0
s 17857
= 17856 17858
imp 17859 89
all 17860
imp 17861 89
imp 1230 17862
all 17863
spec 17849 0 2283
spec 181 1 2283
imp 97 186
imp 440 17867
imp 108 11949
imp 1731 17869
all 17870
spec 125 193 2283
spec 17871 0 17872
spec 17868 1 17873
mp 1230 17874 2283
mp 97 17875 4188
mp 180 17866 17876
intro 17877
dne 17878
intro 17879
gen 17880
mp 17864 17865 17881
intro 17882
intro 17883
mp 17852 17853 17884
spec 14997 5 14998
mp 102 17886 15000
mp 602 17887 2283
mp 204 2283 17888
* 14489 17
s 17890
= 15761 17891
imp 17892 89
all 17893
imp 17894 89
imp 5942 17895
all 17896
imp 17897 89
all 17898
imp 17899 89
* 607 5
= 17901 15931
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
* 736 5
= 17908 15942
imp 17909 89
all 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 5901 17915
imp 5734 17916
imp 14487 17917
imp 3477 17918
imp 14060 14537
imp 469 17920
all 17921
* 902 5
s 15967
= 17923 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 602 17931
imp 2257 17932
imp 17922 17933
imp 14533 17934
all 17935
= 456 337
imp 17937 89
all 17938
imp 17939 89
= 59 298
imp 17941 89
all 17942
imp 17943 89
imp 587 17944
imp 469 17945
all 17946
* 934 5
* 13788 1
s 17949
= 17948 17950
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 602 17957
imp 598 17958
imp 17947 17959
imp 17940 17960
all 17961
all 17962
spec 623 112 2283
spec 17963 17 17964
spec 17936 17 17965
spec 17919 5 17966
mp 583 17967 2283
mp 594 17968 2283
mp 2723 17969 2772
mp 955 17970 2283
= 7 296
imp 17972 89
all 17973
imp 17974 89
* 16072 17
s 17976
= 16104 17977
imp 17978 89
all 17979
imp 17980 89
imp 17975 17981
all 17982
imp 17983 89
all 17984
imp 17985 89
= 7 376
imp 17987 89
all 17988
imp 17989 89
* 14750 1
* 14781 17
s 17992
= 17991 17993
imp 17994 89
all 17995
imp 17996 89
imp 17990 17997
all 17998
imp 17999 89
all 18000
imp 18001 89
* 127 17977
+ 18003 17
* 16072 18004
s 18005
= 16104 18006
imp 18007 89
all 18008
imp 18009 89
imp 17975 18010
all 18011
* 17 15931
+ 18013 1
spec 18000 18014 2283
* 934 1
= 18016 5
imp 18017 89
all 18018
imp 18019 89
s 16177
* 15810 18021
* 112 18021
+ 18023 5
* 14489 18024
s 18025
= 1 18006
* 16072 1
s 18028
* 127 18029
+ 18030 1
* 16072 18031
s 18032
* 16074 18029
= 18033 18034
* 14781 1
s 18036
* 5 18037
+ 18038 1
* 14781 18039
s 18040
* 14781 5
s 18042
* 18043 18037
= 18041 18044
all 18045
spec 634 14489 2283
spec 18046 112 18047
spec 18035 5 18048
refl 18026
law 18050
subst 18027 18026 18022 18049 18051
imp 4514 89
* 16074 17977
= 16104 18054
imp 18055 89
all 18056
imp 18057 89
* 14781 234
s 18059
= 18016 18060
imp 18061 89
all 18062
imp 18063 89
* 18060 5
= 18016 18065
imp 18066 89
all 18067
imp 18068 89
imp 18064 18069
= 16024 17
imp 18071 89
all 18072
imp 18073 89
= 16024 69
imp 18075 89
all 18076
imp 18077 89
imp 18074 18078
all 18079
* 193 375
s 18081
spec 489 18082 2283
spec 18080 15810 18083
spec 18070 18021 18084
= 7 234
imp 18086 89
all 18087
imp 18088 89
= 17991 18060
imp 18090 89
all 18091
imp 18092 89
imp 16101 18093
spec 18094 1 2283
spec 209 127 15698
spec 492 1 2283
spec 491 127 18097
mp 17975 18098 2283
mp 5115 18096 18099
mp 18053 18100 2283
mp 18089 18095 18101
mp 16108 18085 18102
mp 18058 2283 18103
intro 18104
* 14781 112
s 18106
* 18060 18107
= 17991 18108
imp 18109 89
all 18110
imp 18111 89
subst 3263 1 127 2283 3408
* 376 298
s 18114
* 18115 1
= 18116 5
imp 18117 89
all 18118
imp 18119 89
* 18021 15810
= 1 18054
* 16074 1
* 1 16074
= 18123 18124
spec 66 15810 2283
spec 18125 18021 18126
refl 18022
law 18128
subst 18122 18022 18121 18127 18129
* 13758 1
= 18131 17977
imp 18132 89
all 18133
imp 18134 89
= 18116 18107
imp 18136 89
all 18137
imp 18138 89
* 18107 5
= 18116 18140
imp 18141 89
all 18142
imp 18143 89
imp 18139 18144
* 338 327
s 18146
* 18147 1
= 18148 17
imp 18149 89
all 18150
imp 18151 89
= 18148 69
imp 18153 89
all 18154
imp 18155 89
imp 18152 18156
all 18157
spec 489 13729 2283
spec 18158 18021 18159
spec 18145 15810 18160
* 13729 17
= 18162 18021
spec 18133 17 2283
mp 18163 18164 2283
intro 18165
mp 18135 18161 18166
subst 18120 18121 18022 18130 18167
subst 18112 127 1 18113 18168
mp 18058 2283 18169
intro 18170
mp 18053 18105 18171
intro 18172
dne 18173
subst 18020 18022 18026 18052 18174
intro 18175
gen 18176
mp 18012 18015 18177
intro 18178
mp 18002 2283 18179
intro 18180
gen 18181
mp 17904 2283 18182
intro 18183
dne 18184
mp 17986 2283 18185
intro 18186
gen 18187
mp 17907 17971 18188
intro 18189
dne 18190
mp 17900 2283 18191
intro 18192
gen 18193
mp 17831 17889 18194
intro 18195
dne 18196
intro 18197
intro 18198
gen 18199
mp 17846 17885 18200
mp 17834 17838 18201
intro 18202
intro 18203
gen 18204
gen 18205
mp 666 17827 18206
intro 18207
s 148
* 17 18209
+ 18210 5
* 112 18211
s 18212
= 18213 1
* 17 17
* 5 18215
* 1 18216
+ 2716 6451
+ 18217 18218
+ 51 18219
s 572
* 18221 18209
= 1 18222
= 18222 1
+ 51 6451
+ 51 2716
* 18225 18226
+ 51 6453
+ 51 2681
* 18228 18229
= 18230 1
+ 18217 6451
+ 18226 18232
* 5 16931
+ 18234 6453
+ 18229 18235
= 18236 1
+ 2716 18232
+ 51 18238
+ 2681 18235
+ 51 18240
= 18241 456
+ 18234 1
+ 2681 18243
+ 18234 2682
= 18244 18245
+ 2691 8
+ 5 2696
= 18247 18248
all 18249
spec 34 2716 2283
spec 18250 18217 18251
spec 18246 6451 18252
refl 18239
law 18254
subst 18242 18238 18219 18253 18255
+ 18229 1
+ 51 2682
= 18257 18258
spec 8321 2716 8322
spec 18259 18232 18260
subst 18237 18239 18220 18256 18261
* 51 18226
* 6451 18226
+ 18263 18264
* 51 18229
* 6453 18229
+ 18266 18267
= 18268 1
+ 18226 18264
+ 18229 18267
= 18271 18257
= 18267 1
+ 6451 18217
+ 6453 1
+ 1 6453
= 18275 18276
spec 15 6451 2283
spec 18277 18217 18278
* 6451 2716
+ 17224 18280
* 6453 51
* 6453 2681
+ 18282 18283
= 18284 1
+ 6451 18280
+ 6453 18283
= 18287 18275
= 18283 1
* 1 18215
* 5 18290
* 5 16930
* 17 18292
= 18293 1
* 64 18215
spec 9977 18215 9978
* 59 18215
* 69 16930
* 1 16930
= 18298 18299
refl 18297
law 18301
subst 18300 59 64 3521 18302
= 1 18298
spec 84 18215 10024
subst 18304 18297 18291 18305 18302
subst 18294 18297 18295 18303 18306
subst 18294 18295 18217 18296 18307
* 17 2716
* 5 18309
* 112 2681
* 17 18311
= 18312 70
= 18311 1
* 2716 17
* 2681 1
* 5 478
= 18316 18317
spec 85 17 9790
spec 18318 17 18319
* 70 17
* 148 112
= 18322 6485
spec 6508 1 6509
refl 18321
law 18325
subst 18323 70 2716 18324 18326
= 1 18322
spec 17164 1 17165
spec 6476 17 18329
subst 18328 18321 18309 18330 18326
subst 18314 18321 18315 18327 18331
subst 18314 18315 18290 18320 18332
refl 18310
law 18334
subst 18313 18309 18290 18333 18335
spec 6519 2716 6520
subst 18289 18310 18291 18336 18337
subst 18289 18291 18217 18308 18338
refl 18286
law 18340
subst 18288 18280 18217 18339 18341
+ 1 18283
= 18284 18343
spec 53 6451 2283
refl 18281
law 18346
subst 18344 17224 6451 18345 18347
subst 18285 18286 18274 18342 18348
* 6453 456
+ 18282 6517
= 18350 18351
* 16950 8
* 16950 5
+ 18354 17158
= 18353 18355
all 18356
spec 74 6451 2283
spec 18357 51 18358
spec 18352 2716 18359
subst 18273 18281 18274 18349 18360
subst 18273 18274 18232 18279 18361
refl 18270
law 18363
subst 18272 18264 18232 18362 18364
+ 1 18267
= 18268 18366
= 18266 1
* 51 51
* 51 2716
+ 18369 18370
* 51 2681
+ 18369 18372
= 18373 1
+ 51 18370
+ 51 18372
= 18376 456
spec 56 2716 2283
refl 18375
law 18379
subst 18377 18370 2716 18378 18380
+ 1 18372
= 18373 18382
spec 56 51 2283
refl 18371
law 18385
subst 18383 18369 51 18384 18386
subst 18374 18375 18226 18381 18387
* 51 456
+ 18369 55
= 18389 18390
spec 9911 51 9912
spec 18391 2716 18392
subst 18368 18371 18226 18388 18393
refl 18265
law 18395
subst 18367 18263 18226 18394 18396
subst 18269 18270 18233 18365 18397
* 18228 1
+ 55 6517
= 18399 18400
spec 8680 6451 8681
spec 18401 18226 18402
subst 18231 18265 18233 18398 18403
subst 18231 18233 18220 18262 18404
* 18225 625
* 18228 18209
= 18407 18399
= 18209 1
+ 2716 51
+ 1 2681
= 2682 18411
spec 15 2716 2283
spec 18412 51 18413
s 2716
+ 2681 51
= 1 18416
= 18416 1
+ 2716 0
s 18419
+ 2681 0
s 18421
= 18422 193
add0 2716
law 18424
refl 18420
law 18426
subst 18423 18419 2716 18425 18427
addS 2716 0
law 18429
subst 18418 18420 18415 18428 18430
refl 18410
law 18432
subst 18417 18410 18415 18431 18433
= 18209 193
refl 625
law 18436
subst 18435 70 2716 18324 18437
subst 18409 18415 18410 18434 18438
subst 18409 18410 18226 18414 18439
refl 18406
law 18441
subst 18408 625 18226 18440 18442
* 1 18209
= 18222 18444
= 18221 1
+ 6451 51
spec 18277 51 18278
s 6451
+ 6453 51
= 1 18450
= 18450 1
+ 6451 0
s 18453
+ 6453 0
s 18455
= 18456 193
add0 6451
law 18458
refl 18454
law 18460
subst 18457 18453 6451 18459 18461
addS 6451 0
law 18463
subst 18452 18454 18449 18462 18464
refl 18447
law 18466
subst 18451 18447 18449 18465 18467
= 18221 193
refl 630
law 18470
subst 18469 69 6451 6510 18471
subst 18446 18449 18447 18468 18472
subst 18446 18447 18225 18448 18473
refl 631
law 18475
subst 18445 630 18225 18474 18476
subst 18224 18406 18227 18443 18477
subst 18224 18227 18220 18405 18478
subst 18223 631 18220 18479 18476
+ 18219 51
+ 2681 6453
+ 18234 18482
+ 18483 51
= 18484 1
+ 51 18218
+ 18217 18486
+ 18234 456
+ 51 18243
= 18488 18489
* 17 16953
+ 18491 8
+ 18491 1
+ 5 18493
= 18492 18494
all 18495
spec 34 18217 2283
spec 18496 51 18497
spec 18490 18218 18498
+ 18218 51
+ 18217 18500
+ 18482 51
+ 18234 18502
= 18503 18243
= 18502 1
+ 2716 18225
+ 2681 456
= 18507 18258
spec 18250 51 18251
spec 18508 6451 18509
+ 2716 18447
+ 2681 18450
= 18512 2682
refl 18511
law 18514
subst 18513 18447 18225 18448 18515
+ 18482 1
+ 2681 18275
= 18517 18518
+ 2691 5
+ 18520 1
= 18521 18247
all 18522
spec 23 2716 2283
spec 18523 6451 18524
spec 18519 51 18525
subst 18505 18511 18506 18516 18526
subst 18505 18506 18486 18510 18527
refl 18501
law 18529
subst 18504 18500 18486 18528 18530
+ 18483 1
+ 18234 18517
= 18532 18533
+ 18491 5
+ 18535 1
= 18536 18492
all 18537
spec 23 18217 2283
spec 18538 18218 18539
spec 18534 51 18540
subst 18485 18501 18487 18531 18541
subst 18485 18487 18220 18499 18542
s 18219
= 1 18484
+ 18219 0
s 18546
+ 18483 0
s 18548
= 18549 193
add0 18219
law 18551
refl 18547
law 18553
subst 18550 18546 18219 18552 18554
addS 18219 0
law 18556
subst 18485 18547 18544 18555 18557
refl 18481
law 18559
subst 18545 18481 18544 18558 18560
= 18213 193
= 18212 1
* 1 6451
+ 18564 5
+ 1 18565
* 17 18566
* 5 6453
+ 18568 17
+ 5 18569
* 112 18570
= 18571 1
* 17 18565
+ 70 18573
* 112 18569
+ 148 18575
= 18576 1
+ 2716 18573
+ 2681 18575
= 18579 2682
= 18575 1
* 17 18564
+ 18582 69
* 112 18568
+ 18584 572
= 18585 1
+ 18217 69
+ 18234 572
= 18588 18243
refl 18587
law 18590
subst 18589 69 6451 6510 18591
+ 1 572
= 18585 18593
= 18584 1
* 17 6451
* 1 18596
* 5 17599
= 18598 59
= 17599 1
* 6451 17
spec 6519 17 6520
* 69 17
= 17605 6485
refl 18603
law 18605
subst 18604 69 6451 6510 18606
= 1 17605
* 572 1
* 112 70
= 18609 18610
spec 17164 5 17165
spec 18611 17 18612
subst 18608 18603 18596 18613 18606
subst 18600 18603 18601 18607 18614
subst 18600 18601 18216 18602 18615
refl 18597
law 18617
subst 18599 18596 18216 18616 18618
* 2716 6451
spec 18318 6451 18319
* 70 6451
* 148 6453
= 18623 16929
refl 18622
law 18625
subst 18624 70 2716 18324 18626
= 1 18623
spec 6476 6451 18329
subst 18628 18622 18582 18629 18626
subst 18595 18622 18620 18627 18630
subst 18595 18620 18597 18621 18631
subst 18595 18597 18217 18619 18632
refl 18583
law 18634
subst 18594 18582 18217 18633 18635
subst 18586 18587 18232 18592 18636
+ 18568 1
* 112 18638
+ 18584 478
= 18639 18640
spec 17131 18564 17132
spec 18641 5 18642
subst 18581 18583 18232 18637 18643
refl 18578
law 18645
subst 18580 18573 18232 18644 18646
+ 1 18575
= 18576 18648
refl 18574
law 18650
subst 18649 70 2716 18324 18651
subst 18577 18578 18238 18647 18652
spec 17131 1 17132
spec 10436 18565 18654
subst 18572 18574 18238 18653 18655
subst 18572 18238 18219 18253 18656
= 18212 478
= 18211 1
+ 18565 1
+ 18569 5
= 18661 1
+ 18564 13
+ 18568 8
+ 5 18638
= 18664 18665
* 17 16950
+ 18667 8
+ 18667 1
+ 5 18669
= 18668 18670
all 18671
spec 34 18564 2283
spec 18672 1 18673
spec 18666 5 18674
+ 18564 8
+ 18568 18
= 18677 18638
refl 18676
law 18679
subst 18678 8 13 16532 18680
+ 18569 1
+ 18568 25
= 18682 18683
+ 18667 5
+ 18685 1
= 18686 18668
all 18687
spec 23 18564 2283
spec 18688 5 18689
spec 18684 1 18690
subst 18662 18676 18663 18681 18691
subst 18662 18663 18566 18675 18692
= 18211 13
= 18210 1
* 5 18226
* 17 18229
= 18697 1
+ 5 18564
spec 15724 18564 15725
* 5 2716
+ 6366 18701
* 17 2681
+ 16346 18703
= 18704 1
+ 5 18701
+ 17 18703
= 18707 25
= 18703 1
* 64 17
spec 9977 17 9978
* 59 17
* 69 112
= 18713 6485
refl 18712
law 18715
subst 18714 59 64 3521 18716
= 1 18713
spec 84 17 10024
subst 18718 18712 18701 18719 18716
subst 18709 18712 18710 18717 18720
subst 18709 18710 18564 18711 18721
refl 18706
law 18723
subst 18708 18701 18564 18722 18724
+ 1 18703
= 18704 18726
refl 18702
law 18728
subst 18727 6366 5 16364 18729
subst 18705 18706 18699 18725 18730
spec 16371 2716 16372
subst 18698 18702 18699 18731 18732
subst 18698 18699 18565 18700 18733
= 18210 70
refl 626
law 18736
subst 18735 625 18226 18440 18737
subst 18695 18696 18565 18734 18738
refl 627
law 18740
subst 18694 626 18565 18739 18741
subst 18659 18660 18566 18693 18742
refl 628
law 18744
subst 18658 627 18566 18743 18745
subst 18563 18567 18219 18657 18746
refl 629
law 18748
subst 18562 628 18219 18747 18749
subst 18214 18544 18481 18561 18750
subst 18214 18481 18220 18543 18751
subst 18214 18220 631 18480 18752
gen 18753
gen 18754
gen 18755
mp 635 18208 18756
intro 18757
* 13119 5
* 13729 1
s 18760
= 18759 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
= 58 234
imp 18769 89
all 18770
spec 14486 193 2283
spec 460 1 2283
mp 460 18772 18773
imp 853 186
imp 14353 18775
spec 17871 17 17872
spec 18776 112 18777
+ 193 5
= 18779 17
spec 644 5 2283
+ 6 17
= 18782 1
+ 51 13
+ 168 5
= 1 18785
= 18785 1
+ 51 17
+ 18788 5
= 18789 1
+ 51 18
= 18791 456
refl 8319
law 18793
subst 18792 8 13 16532 18794
+ 18788 1
+ 51 25
= 18796 18797
spec 8321 5 8322
spec 18798 1 18799
subst 18790 8319 18784 18795 18800
= 18785 13
= 168 1
+ 5 51
spec 15724 51 15725
+ 17 51
= 1 18806
= 18806 1
s 6126
s 6128
= 18810 193
refl 18809
law 18812
subst 18811 6126 5 6361 18813
addS 5 0
law 18815
subst 18808 18809 6 18814 18816
refl 18804
law 18818
subst 18807 18804 6 18817 18819
subst 18803 18804 8317 18805 18820
refl 7
law 18822
subst 18802 6 8317 18821 18823
subst 18787 8318 18784 18801 18824
subst 18786 7 18784 18825 18823
+ 456 5
spec 8321 1 8322
spec 8320 5 18828
= 18782 42
= 6 1
+ 1 51
spec 15 1 2283
spec 14 51 18833
= 1 18804
= 18804 1
+ 1 0
s 18837
= 18809 193
add0 1
law 18840
refl 18838
law 18842
subst 18839 18837 1 18841 18843
addS 1 0
law 18845
subst 18836 18838 193 18844 18846
refl 18832
law 18848
subst 18835 18832 193 18847 18849
subst 18831 18832 456 18834 18850
refl 18779
law 18852
subst 18830 193 456 18851 18853
subst 18783 18827 18784 18829 18854
subst 18783 18784 7 18826 18855
subst 18783 7 17 2283 18856
mp 18780 18781 18857
intro 18858
mp 646 18778 18859
mp 1770 18860 2283
mp 5901 18774 18861
* 14632 5
s 18131
= 18863 18864
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
* 13119 1
* 13118 13118
* 13118 18873
s 18874
= 18872 18875
imp 18876 89
all 18877
= 456 13118
imp 18879 89
all 18880
imp 18881 89
spec 570 603 2283
spec 7302 234 7303
mp 7292 18884 7305
mp 14533 18885 2283
mp 18882 18883 18886
* 296 298
s 18888
* 18889 5
s 18116
= 18890 18891
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
* 335 17
* 335 14631
* 18899 18900
+ 18901 5
* 14632 18902
= 18903 18864
imp 18904 89
all 18905
imp 18906 89
* 373 13118
* 11360 18908
+ 18909 1
spec 18896 18910 2283
* 13119 18910
* 13729 18909
s 18913
= 18912 18914
spec 18905 18909 2283
= 18903 1
* 13119 18909
+ 18918 18872
* 14632 18901
+ 18920 18863
= 18921 1
+ 18918 18875
* 14631 14631
* 14631 18924
s 18925
+ 18920 18926
= 18927 1
* 735 18909
s 18929
+ 18918 18930
* 13667 18901
s 18932
+ 18920 18933
= 18934 1
+ 13119 735
* 18936 18909
s 18937
+ 14632 13667
* 18939 18901
s 18940
* 1 18901
s 18942
= 18941 18943
= 1 13758
= 13758 1
+ 373 168
* 18947 375
s 18948
+ 335 373
* 18950 337
s 18951
= 18952 1
+ 13118 735
s 18954
= 1 18939
+ 14632 1
+ 14631 1
s 18958
= 18957 18959
spec 11 13118 2283
spec 18960 735 18961
refl 18936
law 18963
subst 18956 18936 18955 18962 18964
= 18952 193
* 18950 1
+ 789 527
= 18967 18968
+ 296 5
* 18970 1
+ 7434 59
= 18971 18972
all 18973
spec 80 373 2283
spec 18974 168 18975
spec 18969 375 18976
refl 18949
law 18978
subst 18966 18948 18954 18977 18979
subst 18953 18955 18936 18965 18980
s 7101
= 13758 18982
s 1455
= 1 18950
addS 373 17
law 18986
refl 18947
law 18988
subst 18985 18947 18984 18987 18989
= 296 193
+ 335 112
= 1 18992
refl 1455
law 18994
subst 18993 1455 127 2283 18995
refl 335
law 18997
subst 18991 127 1455 18996 18998
subst 16500 18984 18947 18990 18999
refl 13729
law 19001
subst 18983 335 18947 19000 19002
subst 18946 18949 18936 18981 19003
subst 18945 13729 18936 19004 19002
refl 18938
law 19006
subst 18944 18936 13729 19005 19007
+ 18918 18929
s 19009
+ 18920 18932
s 19011
= 19012 193
= 1 18940
* 18939 1
* 14632 1
* 13667 1
+ 19016 19017
= 19015 19018
+ 18889 5
* 19020 1
* 18889 1
+ 19022 59
= 19021 19023
all 19024
spec 80 13119 2283
spec 19025 735 19026
spec 19019 18909 19027
refl 18937
law 19029
subst 19014 18937 19009 19028 19030
refl 19010
law 19032
subst 19013 19009 18937 19031 19033
addS 18918 18929
law 19035
subst 18935 19010 18938 19034 19036
subst 18935 18938 18914 19008 19037
+ 18920 193
= 18927 19039
= 1 18932
= 18932 1
* 168 11360
* 375 18908
* 19043 19044
* 337 18900
* 1 19046
= 19047 18925
* 373 18899
= 1 19049
= 19049 1
* 373 273
* 335 12884
= 19053 789
refl 19052
law 19055
subst 19054 273 375 2283 19056
+ 18568 2681
+ 6451 19058
+ 5 19059
= 1 19053
= 19053 1
+ 5 6451
* 17072 19063
* 16479 16933
= 19065 1
+ 19063 19058
+ 16933 1
+ 17 18275
= 19068 19069
spec 16252 6451 16253
spec 19070 19058 19071
* 51 19063
* 112 19063
+ 19073 19074
* 51 16933
* 127 16933
+ 19076 19077
= 19078 1
+ 19063 19074
+ 16933 19077
= 19081 19068
= 19077 1
+ 2681 18568
+ 1 2691
= 2696 19085
spec 15 2681 2283
spec 19086 18568 19087
* 112 6451
+ 148 19089
* 127 6453
+ 146 19091
= 19092 1
+ 2681 19089
+ 2691 19091
= 19095 2696
= 19091 1
* 5 572
* 17 3175
= 19099 70
refl 19098
law 19101
subst 19100 572 6453 17306 19102
* 2681 17
* 2691 1
* 17 3261
= 19105 19106
spec 6477 112 6478
spec 19107 17 19108
* 148 17
* 146 112
= 19111 6485
refl 19110
law 19113
subst 19112 148 2681 17638 19114
= 1 19111
* 146 1
* 127 70
= 19117 19118
spec 9742 5 9743
spec 19119 17 19120
subst 19116 19110 19089 19121 19114
subst 19097 19110 19104 19115 19122
subst 19097 19104 19098 19109 19123
subst 19097 19098 18568 19103 19124
refl 19094
law 19126
subst 19096 19089 18568 19125 19127
+ 1 19091
= 19092 19129
refl 19090
law 19131
subst 19130 148 2681 17638 19132
subst 19093 19094 19084 19128 19133
* 127 25
+ 146 3261
= 19135 19136
* 234 8
+ 6481 9793
= 19138 19139
all 19140
spec 74 112 2283
spec 19141 5 19142
spec 19137 6451 19143
subst 19083 19090 19084 19134 19144
subst 19083 19084 19058 19088 19145
refl 19080
law 19147
subst 19082 19074 19058 19146 19148
+ 1 19077
= 19078 19150
= 19076 1
* 51 6451
+ 238 19153
+ 2665 17683
= 19155 1
+ 5 19153
+ 17 17683
= 19158 25
spec 56 6451 2283
refl 19157
law 19161
subst 19159 19153 6451 19160 19162
+ 1 17683
= 19155 19164
refl 19154
law 19166
subst 19165 238 5 10074 19167
subst 19156 19157 19063 19163 19168
spec 17703 6451 17704
subst 19152 19154 19063 19169 19170
refl 19075
law 19172
subst 19151 19073 19063 19171 19173
subst 19079 19080 19067 19149 19174
spec 17798 19063 17799
subst 19066 19075 19067 19175 19176
subst 19066 19067 19060 19072 19177
* 17072 273
* 16479 12884
= 19180 17796
= 12884 1
* 18788 5
* 17072 17
= 19184 1
+ 238 69
+ 2665 572
= 19187 1
+ 5 69
+ 17 572
= 19190 25
refl 19189
law 19192
subst 19191 69 6451 6510 19193
= 19187 18593
refl 19186
law 19196
subst 19195 238 5 10074 19197
subst 19188 19189 19063 19194 19198
= 17777 17780
spec 8680 17 8681
spec 19200 5 19201
subst 19185 19186 19063 19199 19202
= 12884 2716
= 373 1
spec 14168 51 14169
= 1 17261
= 17261 1
= 17265 193
add0 17
law 19210
refl 18810
law 19212
subst 19209 6128 17 19211 19213
addS 17 0
law 19215
subst 19208 18810 168 19214 19216
refl 18806
law 19218
subst 19207 18806 168 19217 19219
subst 19205 18806 18788 19206 19220
refl 273
law 19222
subst 19204 168 18788 19221 19223
subst 19182 19183 19063 19203 19224
refl 19179
law 19226
subst 19181 273 19063 19225 19227
* 1 12884
= 19053 19229
subst 19230 373 17072 17278 19056
subst 19062 19179 19064 19228 19231
subst 19062 19064 19060 19178 19232
subst 19061 19052 19060 19233 19056
+ 5 2681
* 18788 19235
+ 17 2691
* 17072 19237
= 19238 1
+ 6451 18568
+ 19235 19240
+ 6453 18667
+ 19237 19242
= 19243 1
+ 2681 19240
+ 5 19245
+ 2691 19242
+ 17 19247
= 19248 25
= 19247 1
+ 6451 19084
+ 2691 18667
+ 6453 19252
= 19253 18275
refl 19251
law 19255
subst 19254 19084 19058 19088 19256
+ 2691 18275
+ 6453 2696
= 19258 19259
+ 9247 8
+ 9247 1
+ 5 19262
= 19261 19263
all 19264
spec 34 2681 2283
spec 19265 6451 19266
spec 19260 18568 19267
subst 19250 19251 19059 19257 19268
refl 19246
law 19270
subst 19249 19245 19059 19269 19271
+ 19237 1
+ 17 2696
= 19273 19274
spec 16252 2681 16253
spec 19275 19240 19276
subst 19244 19246 19060 19272 19277
* 51 19235
* 17 19235
+ 19279 19280
* 51 19237
* 112 19237
+ 19282 19283
= 19284 1
+ 19235 19280
+ 19237 19283
= 19287 19273
= 19283 1
+ 69 18703
* 112 2691
+ 572 19291
= 19292 1
+ 6451 18703
+ 6453 19291
= 19295 18275
= 19291 1
* 6451 112
spec 6519 112 6520
* 572 127
= 19300 9834
refl 18713
law 19302
subst 19301 69 6451 6510 19303
= 1 19300
spec 18611 112 18612
subst 19305 18713 18703 19306 19303
subst 19297 18713 19298 19304 19307
subst 19297 19298 18568 19299 19308
refl 19294
law 19310
subst 19296 18703 18568 19309 19311
+ 1 19291
= 19292 19313
refl 19290
law 19315
subst 19314 69 6451 6510 19316
subst 19293 19294 19240 19312 19317
* 112 25
+ 572 478
= 19319 19320
spec 17131 5 17132
spec 19321 2681 19322
subst 19289 19290 19240 19318 19323
refl 19286
law 19325
subst 19288 19280 19240 19324 19326
+ 1 19283
= 19284 19328
= 19282 1
+ 238 18372
* 51 2691
+ 2665 19332
= 19333 1
+ 5 18372
+ 17 19332
= 19336 25
spec 56 2681 2283
refl 19335
law 19339
subst 19337 18372 2681 19338 19340
+ 1 19332
= 19333 19342
refl 19331
law 19344
subst 19343 238 5 10074 19345
subst 19334 19335 19235 19341 19346
spec 17703 2681 17704
subst 19330 19331 19235 19347 19348
refl 19281
law 19350
subst 19329 19279 19235 19349 19351
subst 19285 19286 19241 19327 19352
spec 19200 19235 19201
subst 19239 19281 19241 19353 19354
subst 19239 19241 19060 19278 19355
* 18788 11360
* 17072 18899
= 19358 17777
= 18899 1
* 17072 5
* 16479 17
= 19362 1
+ 238 148
+ 2665 146
= 19365 1
+ 5 148
+ 17 146
= 19368 25
refl 19367
law 19370
subst 19369 148 2681 17638 19371
+ 1 146
= 19365 19373
refl 19364
law 19375
subst 19374 238 5 10074 19376
subst 19366 19367 19235 19372 19377
spec 17798 5 17799
subst 19363 19364 19235 19378 19379
= 18899 2716
refl 11360
law 19382
subst 19381 373 17072 17278 19383
subst 19360 19361 19235 19380 19384
refl 19357
law 19386
subst 19359 11360 19235 19385 19387
* 1 18899
= 19049 19389
refl 19043
law 19391
subst 19390 168 18788 19221 19392
subst 19051 19357 19236 19388 19393
subst 19051 19236 19060 19356 19394
subst 19051 19060 19052 19234 19395
subst 19051 19052 13118 19057 19396
subst 19050 19043 13118 19397 19392
* 14631 1
= 19399 18925
= 1 19046
= 19046 1
* 375 373
* 19403 13118
* 337 335
* 19405 14631
* 1 14631
= 19406 19407
spec 7115 373 7116
refl 19404
law 19410
subst 19408 19403 13118 19409 19411
= 1 19406
* 19405 1
* 337 789
= 19414 19415
spec 7146 373 7147
spec 19416 13118 19417
subst 19413 19404 19044 19418 19411
subst 19402 19404 18873 19412 19419
refl 19044
law 19421
subst 19401 19044 18873 19420 19422
refl 18874
law 19424
subst 19400 18873 19044 19423 19425
subst 19048 13118 19043 19398 19426
* 18899 1
* 13667 19428
* 19049 6434
= 19429 19430
* 13713 59
* 786 10289
= 19432 19433
all 19434
* 8594 59
* 1376 70
= 19436 19437
all 19438
all 19439
spec 578 168 2283
spec 19440 375 19441
spec 19435 11360 19442
spec 19431 18908 19443
subst 19042 19045 18874 19427 19444
refl 18929
law 19446
subst 19041 18929 18874 19445 19447
refl 18923
law 19449
subst 19040 18874 18929 19448 19450
subst 18928 18931 18914 19038 19451
+ 18920 1
= 18921 19453
refl 18919
law 19455
subst 19454 18872 18875 2283 19456
subst 18922 18923 18914 19452 19457
+ 18901 1
* 14632 19459
+ 18920 19016
= 19460 19461
* 18889 8
+ 18890 19022
= 19463 19464
all 19465
spec 74 13119 2283
spec 19466 18909 19467
spec 19462 1 19468
subst 18917 18919 18914 19458 19469
mp 18915 18916 19470
intro 19471
mp 18907 18911 19472
intro 19473
mp 18898 2283 19474
intro 19475
gen 19476
mp 18878 18887 19477
intro 19478
dne 19479
mp 18871 2283 19480
intro 19481
gen 19482
mp 18771 18862 19483
intro 19484
dne 19485
mp 18768 2283 19486
intro 19487
gen 19488
mp 601 2283 19489
intro 19490
dne 19491
intro 19492
intro 19493
intro 19494
intro 19495
gen 19496
gen 19497
gen 19498
gen 19499
mp 624 18758 19500
intro 19501
* 3175 69
= 19503 1
* 112 83
* 112 69
* 127 19506
= 19507 1
* 112 9976
* 146 148
= 1 19510
spec 19119 70 19120
refl 574
law 19513
subst 19511 574 19509 19512 19514
= 19507 3261
= 19506 1
* 17 148
= 1 19518
= 19518 1
= 19518 70
refl 9976
law 19522
subst 19521 70 2716 18324 19523
subst 19520 18701 18564 18722 19524
subst 19519 9976 18564 19525 19523
* 17 64
= 19089 1
* 1 69
= 19098 59
refl 19529
law 19531
subst 19530 69 6451 6510 19532
* 2716 5
spec 18318 5 18319
* 70 5
= 19110 2716
refl 19536
law 19538
subst 19537 70 2716 18324 19539
= 1 19110
spec 6476 5 18329
subst 19541 19536 19527 19542 19539
subst 19528 19536 19534 19540 19543
subst 19528 19534 19529 19535 19544
subst 19528 19529 18564 19533 19545
= 19506 478
refl 83
law 19548
subst 19547 59 64 3521 19549
subst 19517 19527 18564 19546 19550
subst 19517 18564 9976 19526 19551
refl 19505
law 19553
subst 19516 83 9976 19552 19554
subst 19508 19509 574 19515 19555
spec 17614 59 17615
subst 19504 19505 574 19556 19557
gen 19558
gen 19559
gen 19560
gen 19561
mp 579 19502 19562
intro 19563
spec 561 1 2283
mp 469 19565 2283
* 17 18215
s 19567
= 1403 19568
imp 19569 89
all 19570
imp 19571 89
s 59
* 6 19573
= 19574 565
spec 19570 19573 2283
s 64
* 193 19577
* 1 1
* 1 19579
s 19580
= 19578 19581
subst 2780 5 193 2283 3153
* 6 5
s 19584
* 13355 19585
= 19586 1
+ 19579 19580
+ 19579 19588
+ 19579 19589
+ 1 19590
+ 1 19591
+ 1 19592
+ 51 19593
+ 51 19594
* 193 193
* 193 19596
s 19597
* 6 6
* 6 19599
s 19600
= 1 19601
= 19601 1
+ 19594 51
+ 563 564
+ 563 19605
+ 563 19606
+ 5 19607
+ 5 19608
+ 5 19609
+ 51 19610
+ 19611 51
= 19612 1
+ 19593 51
+ 51 19614
+ 19610 51
+ 51 19616
= 19617 456
= 19616 1
+ 51 19592
+ 1 19620
spec 17733 19592 17735
+ 19592 51
+ 1 19623
+ 19609 51
+ 5 19625
= 19626 8
= 19625 1
+ 51 19591
+ 1 19629
spec 17733 19591 17735
+ 19591 51
+ 1 19632
+ 19608 51
+ 5 19634
= 19635 8
= 19634 1
+ 51 19590
+ 1 19638
spec 17733 19590 17735
+ 19590 51
+ 1 19641
+ 19607 51
+ 5 19643
= 19644 8
= 19643 1
+ 51 19589
+ 19579 19647
+ 563 456
+ 563 1
+ 51 19650
= 19649 19651
+ 18215 8
+ 18215 1
+ 5 19654
= 19653 19655
all 19656
spec 34 19579 2283
spec 19657 51 19658
spec 19652 19589 19659
+ 19589 51
+ 19579 19661
+ 19606 51
+ 563 19663
= 19664 19650
= 19663 1
+ 51 19588
+ 19579 19667
spec 19652 19588 19659
+ 19588 51
+ 19579 19670
+ 19605 51
+ 563 19672
= 19673 19650
= 19672 1
+ 51 19580
+ 19579 19676
spec 19652 19580 19659
+ 19580 51
+ 19579 19679
+ 564 51
+ 563 19681
= 19682 19650
+ 564 1
+ 1 564
= 19684 19685
spec 15 19580 2283
spec 19686 51 19687
refl 19680
law 19689
subst 19683 19679 19676 19688 19690
+ 19605 1
+ 563 19684
= 19692 19693
+ 18215 5
+ 19695 1
= 19696 19653
all 19697
spec 23 19579 2283
spec 19698 19580 19699
spec 19694 51 19700
subst 19675 19680 19677 19691 19701
subst 19675 19677 19667 19678 19702
refl 19671
law 19704
subst 19674 19670 19667 19703 19705
+ 19606 1
+ 563 19692
= 19707 19708
spec 19698 19588 19699
spec 19709 51 19710
subst 19666 19671 19668 19706 19711
subst 19666 19668 19647 19669 19712
refl 19662
law 19714
subst 19665 19661 19647 19713 19715
+ 19607 1
+ 563 19707
= 19717 19718
spec 19698 19589 19699
spec 19719 51 19720
subst 19646 19662 19648 19716 19721
subst 19646 19648 19638 19660 19722
refl 19642
law 19724
subst 19645 19641 19638 19723 19725
+ 19608 1
+ 5 19717
= 19727 19728
spec 22 19590 16293
spec 19729 51 19730
subst 19637 19642 19639 19726 19731
subst 19637 19639 19629 19640 19732
refl 19633
law 19734
subst 19636 19632 19629 19733 19735
+ 19609 1
+ 5 19727
= 19737 19738
spec 22 19591 16293
spec 19739 51 19740
subst 19628 19633 19630 19736 19741
subst 19628 19630 19620 19631 19742
refl 19624
law 19744
subst 19627 19623 19620 19743 19745
+ 19610 1
+ 5 19737
= 19747 19748
spec 22 19592 16293
spec 19749 51 19750
subst 19619 19624 19621 19746 19751
subst 19619 19621 19594 19622 19752
refl 19615
law 19754
subst 19618 19614 19594 19753 19755
+ 19611 1
+ 51 19747
= 19757 19758
spec 8321 19593 8322
spec 19759 51 19760
subst 19613 19615 19595 19756 19761
s 19594
= 1 19612
+ 19594 0
s 19765
+ 19611 0
s 19767
= 19768 193
add0 19594
law 19770
refl 19766
law 19772
subst 19769 19765 19594 19771 19773
addS 19594 0
law 19775
subst 19613 19766 19763 19774 19776
refl 19604
law 19778
subst 19764 19604 19763 19777 19779
= 19601 193
= 19600 1
+ 1 19579
+ 1 19783
+ 51 19784
* 456 19785
+ 5 563
+ 5 19787
+ 51 19788
* 8317 19789
= 19790 1
+ 1 19589
+ 19785 19792
+ 5 19606
+ 19789 19794
= 19795 1
+ 19784 19792
+ 51 19797
+ 19788 19794
+ 51 19799
= 19800 456
= 19799 1
+ 19783 19792
+ 1 19803
+ 19787 19794
+ 5 19805
= 19806 8
= 19805 1
+ 19579 19792
+ 1 19809
+ 563 19794
+ 5 19811
= 19812 8
+ 563 8
+ 5 19650
= 19814 19815
spec 19657 1 19658
spec 19816 19589 19817
refl 19810
law 19819
subst 19813 19809 19591 19818 19820
+ 19787 1
= 19822 19815
spec 22 19579 16293
spec 19823 19792 19824
subst 19808 19810 19592 19821 19825
refl 19804
law 19827
subst 19807 19803 19592 19826 19828
+ 19788 1
+ 5 19822
= 19830 19831
spec 22 19783 16293
spec 19832 19792 19833
subst 19802 19804 19593 19829 19834
refl 19798
law 19836
subst 19801 19797 19593 19835 19837
+ 19789 1
+ 51 19830
= 19839 19840
spec 8321 19784 8322
spec 19841 19792 19842
subst 19796 19798 19594 19838 19843
* 51 19785
* 1 19785
+ 19845 19846
* 51 19789
* 5 19789
+ 19848 19849
= 19850 1
+ 19785 19846
+ 19789 19849
= 19853 19839
= 19849 1
* 1 19784
+ 52 19856
* 5 19788
+ 6366 19858
= 19859 1
+ 1 19856
+ 5 19858
= 19862 8
= 19858 1
* 1 19783
+ 19579 19865
* 5 19787
+ 563 19867
= 19868 19650
* 5 8
+ 563 59
= 19870 19871
spec 73 1 16392
spec 19872 19579 19873
refl 19866
law 19875
subst 19869 19865 19588 19874 19876
spec 19872 19783 19873
subst 19864 19866 19589 19877 19878
refl 19861
law 19880
subst 19863 19856 19589 19879 19881
+ 1 19858
= 19859 19883
refl 19857
law 19885
subst 19884 52 1 6369 19886
subst 19860 19861 19792 19882 19887
spec 16406 19784 16407
subst 19855 19857 19792 19888 19889
refl 19852
law 19891
subst 19854 19846 19792 19890 19892
+ 1 19849
= 19850 19894
= 19848 1
* 51 19784
+ 18369 19897
* 51 19788
+ 18369 19899
= 19900 1
+ 51 19897
+ 51 19899
= 19903 456
= 19899 1
* 51 19783
+ 55 19906
* 51 19787
+ 238 19908
= 19909 1
+ 1 19906
+ 5 19908
= 19912 8
= 19908 1
* 51 19579
+ 55 19915
* 51 563
+ 238 19917
= 19918 1
+ 1 19915
+ 5 19917
= 19921 8
spec 56 19579 2283
refl 19920
law 19924
subst 19922 19915 19579 19923 19925
+ 1 19917
= 19918 19927
refl 19916
law 19929
subst 19928 55 1 10455 19930
subst 19919 19920 19783 19926 19931
spec 9911 1 9912
spec 9910 19579 19933
subst 19914 19916 19783 19932 19934
refl 19911
law 19936
subst 19913 19906 19783 19935 19937
+ 1 19908
= 19909 19939
refl 19907
law 19941
subst 19940 55 1 10455 19942
subst 19910 19911 19784 19938 19943
spec 9910 19783 19933
subst 19905 19907 19784 19944 19945
refl 19902
law 19947
subst 19904 19897 19784 19946 19948
+ 1 19899
= 19900 19950
refl 19898
law 19952
subst 19951 18369 51 18384 19953
subst 19901 19902 19785 19949 19954
spec 18391 19784 18392
subst 19896 19898 19785 19955 19956
refl 19847
law 19958
subst 19895 19845 19785 19957 19959
subst 19851 19852 19793 19893 19960
spec 8680 1 8681
spec 8679 19785 19962
subst 19791 19847 19793 19961 19963
subst 19791 19793 19594 19844 19964
* 456 19596
* 8317 19599
= 19967 8677
= 19599 1
* 456 456
* 8317 8317
= 19971 1
+ 456 19783
spec 8320 19783 18828
* 1 456
+ 18389 19975
* 51 8317
* 5 8317
+ 19977 19978
= 19979 1
+ 456 19975
+ 8317 19978
= 19982 8318
= 19978 1
+ 52 19579
+ 6366 563
+ 1 563
= 19986 19987
refl 19985
law 19989
subst 19988 52 1 6369 19990
spec 16406 1 16407
subst 19984 19985 19783 19991 19992
refl 19981
law 19994
subst 19983 19975 19783 19993 19995
+ 1 19978
= 19979 19997
= 19977 1
+ 18369 238
= 20000 1
+ 51 55
+ 51 238
= 20003 456
refl 20002
law 20005
subst 20004 55 1 10455 20006
+ 1 238
= 20000 20008
refl 18390
law 20010
subst 20009 18369 51 18384 20011
subst 20001 20002 456 20007 20012
spec 18391 1 18392
subst 19999 18390 456 20013 20014
refl 19976
law 20016
subst 19998 18389 456 20015 20017
subst 19980 19981 19973 19996 20018
spec 8679 456 19962
subst 19972 19976 19973 20019 20020
subst 19972 19973 19785 19974 20021
* 456 193
* 8317 6
= 20024 8677
refl 20023
law 20026
subst 20025 193 456 18851 20027
* 1 6
= 19599 20029
refl 19596
law 20031
subst 20030 193 456 18851 20032
subst 19969 20023 19970 20028 20033
subst 19969 19970 19785 20022 20034
refl 19966
law 20036
subst 19968 19596 19785 20035 20037
* 1 19599
= 19600 20039
refl 19597
law 20041
subst 20040 193 456 18851 20042
subst 19782 19966 19786 20038 20043
subst 19782 19786 19594 19965 20044
refl 19598
law 20046
subst 19781 19597 19594 20045 20047
subst 19603 19763 19604 19780 20048
subst 19603 19604 19595 19762 20049
subst 19602 19598 19595 20050 20047
+ 51 456
+ 51 19783
* 20052 20053
+ 51 8317
+ 51 19787
* 20055 20056
= 20057 1
+ 1 19792
+ 51 20059
+ 20053 20060
+ 5 19794
+ 51 20062
+ 20056 20063
= 20064 1
+ 19783 20060
+ 51 20066
+ 19787 20063
+ 51 20068
= 20069 456
= 20068 1
+ 19579 20060
+ 1 20072
+ 563 20063
+ 5 20074
= 20075 8
= 20074 1
+ 19579 20059
+ 51 20078
+ 563 20062
+ 51 20080
= 20081 456
= 20080 1
spec 19816 19792 19817
subst 20083 19810 19592 19821 20084
refl 20079
law 20086
subst 20082 20078 19592 20085 20087
spec 19652 20059 19659
subst 20077 20079 19620 20088 20089
refl 20073
law 20091
subst 20076 20072 19620 20090 20092
spec 19823 20060 19824
subst 20071 20073 19621 20093 20094
subst 20071 19621 19594 19622 20095
refl 20067
law 20097
subst 20070 20066 19594 20096 20098
+ 20056 1
+ 51 19822
= 20100 20101
spec 8321 19783 8322
spec 20102 20060 20103
subst 20065 20067 19595 20099 20104
* 51 20053
* 456 20053
+ 20106 20107
* 51 20056
* 8317 20056
+ 20109 20110
= 20111 1
+ 20053 20107
+ 20056 20110
= 20114 20100
= 20110 1
+ 1 19588
+ 20053 20117
+ 5 19605
+ 20056 20119
= 20120 1
+ 19783 20117
+ 51 20122
+ 19787 20119
+ 51 20124
= 20125 456
= 20124 1
+ 19579 20117
+ 1 20128
+ 563 20119
+ 5 20130
= 20131 8
spec 19816 19588 19817
refl 20129
law 20134
subst 20132 20128 19792 20133 20135
spec 19823 20117 19824
subst 20127 20129 20059 20136 20137
refl 20123
law 20139
subst 20126 20122 20059 20138 20140
spec 20102 20117 20103
subst 20121 20123 20060 20141 20142
* 1 20053
+ 20106 20144
* 5 20056
+ 20109 20146
= 20147 1
+ 20053 20144
+ 20056 20146
= 20150 20100
= 20146 1
+ 52 19865
+ 6366 19867
= 20154 1
+ 1 19865
+ 5 19867
= 20157 8
refl 20156
law 20159
subst 20158 19865 19588 19874 20160
+ 1 19867
= 20154 20162
refl 20153
law 20164
subst 20163 52 1 6369 20165
subst 20155 20156 20117 20161 20166
spec 16406 19783 16407
subst 20152 20153 20117 20167 20168
refl 20149
law 20170
subst 20151 20144 20117 20169 20171
+ 1 20146
= 20147 20173
= 20109 1
+ 18369 19906
+ 18369 19908
= 20177 1
+ 51 19906
+ 51 19908
= 20180 456
refl 20179
law 20182
subst 20181 19906 19783 19935 20183
= 20177 19939
refl 20176
law 20186
subst 20185 18369 51 18384 20187
subst 20178 20179 20053 20184 20188
spec 18391 19783 18392
subst 20175 20176 20053 20189 20190
refl 20145
law 20192
subst 20174 20106 20053 20191 20193
subst 20148 20149 20118 20172 20194
spec 8679 20053 19962
subst 20116 20145 20118 20195 20196
subst 20116 20118 20060 20143 20197
refl 20113
law 20199
subst 20115 20107 20060 20198 20200
+ 1 20110
= 20111 20202
refl 20108
law 20204
subst 20203 20106 20053 20191 20205
subst 20112 20113 20061 20201 20206
* 20055 1
+ 55 8677
= 20208 20209
spec 8680 456 8681
spec 20210 20053 20211
subst 20058 20108 20061 20207 20212
subst 20058 20061 19595 20105 20213
* 193 1
s 20215
* 20052 20216
* 20055 19585
= 20218 20208
= 19585 1
+ 19783 51
+ 19787 51
= 20222 1
+ 51 19579
+ 1 20224
spec 17733 19579 17735
+ 19579 51
+ 1 20227
+ 563 51
+ 5 20229
= 20230 8
= 19650 19987
spec 15 19579 2283
spec 20232 51 20233
refl 20228
law 20235
subst 20231 20227 20224 20234 20236
spec 19823 51 19824
subst 20223 20228 20225 20237 20238
subst 20223 20225 20053 20226 20239
s 19783
= 1 20222
+ 19783 0
s 20243
+ 19787 0
s 20245
= 20246 193
add0 19783
law 20248
refl 20244
law 20250
subst 20247 20243 19783 20249 20251
addS 19783 0
law 20253
subst 20223 20244 20241 20252 20254
refl 20221
law 20256
subst 20242 20221 20241 20255 20257
= 19585 193
= 19584 1
* 456 1
* 8317 5
= 20262 1
+ 55 19579
+ 238 563
= 20265 19987
refl 20264
law 20267
subst 20266 55 1 10455 20268
spec 8679 1 19962
subst 20263 20264 19783 20269 20270
= 19584 64
refl 20215
law 20273
subst 20272 193 456 18851 20274
subst 20260 20261 19783 20271 20275
refl 20216
law 20277
subst 20259 20215 19783 20276 20278
subst 20220 20241 20221 20258 20279
subst 20220 20221 20053 20240 20280
refl 20217
law 20282
subst 20219 20216 20053 20281 20283
* 1 19585
= 19586 20285
s 193
= 13355 1
+ 456 51
+ 8317 51
= 20290 1
+ 51 18832
+ 51 18804
= 20293 456
refl 20292
law 20295
subst 20294 18832 456 18834 20296
spec 8320 51 18828
subst 20291 20292 20052 20297 20298
s 456
= 1 20290
+ 456 0
s 20302
+ 8317 0
s 20304
= 20305 193
add0 456
law 20307
refl 20303
law 20309
subst 20306 20302 456 20308 20310
addS 456 0
law 20312
subst 20291 20303 20300 20311 20313
refl 20289
law 20315
subst 20301 20289 20300 20314 20316
= 13355 193
refl 20287
law 20319
subst 20318 193 456 18851 20320
subst 20288 20300 20289 20317 20321
subst 20288 20289 20052 20299 20322
* 20287 20216
refl 20324
law 20325
subst 20286 20287 20052 20323 20326
subst 19587 20217 20054 20284 20327
subst 19587 20054 19595 20214 20328
subst 19587 19595 19598 20051 20329
subst 19582 193 5 19583 20330
mp 19575 19576 20331
intro 20332
mp 19572 2283 20333
intro 20334
gen 20335
mp 196 19566 20336
intro 20337
dne 20338
intro 20339
gen 20340
mp 571 19564 20341
intro 20342
spec 3493 1 3494
mp 469 20344 2283
mp 3484 20345 4222
intro 20346
mp 192 4234 20347
intro 20348
gen 20349
mp 562 20343 20350
intro 20351
imp 549 89
all 20353
= 15018 17
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 834 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
* 193 5
spec 539 20365 2283
spec 20364 17 20366
imp 842 89
all 20368
imp 20369 89
spec 20368 1 2283
imp 15025 842
* 604 1
+ 20373 5
= 20374 375
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 12849 20379
imp 20380 89
imp 20381 12858
all 20382
= 542 337
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
imp 263 20388
imp 20389 89
= 337 265
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
imp 263 20395
imp 20396 89
imp 20390 20397
all 20398
all 20399
spec 553 112 2283
spec 20400 17 20401
spec 20383 5 20402
spec 20372 1 20403
mp 549 20404 2283
mp 272 20371 20405
intro 20406
mp 20370 2283 20407
intro 20408
gen 20409
mp 20354 20367 20410
intro 20411
dne 20412
gen 20413
gen 20414
gen 20415
mp 560 20352 20416
intro 20417
mp 548 2283 15164
intro 20419
dne 20420
mp 263 2283 20421
mp 546 2283 2283
intro 20423
intro 20424
mp 548 2283 20425
intro 20426
dne 20427
spec 687 1 2283
= 1 15177
subst 20430 542 127 2283 15185
subst 3174 542 265 15186 20431
mp 266 20429 20432
intro 20433
mp 689 2283 20434
intro 20435
gen 20436
mp 545 20428 20437
intro 20438
dne 20439
mp 269 20422 20440
intro 20441
intro 20442
gen 20443
gen 20444
gen 20445
gen 20446
mp 554 20418 20447
intro 20448
= 528 168
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
imp 526 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 538 20459
all 20460
= 7 168
imp 20462 89
all 20463
imp 20464 89
+ 1403 5
= 20466 0
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
imp 20465 20471
imp 20472 89
imp 20473 89
all 20474
imp 20475 89
ind 538
+ 58 0
= 20478 0
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
imp 460 20483
imp 20484 89
spec 20474 0 2283
mp 460 2283 18773
* 193 0
+ 20488 0
= 20489 0
spec 20480 0 2283
* 6 0
+ 20492 0
= 20493 1
mul0 193
law 20495
add0 20488
law 20497
subst 20494 20488 0 20496 20498
mp 20490 20491 20499
intro 20500
mp 20482 20487 20501
intro 20502
mp 20485 20486 20503
intro 20504
mp 20476 20477 20505
+ 789 5
= 20507 373
imp 20508 89
all 20509
imp 20510 89
imp 20511 89
imp 5942 20512
imp 20513 89
imp 20514 89
all 20515
imp 20516 89
mp 532 2283 2283
intro 20518
intro 20519
mp 534 2283 20520
intro 20521
dne 20522
+ 7434 5
= 20524 335
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
imp 17975 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
= 6 373
imp 20535 89
= 4980 335
imp 20537 89
all 20538
imp 20539 89
+ 789 168
= 20541 373
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
imp 20540 20546
imp 20547 89
spec 20532 6 2283
imp 18803 89
imp 20550 5050
imp 11949 20551
spec 210 6 2283
spec 20552 373 20553
mp 14370 20554 2283
mp 20536 20555 2283
mp 20540 2283 20556
+ 527 6
= 20558 168
spec 20543 1 2283
+ 786 168
= 20561 1
s 528
s 15207
= 20564 193
refl 20563
law 20566
subst 20565 528 17 2283 20567
addS 527 5
law 20569
subst 20562 20563 168 20568 20570
mp 20559 20560 20571
intro 20572
mp 20545 20557 20573
intro 20574
mp 20548 20549 20575
intro 20576
mp 20534 2283 20577
intro 20578
+ 789 0
= 20580 373
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
imp 7296 20585
imp 20586 89
spec 20532 0 2283
spec 460 112 2283
mp 7296 2283 20589
* 373 193
+ 20591 0
= 20592 168
spec 20582 193 2283
+ 15610 0
= 20595 1
+ 527 373
= 15455 1
+ 64 1
+ 64 168
= 20599 20600
= 1 335
= 1 168
refl 6
law 20604
subst 20603 6 373 2283 20605
refl 373
law 20607
subst 20602 373 6 20606 20608
+ 58 6
refl 20610
law 20611
subst 20601 6 373 20609 20612
subst 20598 20558 168 20571 20613
mulS 373 1
law 20615
add0 20591
law 20617
subst 20596 20591 20597 20616 20618
subst 20596 20597 168 20614 20619
mp 20593 20594 20620
intro 20621
mp 20584 20590 20622
intro 20623
mp 20587 20588 20624
intro 20625
mp 20534 2283 20626
intro 20627
mp 20536 20579 20628
intro 20629
dne 20630
mp 20534 2283 20631
intro 20632
gen 20633
mp 531 20523 20634
intro 20635
dne 20636
intro 20637
mp 534 2283 15346
intro 20639
dne 20640
mp 526 20638 20641
mp 20517 2283 20642
intro 20643
gen 20644
mp 537 2283 20645
intro 20646
dne 20647
intro 20648
gen 20649
mp 20461 20506 20650
gen 20651
mp 540 20449 20652
intro 20653
imp 5055 508
imp 469 20655
all 20656
imp 20657 512
imp 20658 89
imp 20659 89
imp 469 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
imp 520 20665
all 20666
imp 4160 508
imp 469 20668
all 20669
imp 20670 200
imp 20671 89
imp 20672 89
imp 469 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
ind 520
= 59 168
imp 20680 89
all 20681
imp 20682 89
imp 4160 20683
imp 469 20684
all 20685
imp 102 89
imp 20686 20687
imp 20688 89
imp 20689 89
imp 460 20690
imp 20691 89
spec 20676 193 2283
= 456 0
imp 20694 89
all 20695
imp 20696 89
spec 181 0 2283
spec 2287 0 2290
mp 469 20699 2283
mp 4160 20700 2283
mp 20697 20698 20701
intro 20702
dne 20703
intro 20704
intro 20705
gen 20706
mp 20686 2283 20707
mp 102 20708 15000
intro 20709
mp 20689 20487 20710
intro 20711
mp 20692 20693 20712
intro 20713
mp 20678 20679 20714
= 8 335
imp 20716 89
all 20717
imp 20718 89
imp 20719 508
imp 469 20720
all 20721
imp 853 89
imp 20722 20723
imp 20724 89
imp 20725 89
imp 469 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
* 5 168
= 456 20732
imp 20733 89
all 20734
imp 20735 89
* 17 373
= 59 20737
imp 20738 89
all 20739
imp 20740 89
imp 5055 20741
imp 469 20742
all 20743
= 113 20732
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20744 20749
imp 20750 89
imp 20751 89
imp 20736 20752
imp 20753 89
spec 20729 20029 2283
= 456 168
imp 20756 89
all 20757
imp 20758 89
spec 476 1 2283
spec 475 6 20760
mp 469 20761 2283
spec 460 5 2283
mp 20759 20762 20763
mp 20736 2283 20764
imp 20603 89
= 70 112
imp 20767 89
all 20768
imp 20769 89
= 70 148
imp 20771 89
all 20772
imp 20773 89
imp 20770 20774
spec 489 1 2283
spec 488 5 20776
spec 20775 168 20777
imp 587 639
imp 469 20779
spec 20780 1 2283
mp 469 20781 2283
spec 491 17 18097
spec 209 168 15698
mp 5055 20784 2283
mp 20766 20785 2283
mp 526 20783 20786
mp 504 20782 20787
mp 508 20778 20788
mp 20741 2283 20789
intro 20790
= 64 20732
spec 20739 5 2283
= 2716 20737
subst 3263 1 168 2283 3408
* 1 373
= 527 20796
spec 66 168 2283
spec 20797 5 20798
subst 20794 168 1 20795 20799
mp 20792 20793 20800
intro 20801
mp 20741 2283 20802
intro 20803
mp 20766 20791 20804
intro 20805
dne 20806
intro 20807
intro 20808
gen 20809
mp 20744 2283 20810
= 8 20732
imp 20812 89
all 20813
imp 20814 89
spec 2664 1 2666
spec 15853 20029 20816
mp 121 20817 2283
spec 499 1 2283
spec 498 6 20819
mp 20759 20820 20763
mp 20815 20818 20821
mp 20748 20811 20822
intro 20823
mp 20751 20765 20824
intro 20825
mp 20754 20755 20826
intro 20827
intro 20828
mp 121 2283 2283
intro 20830
intro 20831
mp 513 2283 20832
intro 20833
dne 20834
mp 121 20829 20835
intro 20836
mp 511 2283 2283
intro 20838
intro 20839
mp 513 2283 20840
intro 20841
dne 20842
mp 511 20837 20843
intro 20844
mp 514 2283 2283
intro 20846
intro 20847
mp 516 2283 20848
intro 20849
dne 20850
mp 514 20845 20851
intro 20852
mp 516 2283 14331
intro 20854
dne 20855
mp 469 20853 20856
intro 20857
mp 517 20858 2283
mp 20731 2283 20859
intro 20860
gen 20861
mp 519 2283 20862
intro 20863
dne 20864
intro 20865
gen 20866
mp 20667 20715 20867
gen 20868
mp 522 20654 20869
intro 20870
+ 16346 1
= 20872 69
imp 20873 89
all 20874
imp 20875 89
= 25 16346
imp 20877 89
all 20878
imp 20879 89
= 113 17117
imp 20881 89
all 20882
imp 20883 89
+ 17117 1
= 20885 5
imp 20886 89
all 20887
imp 20888 89
imp 20889 121
imp 20884 20890
spec 15854 6366 15855
spec 20891 59 20892
= 5 6366
spec 15705 6366 15706
= 1 16346
refl 6366
law 20897
subst 20896 6366 5 16364 20898
mp 20894 20895 20899
mp 20880 20893 20900
= 20885 148
imp 20902 89
all 20903
imp 20904 89
imp 469 20905
imp 2723 20906
= 147 17128
imp 20908 89
all 20909
imp 20910 89
imp 108 20911
imp 5734 20912
all 20913
= 2150 112
imp 20915 89
all 20916
imp 20917 89
+ 6456 1
= 20919 148
imp 20920 89
all 20921
imp 20922 89
imp 108 20923
imp 20918 20924
all 20925
all 20926
spec 157 5 2283
spec 20927 5 20928
spec 20914 51 20929
spec 20907 1 20930
mp 6098 20931 14364
mp 469 20932 2283
mp 20876 20901 20933
intro 20934
gen 20935
gen 20936
mp 500 20871 20937
intro 20938
+ 18806 1
= 20940 18804
imp 20941 89
all 20942
imp 20943 89
= 8752 18
imp 20945 89
all 20946
imp 20947 89
imp 20948 15851
all 20949
spec 166 5 2283
spec 20950 1 20951
spec 164 51 20952
= 169 18804
imp 20954 89
all 20955
imp 20956 89
= 20940 168
imp 20958 89
all 20959
imp 20960 89
+ 17261 1
= 20962 373
imp 20963 89
all 20964
imp 20965 89
= 20962 5
imp 20967 89
all 20968
imp 20969 89
imp 11949 20970
imp 20966 20971
+ 16501 1
= 20973 17
imp 20974 89
all 20975
imp 20976 89
= 20973 5
imp 20978 89
all 20979
imp 20980 89
imp 108 20981
imp 20977 20982
all 20983
spec 125 18804 2283
spec 20984 6 20985
spec 20972 18832 20986
= 18804 6
imp 18808 20970
spec 110 18804 2283
spec 20989 6 20990
subst 20603 6 8317 18821 20605
subst 18808 8317 6 20992 18805
mp 20988 20991 20993
mp 20961 20987 20994
= 7 18804
imp 20996 89
all 20997
imp 20998 89
= 374 168
imp 21000 89
all 21001
imp 21002 89
imp 186 11949
imp 21003 21004
spec 11954 193 11955
spec 21005 18832 21006
mp 173 21007 2283
= 193 18832
imp 18831 186
spec 110 193 2283
spec 21010 18832 21011
subst 18835 18832 456 18834 18849
subst 18831 456 18832 21013 18851
mp 21009 21012 21014
mp 20999 21008 21015
mp 20957 20995 21016
mp 20944 20953 21017
intro 21018
gen 21019
gen 21020
mp 493 20939 21021
intro 21022
= 3261 572
imp 21024 89
all 21025
imp 21026 89
* 112 64
= 21028 69
spec 21025 64 2283
* 127 6451
= 21031 1
* 478 5
* 17128 17
= 21034 2716
refl 21033
law 21036
subst 21035 478 17 2283 21037
= 1 21034
spec 9742 1 9743
spec 17163 5 21040
subst 21039 21033 21028 21041 21037
subst 21032 21033 69 21038 21042
mp 21029 21030 21043
intro 21044
mp 21027 2283 21045
intro 21046
gen 21047
mp 481 2283 21048
intro 21049
dne 21050
intro 21051
gen 21052
gen 21053
gen 21054
mp 490 21023 21055
intro 21056
+ 18369 1
= 21058 69
imp 21059 89
all 21060
imp 21061 89
= 456 18369
imp 21063 89
all 21064
imp 21065 89
= 21058 5
imp 21067 89
all 21068
imp 21069 89
imp 21070 469
imp 21066 21071
spec 2288 18369 2289
spec 21072 59 21073
= 51 18369
= 51 1
imp 21076 469
spec 110 51 2283
spec 21077 18369 21078
= 1 18369
refl 18369
law 21081
subst 21080 18369 51 18384 21082
mp 21075 21079 21083
mp 21066 21074 21084
= 21058 148
imp 21086 89
all 21087
imp 21088 89
imp 469 21089
imp 716 21090
= 2730 17128
imp 21092 89
all 21093
imp 21094 89
imp 108 21095
imp 583 21096
all 21097
spec 2738 5 2739
spec 21098 51 21099
spec 21091 1 21100
mp 465 21101 2283
mp 469 21102 2283
mp 21062 21085 21103
intro 21104
intro 21105
gen 21106
gen 21107
mp 477 21057 21108
intro 21109
imp 97 460
spec 175 0 2283
spec 21111 1 21112
mp 97 21113 4188
gen 21114
mp 461 21110 21115
intro 21116
= 51 245
imp 21118 89
all 21119
imp 21120 89
imp 21121 89
imp 243 21122
imp 21123 89
= 51 265
imp 21125 89
all 21126
imp 21127 89
imp 21128 89
imp 263 21129
imp 21130 89
= 51 284
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 282 21136
imp 21137 89
imp 21131 21138
imp 440 21139
all 21140
all 21141
imp 21124 89
imp 21142 21143
imp 21144 89
imp 21145 89
imp 21124 21146
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
spec 453 51 2283
s 18369
= 237 21153
imp 21154 89
all 21155
imp 21156 89
* 1 21153
+ 21158 51
= 51 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 21157 21164
imp 21165 89
* 168 51
s 21167
= 7 21168
imp 21169 89
all 21170
imp 21171 89
* 1 21168
+ 21173 5
= 51 21174
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
imp 21172 21179
imp 21180 89
* 276 51
s 21182
= 275 21183
imp 21184 89
all 21185
imp 21186 89
* 1 21183
+ 21188 273
= 51 21189
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 21187 21194
imp 21195 89
imp 21181 21196
imp 440 21197
all 21198
all 21199
imp 21166 89
imp 21200 21201
imp 21202 89
imp 21203 89
imp 21166 21204
imp 21205 89
spec 21149 51 2283
+ 236 0
= 21208 21153
spec 21155 0 2283
= 21208 1
+ 51 51
= 1 21153
= 21153 1
= 1 21212
= 21212 1
+ 51 0
s 21217
= 21218 193
refl 21218
law 21220
subst 21219 21217 51 5950 21221
addS 51 0
law 21223
subst 21216 21218 236 21222 21224
refl 21212
law 21226
subst 21215 21212 236 21225 21227
= 21153 193
refl 21153
law 21230
subst 21229 18369 51 18384 21231
subst 21214 236 21212 21228 21232
subst 21213 21153 21212 21233 21231
+ 21212 0
add0 21212
law 21236
= 21208 18837
refl 21208
law 21239
subst 21238 236 21212 21228 21240
subst 21211 21235 21212 21237 21241
subst 21211 21212 21153 21234 21242
mp 21209 21210 21243
intro 21244
mp 21157 2283 21245
* 0 21153
+ 21247 51
= 51 21248
spec 21161 0 2283
= 1 21248
= 21248 1
+ 0 51
spec 3 51 2283
= 21248 18832
= 21247 1
* 0 21212
spec 49 21212 2283
= 21247 48
refl 21247
law 21260
subst 21259 21153 21212 21233 21261
subst 21256 21257 0 21258 21262
refl 21248
law 21264
subst 21255 21247 0 21263 21265
subst 21252 21253 51 21254 21266
subst 21251 21248 51 21267 21265
mp 21249 21250 21268
intro 21269
mp 21163 21246 21270
intro 21271
mp 21166 2283 21272
mp 21200 2283 14414
mp 21166 21274 21272
intro 21275
mp 21203 21273 21276
intro 21277
mp 21206 21207 21278
intro 21279
mp 21151 21152 21280
intro 21281
mp 455 21117 21282
intro 21283
intro 4002
mp 232 2283 21285
spec 11954 1 11955
spec 17870 5 21287
mp 186 21288 2283
mp 204 21289 2283
mp 6093 14400 21290
intro 21291
dne 21292
intro 21293
mp 430 21286 21294
intro 21295
intro 21296
gen 21297
gen 21298
mp 436 21284 21299
intro 21300
imp 117 89
= 221 220
* 112 193
= 220 21304
imp 21305 5096
imp 1770 21306
= 21304 221
= 112 5
imp 21308 21309
imp 15851 21310
all 21311
spec 226 5 2283
spec 21312 17 21313
spec 21307 1 21314
imp 20723 587
spec 206 17 2283
spec 21316 5 21317
mp 21302 21318 2283
mp 598 21315 21319
* 112 6
= 1 21321
refl 220
law 21323
subst 21322 220 221 2283 21324
mp 21303 21320 21325
subst 2780 5 17 21326 3153
mp 37 2283 21327
intro 21328
= 21304 220
imp 21330 5094
imp 132 21331
* 127 193
= 21333 221
= 127 5
imp 21334 21335
imp 2657 21336
all 21337
spec 226 17 2283
spec 21338 5 21339
spec 21332 1 21340
mp 117 21341 2283
mp 222 21342 2283
mp 37 2283 21343
intro 21344
mp 21302 21329 21345
intro 21346
dne 21347
intro 21348
gen 21349
gen 21350
gen 21351
mp 230 21301 21352
intro 21353
= 20029 0
= 127 128
= 1 6193
refl 6136
law 21358
subst 21357 6136 112 17268 21359
subst 21356 0 1 4222 21360
subst 6443 113 17 2283 21361
intro 21362
= 20599 0
= 10009 0
imp 21365 191
spec 218 64 2283
spec 21366 1 21367
+ 6451 5
= 21369 1
= 1 20732
mulS 1 5
law 21372
refl 20029
law 21374
subst 21371 20029 20599 21373 21375
subst 21370 20029 0 2283 21376
mp 21364 21368 21377
mp 191 21363 21378
intro 21379
+ 21321 20029
+ 21321 0
= 21381 21382
+ 1 20732
= 21384 18837
= 20732 0
imp 21385 21386
+ 1 20737
= 21388 13
= 20737 5
imp 21389 21390
all 21391
spec 46 20029 2283
spec 21392 0 21393
spec 21387 21321 21394
* 127 168
+ 21396 20732
= 21397 1
* 113 6
* 8751 168
= 21400 1
* 17 6
* 112 168
= 21403 1
+ 21396 0
= 1 21405
add0 21321
law 21407
refl 21382
law 21409
subst 21406 21382 21321 21408 21410
= 1 21396
refl 21321
law 21413
subst 21412 21321 21402 2283 21414
subst 21404 21321 21382 21411 21415
* 1 168
= 21400 21417
refl 21399
law 21419
subst 21418 113 17 2283 21420
subst 21401 21402 21382 21416 21421
+ 2681 112
+ 64 21423
+ 1 21424
= 1 21400
* 14167 8317
+ 5 127
* 21428 18788
= 21429 1
+ 1 64
+ 21431 21423
+ 19063 1
+ 5 10009
= 21433 21434
spec 22 64 16293
spec 21435 21423 21436
* 1 8317
* 112 8317
+ 21438 21439
* 5 18788
* 127 18788
+ 21441 21442
= 21443 1
+ 21431 21439
+ 19063 21442
= 21446 21433
= 21442 1
+ 112 2681
spec 16719 2681 16720
+ 17117 148
* 127 51
+ 21452 146
= 21453 1
+ 112 148
+ 127 146
= 21456 128
refl 21455
law 21458
subst 21457 148 2681 17638 21459
= 21453 19373
spec 53 112 2283
refl 21451
law 21463
subst 21461 17117 112 21462 21464
subst 21454 21455 21449 21460 21465
* 127 456
+ 21452 3261
= 21467 21468
spec 19141 51 19142
spec 21469 5 21470
subst 21448 21451 21449 21466 21471
subst 21448 21449 21423 21450 21472
refl 21445
law 21474
subst 21447 21439 21423 21473 21475
+ 1 21442
= 21443 21477
= 21441 1
+ 52 64
+ 6366 6451
+ 1 6451
= 21481 21482
refl 21480
law 21484
subst 21483 52 1 6369 21485
spec 16406 5 16407
subst 21479 21480 21431 21486 21487
refl 21440
law 21489
subst 21478 21438 21431 21488 21490
subst 21444 21445 21432 21476 21491
* 21428 1
+ 59 3261
= 21493 21494
spec 79 112 16417
spec 21495 8317 21496
subst 21430 21440 21432 21492 21497
subst 21430 21432 21425 21437 21498
* 14167 6
* 21428 168
= 21501 21493
refl 21500
law 21503
subst 21502 6 8317 18821 21504
spec 16719 1 16720
subst 21418 113 14167 21506 21420
subst 21401 21500 21427 21505 21507
subst 21401 21427 21425 21499 21508
subst 21426 21399 21425 21509 21420
+ 21423 21431
+ 2691 127
+ 21512 19063
= 21513 1
+ 64 112
+ 1 21515
+ 2681 21516
+ 6451 127
+ 5 21518
+ 2691 21519
= 21520 1
+ 2681 21515
+ 1 21522
+ 2691 21518
+ 5 21524
= 21525 8
+ 2691 10009
+ 6451 2696
= 21527 21528
spec 19265 64 19266
spec 21529 112 21530
refl 21523
law 21532
subst 21526 21522 21424 21531 21533
spec 19265 1 19266
spec 18249 21515 21535
subst 21521 21523 21425 21534 21536
+ 112 21431
+ 2681 21538
+ 127 19063
+ 2691 21540
= 21541 2696
= 21540 1
+ 112 64
+ 1 21544
+ 127 6451
+ 5 21546
= 21547 8
spec 16719 64 16720
refl 21545
law 21550
subst 21548 21544 21515 21549 21551
spec 16740 64 16741
subst 21543 21545 21516 21552 21553
refl 21539
law 21555
subst 21542 21538 21516 21554 21556
+ 21512 1
+ 2691 128
= 21558 21559
+ 9247 5
+ 21561 1
= 21562 19261
all 21563
spec 23 2681 2283
spec 21564 112 21565
spec 21560 21431 21566
subst 21514 21539 21517 21557 21567
subst 21514 21517 21425 21537 21568
+ 21423 20029
+ 21512 20732
= 21571 21558
= 20732 1
= 20732 59
subst 21574 6 8317 18821 21375
subst 21573 21438 21431 21488 21575
refl 21570
law 21577
subst 21572 20029 21431 21576 21578
= 21397 21384
= 21396 1
= 21396 3261
subst 21582 6 8317 18821 21414
subst 21581 21439 21423 21473 21583
refl 21381
law 21585
subst 21580 21321 21423 21584 21586
subst 21398 21570 21511 21579 21587
subst 21398 21511 21425 21569 21588
subst 21398 21425 21399 21510 21589
subst 21398 21399 21382 21422 21590
mp 21383 21395 21591
mp 21355 21380 21592
mp 5094 2283 21593
intro 21594
gen 21595
mp 116 2283 21596
intro 21597
dne 21598
intro 21599
intro 21600
gen 21601
gen 21602
gen 21603
mp 227 21354 21604
intro 21605
+ 5 193
= 21607 0
= 193 0
imp 21608 21609
imp 217 21610
all 21611
= 18837 0
imp 21613 231
ind 217
mp 21614 21615 21285
= 9 0
nz 8
law 21618
s 18
= 21620 1
+ 17 6
= 1 21622
addS 5 1
law 21624
refl 21607
law 21626
subst 21623 21607 9 21625 21627
subst 21621 21607 0 2283 21628
mp 21617 21619 21629
intro 21630
dne 21631
intro 21632
intro 21633
gen 21634
mp 21612 21616 21635
gen 21636
mp 219 21606 21637
intro 21638
spec 13336 1 13337
mp 108 21640 2283
mp 187 21641 2283
mp 186 21288 21642
mp 204 21643 2283
mp 6093 14400 21644
intro 21645
dne 21646
intro 21647
intro 21648
gen 21649
gen 21650
mp 215 21639 21651
intro 21652
spec 1763 1 2283
= 5175 1
= 1 133
refl 135
law 21657
subst 21656 135 17 2283 21658
subst 3501 17 135 21659 3503
= 5175 128
+ 51 14167
+ 112 193
+ 127 6
= 1 21664
= 21664 1
+ 112 456
+ 127 8317
= 21668 1
+ 51 113
+ 51 8751
= 21671 456
refl 21670
law 21673
subst 21672 113 14167 21506 21674
+ 127 456
+ 51 128
= 21676 21677
spec 16731 51 16732
spec 21678 1 21679
subst 21669 21670 21662 21675 21680
= 21664 128
refl 21663
law 21683
subst 21682 193 456 18851 21684
subst 21666 21667 21662 21681 21685
subst 21665 21663 21662 21686 21684
+ 17072 1
+ 16479 5
= 21689 1
+ 16479 1
= 21691 21677
spec 8321 112 8322
spec 21692 1 21693
subst 21690 21670 21662 21675 21694
= 5175 13
refl 374
law 21697
subst 21696 373 17072 17278 21698
subst 21655 21688 21662 21695 21699
subst 21655 21662 21663 21687 21700
subst 21661 193 5 19583 21701
subst 21655 135 17 21660 21702
mp 1728 21654 21703
intro 21704
mp 1765 2283 21705
intro 21706
gen 21707
mp 196 4235 21708
intro 21709
dne 21710
mp 1731 2283 21711
intro 21712
= 112 113
= 1 6136
refl 6128
law 21716
subst 21715 6128 17 19211 21717
subst 21714 0 1 4222 21718
subst 2670 25 5 2283 21719
mp 37 2283 21720
intro 21721
dne 21722
mp 1731 2283 21723
intro 21724
mp 192 21713 21725
intro 21726
dne 21727
mp 1731 2283 21728
intro 21729
gen 21730
mp 107 2283 21731
intro 21732
dne 21733
intro 21734
intro 21735
gen 21736
gen 21737
mp 211 21653 21738
intro 21739
imp 1314 4989
all 21741
imp 206 21742
all 21743
imp 97 89
imp 21745 4160
all 21746
ind 206
mp 97 2283 4188
intro 21749
dne 21750
intro 21751
gen 21752
mp 21747 21748 21753
spec 175 1 2283
spec 174 17 21755
spec 21316 1 2283
= 336 6
imp 21758 89
all 21759
imp 21760 89
imp 853 21761
spec 175 17 2283
spec 21762 1 21763
mp 121 21764 2283
subst 5102 193 5 19583 21765
mp 1731 2283 21766
intro 21767
mp 512 21757 21768
mp 504 21756 21769
subst 20719 193 5 19583 21770
mp 4048 2283 21771
intro 21772
gen 21773
mp 196 4235 21774
intro 21775
dne 21776
mp 4989 2283 21777
intro 21778
spec 97 6 2283
subst 5055 0 1 4222 21780
mp 4989 2283 21781
intro 21782
mp 192 21779 21783
intro 21784
dne 21785
intro 21786
gen 21787
intro 21788
gen 21789
mp 21744 21754 21790
mp 207 21740 21791
intro 21792
imp 21609 89
= 6 193
imp 21795 89
all 21796
imp 21797 89
imp 21794 21798
imp 198 21799
all 21800
imp 231 89
= 0 193
imp 21803 89
all 21804
imp 21805 89
imp 21802 21806
ind 198
mp 231 2283 4002
intro 21809
dne 21810
intro 21811
mp 21807 21808 21812
= 193 193
spec 21796 1 2283
refl 193
law 21816
mp 21814 21815 21817
intro 21818
intro 21819
intro 21820
gen 21821
mp 21801 21813 21822
mp 199 21793 21823
intro 21824
spec 110 1 2283
spec 109 5 21826
subst 2780 5 1 2283 3153
mp 3263 21827 21828
mp 204 21289 21829
mp 6093 14400 21830
intro 21831
intro 21832
gen 21833
gen 21834
mp 190 21825 21835
intro 21836
nz 1
law 21838
= 21607 6126
+ 1 6
= 21841 18837
= 6 0
imp 21842 21843
+ 1 168
= 21845 13
= 168 5
imp 21846 21847
all 21848
spec 46 193 2283
spec 21849 0 21850
spec 21844 5 21851
= 21622 1
= 1 6128
refl 6126
law 21855
subst 21854 6126 5 6361 21856
subst 18787 5 6126 21857 2283
+ 17 8317
= 21859 1
+ 17 456
= 21861 18797
spec 16574 51 16575
spec 21862 1 21863
subst 21860 8319 18784 18795 21864
= 21622 25
subst 21866 193 456 18851 21627
subst 21853 17732 18784 21865 21867
subst 21853 18784 7 18826 21868
subst 21853 7 6126 21858 21869
mp 21840 21852 21870
mp 21609 21839 21871
mp 89 2283 21872
intro 21873
gen 21874
mp 179 2283 21875
intro 21876
dne 21877
intro 21878
gen 21879
mp 182 21837 21880
intro 21881
spec 21001 1 2283
+ 373 5
= 21884 193
= 1 135
refl 25
law 21887
subst 21886 25 5 2283 21888
subst 2780 5 25 21889 3153
= 21884 1
+ 51 42
s 25
s 135
= 1 21894
= 21894 1
+ 42 51
+ 5 112
+ 21898 51
= 21899 1
+ 1 18788
spec 17733 17 17735
+ 1 18806
+ 5 17261
= 21904 8
refl 21903
law 21906
subst 21905 18806 18788 19206 21907
+ 21898 1
= 21909 16572
spec 22 17 16293
spec 21910 51 21911
subst 21900 21903 21901 21908 21912
subst 21900 21901 21892 21902 21913
s 42
= 1 21899
+ 42 0
s 21917
+ 21898 0
s 21919
= 21920 193
add0 42
law 21922
refl 21918
law 21924
subst 21921 21917 42 21923 21925
addS 42 0
law 21927
subst 21900 21918 21915 21926 21928
refl 21897
law 21930
subst 21916 21897 21915 21929 21931
= 21894 193
spec 14168 1 14169
refl 21893
law 21935
subst 21933 25 42 21934 21936
subst 21896 21915 21897 21932 21937
subst 21896 21897 21892 21914 21938
subst 21895 21893 21892 21939 21936
+ 17072 5
= 21941 1
+ 51 135
= 21943 456
refl 18797
law 21945
subst 21944 25 42 21934 21946
= 21688 21670
spec 8321 17 8322
spec 21948 1 21949
subst 21942 18797 21892 21947 21950
= 21884 13
refl 169
law 21953
subst 21952 168 18788 19221 21954
subst 21891 18796 21892 21951 21955
subst 21891 21892 21893 21940 21956
subst 21885 25 5 21890 21957
mp 170 21883 21958
intro 21959
mp 21003 2283 21960
intro 21961
gen 21962
mp 107 2283 21963
intro 21964
dne 21965
intro 21966
gen 21967
gen 21968
mp 176 21882 21969
intro 21970
spec 130 1 2283
+ 113 5
= 21973 18
= 8752 113
= 8751 112
imp 21975 21976
= 13875 8
= 13874 5
imp 21978 21979
all 21980
spec 40 113 2283
spec 21981 17 21982
spec 21977 5 21983
+ 8751 17
= 21985 1
+ 1 21898
+ 133 5
= 1 21988
= 21988 1
+ 17 127
+ 21991 5
= 21992 1
+ 5 14167
spec 32 112 16590
+ 17 8751
= 21996 25
refl 16572
law 21998
subst 21997 113 14167 21506 21999
+ 21991 1
+ 17 128
= 22001 22002
spec 16252 112 16253
spec 22003 1 22004
subst 21993 16572 21994 22000 22005
subst 21993 21994 21987 21995 22006
= 21988 13
spec 16719 5 16720
refl 159
law 22010
subst 22008 135 21898 22009 22011
subst 21990 21909 21987 22007 22012
subst 21989 159 21987 22013 22011
+ 14167 5
+ 21428 17
= 22016 1
+ 1 135
+ 5 133
= 22019 8
refl 22018
law 22021
subst 22020 135 21898 22009 22022
+ 21428 1
= 22024 16739
spec 22 112 16293
spec 22025 5 22026
subst 22017 22018 21987 22023 22027
= 21985 42
refl 21973
law 22030
subst 22029 113 14167 21506 22031
subst 21986 22015 21987 22028 22032
subst 21986 21987 159 22014 22033
subst 21986 159 18 2283 22034
mp 21974 21984 22035
mp 114 21972 22036
intro 22037
mp 132 2283 22038
intro 22039
gen 22040
mp 162 2283 22041
intro 22042
dne 22043
intro 22044
gen 22045
gen 22046
gen 22047
mp 167 21971 22048
intro 22049
+ 9746 1
= 22051 146
imp 22052 89
all 22053
imp 22054 89
+ 9748 1
= 22056 9746
imp 22057 89
all 22058
imp 22059 89
+ 2681 3261
+ 9746 22061
= 22062 146
spec 22058 22061 2283
+ 2691 64
+ 9748 22065
= 22066 6485
= 1 16150
refl 698
law 22069
subst 22068 698 127 2283 22070
subst 3508 127 698 22071 3510
* 16150 5
+ 2691 22073
+ 9748 22074
* 16150 1
= 22075 22076
= 1 8751
refl 113
law 22079
subst 22078 113 17 2283 22080
subst 3501 17 113 22081 3503
= 22075 1
+ 2681 9247
+ 9785 22084
+ 64 22085
* 698 113
* 16150 8751
= 1 22088
= 22088 1
+ 5 234
* 22091 14167
+ 17 375
* 22093 21428
= 22094 1
+ 64 2681
+ 9785 9247
+ 22096 22097
+ 6451 2691
+ 7121 9264
+ 22099 22100
= 22101 1
+ 2681 22097
+ 64 22103
+ 2691 22100
+ 6451 22105
= 22106 10009
+ 2691 16224
+ 7121 2696
= 22108 22109
spec 19265 9785 19266
spec 22110 9247 22111
refl 22104
law 22113
subst 22107 22103 22085 22112 22114
+ 22099 1
= 22116 21528
spec 10918 2681 10919
spec 22117 22097 22118
subst 22102 22104 22086 22115 22119
* 5 14167
* 234 14167
+ 22121 22122
* 17 21428
* 375 21428
+ 22124 22125
= 22126 1
+ 22096 22122
+ 22099 22125
= 22129 22116
= 22125 1
+ 9793 9746
+ 7129 9748
= 22133 1
+ 9785 9746
+ 7121 9748
= 22136 16224
refl 22135
law 22138
subst 22137 9746 9247 9751 22139
+ 1 9748
= 22133 22141
refl 22132
law 22143
subst 22142 9793 9785 9798 22144
subst 22134 22135 22097 22140 22145
* 375 8
+ 7129 6435
= 22147 22148
spec 9873 1 9874
spec 22149 112 22150
subst 22131 22132 22097 22146 22151
refl 22128
law 22153
subst 22130 22122 22097 22152 22154
+ 1 22125
= 22126 22156
= 22124 1
+ 59 2681
+ 69 2691
= 22160 19085
refl 22159
law 22162
subst 22161 59 64 3521 22163
spec 72 112 10439
subst 22158 22159 22096 22164 22165
refl 22123
law 22167
subst 22157 22121 22096 22166 22168
subst 22127 22128 22098 22155 22169
* 22093 1
+ 70 6435
= 22171 22172
spec 10053 234 10054
spec 22173 14167 22174
subst 22095 22123 22098 22170 22175
subst 22095 22098 22086 22120 22176
* 22091 113
* 22093 8751
= 22179 22171
refl 22178
law 22181
subst 22180 113 14167 21506 22182
* 1 8751
= 22088 22184
spec 8422 5 8423
refl 22087
law 22187
subst 22185 698 22091 22186 22188
subst 22090 22178 22092 22183 22189
subst 22090 22092 22086 22177 22190
subst 22089 22087 22086 22191 22188
+ 9785 2681
+ 64 22193
+ 9247 22194
+ 7121 2691
+ 6451 22196
+ 9264 22197
= 22198 1
+ 9247 22193
+ 64 22200
+ 9264 22196
+ 6451 22202
= 22203 10009
= 22202 1
+ 9247 2681
+ 9785 22206
+ 9264 2691
+ 7121 22208
= 22209 16224
+ 9264 1
+ 1 9264
= 22211 22212
spec 15 9247 2283
spec 22213 2681 22214
refl 22207
law 22216
subst 22210 22206 22084 22215 22217
+ 9264 16224
+ 7121 22211
= 22219 22220
+ 9285 8
+ 9285 1
+ 5 22223
= 22222 22224
all 22225
spec 34 9247 2283
spec 22226 9785 22227
spec 22221 2681 22228
subst 22205 22207 22085 22218 22229
refl 22201
law 22231
subst 22204 22200 22085 22230 22232
+ 9264 10009
+ 6451 22211
= 22234 22235
spec 22226 64 22227
spec 22236 22193 22237
subst 22199 22201 22086 22233 22238
* 698 1
+ 2681 22240
+ 9247 22241
+ 9264 22074
= 22243 22211
= 22074 1
+ 64 9785
+ 2681 22246
+ 6451 7121
+ 2691 22248
= 22249 1
+ 2681 9785
+ 64 22251
+ 2691 7121
+ 6451 22253
= 22254 10009
spec 19086 9785 19087
refl 22252
law 22257
subst 22255 22251 22193 22256 22258
spec 21529 9785 21530
subst 22250 22252 22194 22259 22260
= 22074 2696
= 22073 1
* 22091 1
* 22093 5
= 22265 1
+ 59 9793
+ 69 7129
= 22268 1
+ 64 9793
+ 6451 7129
= 22271 10009
refl 22270
law 22273
subst 22272 9793 9785 9798 22274
= 22268 10453
refl 22267
law 22277
subst 22276 59 64 3521 22278
subst 22269 22270 22246 22275 22279
spec 22173 1 22174
subst 22266 22267 22246 22280 22281
= 22073 64
refl 22240
law 22284
subst 22283 698 22091 22186 22285
subst 22263 22264 22246 22282 22286
refl 22241
law 22288
subst 22262 22240 22246 22287 22289
subst 22245 22247 22194 22261 22290
refl 22242
law 22292
subst 22244 22241 22194 22291 22293
+ 1 22074
= 22075 22295
+ 9746 22241
refl 22297
law 22298
subst 22296 9746 9247 9751 22299
subst 22083 22242 22195 22294 22300
subst 22083 22195 22086 22239 22301
subst 22083 22086 22087 22192 22302
subst 22077 113 17 22082 22303
subst 22067 698 127 22072 22304
mp 22063 22064 22305
intro 22306
mp 22060 2283 22307
intro 22308
gen 22309
mp 116 2283 22310
intro 22311
dne 22312
mp 22055 2283 22313
intro 22314
gen 22315
mp 131 2283 22316
intro 22317
dne 22318
intro 22319
intro 22320
gen 22321
gen 22322
gen 22323
gen 22324
mp 158 22050 22325
intro 22326
+ 1033 1
= 22328 133
imp 22329 89
all 22330
imp 22331 89
+ 3561 1
= 22333 1033
imp 22334 89
all 22335
imp 22336 89
+ 1033 8
= 22338 133
spec 22335 8 2283
+ 3561 18
= 22341 14167
+ 16150 1
= 22341 22343
= 22341 1
+ 112 234
+ 5 22346
+ 1 22347
+ 698 113
+ 16150 8751
= 1 22350
= 22350 1
+ 22091 14167
+ 22093 21428
= 22354 1
+ 1 22346
+ 5 22356
spec 32 22346 16590
+ 234 14167
+ 5 22359
+ 375 21428
+ 17 22361
= 22362 25
= 22361 1
+ 1 1033
+ 5 3561
= 22366 8
spec 8422 112 8423
refl 22365
law 22369
subst 22367 1033 22346 22368 22370
+ 375 8
+ 5 1104
= 22372 22373
spec 8283 1 8284
spec 22374 112 22375
subst 22364 22365 22356 22371 22376
refl 22360
law 22378
subst 22363 22359 22356 22377 22379
+ 22093 1
+ 17 1104
= 22381 22382
spec 16252 234 16253
spec 22383 14167 22384
subst 22355 22360 22357 22380 22385
subst 22355 22357 22348 22358 22386
+ 22091 113
+ 22093 8751
= 22389 22381
refl 22388
law 22391
subst 22390 113 14167 21506 22392
+ 1 8751
= 22350 22394
refl 22349
law 22396
subst 22395 698 22091 22186 22397
subst 22352 22388 22353 22393 22398
subst 22352 22353 22348 22387 22399
subst 22351 22349 22348 22400 22397
+ 22346 13
+ 127 375
+ 22403 16302
= 22404 1
+ 1 22091
+ 112 22406
+ 5 22093
+ 127 22408
= 22409 1
+ 112 22091
+ 1 22411
+ 127 22093
+ 5 22413
= 22414 8
+ 127 25
= 22416 22002
spec 16731 5 16732
spec 22417 234 22418
refl 22412
law 22420
subst 22415 22411 22347 22419 22421
spec 16740 22091 16741
subst 22410 22412 22348 22422 22423
+ 234 13
+ 112 22425
+ 375 16302
+ 127 22427
= 22428 128
= 22427 1
+ 1 698
+ 5 16150
= 22432 8
refl 22431
law 22434
subst 22433 698 22091 22186 22435
spec 22374 5 22375
subst 22430 22431 22406 22436 22437
refl 22426
law 22439
subst 22429 22425 22406 22438 22440
+ 22403 1
+ 127 1104
= 22442 22443
+ 698 1
= 22445 16728
all 22446
spec 23 112 2283
spec 22447 234 22448
spec 22444 13 22449
subst 22405 22426 22407 22441 22450
subst 22405 22407 22348 22424 22451
+ 22346 8
+ 22403 18
= 22454 22442
refl 22453
law 22456
subst 22455 8 13 16532 22457
+ 1 18
= 22341 22459
refl 22338
law 22461
subst 22460 1033 22346 22368 22462
subst 22345 22453 22402 22458 22463
subst 22345 22402 22348 22452 22464
subst 22345 22348 22349 22401 22465
subst 22344 113 17 22082 22466
subst 22342 698 127 22072 22467
mp 22339 22340 22468
intro 22469
mp 22337 2283 22470
intro 22471
gen 22472
mp 116 2283 22473
intro 22474
dne 22475
mp 22332 2283 22476
intro 22477
gen 22478
mp 131 2283 22479
intro 22480
dne 22481
intro 22482
intro 22483
gen 22484
gen 22485
gen 22486
gen 22487
mp 145 22327 22488
intro 22489
= 8753 17
spec 20916 8 2283
+ 234 18
= 22493 1
= 22493 13
= 1 13874
subst 22496 8751 112 2283 13999
subst 4514 112 8751 22497 4516
+ 1 21428
+ 13874 5
= 1 22500
= 22500 1
+ 14164 5
= 22503 1
+ 5 11389
spec 32 127 16590
+ 17 698
= 22507 25
spec 10898 1 10899
refl 16739
law 22510
subst 22508 128 11389 22509 22511
+ 14164 1
+ 17 2150
= 22513 22514
spec 16252 127 16253
spec 22515 1 22516
subst 22504 16739 22505 22512 22517
subst 22504 22505 22499 22506 22518
= 22500 13
spec 10898 5 10899
refl 8752
law 22522
subst 22520 8751 21428 22521 22523
subst 22502 22024 22499 22519 22524
subst 22501 8752 22499 22525 22523
+ 127 13
+ 234 16302
= 22528 1
+ 5 13874
= 22530 8
refl 22394
law 22532
subst 22531 8751 21428 22521 22533
all 22374
spec 34 127 2283
spec 22535 1 22536
spec 16730 5 22537
subst 22529 22394 22499 22534 22538
= 22493 2150
refl 8753
law 22541
subst 22540 8 13 16532 22542
subst 22494 22527 22499 22539 22543
subst 22494 22499 8752 22526 22544
subst 22495 8751 112 22498 22545
subst 22494 113 17 22082 22546
mp 22491 22492 22547
intro 22548
mp 20918 2283 22549
intro 22550
gen 22551
mp 116 2283 22552
intro 22553
dne 22554
mp 15851 2283 22555
intro 22556
gen 22557
mp 116 2283 22558
intro 22559
dne 22560
intro 22561
intro 22562
gen 22563
gen 22564
gen 22565
mp 126 22490 22566
intro 22567
= 6126 1
spec 106 0 2283
= 6128 1
subst 22571 5 1 2283 6361
mp 22569 22570 22572
intro 22573
intro 22574
gen 22575
gen 22576
mp 111 22568 22577
intro 22578
= 18832 193
spec 100 51 2283
= 1 6
subst 22582 193 456 18851 21817
subst 18836 456 193 22583 18834
mp 22580 22581 22584
intro 22585
gen 22586
mp 103 22579 22587
intro 22588
spec 95 1 2283
spec 3 1 2283
mp 3 22590 22591
intro 22592
gen 22593
mp 98 22589 22594
intro 22595
= 18837 1
spec 90 0 2283
mp 22597 22598 18841
intro 22599
gen 22600
mp 93 22596 22601
intro 22602
* 69 193
* 17 221
= 22604 22605
imp 84 22606
all 22607
* 5 3517
= 404 22609
ind 84
* 5 0
* 17 0
= 22613 70
= 1 22612
mul0 1
law 22616
refl 3517
law 22618
subst 22615 3517 0 22617 22619
refl 22612
law 22621
subst 22614 0 3517 22620 22622
= 1 22613
mul0 5
law 22625
subst 22624 22612 0 22626 22622
subst 3484 22612 22609 22623 22627
mul0 59
law 22629
subst 3513 0 22609 22628 22630
mp 22610 22611 22631
* 572 6
= 22633 1
+ 82 69
* 572 5
+ 22636 572
= 22637 1
+ 83 69
+ 19506 572
= 22640 1
+ 59 5
* 17 22642
+ 69 17
* 112 22644
= 22645 478
= 1 21402
mulS 5 1
law 22648
refl 221
law 22650
subst 22647 221 22642 22649 22651
refl 22643
law 22653
subst 22646 22642 221 22652 22654
= 1 22645
+ 69 1
* 112 22657
+ 19506 478
= 22658 22659
spec 17131 59 17132
spec 22660 5 22661
subst 22656 22643 22639 22662 22654
subst 22641 22643 22605 22655 22663
= 22637 18593
refl 22635
law 22666
subst 22665 82 83 2283 22667
subst 22638 22639 22605 22664 22668
mulS 69 1
law 22670
subst 22634 22635 22605 22669 22671
intro 22672
gen 22673
mp 22608 22632 22674
gen 22675
gen 22676
mp 87 22603 22677
intro 22678
* 7368 5
= 22680 1
* 1 18
* 5 7368
= 22683 1
+ 2716 64
+ 2681 6451
= 22686 1
+ 70 64
+ 148 6451
+ 148 1
= 22689 22690
spec 66 1 2283
spec 65 5 22692
refl 22688
law 22694
subst 22691 64 59 22693 22695
= 22686 21482
spec 65 17 22692
refl 22685
law 22699
subst 22697 2716 70 22698 22700
subst 22687 22688 77 22696 22701
* 5 113
+ 2681 59
= 22703 22704
spec 73 17 16392
spec 22705 5 22706
subst 22684 22685 77 22702 22707
* 7368 1
* 1 7368
= 22709 22710
spec 66 18 2283
spec 22711 1 22712
subst 22681 22682 77 22708 22713
gen 22714
gen 22715
gen 22716
mp 81 22679 22717
intro 22718
* 17 21607
+ 69 220
= 22720 22721
imp 72 22722
all 22723
* 5 18837
+ 59 22612
= 22725 22726
ind 72
* 17 6126
= 22729 1
= 69 1
+ 59 0
+ 69 0
= 22733 22657
refl 22732
law 22735
subst 22734 0 22612 22627 22736
= 1 22733
add0 59
law 22739
subst 22738 22732 59 22740 22736
subst 22731 22732 22726 22737 22741
= 22729 70
refl 22725
law 22744
subst 22743 18837 1 18841 22745
subst 22730 59 22726 22742 22746
mp 22727 22728 22747
* 112 21622
= 22749 1
* 17 9
* 112 21620
= 22752 1
+ 68 17
* 112 18
+ 22755 112
= 22756 1
+ 71 17
+ 572 148
+ 22759 112
= 22760 1
+ 70 17
+ 69 22762
+ 148 112
+ 572 22764
+ 572 1
= 22765 22766
mulS 17 1
law 22768
subst 21322 220 22762 22769 21324
refl 22763
law 22771
subst 22767 22762 220 22770 22772
+ 22759 1
+ 572 22690
= 22774 22775
+ 3175 5
+ 22777 1
+ 3175 8
= 22778 22779
all 22780
spec 23 69 2283
spec 22781 70 22782
spec 22776 17 22783
subst 22761 22763 22721 22773 22784
= 22756 14167
refl 22754
law 22787
subst 22786 68 71 2283 22788
subst 22757 22758 22721 22785 22789
mulS 17 8
law 22791
subst 22753 22754 22721 22790 22792
= 22749 478
refl 22720
law 22795
subst 22794 21607 9 21625 22796
subst 22750 22751 22721 22793 22797
intro 22798
gen 22799
mp 22724 22748 22800
gen 22801
gen 22802
mp 75 22719 22803
intro 22804
= 221 20365
imp 65 22806
all 22807
= 3517 48
ind 65
= 22612 1
* 0 5
= 1 22812
spec 49 1 2283
refl 48
law 22815
subst 22813 48 0 22814 22816
subst 22811 0 48 22817 22617
mp 22809 22810 22818
= 21402 1
= 22644 1
+ 64 5
= 1 13352
spec 62 1 2283
spec 61 5 22824
refl 20365
law 22826
subst 22823 20365 22822 22825 22827
= 22644 42
refl 22642
law 22830
subst 22829 59 64 2283 22831
subst 22821 22822 20365 22828 22832
subst 22820 22642 20365 22833 22649
intro 22834
gen 22835
mp 22808 22819 22836
gen 22837
mp 67 22805 22838
intro 22839
* 6 193
+ 221 193
= 22841 22842
imp 61 22843
all 22844
+ 3517 0
= 20488 22846
ind 61
= 20492 1
+ 22612 0
= 1 22850
add0 3517
law 22852
refl 22846
law 22854
subst 22851 22846 3517 22853 22855
subst 3484 3517 22846 22856 22620
subst 22849 0 22846 22857 20496
mp 22847 22848 22858
* 168 6
= 22860 1
+ 273 168
= 22862 1
+ 60 6
+ 69 5
+ 22865 168
= 22866 1
+ 60 5
s 22868
+ 22865 17
s 22870
= 22871 1
+ 22642 1
s 22873
+ 22644 5
s 22875
= 22876 1
+ 22642 193
+ 22644 6
= 22879 21841
refl 22878
law 22881
subst 22880 22642 221 22652 22882
= 1 22879
addS 22642 1
law 22885
subst 22884 22878 22874 22886 22882
subst 22877 22878 22842 22883 22887
= 22871 193
+ 22865 1
+ 22657 5
= 22890 22891
+ 668 1
+ 22766 5
= 22893 22894
all 22895
spec 29 59 2283
spec 22896 1 22897
spec 22892 5 22898
refl 22869
law 22900
subst 22889 22868 22873 22899 22901
subst 22872 22874 22842 22888 22902
addS 60 5
law 22904
subst 22867 22869 22842 22903 22905
= 22862 21845
subst 22907 58 60 2283 20612
subst 22863 22864 22842 22906 22908
mulS 6 1
law 22910
subst 22861 20610 22842 22909 22911
intro 22912
gen 22913
mp 22845 22859 22914
gen 22915
mp 63 22840 22916
intro 22917
* 51 193
= 22919 193
imp 56 22920
all 22921
* 51 0
= 22923 0
ind 56
mul0 51
law 22926
mp 22924 22925 22927
* 51 6
= 22929 1
+ 55 51
+ 238 51
= 22932 1
+ 55 0
s 22934
+ 238 0
s 22936
= 22937 1
s 55
= 239 193
refl 22939
law 22941
subst 22940 55 1 2283 22942
= 22937 193
add0 55
law 22945
refl 22935
law 22947
subst 22944 22934 55 22946 22948
subst 22938 22939 193 22943 22949
addS 55 0
law 22951
subst 22933 22935 193 22950 22952
mulS 51 1
law 22954
subst 22930 22931 193 22953 22955
intro 22956
gen 22957
mp 22922 22928 22958
mp 57 22918 22959
intro 22960
= 6366 1
+ 3517 1
+ 22612 5
= 22964 1
= 22964 13
refl 22963
law 22967
subst 22966 3517 0 22617 22968
subst 22965 2 1 22591 22969
mulS 1 0
law 22971
subst 22962 22963 1 22970 22972
gen 22973
mp 54 22961 22974
intro 22975
* 0 193
= 22977 0
imp 49 22978
all 22979
* 0 0
= 22981 0
ind 49
mul0 0
law 22984
mp 22982 22983 22985
* 0 6
= 22987 1
+ 48 0
+ 22812 0
= 22990 1
add0 48
law 22992
subst 22991 48 0 2283 22993
mulS 0 1
law 22995
subst 22988 22989 0 22994 22996
intro 22997
gen 22998
mp 22980 22986 22999
mp 50 22976 23000
intro 23001
= 113 25
imp 23003 5094
= 128 8
imp 23005 21335
all 23006
spec 40 17 2283
spec 23007 5 23008
spec 23004 1 23009
= 135 1
= 21898 1
spec 14 5 18833
subst 23012 13 8 23013 2283
subst 23011 42 8 23014 21934
mp 36 23010 23015
intro 23016
gen 23017
gen 23018
gen 23019
mp 47 23002 23020
intro 23021
+ 17 193
= 23023 21607
imp 23024 37
imp 38 23025
all 23026
= 6126 18837
imp 23028 104
ind 38
subst 22571 18837 1 18841 2283
subst 3225 6126 1 23031 21857
intro 23032
mp 23029 23030 23033
= 21893 9
inj 25 8
law 23036
+ 112 6
= 23038 1
subst 23039 21607 9 21625 2283
= 1 23038
addS 17 1
law 23042
refl 23023
law 23044
subst 23041 23023 21893 23043 23045
subst 21896 23023 9 23040 23046
mp 23035 23037 23047
mp 36 2283 23048
intro 23049
intro 23050
gen 23051
mp 23027 23034 23052
gen 23053
gen 23054
mp 41 23022 23055
intro 23056
+ 112 18
= 23058 1
+ 7368 5
= 23060 1
+ 16302 1
+ 17 112
+ 23063 1
= 23064 16991
spec 16252 17 16253
spec 23065 1 23066
= 23060 13
spec 14168 5 14169
refl 19
law 23070
subst 23068 18 16302 23069 23071
subst 23061 23062 31 23067 23072
= 1 23060
+ 7368 1
= 23075 16990
spec 8755 5 8756
spec 23076 1 23077
subst 23074 19 20 23078 23071
subst 23059 19 31 23073 23079
gen 23080
gen 23081
gen 23082
mp 35 23057 23083
intro 23084
+ 17 13
+ 135 17
= 1 23087
spec 8755 1 8756
spec 16251 5 23089
refl 26
law 23091
subst 23088 26 23086 23090 23092
= 23058 113
refl 20
law 23095
subst 23094 8 13 16532 23096
subst 23059 23086 26 23093 23097
subst 23061 20 26 23098 23078
gen 23099
gen 23100
gen 23101
mp 30 23085 23102
intro 23103
+ 18 193
+ 17 21607
= 23105 23106
imp 21 23107
all 23108
+ 8 0
+ 5 18837
= 23110 23111
ind 21
+ 18 0
= 23114 1
= 18 25
= 1 6126
refl 18837
law 23118
subst 23117 18837 1 18841 23119
subst 23116 1 18837 23120 5954
add0 8
law 23122
subst 23115 8 23111 23121 23123
mp 23112 23113 23124
+ 7368 6
= 23126 1
s 19
s 23060
= 23129 1
s 20
s 23058
= 23132 1
+ 17 9
+ 112 21620
= 23135 113
refl 23134
law 23137
subst 23136 9 21607 21628 23138
= 1 23135
addS 17 8
law 23141
subst 23140 23134 23131 23142 23138
subst 23133 23134 23106 23139 23143
= 23129 193
refl 23128
law 23146
subst 23145 19 20 2283 23147
subst 23130 23131 23106 23144 23148
addS 18 1
law 23150
subst 23127 23128 23106 23149 23151
intro 23152
gen 23153
mp 23109 23125 23154
gen 23155
gen 23156
mp 24 23104 23157
intro 23158
= 21607 18779
imp 14 23160
all 23161
= 18837 2
ind 14
= 1 12382
refl 2
law 23166
subst 23165 2 1 22591 23167
subst 22569 1 2 23168 18841
mp 23163 23164 23169
s 13
= 1 18782
spec 11 1 2283
spec 10 5 23173
subst 23172 18779 23171 23174 18853
= 21620 193
refl 9
law 23177
subst 23176 8 13 2283 23178
subst 21621 23171 18779 23175 23179
subst 21853 9 18779 23180 21625
intro 23181
gen 23182
mp 23162 23170 23183
gen 23184
mp 16 23159 23185
intro 23186
+ 6 193
s 21607
= 23188 23189
imp 10 23190
all 23191
+ 193 0
= 23193 18838
ind 10
+ 6 0
= 23196 1
subst 21795 1 18837 23120 21817
add0 193
law 23199
subst 23197 193 18838 23198 23200
mp 23194 23195 23201
+ 168 6
= 23203 1
s 7
s 18785
= 23206 1
s 9
s 21620
= 23209 193
refl 23208
law 23211
subst 23210 9 21607 21628 23212
= 23206 193
refl 23205
law 23215
subst 23214 7 9 2283 23216
subst 23207 23208 23189 23213 23217
addS 6 1
law 23219
subst 23204 23205 23189 23218 23220
intro 23221
gen 23222
mp 23192 23202 23223
gen 23224
mp 12 23187 23225
intro 23226
+ 0 193
= 23228 193
imp 3 23229
all 23230
+ 0 0
= 23232 0
ind 3
mp 23233 23234 6028
+ 0 6
= 23236 1
s 2
s 12382
= 23239 193
refl 23238
law 23241
subst 23240 2 1 2283 23242
addS 0 1
law 23244
subst 23237 23238 193 23243 23245
intro 23246
gen 23247
mp 23231 23235 23248
mp 4 23227 23249"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
