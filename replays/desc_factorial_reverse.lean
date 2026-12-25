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
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 3 10
= 2 11
imp 12 5
all 13
imp 14 5
v n2
v n1
+ 16 17
+ 0 10
= 18 19
imp 15 20
+ 11 1
= 22 0
imp 23 5
all 24
imp 25 5
= 17 9
imp 26 27
imp 28 5
imp 21 29
imp 30 5
s 10
+ 32 1
* 10 17
s 34
= 33 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 10
= 16 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 16
+ 49 1
v n9
= 50 51
imp 52 5
all 53
imp 54 5
s 17
+ 56 1
* 49 0
s 58
= 57 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 17
= 3 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
* 49 17
s 73
+ 74 1
s 49
* 76 0
s 77
= 75 78
imp 79 5
all 80
imp 81 5
* 1 78
+ 83 73
= 3 84
imp 85 5
all 86
imp 87 5
imp 88 5
imp 82 89
imp 90 5
imp 72 91
imp 55 92
all 93
all 94
s 3
+ 96 1
v n7
s 98
* 99 17
s 100
= 97 101
imp 102 5
all 103
imp 104 5
* 1 101
+ 106 3
= 16 107
imp 108 5
all 109
imp 110 5
imp 111 5
imp 105 112
imp 113 5
imp 114 5
imp 95 115
imp 116 5
imp 117 5
imp 48 118
imp 119 5
imp 120 5
all 121
imp 122 5
imp 123 5
all 124
imp 125 5
v n6
s 127
+ 128 1
v n5
= 129 130
imp 131 5
all 132
imp 133 5
= 1 9
imp 134 135
+ 130 1
= 137 127
imp 138 5
all 139
imp 140 5
v n8
+ 142 0
= 143 51
v n14
= 50 145
imp 146 5
all 147
imp 148 5
imp 149 92
all 150
all 151
s 130
+ 153 1
v n12
s 155
* 156 17
s 157
= 154 158
imp 159 5
all 160
imp 161 5
* 1 158
+ 163 130
= 16 164
imp 165 5
all 166
imp 167 5
imp 168 5
imp 162 169
imp 170 5
imp 171 5
imp 152 172
imp 173 5
imp 174 5
imp 48 175
imp 176 5
imp 177 5
all 178
imp 179 5
imp 180 5
all 181
imp 182 5
v n13
= 50 184
imp 185 5
all 186
imp 187 5
imp 188 92
all 189
all 190
v n11
s 192
* 193 17
s 194
= 97 195
imp 196 5
all 197
imp 198 5
* 1 195
+ 200 3
= 16 201
imp 202 5
all 203
imp 204 5
imp 205 5
imp 199 206
imp 207 5
imp 208 5
imp 191 209
imp 210 5
imp 211 5
imp 48 212
imp 213 5
imp 214 5
all 215
imp 216 5
imp 217 5
all 218
imp 219 5
= 50 142
imp 221 5
all 222
imp 223 5
imp 224 92
all 225
all 226
s 0
+ 228 1
* 128 17
s 230
= 229 231
imp 232 5
all 233
imp 234 5
* 1 231
+ 236 0
= 16 237
imp 238 5
all 239
imp 240 5
imp 241 5
imp 235 242
imp 243 5
imp 244 5
imp 227 245
imp 246 5
imp 247 5
imp 48 248
imp 249 5
imp 250 5
all 251
imp 252 5
imp 253 5
all 254
imp 255 5
* 17 1
* 257 3
= 258 16
imp 259 5
imp 256 260
imp 261 5
imp 262 5
imp 220 263
imp 264 5
imp 265 5
imp 183 266
imp 267 5
imp 268 5
imp 144 269
imp 270 5
imp 271 5
all 272
imp 273 5
imp 274 5
all 275
imp 276 5
imp 277 5
all 278
imp 279 5
imp 280 5
all 281
imp 282 5
imp 141 283
imp 284 5
imp 136 285
imp 286 5
= 16 257
imp 288 5
imp 287 289
imp 290 5
imp 291 5
imp 126 292
imp 293 5
imp 294 5
all 295
imp 296 5
imp 297 5
all 298
imp 299 5
+ 10 1
+ 130 127
= 301 302
imp 303 5
all 304
imp 305 5
+ 3 130
= 301 307
imp 306 308
+ 302 1
= 310 10
imp 311 5
all 312
imp 313 5
imp 314 135
imp 315 5
imp 309 316
imp 317 5
= 57 127
imp 319 5
all 320
imp 321 5
imp 322 27
+ 127 1
= 324 17
imp 325 5
all 326
imp 327 5
+ 51 0
= 329 3
= 154 101
imp 331 5
all 332
imp 333 5
+ 106 130
= 16 335
imp 336 5
all 337
imp 338 5
imp 339 5
imp 334 340
imp 341 5
imp 342 5
imp 95 343
imp 344 5
imp 345 5
imp 48 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
= 97 158
imp 355 5
all 356
imp 357 5
+ 163 3
= 16 359
imp 360 5
all 361
imp 362 5
imp 363 5
imp 358 364
imp 365 5
imp 366 5
imp 152 367
imp 368 5
imp 369 5
imp 48 370
imp 371 5
imp 372 5
all 373
imp 374 5
imp 375 5
all 376
imp 377 5
* 257 130
= 379 16
imp 380 5
imp 256 381
imp 382 5
imp 383 5
imp 378 384
imp 385 5
imp 386 5
imp 354 387
imp 388 5
imp 389 5
imp 330 390
imp 391 5
imp 392 5
all 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 401 5
all 402
imp 403 5
imp 328 404
imp 405 5
imp 323 406
imp 407 5
imp 408 5
imp 318 409
imp 410 5
imp 411 5
all 412
imp 413 5
imp 414 289
imp 415 5
imp 416 5
imp 126 417
imp 418 5
imp 419 5
all 420
imp 421 5
imp 422 5
all 423
imp 424 5
imp 300 425
imp 31 426
imp 8 427
all 428
all 429
all 430
all 431"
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
imp 446 201
imp 117 191
imp 891 89
imp 890 892
imp 893 89
imp 894 89
all 895
imp 896 89
all 897
all 898
= 0 0
imp 186 900
+ 127 112
= 902 435
v n10
= 169 904
imp 905 89
all 906
imp 907 89
imp 908 286
all 909
all 910
+ 634 1
s 761
* 913 5
s 914
= 912 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 435
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 928 89
imp 911 929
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
= 169 794
imp 941 89
all 942
imp 943 89
imp 944 286
all 945
all 946
s 590
* 948 5
s 949
= 633 950
imp 951 89
all 952
imp 953 89
* 1 950
+ 955 127
= 17 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 954 961
imp 962 89
imp 963 89
imp 947 964
imp 965 89
imp 966 89
imp 247 967
imp 968 89
imp 969 89
all 970
imp 971 89
imp 972 89
all 973
imp 974 89
= 169 761
imp 976 89
all 977
imp 978 89
imp 979 286
all 980
all 981
* 844 5
s 983
= 736 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 112
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
imp 997 89
imp 982 998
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
* 59 0
= 1010 17
imp 1011 89
imp 1009 1012
imp 1013 89
imp 1014 89
imp 975 1015
imp 1016 89
imp 1017 89
imp 940 1018
imp 1019 89
imp 1020 89
imp 903 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 204 1035
imp 1036 89
imp 901 1037
imp 1038 89
imp 186 1039
all 1040
all 1041
+ 435 112
= 1043 583
v n11
= 169 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 286
all 1050
all 1051
s 794
* 1053 5
s 1054
= 912 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 435
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1052 1069
imp 1070 89
imp 1071 89
imp 247 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 633 915
imp 1081 89
all 1082
imp 1083 89
+ 920 127
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 911 1093
imp 1094 89
imp 1095 89
imp 247 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
* 59 127
= 1105 17
+ 948 1
= 1107 583
imp 1108 89
all 1109
imp 1110 89
= 127 0
imp 1111 1112
+ 583 1
= 1114 590
imp 1115 89
all 1116
imp 1117 89
+ 794 112
= 1119 904
v n15
= 169 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 286
all 1126
all 1127
v n13
s 1129
* 1130 5
s 1131
= 912 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 435
= 17 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
imp 1145 89
imp 1128 1146
imp 1147 89
imp 1148 89
imp 247 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
v n14
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 286
all 1163
all 1164
v n12
s 1166
* 1167 5
s 1168
= 633 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1165 1183
imp 1184 89
imp 1185 89
imp 247 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 761
= 1195 17
imp 1196 89
imp 1009 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
imp 1202 89
imp 1157 1203
imp 1204 89
imp 1205 89
imp 1120 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1118 1220
imp 1221 89
imp 1113 1222
imp 1223 89
imp 1106 1224
imp 1009 1225
imp 1104 1226
imp 1080 1227
imp 1044 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
all 1235
= 7 0
imp 1237 89
all 1238
imp 1239 89
= 51 0
imp 1240 1241
+ 0 112
= 1243 127
= 912 950
imp 1245 89
all 1246
imp 1247 89
+ 955 435
= 17 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
imp 1256 89
imp 947 1257
imp 1258 89
imp 1259 89
imp 247 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
= 633 234
imp 1269 89
all 1270
imp 1271 89
+ 239 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 289 1281
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 59 51
= 1293 17
imp 1294 89
imp 1009 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1268 1301
imp 1302 89
imp 1303 89
imp 1244 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 97 1318
imp 1319 89
imp 1242 1320
imp 1321 89
all 1322
imp 186 89
imp 1324 204
all 1325
all 1326
= 736 234
imp 1328 89
all 1329
imp 1330 89
+ 239 112
= 17 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
imp 1331 1337
imp 1338 89
imp 1339 89
imp 289 1340
imp 1341 89
imp 1342 89
imp 247 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
= 1 51
imp 1351 1352
all 1353
= 736 857
imp 1355 89
all 1356
imp 1357 89
+ 862 112
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 851 1367
imp 1368 89
imp 1369 89
imp 247 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 169 590
imp 1379 89
all 1380
imp 1381 89
imp 1382 286
all 1383
all 1384
* 634 5
s 1386
= 736 1387
imp 1388 89
all 1389
imp 1390 89
* 1 1387
+ 1392 112
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1391 1398
imp 1399 89
imp 1400 89
imp 1385 1401
imp 1402 89
imp 1403 89
imp 247 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
* 168 1
= 5 1413
imp 1414 89
imp 1412 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1378 1420
all 1421
all 1422
= 633 1387
imp 1424 89
all 1425
imp 1426 89
+ 1392 127
= 17 1428
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1427 1433
imp 1434 89
imp 1435 89
imp 1385 1436
imp 1437 89
imp 1438 89
imp 247 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1412 104
imp 1447 1448
all 1449
all 1450
all 1451
imp 1009 1106
imp 1104 1453
imp 1080 1454
imp 1044 1455
imp 1224 1456
all 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
+ 369 17
= 1465 127
= 912 127
imp 1467 89
all 1468
imp 1469 89
= 5 0
imp 1470 1471
= 128 435
imp 1473 89
all 1474
imp 1475 89
+ 590 112
= 1477 761
= 169 1129
imp 1479 89
all 1480
imp 1481 89
imp 1482 286
all 1483
all 1484
s 1045
* 1486 5
s 1487
= 912 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 435
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1485 1502
imp 1503 89
imp 1504 89
imp 247 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 169 1166
imp 1514 89
all 1515
imp 1516 89
imp 1517 286
all 1518
all 1519
s 904
* 1521 5
s 1522
= 633 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 127
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1520 1537
imp 1538 89
imp 1539 89
imp 247 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
* 59 435
= 1549 17
imp 1550 89
imp 1009 1551
imp 1552 89
imp 1553 89
imp 1548 1554
imp 1555 89
imp 1556 89
imp 1513 1557
imp 1558 89
imp 1559 89
imp 1478 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1476 1574
imp 1575 89
imp 1472 1576
imp 1577 89
= 912 632
imp 1579 89
all 1580
imp 1581 89
imp 1582 191
= 633 435
imp 1584 89
all 1585
imp 1586 89
+ 948 112
= 1588 761
= 169 1167
imp 1590 89
all 1591
imp 1592 89
imp 1593 286
all 1594
all 1595
s 1521
* 1597 5
s 1598
= 633 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1596 1613
imp 1614 89
imp 1615 89
imp 247 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1106 89
imp 1009 1625
imp 1626 89
imp 1627 89
imp 1624 1628
imp 1629 89
imp 1630 89
imp 1513 1631
imp 1632 89
imp 1633 89
imp 1589 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1587 1648
imp 1649 89
imp 1583 1650
imp 1651 89
s 634
+ 1653 1
= 1654 632
imp 1655 89
all 1656
imp 1657 89
imp 1658 216
= 1588 913
= 169 1130
imp 1661 89
all 1662
imp 1663 89
imp 1664 286
all 1665
all 1666
s 1486
* 1668 5
s 1669
= 912 1670
imp 1671 89
all 1672
imp 1673 89
* 1 1670
+ 1675 435
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1674 1681
imp 1682 89
imp 1683 89
imp 1667 1684
imp 1685 89
imp 1686 89
imp 247 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
+ 435 127
* 59 1696
= 1697 17
imp 1698 89
imp 1009 1699
imp 1700 89
imp 1701 89
imp 1624 1702
imp 1703 89
imp 1704 89
imp 1695 1705
imp 1706 89
imp 1707 89
imp 1660 1708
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
imp 638 1722
imp 1723 89
imp 1659 1724
imp 1725 89
imp 1652 1726
imp 1578 1727
imp 1466 1728
all 1729
all 1730
all 1731
all 1732
all 1733
imp 843 315
all 1735
all 1736
= 736 17
imp 1738 89
all 1739
imp 1740 89
imp 1741 191
imp 1104 1628
imp 1743 89
imp 1744 89
imp 1080 1745
imp 1746 89
imp 1747 89
imp 1044 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 446 1762
imp 1763 89
imp 1742 1764
imp 1765 89
imp 1766 191
imp 1741 1767
all 1768
all 1769
all 1770
= 633 112
imp 1772 89
all 1773
imp 1774 89
imp 1775 1471
= 113 127
imp 1777 89
all 1778
imp 1779 89
+ 583 112
= 1781 590
= 912 1523
imp 1783 89
all 1784
imp 1785 89
+ 1528 435
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
imp 1520 1795
imp 1796 89
imp 1797 89
imp 247 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
= 633 1055
imp 1807 89
all 1808
imp 1809 89
+ 1060 127
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1810 1816
imp 1817 89
imp 1818 89
imp 1052 1819
imp 1820 89
imp 1821 89
imp 247 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 1554
imp 1831 89
imp 1832 89
imp 1806 1833
imp 1834 89
imp 1835 89
imp 1782 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1780 1850
imp 1851 89
imp 1776 1852
imp 1853 89
imp 1775 191
imp 1830 1628
imp 1856 89
imp 1857 89
imp 1806 1858
imp 1859 89
imp 1860 89
imp 1782 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1780 1875
imp 1876 89
imp 1855 1877
imp 1878 89
imp 1879 104
imp 1854 1880
all 1881
all 1882
all 1883
all 1884
imp 180 1241
= 902 127
imp 975 1298
imp 1888 89
imp 1889 89
imp 1268 1890
imp 1891 89
imp 1892 89
imp 1887 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 92 1907
imp 1908 89
imp 1886 1909
imp 1910 89
all 1911
= 633 369
imp 1913 89
all 1914
imp 1915 89
imp 1916 191
= 736 127
imp 1918 89
all 1919
imp 1920 89
+ 844 112
= 1922 590
= 169 1486
imp 1924 89
all 1925
imp 1926 89
imp 1927 286
all 1928
all 1929
s 1053
* 1931 5
s 1932
= 633 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 247 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1628
imp 1959 89
imp 1960 89
imp 1806 1961
imp 1962 89
imp 1963 89
imp 1923 1964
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
imp 1975 89
all 1976
imp 1977 89
imp 1921 1978
imp 1979 89
imp 1917 1980
imp 1981 89
+ 855 1
= 1983 369
imp 1984 89
all 1985
imp 1986 89
imp 1987 216
= 736 632
imp 1989 89
all 1990
imp 1991 89
= 1922 948
= 912 1599
imp 1994 89
all 1995
imp 1996 89
+ 1604 435
= 17 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
imp 1997 2003
imp 2004 89
imp 2005 89
imp 1596 2006
imp 2007 89
imp 2008 89
imp 247 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 1958 1702
imp 2018 89
imp 2019 89
imp 2017 2020
imp 2021 89
imp 2022 89
imp 1993 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1992 2037
imp 2038 89
imp 1988 2039
imp 2040 89
imp 1982 2041
imp 1854 2042
all 2043
all 2044
all 2045
all 2046
imp 1766 89
all 2048
imp 2049 89
all 2050
all 2051
= 302 902
imp 2053 89
all 2054
imp 2055 89
+ 112 17
= 302 2057
imp 2056 2058
+ 902 1
= 2060 51
imp 2061 89
all 2062
imp 2063 89
imp 2064 191
imp 2065 89
imp 2059 2066
imp 2067 89
imp 494 1471
= 1781 127
imp 1268 1833
imp 2071 89
imp 2072 89
imp 2070 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 121 2087
imp 2088 89
imp 2069 2089
imp 2090 89
imp 2091 89
imp 2068 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
all 2100
all 2101
= 633 984
imp 2103 89
all 2104
imp 2105 89
+ 989 127
= 17 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 89
imp 982 2115
imp 2116 89
imp 2117 89
imp 247 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
+ 583 435
= 302 2127
imp 2128 89
all 2129
imp 2130 89
= 302 1696
imp 2131 2132
+ 2127 1
= 2134 51
imp 2135 89
all 2136
imp 2137 89
imp 2138 191
imp 2139 89
imp 2133 2140
imp 2141 89
= 7 435
imp 2143 89
all 2144
imp 2145 89
imp 2146 1471
+ 435 1
= 2148 5
imp 2149 89
all 2150
imp 2151 89
+ 761 112
= 2153 127
= 633 1488
imp 2155 89
all 2156
imp 2157 89
+ 1493 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 1485 2167
imp 2168 89
imp 2169 89
imp 247 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 1554
imp 2179 89
imp 2180 89
imp 1268 2181
imp 2182 89
imp 2183 89
imp 2154 2184
imp 2185 89
imp 2186 89
all 2187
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
imp 2152 2198
imp 2199 89
imp 2147 2200
imp 2201 89
imp 2202 89
imp 2142 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
= 17 59
imp 2209 89
imp 2208 2210
imp 2211 89
imp 2212 89
imp 2126 2213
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
all 2224
all 2225
imp 1111 191
imp 1194 1628
imp 2228 89
imp 2229 89
imp 1157 2230
imp 2231 89
imp 2232 89
imp 1120 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 1118 2247
imp 2248 89
imp 2227 2249
imp 2250 89
= 127 59
imp 2252 89
imp 2251 2253
imp 2254 89
imp 2255 89
imp 1104 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 1470 191
imp 1548 1628
imp 2266 89
imp 2267 89
imp 1513 2268
imp 2269 89
imp 2270 89
imp 1478 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1476 2285
imp 2286 89
imp 2265 2287
imp 2288 89
imp 2289 2209
imp 2126 2290
imp 2264 2291
all 2292
all 2293
all 2294
all 2295
all 2296
+ 844 1
= 2298 435
imp 2299 89
all 2300
imp 2301 89
imp 2302 191
= 2148 583
imp 2304 89
all 2305
imp 2306 89
= 2153 794
= 912 1169
imp 2309 89
all 2310
imp 2311 89
+ 1174 435
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
imp 1165 2321
imp 2322 89
imp 2323 89
imp 247 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2178 1628
imp 2333 89
imp 2334 89
imp 2332 2335
imp 2336 89
imp 2337 89
imp 2308 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2307 2352
imp 2353 89
imp 2303 2354
imp 2355 89
= 112 59
imp 2357 89
imp 2356 2358
imp 2359 89
imp 2360 89
imp 975 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2356 2210
imp 2370 89
imp 2371 89
imp 975 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 104
imp 2369 2381
all 2382
all 2383
all 2384
all 2385
= 18 112
imp 1780 2387
imp 132 1471
imp 2389 89
imp 2388 2390
imp 2391 89
imp 1780 443
imp 132 191
imp 2394 89
imp 2393 2395
imp 2396 89
imp 2397 104
imp 2392 2398
all 2399
all 2400
all 2401
all 2402
imp 2132 89
all 2404
imp 2405 89
imp 2406 2053
+ 1696 1
= 2408 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
imp 2413 89
imp 2407 2414
imp 2415 89
= 7 127
imp 2417 89
all 2418
imp 2419 89
= 17 0
imp 2420 2421
= 1477 127
* 59 583
= 2424 17
imp 2425 89
imp 1009 2426
imp 2427 89
imp 2428 89
imp 1548 2429
imp 2430 89
imp 2431 89
imp 1268 2432
imp 2433 89
imp 2434 89
imp 2423 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 706 2449
imp 2450 89
imp 2422 2451
imp 2452 89
imp 2453 89
imp 2416 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2068 2091
imp 2459 2460
all 2461
all 2462
all 2463
all 2464
imp 2420 1471
imp 1268 1557
imp 2467 89
imp 2468 89
imp 2423 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 706 2483
imp 2484 89
imp 2466 2485
imp 2486 89
imp 2487 89
imp 2416 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 104
imp 2459 2494
all 2495
all 2496
all 2497
all 2498
+ 761 590
= 302 2500
imp 2501 89
all 2502
imp 2503 89
+ 590 583
= 302 2505
imp 2504 2506
+ 2500 1
= 2508 51
imp 2509 89
all 2510
imp 2511 89
imp 2512 191
imp 2513 89
imp 2507 2514
imp 2515 89
= 7 590
imp 2517 89
all 2518
imp 2519 89
imp 2520 1471
+ 590 1
= 2522 5
imp 2523 89
all 2524
imp 2525 89
+ 904 112
= 2527 127
= 633 1132
imp 2529 89
all 2530
imp 2531 89
+ 1137 127
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2532 2538
imp 2539 89
imp 2540 89
imp 1128 2541
imp 2542 89
imp 2543 89
imp 247 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 1554
imp 2553 89
imp 2554 89
imp 1268 2555
imp 2556 89
imp 2557 89
imp 2528 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2526 2572
imp 2573 89
imp 2521 2574
imp 2575 89
imp 2576 89
imp 2516 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 2253
imp 2583 89
imp 2584 89
imp 1104 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2208 2209
imp 2126 2594
imp 2593 2595
all 2596
all 2597
all 2598
all 2599
all 2600
imp 2506 89
all 2602
imp 2603 89
imp 2604 2128
+ 2505 1
= 2606 51
imp 2607 89
all 2608
imp 2609 89
imp 2610 191
imp 2611 89
imp 2605 2612
imp 2613 89
= 7 583
imp 2615 89
all 2616
imp 2617 89
imp 2618 1471
= 1114 5
imp 2620 89
all 2621
imp 2622 89
= 1119 127
imp 1194 1554
imp 2625 89
imp 2626 89
imp 1268 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2623 2644
imp 2645 89
imp 2619 2646
imp 2647 89
imp 2648 89
imp 2614 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 2358
imp 2655 89
imp 2656 89
imp 975 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 736 435
imp 2666 89
all 2667
imp 2668 89
imp 2669 191
= 2148 112
imp 2671 89
all 2672
imp 2673 89
= 2153 583
imp 1080 2335
imp 2676 89
imp 2677 89
imp 2675 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2674 2692
imp 2693 89
imp 2670 2694
imp 2695 89
imp 2696 2358
imp 2697 89
imp 2698 89
imp 975 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2068 2707
imp 2665 2708
all 2709
all 2710
all 2711
all 2712
imp 201 894
all 2714
all 2715
all 2716
+ 583 590
= 302 2718
imp 2719 89
all 2720
imp 2721 89
+ 435 583
= 302 2723
imp 2722 2724
+ 2718 1
= 2726 51
imp 2727 89
all 2728
imp 2729 89
imp 2730 191
imp 2731 89
imp 2725 2732
imp 2733 89
imp 2734 2577
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 2210
imp 2740 89
imp 2741 89
imp 1104 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
+ 590 435
= 302 2753
imp 2754 89
all 2755
imp 2756 89
+ 583 127
= 302 2758
imp 2757 2759
+ 2753 1
= 2761 51
imp 2762 89
all 2763
imp 2764 89
imp 2765 191
imp 2766 89
imp 2760 2767
imp 2768 89
imp 2769 2203
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 2210
imp 2775 89
imp 2776 89
imp 2126 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
hyp
spec 2225 5 2789
spec 2788 17 2790
imp 2739 2358
imp 2792 89
imp 2793 89
imp 1104 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
+ 590 761
= 302 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 2719
+ 2803 1
= 2809 51
imp 2810 89
all 2811
imp 2812 89
imp 2813 191
imp 2814 89
imp 2808 2815
imp 2816 89
= 7 761
imp 2818 89
all 2819
imp 2820 89
imp 2821 1471
+ 761 1
= 2823 5
imp 2824 89
all 2825
imp 2826 89
+ 1045 112
= 2828 127
v n16
= 169 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 286
all 2835
all 2836
s 1158
* 2838 5
s 2839
= 633 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 127
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 89
imp 2837 2854
imp 2855 89
imp 2856 89
imp 247 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 1554
imp 2866 89
imp 2867 89
imp 1268 2868
imp 2869 89
imp 2870 89
imp 2829 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2827 2885
imp 2886 89
imp 2822 2887
imp 2888 89
imp 2889 89
imp 2817 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 2210
imp 2896 89
imp 2897 89
imp 1830 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2251 2358
imp 2907 89
imp 2908 89
imp 1104 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2251 2210
imp 2918 89
imp 2919 89
imp 1104 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
+ 913 1
= 2929 590
imp 2930 89
all 2931
imp 2932 89
imp 2933 191
= 2522 761
imp 2935 89
all 2936
imp 2937 89
= 2527 1045
= 912 2840
imp 2940 89
all 2941
imp 2942 89
+ 2845 435
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
imp 2951 89
imp 2837 2952
imp 2953 89
imp 2954 89
imp 247 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2552 1628
imp 2964 89
imp 2965 89
imp 2963 2966
imp 2967 89
imp 2968 89
imp 2939 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2938 2983
imp 2984 89
imp 2934 2985
imp 2986 89
imp 2987 2358
imp 2988 89
imp 2989 89
imp 1830 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2987 2210
imp 2999 89
imp 3000 89
imp 1830 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 104
imp 2998 3010
+ 1053 1
= 3012 761
imp 3013 89
all 3014
imp 3015 89
imp 3016 191
= 2823 794
imp 3018 89
all 3019
imp 3020 89
= 2828 1166
v n17
= 169 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 286
all 3028
all 3029
s 1121
* 3031 5
s 3032
= 912 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 435
= 17 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
imp 3046 89
imp 3030 3047
imp 3048 89
imp 3049 89
imp 247 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 2865 1628
imp 3059 89
imp 3060 89
imp 3058 3061
imp 3062 89
imp 3063 89
imp 3022 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3021 3078
imp 3079 89
imp 3017 3080
imp 3081 89
imp 3082 2358
imp 3083 89
imp 3084 89
imp 1548 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3082 2210
imp 3094 89
imp 3095 89
imp 1548 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 104
imp 3093 3105
all 3106
+ 1521 1
= 3108 435
imp 3109 89
all 3110
imp 3111 89
imp 3112 191
= 2148 904
imp 3114 89
all 3115
imp 3116 89
= 2153 1129
v n18
= 169 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 286
all 3124
all 3125
s 2830
* 3127 5
s 3128
= 912 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 435
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
imp 3142 89
imp 3126 3143
imp 3144 89
imp 3145 89
imp 247 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 2335
imp 3155 89
imp 3156 89
imp 3118 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3117 3171
imp 3172 89
imp 3113 3173
imp 3174 89
imp 3175 2358
imp 3176 89
imp 3177 89
imp 975 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3175 2210
imp 3187 89
imp 3188 89
imp 975 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 104
imp 3186 3198
all 3199
all 3200
spec 2385 127 2789
spec 3201 112 3202
spec 3107 1 3203
spec 3011 5 3204
+ 112 127
= 302 3206
imp 3207 89
all 3208
imp 3209 89
+ 51 127
+ 17 112
= 3211 3212
imp 3210 3213
+ 3206 1
= 3215 51
imp 3216 89
all 3217
imp 3218 89
imp 3219 1112
imp 3220 89
imp 3214 3221
imp 3222 89
imp 2895 2358
imp 3224 89
imp 3225 89
imp 1830 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
+ 127 435
= 302 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 3207
+ 3235 1
= 3241 51
imp 3242 89
all 3243
imp 3244 89
imp 3245 191
imp 3246 89
imp 3240 3247
imp 3248 89
= 736 590
imp 3250 89
all 3251
imp 3252 89
imp 3253 191
= 2522 112
imp 3255 89
all 3256
imp 3257 89
= 2527 583
imp 1080 2966
imp 3260 89
imp 3261 89
imp 3259 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3258 3276
imp 3277 89
imp 3254 3278
imp 3279 89
imp 3280 2358
imp 3281 89
imp 3282 89
imp 1830 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3249 3291
imp 3234 3292
+ 761 794
= 302 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 2804
+ 3294 1
= 3300 51
imp 3301 89
all 3302
imp 3303 89
imp 3304 191
imp 3305 89
imp 3299 3306
imp 3307 89
= 7 794
imp 3309 89
all 3310
imp 3311 89
imp 3312 1471
+ 794 1
= 3314 5
imp 3315 89
all 3316
imp 3317 89
+ 1166 112
= 3319 127
= 633 3033
imp 3321 89
all 3322
imp 3323 89
+ 3038 127
= 17 3325
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
imp 3030 3333
imp 3334 89
imp 3335 89
imp 247 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 1554
imp 3345 89
imp 3346 89
imp 1268 3347
imp 3348 89
imp 3349 89
imp 3320 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3318 3364
imp 3365 89
imp 3313 3366
imp 3367 89
imp 3368 89
imp 3308 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 2358
imp 3375 89
imp 3376 89
imp 1548 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 2724 89
all 3386
imp 3387 89
imp 3388 3236
+ 2723 1
= 3390 51
imp 3391 89
all 3392
imp 3393 89
imp 3394 191
imp 3395 89
imp 3389 3396
imp 3397 89
= 736 761
imp 3399 89
all 3400
imp 3401 89
imp 3402 191
= 2823 112
imp 3404 89
all 3405
imp 3406 89
= 2828 583
imp 1080 3061
imp 3409 89
imp 3410 89
imp 3408 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3407 3425
imp 3426 89
imp 3403 3427
imp 3428 89
imp 3429 2358
imp 3430 89
imp 3431 89
imp 1548 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3398 3440
imp 3385 3441
all 3442
+ 794 583
= 302 3444
imp 3445 89
all 3446
imp 3447 89
+ 761 435
= 302 3449
imp 3448 3450
+ 3444 1
= 3452 51
imp 3453 89
all 3454
imp 3455 89
imp 3456 191
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 2649
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 2358
imp 3466 89
imp 3467 89
imp 975 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
= 302 1781
imp 3477 89
all 3478
imp 3479 89
+ 435 17
= 302 3481
imp 3480 3482
+ 1781 1
= 3484 51
imp 3485 89
all 3486
imp 3487 89
imp 3488 191
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 2707
imp 3476 3493
all 3494
all 3495
spec 2712 17 2789
spec 3496 112 3497
spec 3443 1 3498
spec 3293 127 3499
mp 2750 3500 2789
imp 3207 3249
= 8 3235
= 25 2723
imp 3504 89
all 3505
imp 3506 89
imp 3507 3503
= 3390 17
imp 3509 89
all 3510
imp 3511 89
imp 3512 191
imp 3513 89
imp 3508 3514
imp 3515 89
imp 3503 3516
all 3517
spec 2716 3212 2789
spec 3518 51 3519
spec 3502 127 3520
+ 51 435
= 3522 1
+ 127 51
+ 435 51
= 3525 1
+ 1 127
= 128 3527
spec 15 112 2789
spec 3528 17 3529
= 1 902
= 128 3525
imp 3532 89
all 3533
imp 3534 89
= 2057 3524
imp 3535 3536
+ 3525 1
= 3538 127
imp 3539 89
all 3540
imp 3541 89
imp 3542 2421
imp 3543 89
imp 3537 3544
mp 3537 2789 2789
intro 3546
intro 3547
mp 3545 2789 3548
intro 3549
dne 3550
= 2148 3525
imp 3552 89
all 3553
imp 3554 89
imp 2623 2152
imp 2307 3556
= 1114 17
imp 3558 89
all 3559
imp 3560 89
imp 108 2623
imp 3561 3562
all 3563
spec 125 112 2789
spec 3564 127 3565
spec 3557 3524 3566
mp 1476 3567 2789
= 3524 3524
spec 3553 51 2789
refl 3524
law 3571
mp 3569 3570 3572
intro 3573
mp 3555 3568 3574
mp 3535 3551 3575
refl 2057
law 3577
subst 3531 2057 3524 3576 3578
subst 3526 2057 3212 3530 3579
= 1 3525
+ 1 435
= 2148 3582
spec 15 127 2789
spec 3583 51 3584
subst 3581 3524 3211 3585 3572
subst 3523 3524 3212 3580 3586
mp 3213 3521 3587
mp 3223 3501 3588
mp 2928 3205 3589
mp 2917 3590 2789
subst 2906 1 5 3591 2789
mp 2802 2789 3592
intro 3593
gen 3594
mp 2752 2791 3595
intro 3596
dne 3597
intro 3598
intro 3599
intro 3600
gen 3601
gen 3602
gen 3603
gen 3604
intro 3605
imp 2397 89
all 3607
= 25 435
imp 3609 89
all 3610
imp 3611 89
imp 3612 431
= 2148 17
imp 3614 89
all 3615
imp 3616 89
imp 3617 191
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
spec 898 17 2789
spec 3624 5 3625
imp 1476 1777
= 2148 127
imp 3628 89
all 3629
imp 3630 89
imp 3631 191
imp 3632 89
imp 3627 3633
imp 3634 89
= 25 18
= 13 42
= 5 17
imp 3637 3638
spec 46 1 2789
spec 45 5 3640
spec 3639 17 3641
= 135 1
= 1 2057
refl 18
law 3645
subst 3644 18 112 2789 3646
mp 2393 2789 2789
intro 3648
intro 3649
mp 2396 2789 3650
intro 3651
dne 3652
spec 1778 5 2789
mp 2387 3654 2789
intro 3655
mp 1780 3653 3656
subst 3643 112 18 3647 3657
mp 3636 3642 3658
subst 3635 1 5 3659 2789
mp 2392 2789 3660
intro 3661
gen 3662
mp 3608 3626 3663
intro 3664
dne 3665
intro 3666
gen 3667
gen 3668
gen 3669
mp 2717 3606 3670
intro 3671
imp 1009 89
all 3673
spec 888 17 2789
= 633 583
imp 3676 89
all 3677
imp 3678 89
imp 3679 191
= 1114 127
imp 3681 89
all 3682
imp 3683 89
= 1119 590
imp 1806 2230
imp 3686 89
imp 3687 89
imp 3685 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3684 3702
imp 3703 89
imp 3680 3704
imp 3705 89
imp 3706 2253
imp 3707 89
imp 3708 89
imp 1104 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 2654 89
all 3718
= 302 2153
imp 3720 89
all 3721
imp 3722 89
+ 590 17
= 302 3724
imp 3723 3725
+ 2153 1
= 3727 51
imp 3728 89
all 3729
imp 3730 89
imp 3731 191
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3735 2092
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
spec 2101 127 2789
spec 3743 112 3744
= 912 590
imp 3746 89
all 3747
imp 3748 89
imp 3749 191
= 2522 435
imp 3751 89
all 3752
imp 3753 89
= 2527 761
imp 1513 2966
imp 3756 89
imp 3757 89
imp 3755 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3754 3772
imp 3773 89
imp 3750 3774
imp 3775 89
= 435 59
imp 3777 89
imp 3776 3778
imp 3779 89
imp 3780 89
imp 1830 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
= 127 70
imp 3790 89
imp 3706 3791
imp 3792 89
imp 3793 89
imp 940 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
spec 3787 5 2789
spec 3797 1 2789
mp 975 2789 2789
+ 51 17
= 3803 1696
imp 2131 3804
imp 2138 2421
imp 3806 89
imp 3805 3807
imp 3808 89
imp 2520 2421
imp 2552 2429
imp 3811 89
imp 3812 89
imp 1268 3813
imp 3814 89
imp 3815 89
imp 2528 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 2526 3830
imp 3831 89
imp 3810 3832
imp 3833 89
imp 3834 89
imp 2516 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 2614 2648
imp 3840 3841
+ 794 761
= 302 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 2501
+ 3843 1
= 3849 51
imp 3850 89
all 3851
imp 3852 89
imp 3853 191
imp 3854 89
imp 3848 3855
imp 3856 89
imp 2821 2421
imp 2865 2429
imp 3859 89
imp 3860 89
imp 1268 3861
imp 3862 89
imp 3863 89
imp 2829 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 2827 3878
imp 3879 89
imp 3858 3880
imp 3881 89
imp 3882 89
imp 3857 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 2516 2576
imp 3888 3889
all 3890
+ 904 127
= 302 3892
imp 3893 89
all 3894
imp 3895 89
= 302 1119
imp 3896 3897
+ 3892 1
= 3899 51
imp 3900 89
all 3901
imp 3902 89
imp 3903 191
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 2454
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3897 89
all 3913
imp 3914 89
+ 761 17
= 302 3916
imp 3915 3917
+ 1119 1
= 3919 51
imp 3920 89
all 3921
imp 3922 89
imp 3923 191
imp 3924 89
imp 3918 3925
imp 3926 89
imp 3927 2091
imp 3912 3928
all 3929
all 3930
spec 2464 435 2789
spec 3931 127 3932
spec 3891 1 3933
spec 3842 17 3934
mp 2654 3935 2789
mp 3809 3936 2789
mp 2696 2789 3937
imp 3857 2890
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 3778
imp 3944 89
imp 3945 89
imp 1830 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
+ 904 794
= 302 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 3844
+ 3955 1
= 3961 51
imp 3962 89
all 3963
imp 3964 89
imp 3965 191
imp 3966 89
imp 3960 3967
imp 3968 89
imp 3969 3369
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
= 583 59
imp 3975 89
imp 3974 3976
imp 3977 89
imp 3978 89
imp 1548 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 2582 3790
imp 940 3988
imp 3987 3989
+ 1045 904
= 302 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 3956
+ 3991 1
= 3997 51
imp 3998 89
all 3999
imp 4000 89
imp 4001 191
imp 4002 89
imp 3996 4003
imp 4004 89
= 7 904
imp 4006 89
all 4007
imp 4008 89
imp 4009 1471
+ 904 1
= 4011 5
imp 4012 89
all 4013
imp 4014 89
+ 1129 112
= 4016 127
= 633 3129
imp 4018 89
all 4019
imp 4020 89
+ 3134 127
= 17 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4021 4027
imp 4028 89
imp 4029 89
imp 3126 4030
imp 4031 89
imp 4032 89
imp 247 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 1554
imp 4042 89
imp 4043 89
imp 1268 4044
imp 4045 89
imp 4046 89
imp 4017 4047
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
imp 4015 4061
imp 4062 89
imp 4010 4063
imp 4064 89
imp 4065 89
imp 4005 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 590 59
imp 4072 89
imp 4071 4073
imp 4074 89
imp 4075 89
imp 2178 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 3943 3777
imp 1830 4085
imp 4084 4086
all 4087
+ 1166 1045
= 302 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 3992
+ 4089 1
= 4095 51
imp 4096 89
all 4097
imp 4098 89
imp 4099 191
imp 4100 89
imp 4094 4101
imp 4102 89
= 7 1045
imp 4104 89
all 4105
imp 4106 89
imp 4107 1471
+ 1045 1
= 4109 5
imp 4110 89
all 4111
imp 4112 89
+ 1158 112
= 4114 127
v n19
= 169 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 286
all 4121
all 4122
s 3023
* 4124 5
s 4125
= 633 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 127
= 17 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 4139 89
imp 4123 4140
imp 4141 89
imp 4142 89
imp 247 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 1554
imp 4152 89
imp 4153 89
imp 1268 4154
imp 4155 89
imp 4156 89
imp 4115 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4113 4171
imp 4172 89
imp 4108 4173
imp 4174 89
imp 4175 89
imp 4103 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 2253
imp 4182 89
imp 4183 89
imp 1194 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 3974 2209
imp 1548 4193
imp 4192 4194
all 4195
all 4196
+ 1129 590
= 302 4198
imp 4199 89
all 4200
imp 4201 89
+ 1166 583
= 302 4203
imp 4202 4204
+ 4198 1
= 4206 51
imp 4207 89
all 4208
imp 4209 89
imp 4210 191
imp 4211 89
imp 4205 4212
imp 4213 89
imp 4214 2577
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 2253
imp 4220 89
imp 4221 89
imp 1104 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
+ 1045 435
= 302 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 3893
+ 4231 1
= 4237 51
imp 4238 89
all 4239
imp 4240 89
imp 4241 191
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4245 2203
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 2209
imp 2126 4251
imp 4230 4252
all 4253
all 4254
all 4255
spec 2600 435 2789
spec 4256 127 4257
spec 4197 112 4258
spec 4088 5 4259
spec 3990 1 4260
mp 3954 4261 2789
mp 975 4262 2789
mp 2654 4263 2789
mp 2357 3938 4264
intro 4265
mp 2698 3802 4266
intro 4267
mp 2701 3801 4268
intro 4269
mp 3799 3800 4270
intro 4271
mp 3789 2789 4272
intro 4273
gen 4274
mp 3719 3745 4275
intro 4276
dne 4277
mp 3717 2789 4278
intro 4279
gen 4280
mp 3674 3675 4281
intro 4282
dne 4283
intro 4284
intro 4285
gen 4286
gen 4287
gen 4288
gen 4289
mp 2713 3672 4290
intro 4291
= 112 69
= 127 419
= 435 1
* 127 112
= 64 4296
= 1 17
= 2298 915
imp 4299 89
all 4300
imp 4301 89
+ 920 583
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 4310 89
imp 911 4311
imp 4312 89
imp 4313 89
imp 247 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
= 736 1055
imp 4323 89
all 4324
imp 4325 89
+ 1060 112
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 1052 4335
imp 4336 89
imp 4337 89
imp 247 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
= 17 1
imp 4346 4347
imp 1080 4348
= 736 1523
imp 4350 89
all 4351
imp 4352 89
+ 1528 112
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4353 4359
imp 4360 89
imp 4361 89
imp 1520 4362
imp 4363 89
imp 4364 89
imp 247 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 104
imp 1548 4374
all 4375
spec 1451 435 2789
spec 4376 5 4377
spec 4349 112 4378
mp 1104 4379 2789
mp 4322 4380 2789
refl 5
law 4382
subst 4298 5 112 4381 4383
* 127 1
= 4385 4296
= 1 5
= 112 0
imp 2520 4388
* 59 590
= 4390 17
imp 4391 89
imp 1009 4392
imp 4393 89
imp 4394 89
imp 2552 4395
imp 4396 89
imp 4397 89
imp 1268 4398
imp 4399 89
imp 4400 89
imp 2528 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 2526 4415
imp 4416 89
imp 4389 4417
imp 4418 89
imp 4419 89
imp 2516 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 3943 104
imp 3888 4426
imp 3312 2421
imp 3344 2429
imp 4429 89
imp 4430 89
imp 1268 4431
imp 4432 89
imp 4433 89
imp 3320 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 3318 4448
imp 4449 89
imp 4428 4450
imp 4451 89
imp 4452 89
imp 3969 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 3974 104
imp 4458 4459
all 4460
+ 1045 127
= 302 4462
imp 4463 89
all 4464
imp 4465 89
= 302 2527
imp 4466 4467
+ 4462 1
= 4469 51
imp 4470 89
all 4471
imp 4472 89
imp 4473 191
imp 4474 89
imp 4468 4475
imp 4476 89
imp 4477 2454
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4477 2488
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 104
imp 4482 4488
all 4489
all 4490
spec 2498 583 2789
spec 4491 435 4492
spec 4461 1 4493
spec 4427 17 4494
mp 2582 4495 2789
mp 4425 4496 2789
refl 1
law 4498
subst 4387 1 17 4497 4499
refl 419
law 4501
subst 4386 17 1 4500 4502
subst 4297 112 5 4384 4503
subst 4295 59 419 4504 2789
intro 4505
mp 2252 2789 2789
intro 4507
intro 4508
mp 2583 2789 4509
intro 4510
dne 4511
mp 2252 4506 4512
intro 4513
mp 2582 2789 2789
intro 4515
intro 4516
mp 2583 2789 4517
intro 4518
dne 4519
mp 2582 4514 4520
intro 4521
mp 2584 2789 2789
intro 4523
intro 4524
mp 2586 2789 4525
intro 4526
dne 4527
mp 2584 4522 4528
intro 4529
mp 1104 2789 2789
intro 4531
intro 4532
mp 2586 2789 4533
intro 4534
dne 4535
mp 1104 4530 4536
intro 4537
mp 2587 4538 2789
mp 4294 2789 4539
intro 4540
gen 4541
mp 2589 2789 4542
intro 4543
dne 4544
mp 4293 2789 4545
intro 4546
gen 4547
mp 2592 2789 4548
intro 4549
dne 4550
intro 4551
intro 4552
intro 4553
gen 4554
gen 4555
gen 4556
gen 4557
gen 4558
mp 2601 4292 4559
intro 4560
imp 582 4388
= 2153 435
imp 2178 4395
imp 4564 89
imp 4565 89
imp 940 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 3617 4583
imp 4584 89
imp 4562 4585
imp 4586 89
imp 582 191
imp 940 2335
imp 4589 89
imp 4590 89
imp 4563 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 3617 4605
imp 4606 89
imp 4588 4607
imp 4608 89
= 112 1
imp 4609 4610
imp 4587 4611
= 736 583
imp 4613 89
all 4614
imp 4615 89
imp 4616 1471
= 1114 112
imp 4618 89
all 4619
imp 4620 89
= 1119 583
imp 1080 2627
imp 4623 89
imp 4624 89
imp 4622 4625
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
imp 4636 89
all 4637
imp 4638 89
imp 4621 4639
imp 4640 89
imp 4617 4641
imp 4642 89
imp 4616 191
imp 1080 2230
imp 4645 89
imp 4646 89
imp 4622 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4621 4661
imp 4662 89
imp 4644 4663
imp 4664 89
imp 4665 104
imp 4643 4666
all 4667
spec 1884 1 2789
spec 1883 112 4669
spec 4668 17 4670
spec 4612 5 4671
mp 2453 4672 2789
imp 2146 2421
imp 2178 2429
imp 4675 89
imp 4676 89
imp 1268 4677
imp 4678 89
imp 4679 89
imp 2154 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 2152 4694
imp 4695 89
imp 4674 4696
imp 4697 89
imp 4698 89
imp 2142 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 2618 4388
imp 1194 4395
imp 4706 89
imp 4707 89
imp 1268 4708
imp 4709 89
imp 4710 89
imp 2624 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 2623 4725
imp 4726 89
imp 4705 4727
imp 4728 89
imp 4729 89
imp 2614 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 2142 4698
imp 4735 4736
all 3842
+ 794 127
= 302 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 3720
+ 4739 1
= 4745 51
imp 4746 89
all 4747
imp 4748 89
imp 4749 191
imp 4750 89
imp 4744 4751
imp 4752 89
imp 4753 2454
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 3735 2091
imp 4758 4759
all 4760
all 4761
spec 2464 127 2789
spec 4762 112 4763
spec 4738 5 4764
spec 4737 1 4765
mp 4704 4766 2789
mp 2416 4767 2789
mp 2487 4673 4768
intro 4769
mp 2453 2789 2789
intro 4771
intro 4772
mp 2455 2789 4773
intro 4774
dne 4775
mp 2453 4770 4776
intro 4777
mp 2416 2789 2789
intro 4779
intro 4780
mp 2455 2789 4781
intro 4782
dne 4783
mp 2416 4778 4784
intro 4785
mp 2456 4786 2789
mp 37 2789 4787
intro 4788
gen 4789
mp 2458 2789 4790
intro 4791
dne 4792
intro 4793
intro 4794
gen 4795
gen 4796
gen 4797
gen 4798
mp 2499 4561 4799
intro 4800
= 169 127
imp 4802 89
all 4803
imp 4804 89
imp 4805 2421
= 128 17
imp 4807 89
all 4808
imp 4809 89
= 1477 435
imp 940 2432
imp 4812 89
imp 4813 89
imp 4811 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4810 4828
imp 4829 89
imp 4806 4830
imp 4831 89
imp 2146 4388
imp 1268 4566
imp 4834 89
imp 4835 89
imp 2154 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 2152 4850
imp 4851 89
imp 4833 4852
imp 4853 89
+ 51 5
= 4855 902
imp 2406 4856
imp 2412 1471
imp 4858 89
imp 4857 4859
imp 4860 89
= 4855 1696
imp 2131 4862
imp 2138 1471
imp 4864 89
imp 4863 4865
imp 4866 89
imp 2142 104
imp 4867 4868
= 4855 2127
imp 2604 4870
imp 2610 1471
imp 4872 89
imp 4871 4873
imp 4874 89
imp 2614 104
imp 4875 4876
all 4877
= 113 2500
imp 4879 89
all 4880
imp 4881 89
= 18 2505
imp 4882 4883
= 2508 112
imp 4885 89
all 4886
imp 4887 89
imp 4888 1471
imp 4889 89
imp 4884 4890
imp 4891 89
= 25 2505
imp 4882 4893
imp 4888 191
imp 4895 89
imp 4894 4896
imp 4897 89
imp 4898 104
imp 4892 4899
all 4900
all 4901
spec 2402 902 2789
spec 4902 51 4903
spec 4878 1 4904
spec 4869 5 4905
mp 2416 4906 2789
mp 4861 4907 2789
subst 4854 1 5 4908 2789
intro 4909
mp 2453 4910 4776
intro 4911
mp 2416 4912 4784
intro 4913
mp 2456 4914 2789
mp 4832 2789 4915
intro 4916
gen 4917
mp 2458 2789 4918
intro 4919
dne 4920
intro 4921
intro 4922
gen 4923
gen 4924
gen 4925
gen 4926
mp 2465 4801 4927
intro 4928
imp 132 89
= 18 25
+ 1 112
= 4932 13
= 112 5
imp 4933 4934
all 4935
spec 46 5 2789
spec 4936 1 4937
spec 44 17 4938
= 2057 1
= 1 135
imp 2152 89
= 8 435
imp 4943 89
all 4944
imp 4945 89
imp 4942 4946
spec 206 112 2789
spec 4947 17 4948
mp 4930 4949 2789
mp 1780 3653 4950
refl 25
law 4952
subst 4941 25 112 4951 4953
mp 2388 2789 2789
intro 4955
intro 4956
mp 2391 2789 4957
intro 4958
dne 4959
mp 1780 4960 4950
subst 4940 112 25 4954 4961
mp 4931 4939 4962
mp 104 2789 4963
intro 4964
mp 2394 2789 2789
intro 4966
intro 4967
mp 2396 2789 4968
intro 4969
dne 4970
mp 132 4971 2789
subst 4387 1 0 4972 4499
mp 2389 2789 2789
intro 4974
intro 4975
mp 2391 2789 4976
intro 4977
dne 4978
mp 132 4979 2789
subst 4347 0 1 4973 4980
mp 104 2789 4981
intro 4982
mp 4930 4965 4983
intro 4984
dne 4985
intro 4986
intro 4987
gen 4988
gen 4989
gen 4990
gen 4991
mp 2403 4929 4992
intro 4993
imp 2356 89
all 4995
= 1107 17
imp 4997 89
all 4998
imp 4999 89
imp 5000 191
= 25 590
imp 5002 89
all 5003
imp 5004 89
= 1043 904
imp 1157 1745
imp 5007 89
imp 5008 89
imp 5006 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5005 5023
imp 5024 89
imp 5001 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
spec 2051 127 2789
spec 5030 112 5031
= 112 17
= 127 1
= 1 112
imp 2987 2253
imp 5036 89
imp 5037 89
imp 1830 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 3082 3778
imp 5047 89
imp 5048 89
imp 1548 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
= 112 70
imp 2251 5058
imp 940 5059
imp 5057 5060
= 3108 794
imp 5062 89
all 5063
imp 5064 89
imp 5065 191
= 3314 904
imp 5067 89
all 5068
imp 5069 89
= 3319 1129
imp 3344 1628
imp 5072 89
imp 5073 89
imp 3154 5074
imp 5075 89
imp 5076 89
imp 5071 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5070 5091
imp 5092 89
imp 5066 5093
imp 5094 89
imp 5095 3976
imp 5096 89
imp 5097 89
imp 2178 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 2987 2252
imp 1830 5107
imp 5106 5108
all 5109
+ 1486 1
= 5111 904
imp 5112 89
all 5113
imp 5114 89
imp 5115 191
= 4011 1045
imp 5117 89
all 5118
imp 5119 89
= 4016 1158
= 912 4126
imp 5122 89
all 5123
imp 5124 89
+ 4131 435
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
imp 4123 5134
imp 5135 89
imp 5136 89
imp 247 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 4041 1628
imp 5146 89
imp 5147 89
imp 5145 5148
imp 5149 89
imp 5150 89
imp 5121 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5120 5165
imp 5166 89
imp 5116 5167
imp 5168 89
imp 5169 2253
imp 5170 89
imp 5171 89
imp 1194 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 3082 2209
imp 1548 5181
imp 5180 5182
all 5183
all 5184
+ 1167 1
= 5186 583
imp 5187 89
all 5188
imp 5189 89
imp 5190 191
= 1114 1166
imp 5192 89
all 5193
imp 5194 89
= 1119 1121
v n20
= 169 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 286
all 5202
all 5203
s 3119
* 5205 5
s 5206
= 912 5207
imp 5208 89
all 5209
imp 5210 89
* 1 5207
+ 5212 435
= 17 5213
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 5211 5218
imp 5219 89
imp 5220 89
imp 5204 5221
imp 5222 89
imp 5223 89
imp 247 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 2230
imp 5233 89
imp 5234 89
imp 5196 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5195 5249
imp 5250 89
imp 5191 5251
imp 5252 89
imp 5253 2253
imp 5254 89
imp 5255 89
imp 1104 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
= 3108 127
imp 5265 89
all 5266
imp 5267 89
imp 5268 191
= 128 904
imp 5270 89
all 5271
imp 5272 89
= 1477 1129
imp 3154 2268
imp 5275 89
imp 5276 89
imp 5274 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5273 5291
imp 5292 89
imp 5269 5293
imp 5294 89
imp 5295 2209
imp 2126 5296
imp 5264 5297
all 5298
all 5299
all 5300
spec 2296 435 2789
spec 5301 127 5302
spec 5185 17 5303
spec 5110 5 5304
spec 5061 1 5305
mp 5046 5306 2789
mp 975 5307 2789
mp 2356 5308 2789
refl 17
law 5310
subst 5035 17 59 5309 5311
imp 2987 3778
imp 5313 89
imp 5314 89
imp 1830 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 3082 3976
imp 5324 89
imp 5325 89
imp 1548 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 2251 3790
imp 940 5335
imp 5334 5336
imp 5095 4073
imp 5338 89
imp 5339 89
imp 2178 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 2987 3777
imp 1830 5349
imp 5348 5350
all 5351
spec 5185 112 5303
spec 5352 5 5353
spec 5337 1 5354
mp 5323 5355 2789
mp 975 5356 2789
mp 2356 5357 2789
subst 5034 59 17 5312 5358
mp 5033 2789 5359
intro 5360
gen 5361
mp 4996 5032 5362
intro 5363
dne 5364
mp 37 2789 5365
intro 5366
gen 5367
mp 3674 3675 5368
intro 5369
dne 5370
intro 5371
intro 5372
gen 5373
gen 5374
gen 5375
gen 5376
mp 2386 4994 5377
intro 5378
imp 1111 2421
imp 1194 2429
imp 5381 89
imp 5382 89
imp 1157 5383
imp 5384 89
imp 5385 89
imp 1120 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 1118 5400
imp 5401 89
imp 5380 5402
imp 5403 89
imp 2933 1471
imp 2963 2555
imp 5406 89
imp 5407 89
imp 2939 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 2938 5422
imp 5423 89
imp 5405 5424
imp 5425 89
imp 2987 104
imp 5426 5427
imp 3016 1471
imp 3058 2868
imp 5430 89
imp 5431 89
imp 3022 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 3021 5446
imp 5447 89
imp 5429 5448
imp 5449 89
imp 3082 104
imp 5450 5451
all 5452
= 3108 112
imp 5454 89
all 5455
imp 5456 89
imp 5457 1471
= 113 904
imp 5459 89
all 5460
imp 5461 89
= 1781 1129
imp 3154 1833
imp 5464 89
imp 5465 89
imp 5463 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5462 5480
imp 5481 89
imp 5458 5482
imp 5483 89
imp 5457 191
imp 3154 1858
imp 5486 89
imp 5487 89
imp 5463 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5462 5502
imp 5503 89
imp 5485 5504
imp 5505 89
imp 5506 104
imp 5484 5507
all 5508
all 5509
spec 1884 583 2789
spec 5510 435 5511
spec 5453 1 5512
spec 5428 17 5513
mp 2251 5514 2789
mp 5404 5515 2789
subst 4387 1 17 5516 4499
subst 4386 17 1 5517 4502
subst 4297 112 5 4384 5518
subst 4295 59 419 5519 2789
intro 5520
mp 2254 2789 4509
intro 5522
dne 5523
mp 2252 5521 5524
intro 5525
mp 2251 2789 2789
intro 5527
intro 5528
mp 2254 2789 5529
intro 5530
dne 5531
mp 2251 5526 5532
intro 5533
mp 2255 2789 2789
intro 5535
intro 5536
mp 2257 2789 5537
intro 5538
dne 5539
mp 2255 5534 5540
intro 5541
mp 2257 2789 4533
intro 5543
dne 5544
mp 1104 5542 5545
intro 5546
mp 2258 5547 2789
mp 4294 2789 5548
intro 5549
gen 5550
mp 2260 2789 5551
intro 5552
dne 5553
mp 4293 2789 5554
intro 5555
gen 5556
mp 2263 2789 5557
intro 5558
dne 5559
intro 5560
intro 5561
intro 5562
gen 5563
gen 5564
gen 5565
gen 5566
gen 5567
mp 2297 5379 5568
intro 5569
spec 888 1 2789
imp 2654 2210
imp 5572 89
imp 5573 89
imp 975 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 2493 89
all 5586
imp 3492 2092
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
spec 2101 17 2789
spec 5595 5 5596
imp 2582 2210
imp 5598 89
imp 5599 89
imp 1104 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
= 419 59
imp 5612 89
imp 2654 5613
imp 5614 89
imp 5615 89
imp 975 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
spec 5609 59 2789
= 912 984
imp 5626 89
all 5627
imp 5628 89
+ 989 435
= 17 5630
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 5629 5635
imp 5636 89
imp 5637 89
imp 982 5638
imp 5639 89
imp 5640 89
imp 247 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
= 69 70
imp 5650 89
imp 2208 5651
imp 5652 89
imp 5653 89
imp 5649 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
spec 5622 5 2789
= 59 59
imp 5661 89
imp 2493 5662
imp 5663 89
imp 5664 89
imp 1447 5665
imp 5666 89
spec 5657 1 2789
mp 1447 2789 2789
mp 2493 2789 2789
refl 59
law 5671
mp 5661 5670 5672
intro 5673
mp 5664 5669 5674
intro 5675
mp 5667 5668 5676
intro 5677
mp 5659 5660 5678
intro 5679
mp 5624 5625 5680
intro 5681
mp 5611 2789 5682
intro 5683
gen 5684
mp 5587 5597 5685
intro 5686
dne 5687
mp 5585 2789 5688
intro 5689
gen 5690
mp 887 5571 5691
intro 5692
dne 5693
gen 5694
gen 5695
mp 2226 5570 5696
intro 5697
imp 2058 89
all 5699
imp 5700 89
= 302 18
imp 5701 5702
+ 2057 1
= 5704 51
imp 5705 89
all 5706
imp 5707 89
imp 5708 191
imp 5709 89
imp 5703 5710
imp 5711 89
imp 5712 89
all 5713
= 25 902
imp 5715 89
all 5716
imp 5717 89
= 8 2057
imp 5718 5719
= 2060 17
imp 5721 89
all 5722
imp 5723 89
imp 5724 191
imp 5725 89
imp 5720 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
spec 898 8 2789
spec 5731 51 5732
imp 5587 89
imp 811 191
= 1781 435
imp 940 1858
imp 5737 89
imp 5738 89
imp 5736 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 117 5753
imp 5754 89
imp 5735 5755
imp 5756 89
imp 5757 89
all 5758
spec 2051 1 2789
spec 2050 5 5760
imp 2208 89
all 5762
imp 5763 89
spec 5762 1 2789
= 4855 2057
imp 2056 5766
imp 2064 1471
imp 5768 89
imp 5767 5769
imp 5770 89
imp 5771 5758
imp 5772 89
spec 2491 5 2789
mp 5771 2789 2789
mp 5757 5775 2789
intro 5776
mp 5773 5774 5777
intro 5778
mp 2493 5765 5779
intro 5780
mp 5764 2789 5781
intro 5782
gen 5783
mp 5759 5761 5784
intro 5785
dne 5786
mp 5734 2789 5787
intro 5788
gen 5789
mp 5714 5733 5790
intro 5791
dne 5792
gen 5793
gen 5794
mp 2102 5698 5795
intro 5796
s 369
+ 5798 1
= 5799 17
imp 5800 89
all 5801
imp 5802 89
imp 5803 191
= 25 369
imp 5805 89
all 5806
imp 5807 89
= 1043 844
= 912 1933
imp 5810 89
all 5811
imp 5812 89
+ 1938 435
= 17 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5813 5819
imp 5820 89
imp 5821 89
imp 1930 5822
imp 5823 89
imp 5824 89
imp 247 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 1745
imp 5834 89
imp 5835 89
imp 5809 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5808 5850
imp 5851 89
imp 5804 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
all 5857
imp 2051 5858
all 5859
imp 311 191
= 25 0
imp 5862 89
all 5863
imp 5864 89
= 1043 0
= 912 234
imp 5867 89
all 5868
imp 5869 89
+ 239 435
= 17 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5870 5876
imp 5877 89
imp 5878 89
imp 289 5879
imp 5880 89
imp 5881 89
imp 247 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 1745
imp 5891 89
imp 5892 89
imp 5866 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5865 5907
imp 5908 89
imp 5861 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
all 5914
ind 2051
imp 315 900
imp 216 89
all 5918
imp 5919 89
= 902 0
imp 5890 1018
imp 5922 89
imp 5923 89
imp 5921 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5920 5938
imp 5939 89
imp 5917 5940
imp 5941 89
spec 5912 0 2789
imp 315 5942
spec 1041 0 2789
spec 5944 1 5945
= 0 1
imp 5947 89
imp 5948 315
imp 97 5949
spec 210 0 2789
spec 5950 1 5951
spec 97 1 2789
mp 97 5952 5953
refl 0
law 5955
subst 191 0 1 2789 5956
mp 191 2789 5957
intro 5958
mp 5948 5954 5959
mp 315 5946 5960
mp 5942 5943 5961
intro 5962
mp 5914 2789 5963
intro 5964
imp 315 1241
imp 5890 1890
imp 5967 89
imp 5968 89
imp 5921 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5920 5983
imp 5984 89
imp 5966 5985
imp 5986 89
spec 5912 51 2789
subst 4387 1 0 2789 4499
spec 1322 0 2789
subst 5987 0 1 5989 5990
mp 5987 5988 5991
intro 5992
mp 5914 2789 5993
intro 5994
mp 192 5965 5995
intro 5996
dne 5997
gen 5998
mp 5915 5916 5999
spec 198 1 2789
mp 192 6001 2789
= 1983 112
imp 6003 89
all 6004
imp 6005 89
imp 6006 191
= 113 632
imp 6008 89
all 6009
imp 6010 89
= 1781 948
imp 2017 1858
imp 6013 89
imp 6014 89
imp 6012 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6011 6029
imp 6030 89
imp 6007 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
= 633 17
imp 6037 89
all 6038
imp 6039 89
imp 6040 191
= 25 127
imp 6042 89
all 6043
imp 6044 89
= 1043 590
imp 1806 1745
imp 6047 89
imp 6048 89
imp 6046 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6045 6063
imp 6064 89
imp 6041 6065
imp 6066 89
imp 6067 89
all 6068
= 912 17
imp 6070 89
all 6071
imp 6072 89
imp 6073 191
= 1043 761
imp 1513 1745
imp 6076 89
imp 6077 89
imp 6075 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 3612 6092
imp 6093 89
imp 6074 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
spec 6099 1 2789
= 1654 127
imp 6101 89
all 6102
imp 6103 89
imp 6104 191
= 128 634
imp 6106 89
all 6107
imp 6108 89
= 1477 913
imp 1695 2268
imp 6111 89
imp 6112 89
imp 6110 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6109 6127
imp 6128 89
imp 6105 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
= 912 369
imp 6135 89
all 6136
imp 6137 89
imp 6138 191
= 1922 761
imp 1513 1961
imp 6141 89
imp 6142 89
imp 6140 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 2669 6157
imp 6158 89
imp 6139 6159
imp 6160 89
imp 6161 89
all 6162
= 2298 17
imp 6164 89
all 6165
imp 6166 89
imp 6167 191
= 25 583
imp 6169 89
all 6170
imp 6171 89
= 1043 794
imp 2332 1745
imp 6174 89
imp 6175 89
imp 6173 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6172 6190
imp 6191 89
imp 6168 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
spec 6197 6 2789
s 844
+ 6199 1
= 6200 435
imp 6201 89
all 6202
imp 6203 89
imp 6204 191
= 2148 844
imp 6206 89
all 6207
imp 6208 89
= 2153 1053
= 169 2838
imp 6211 89
all 6212
imp 6213 89
imp 6214 286
all 6215
all 6216
s 1167
* 6218 5
s 6219
= 912 6220
imp 6221 89
all 6222
imp 6223 89
* 1 6220
+ 6225 435
= 17 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6224 6231
imp 6232 89
imp 6233 89
imp 6217 6234
imp 6235 89
imp 6236 89
imp 247 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 2335
imp 6246 89
imp 6247 89
imp 6210 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6209 6262
imp 6263 89
imp 6205 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6104 216
imp 1548 1702
imp 6271 89
imp 6272 89
imp 1695 6273
imp 6274 89
imp 6275 89
imp 6110 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6109 6290
imp 6291 89
imp 6270 6292
imp 6293 89
spec 6267 8 2789
= 6200 5
imp 6296 89
all 6297
imp 6298 89
= 18 0
imp 6299 6300
= 8 844
imp 6302 89
all 6303
imp 6304 89
= 902 1053
* 59 2127
= 6307 17
imp 6308 89
imp 1009 6309
imp 6310 89
imp 6311 89
imp 975 6312
imp 6313 89
imp 6314 89
imp 6245 6315
imp 6316 89
imp 6317 89
imp 6306 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6305 6332
imp 6333 89
imp 6301 6334
imp 6335 89
= 1 127
refl 112
law 6338
subst 6337 112 168 2789 6339
= 912 112
imp 6341 89
all 6342
imp 6343 89
imp 6344 1471
= 113 435
imp 6346 89
all 6347
imp 6348 89
= 1781 761
imp 1513 1833
imp 6351 89
imp 6352 89
imp 6350 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6349 6367
imp 6368 89
imp 6345 6369
imp 6370 89
= 2298 127
imp 6372 89
all 6373
imp 6374 89
imp 6375 2421
= 128 583
imp 6377 89
all 6378
imp 6379 89
= 1477 794
imp 2332 2432
imp 6382 89
imp 6383 89
imp 6381 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6380 6398
imp 6399 89
imp 6376 6400
imp 6401 89
= 2298 632
imp 6403 89
all 6404
imp 6405 89
imp 6406 191
= 1588 794
imp 2332 1631
imp 6409 89
imp 6410 89
imp 6408 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 3679 6425
imp 6426 89
imp 6407 6427
imp 6428 89
= 6200 632
imp 6430 89
all 6431
imp 6432 89
imp 6433 5862
= 633 844
imp 6435 89
all 6436
imp 6437 89
= 1588 1053
* 59 2758
= 6440 17
imp 6441 89
imp 1009 6442
imp 6443 89
imp 6444 89
imp 1624 6445
imp 6446 89
imp 6447 89
imp 6245 6448
imp 6449 89
imp 6450 89
imp 6439 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6438 6465
imp 6466 89
imp 6434 6467
imp 6468 89
imp 6429 6469
imp 6402 6470
= 1107 435
imp 6472 89
all 6473
imp 6474 89
imp 6475 1471
= 2148 590
imp 6477 89
all 6478
imp 6479 89
= 2153 904
imp 1157 2181
imp 6482 89
imp 6483 89
imp 6481 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6480 6498
imp 6499 89
imp 6476 6500
imp 6501 89
= 1107 634
imp 6503 89
all 6504
imp 6505 89
imp 6506 191
+ 913 112
= 6508 904
= 633 1670
imp 6510 89
all 6511
imp 6512 89
+ 1675 127
= 17 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 6521 89
imp 1667 6522
imp 6523 89
imp 6524 89
imp 247 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 1628
imp 6534 89
imp 6535 89
imp 1157 6536
imp 6537 89
imp 6538 89
imp 6509 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 3749 6553
imp 6554 89
imp 6507 6555
imp 6556 89
s 948
+ 6558 1
= 6559 634
imp 6560 89
all 6561
imp 6562 89
imp 6563 216
= 912 948
imp 6565 89
all 6566
imp 6567 89
= 6508 1521
= 169 3031
imp 6570 89
all 6571
imp 6572 89
imp 6573 286
all 6574
all 6575
s 1130
* 6577 5
s 6578
= 912 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 435
= 17 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
imp 6592 89
imp 6576 6593
imp 6594 89
imp 6595 89
imp 247 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6533 1702
imp 6605 89
imp 6606 89
imp 6604 6607
imp 6608 89
imp 6609 89
imp 6569 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6568 6624
imp 6625 89
imp 6564 6626
imp 6627 89
imp 6557 6628
imp 6502 6629
all 6630
= 2929 112
imp 6632 89
all 6633
imp 6634 89
imp 6635 1471
= 113 761
imp 6637 89
all 6638
imp 6639 89
= 1781 1045
imp 2963 1833
imp 6642 89
imp 6643 89
imp 6641 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6640 6658
imp 6659 89
imp 6636 6660
imp 6661 89
= 2929 369
imp 6663 89
all 6664
imp 6665 89
imp 6666 191
= 1922 1045
imp 2963 1961
imp 6669 89
imp 6670 89
imp 6668 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 3402 6685
imp 6686 89
imp 6667 6687
imp 6688 89
s 913
+ 6690 1
= 6691 369
imp 6692 89
all 6693
imp 6694 89
imp 6695 216
= 736 913
imp 6697 89
all 6698
imp 6699 89
= 1922 1486
= 169 3127
imp 6702 89
all 6703
imp 6704 89
imp 6705 286
all 6706
all 6707
s 2838
* 6709 5
s 6710
= 912 6711
imp 6712 89
all 6713
imp 6714 89
* 1 6711
+ 6716 435
= 17 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
imp 6724 89
imp 6708 6725
imp 6726 89
imp 6727 89
imp 247 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 2020
imp 6737 89
imp 6738 89
imp 6701 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6700 6753
imp 6754 89
imp 6696 6755
imp 6756 89
imp 6689 6757
imp 6662 6758
all 6759
all 6760
spec 2046 127 2789
spec 6761 17 6762
spec 6631 5 6763
spec 6471 1 6764
mp 6371 6765 2789
mp 6161 6766 2789
subst 6336 168 112 6340 6767
mp 6294 6295 6768
intro 6769
mp 6269 2789 6770
intro 6771
gen 6772
mp 6163 6198 6773
intro 6774
dne 6775
mp 6134 2789 6776
intro 6777
gen 6778
mp 6069 6100 6779
intro 6780
dne 6781
mp 6036 2789 6782
intro 6783
gen 6784
mp 196 6002 6785
intro 6786
dne 6787
mp 5857 2789 6788
intro 6789
+ 270 1
= 6791 5
imp 6792 89
all 6793
imp 6794 89
imp 6795 1241
= 8 168
imp 6797 89
all 6798
imp 6799 89
= 902 634
= 169 1521
imp 6802 89
all 6803
imp 6804 89
imp 6805 286
all 6806
all 6807
* 6690 5
s 6809
= 912 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 435
= 17 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
imp 6823 89
imp 6808 6824
imp 6825 89
imp 6826 89
imp 247 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 1890
imp 6836 89
imp 6837 89
imp 6801 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6800 6852
imp 6853 89
imp 6796 6854
imp 6855 89
spec 5855 51 2789
= 5799 5
imp 6858 89
all 6859
imp 6860 89
imp 6861 1241
= 8 369
imp 6863 89
all 6864
imp 6865 89
= 902 844
imp 5833 1890
imp 6868 89
imp 6869 89
imp 6867 6870
imp 6871 89
imp 6872 89
all 6873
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
imp 6866 6884
imp 6885 89
imp 6862 6886
imp 6887 89
spec 1322 6 2789
subst 6888 0 1 5989 6889
mp 6856 6857 6890
intro 6891
mp 5857 2789 6892
intro 6893
mp 192 6790 6894
intro 6895
dne 6896
gen 6897
intro 6898
gen 6899
mp 5860 6000 6900
mp 2052 5797 6901
intro 6902
imp 1775 89
imp 5033 89
= 17 112
imp 6906 89
imp 4610 89
= 633 5
imp 6909 89
all 6910
imp 6911 89
imp 6908 6912
imp 706 6913
spec 210 17 2789
spec 6914 112 6915
= 912 5
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6921 4946
spec 1326 112 2789
spec 6922 17 6923
mp 6904 6924 2789
mp 1780 6916 6925
subst 5035 17 112 2789 5311
mp 5033 2789 6927
intro 6928
mp 6907 6926 6929
imp 1658 6300
imp 1624 6312
imp 6932 89
imp 6933 89
imp 1695 6934
imp 6935 89
imp 6936 89
imp 1660 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 638 6951
imp 6952 89
imp 6931 6953
imp 6954 89
imp 1582 1471
imp 1624 1554
imp 6957 89
imp 6958 89
imp 1513 6959
imp 6960 89
imp 6961 89
imp 1589 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 1587 6976
imp 6977 89
imp 6956 6978
imp 6979 89
imp 1470 2421
imp 1513 2432
imp 6982 89
imp 6983 89
imp 1478 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 1476 6998
imp 6999 89
imp 6981 7000
imp 7001 89
+ 632 5
= 7003 435
imp 2302 4388
imp 2332 4566
imp 7006 89
imp 7007 89
imp 2308 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 2307 7022
imp 7023 89
imp 7005 7024
imp 7025 89
= 2298 634
imp 7027 89
all 7028
imp 7029 89
imp 7030 191
= 912 583
imp 7032 89
all 7033
imp 7034 89
= 6508 794
imp 2332 6536
imp 7037 89
imp 7038 89
imp 7036 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7035 7053
imp 7054 89
imp 7031 7055
imp 7056 89
= 6200 634
imp 7058 89
all 7059
imp 7060 89
= 113 0
imp 7061 7062
= 912 844
imp 7064 89
all 7065
imp 7066 89
= 6508 1053
+ 590 127
* 59 7069
= 7070 17
imp 7071 89
imp 1009 7072
imp 7073 89
imp 7074 89
imp 6533 7075
imp 7076 89
imp 7077 89
imp 6245 7078
imp 7079 89
imp 7080 89
imp 7068 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7067 7095
imp 7096 89
imp 7063 7097
imp 7098 89
imp 7057 7099
imp 7026 7100
imp 7004 7101
+ 634 17
= 7103 583
imp 1111 1471
imp 1157 2627
imp 7106 89
imp 7107 89
imp 1120 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 1118 7122
imp 7123 89
imp 7105 7124
imp 7125 89
= 1107 844
imp 7127 89
all 7128
imp 7129 89
imp 7130 191
= 2298 590
imp 7132 89
all 7133
imp 7134 89
+ 1053 112
= 7136 904
= 633 6220
imp 7138 89
all 7139
imp 7140 89
+ 6225 127
= 17 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 89
imp 6217 7150
imp 7151 89
imp 7152 89
imp 247 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 1628
imp 7162 89
imp 7163 89
imp 1157 7164
imp 7165 89
imp 7166 89
imp 7137 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7135 7181
imp 7182 89
imp 7131 7183
imp 7184 89
= 6559 844
imp 7186 89
all 7187
imp 7188 89
imp 7189 216
= 2298 948
imp 7191 89
all 7192
imp 7193 89
= 7136 1521
imp 7161 1702
imp 7196 89
imp 7197 89
imp 6604 7198
imp 7199 89
imp 7200 89
imp 7195 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7194 7215
imp 7216 89
imp 7190 7217
imp 7218 89
imp 7185 7219
imp 7126 7220
imp 7104 7221
all 7222
+ 844 17
= 7224 590
= 2929 948
imp 7226 89
all 7227
imp 7228 89
imp 7229 191
= 1107 761
imp 7231 89
all 7232
imp 7233 89
+ 1521 112
= 7235 1045
= 633 6579
imp 7237 89
all 7238
imp 7239 89
+ 6584 127
= 17 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7240 7246
imp 7247 89
imp 7248 89
imp 6576 7249
imp 7250 89
imp 7251 89
imp 247 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 1628
imp 7261 89
imp 7262 89
imp 2963 7263
imp 7264 89
imp 7265 89
imp 7236 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7234 7280
imp 7281 89
imp 7230 7282
imp 7283 89
= 6691 948
imp 7285 89
all 7286
imp 7287 89
imp 7288 216
= 1107 913
imp 7290 89
all 7291
imp 7292 89
= 7235 1486
imp 7260 1702
imp 7295 89
imp 7296 89
imp 6736 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7293 7314
imp 7315 89
imp 7289 7316
imp 7317 89
imp 7284 7318
imp 5426 7319
imp 7225 7320
all 7321
all 7322
= 1465 761
= 3012 127
imp 7325 89
all 7326
imp 7327 89
imp 7328 1471
= 128 794
imp 7330 89
all 7331
imp 7332 89
= 1477 1166
imp 3058 1557
imp 7335 89
imp 7336 89
imp 7334 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7333 7351
imp 7352 89
imp 7329 7353
imp 7354 89
= 3012 632
imp 7356 89
all 7357
imp 7358 89
imp 7359 191
= 633 794
imp 7361 89
all 7362
imp 7363 89
= 1588 1166
imp 3058 1631
imp 7366 89
imp 7367 89
imp 7365 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7364 7382
imp 7383 89
imp 7360 7384
imp 7385 89
+ 1931 1
= 7387 632
imp 7388 89
all 7389
imp 7390 89
imp 7391 216
= 633 1053
imp 7393 89
all 7394
imp 7395 89
= 1588 1167
= 169 4124
imp 7398 89
all 7399
imp 7400 89
imp 7401 286
all 7402
all 7403
s 3031
* 7405 5
s 7406
= 912 7407
imp 7408 89
all 7409
imp 7410 89
* 1 7407
+ 7412 435
= 17 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7411 7418
imp 7419 89
imp 7420 89
imp 7404 7421
imp 7422 89
imp 7423 89
imp 247 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 1705
imp 7433 89
imp 7434 89
imp 7397 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7396 7449
imp 7450 89
imp 7392 7451
imp 7452 89
imp 7386 7453
imp 7355 7454
imp 7324 7455
all 7456
all 7457
all 7458
spec 1733 127 2789
spec 7459 112 7460
spec 7323 1 7461
spec 7223 17 7462
spec 7102 5 7463
mp 1918 7464 2789
mp 7002 7465 2789
mp 6980 7466 2789
mp 6955 2789 7467
intro 7468
gen 7469
mp 1920 6930 7470
intro 7471
dne 7472
mp 2041 2789 7473
intro 7474
imp 1658 191
imp 1695 1631
imp 7477 89
imp 7478 89
imp 1660 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 638 7493
imp 7494 89
imp 7476 7495
imp 7496 89
= 1 18
= 13 51
= 736 112
imp 7500 89
all 7501
imp 7502 89
imp 7503 1241
= 113 112
imp 7505 89
all 7506
imp 7507 89
= 1781 583
imp 1830 1298
imp 7510 89
imp 7511 89
imp 1080 7512
imp 7513 89
imp 7514 89
imp 7509 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7508 7529
imp 7530 89
imp 7504 7531
imp 7532 89
imp 7503 1471
imp 1080 1833
imp 7535 89
imp 7536 89
imp 7509 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7508 7551
imp 7552 89
imp 7534 7553
imp 7554 89
= 633 127
imp 7556 89
all 7557
imp 7558 89
imp 7559 2421
= 128 127
imp 7561 89
all 7562
imp 7563 89
= 1477 590
imp 1806 2432
imp 7566 89
imp 7567 89
imp 7565 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7564 7582
imp 7583 89
imp 7560 7584
imp 7585 89
imp 7559 191
imp 1806 2268
imp 7588 89
imp 7589 89
imp 7565 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7564 7604
imp 7605 89
imp 7587 7606
imp 7607 89
imp 7608 4347
imp 7586 7609
= 912 435
imp 7611 89
all 7612
imp 7613 89
imp 7614 1471
= 2148 435
imp 7616 89
all 7617
imp 7618 89
= 2153 761
imp 1513 2181
imp 7621 89
imp 7622 89
imp 7620 7623
imp 7624 89
imp 7625 89
all 7626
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
imp 7619 7637
imp 7638 89
imp 7615 7639
imp 7640 89
imp 7614 191
imp 1513 2335
imp 7643 89
imp 7644 89
imp 7620 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7619 7659
imp 7660 89
imp 7642 7661
imp 7662 89
imp 7663 104
imp 7641 7664
all 7665
= 2298 112
imp 7667 89
all 7668
imp 7669 89
imp 7670 1471
= 113 583
imp 7672 89
all 7673
imp 7674 89
= 1781 794
imp 2332 1833
imp 7677 89
imp 7678 89
imp 7676 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7675 7693
imp 7694 89
imp 7671 7695
imp 7696 89
imp 7670 191
imp 2332 1858
imp 7699 89
imp 7700 89
imp 7676 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7675 7715
imp 7716 89
imp 7698 7717
imp 7718 89
imp 7719 104
imp 7697 7720
all 7721
all 7722
spec 1884 17 2789
spec 7723 17 7724
spec 7666 5 7725
spec 7610 51 7726
subst 2453 112 17 2789 2789
mp 7555 7727 7728
spec 1911 17 2789
mp 7533 7729 7730
subst 4298 5 51 7731 4383
= 302 51
imp 1652 191
imp 1582 7734
imp 6194 191
imp 6167 7736
all 7737
spec 1770 112 2789
spec 7738 168 7739
spec 7735 1 7740
= 7 632
imp 7742 89
all 7743
imp 7744 89
subst 6337 112 17 2789 6339
spec 92 168 2789
subst 7745 17 112 7746 7747
mp 1916 7741 7748
mp 1982 7749 2789
subst 4387 1 0 7750 4499
add0 51
law 7752
subst 7733 0 1 7751 7753
subst 7499 51 5 7732 7754
refl 8
law 7756
subst 7498 8 51 7755 7757
imp 7745 1241
= 1588 127
imp 1624 1298
imp 7761 89
imp 7762 89
imp 1268 7763
imp 7764 89
imp 7765 89
imp 7760 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 6912 7780
imp 7781 89
imp 7759 7782
imp 7783 89
= 369 193
refl 168
law 7786
subst 7785 17 112 7746 7787
spec 1911 168 2789
subst 7784 168 369 7788 7789
subst 7497 51 8 7758 7790
mp 2041 2789 7791
intro 7792
mp 6905 7475 7793
intro 7794
dne 7795
mp 2041 2789 7796
intro 7797
= 13 0
imp 2289 191
imp 1470 7800
spec 7738 17 7739
spec 7801 5 7802
mp 1775 7803 2789
mp 1854 7804 2789
subst 4298 5 0 7805 4383
= 2 0
= 113 369
imp 7808 89
all 7809
imp 7810 89
imp 706 6920
imp 1470 7812
= 2298 5
imp 7814 89
all 7815
imp 7816 89
imp 108 7817
imp 6167 7818
all 7819
spec 125 369 2789
spec 7820 17 7821
spec 7813 168 7822
mp 1775 7823 2789
spec 102 17 2789
mp 7811 7824 7825
mp 1916 7741 7826
mp 1982 7827 2789
subst 4387 1 0 7828 4499
add0 0
law 7830
subst 7807 0 1 7829 7831
subst 7799 0 5 7806 7832
subst 7498 8 0 7833 7757
= 1654 5
imp 7835 89
all 7836
imp 7837 89
imp 7838 900
= 8 634
imp 7840 89
all 7841
imp 7842 89
= 902 913
imp 1695 1018
imp 7845 89
imp 7846 89
imp 7844 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7843 7861
imp 7862 89
imp 7839 7863
imp 7864 89
imp 7838 7865
spec 1041 369 2789
spec 7866 168 7867
= 1654 6
imp 7869 89
all 7870
imp 7871 89
imp 6920 7872
spec 175 369 2789
spec 7873 17 7874
mp 1775 7875 2789
mp 1987 7868 7876
subst 7497 0 8 7834 7877
mp 2041 2789 7878
intro 7879
mp 6904 7798 7880
intro 7881
dne 7882
intro 7883
intro 7884
gen 7885
gen 7886
gen 7887
gen 7888
mp 2047 6903 7889
intro 7890
= 169 17
imp 7892 89
all 7893
imp 7894 89
imp 7895 1241
= 25 17
imp 7897 89
all 7898
imp 7899 89
= 1043 435
imp 1104 1298
imp 7902 89
imp 7903 89
imp 940 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7900 7921
imp 7922 89
imp 7896 7923
imp 7924 89
* 52 51
= 7926 1
+ 5 0
= 7928 5
+ 17 0
= 7930 17
= 1293 5
imp 7932 7533
imp 1351 7933
imp 1447 7934
imp 1447 7935
imp 7931 7936
+ 112 0
= 7938 112
imp 7559 1241
imp 1548 1298
imp 7941 89
imp 7942 89
imp 1806 7943
imp 7944 89
imp 7945 89
imp 7565 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7564 7960
imp 7961 89
imp 7940 7962
imp 7963 89
imp 1294 7964
imp 1351 7965
imp 2126 7966
imp 5649 7967
imp 7939 7968
all 7969
+ 127 0
= 7971 127
imp 7614 1241
imp 2178 1298
imp 7974 89
imp 7975 89
imp 1513 7976
imp 7977 89
imp 7978 89
imp 7620 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7619 7993
imp 7994 89
imp 7973 7995
imp 7996 89
imp 1294 7997
imp 1351 7998
imp 975 7999
imp 1268 8000
imp 7972 8001
all 8002
all 8003
= 2298 583
imp 8005 89
all 8006
imp 8007 89
imp 8008 1241
= 1114 583
imp 8010 89
all 8011
imp 8012 89
= 1119 794
imp 1194 1298
imp 8015 89
imp 8016 89
imp 2332 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8013 8034
imp 8035 89
imp 8009 8036
imp 8037 89
imp 1294 8038
imp 1009 8039
imp 1104 8040
imp 940 8041
imp 7901 8042
all 8043
all 8044
all 8045
= 1107 590
imp 8047 89
all 8048
imp 8049 89
imp 8050 1112
= 2522 590
imp 8052 89
all 8053
imp 8054 89
= 2527 904
imp 2552 1200
imp 8057 89
imp 8058 89
imp 1157 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8055 8076
imp 8077 89
imp 8051 8078
imp 8079 89
imp 1106 8080
imp 1009 8081
imp 1830 8082
imp 1080 8083
imp 7509 8084
all 8085
all 8086
all 8087
all 8088
= 2929 583
imp 8090 89
all 8091
imp 8092 89
imp 8093 1112
= 1114 761
imp 8095 89
all 8096
imp 8097 89
= 1119 1045
imp 2963 1203
imp 8100 89
imp 8101 89
imp 8099 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8098 8116
imp 8117 89
imp 8094 8118
imp 8119 89
imp 1106 8120
imp 1009 8121
imp 1104 8122
imp 1806 8123
imp 6046 8124
all 8125
all 8126
all 8127
all 8128
all 8129
spec 1235 5 2789
spec 8130 5 8131
spec 8089 51 8132
spec 8046 0 8133
spec 8004 1 8134
spec 7970 1 8135
spec 7937 51 8136
add0 5
law 8138
mp 7929 8137 8139
mp 843 8140 2789
mp 843 8141 2789
mp 301 8142 2789
* 5 51
* 8144 51
= 8145 1
spec 53 1 2789
= 8145 52
refl 7926
law 8149
subst 8148 52 1 8147 8150
subst 8146 52 1 8147 8151
mp 7927 8143 8152
mp 7925 2789 8153
intro 8154
gen 8155
mp 887 5571 8156
intro 8157
dne 8158
gen 8159
mp 1912 7891 8160
intro 8161
= 736 915
imp 8163 89
all 8164
imp 8165 89
+ 920 112
= 17 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
imp 8174 89
imp 911 8175
imp 8176 89
imp 8177 89
imp 247 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
spec 888 127 2789
= 127 112
= 435 127
= 69 193
imp 8192 89
all 8193
= 59 0
imp 8195 89
spec 198 59 2789
= 0 59
imp 315 5948
spec 189 0 2789
spec 8199 59 8200
= 302 148
imp 8202 89
all 8203
imp 8204 89
imp 315 8205
imp 564 8206
spec 322 5 2789
spec 8207 1 8208
imp 4373 315
spec 1736 583 2789
spec 8210 5 8211
mp 1830 8212 2789
mp 311 8209 8213
= 736 950
imp 8215 89
all 8216
imp 8217 89
+ 955 112
= 17 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 89
imp 947 8227
imp 8228 89
imp 8229 89
imp 247 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 315
spec 1736 112 2789
spec 8239 1 8240
mp 1009 8241 2789
mp 315 8214 8242
mp 319 8201 8243
= 1 69
subst 8245 59 0 2789 5672
mp 8198 8244 8246
intro 8247
mp 8196 8197 8248
= 583 435
* 583 193
* 435 193
= 8251 8252
* 590 193
= 8254 8251
= 590 583
imp 8255 8256
* 761 193
= 8258 221
= 761 5
imp 8259 8260
all 8261
spec 229 583 2789
spec 8262 435 8263
spec 8257 1 8264
* 590 1
* 583 1
= 8266 8267
* 590 419
= 8269 1
* 69 583
* 435 69
* 419 590
= 8273 1
* 69 435
* 419 583
= 8276 1
* 17 435
* 5 8278
* 583 419
= 1 8280
= 8280 1
* 5 17
* 435 8283
* 17 112
* 583 8285
= 8286 1
* 435 17
* 5 8288
* 583 112
* 17 8290
= 8291 70
* 1 583
= 8267 8293
spec 66 435 2789
spec 8294 17 8295
refl 8289
law 8297
subst 8292 8288 8278 8296 8298
* 5 435
* 8300 17
* 17 583
* 8302 1
* 17 8267
= 8303 8304
* 148 1
* 112 59
= 8306 8307
all 8308
spec 86 5 2789
spec 8309 435 8310
spec 8305 17 8311
* 435 5
* 8313 17
* 583 17
* 8315 112
* 1 112
= 8316 8317
spec 8294 5 8295
refl 8314
law 8320
subst 8318 8313 8300 8319 8321
= 1 8316
* 8315 1
* 583 70
= 8324 8325
* 590 5
* 8327 1
* 590 59
= 8328 8329
all 8330
spec 86 435 2789
spec 8331 5 8332
spec 8326 17 8333
subst 8323 8314 8284 8334 8321
subst 8287 8314 8301 8322 8335
subst 8287 8301 8289 8312 8336
subst 8287 8289 8279 8299 8337
= 8280 8267
= 324 8317
spec 66 17 2789
spec 8340 5 8341
refl 8272
law 8343
subst 8339 69 8283 8342 8344
subst 8282 8284 8279 8338 8345
subst 8281 8272 8279 8346 8344
* 8283 435
* 8285 1
* 17 324
= 8349 8350
spec 8309 17 8310
spec 8351 435 8352
= 8276 8293
refl 8275
law 8355
subst 8354 69 8283 8342 8356
subst 8277 8348 8279 8353 8357
subst 8277 8279 8272 8347 8358
= 1 8276
= 2298 1488
imp 8361 89
all 8362
imp 8363 89
+ 1493 583
= 17 8365
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
imp 8364 8370
imp 8371 89
imp 8372 89
imp 1485 8373
imp 8374 89
imp 8375 89
imp 247 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
= 7069 761
= 435 0
imp 3016 8386
* 59 794
= 8388 17
imp 8389 89
imp 1009 8390
imp 8391 89
imp 8392 89
imp 2865 8393
imp 8394 89
imp 8395 89
imp 3058 8396
imp 8397 89
imp 8398 89
imp 3022 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 3021 8413
imp 8414 89
imp 8387 8415
imp 8416 89
= 583 0
imp 5065 8418
* 59 904
= 8420 17
imp 8421 89
imp 1009 8422
imp 8423 89
imp 8424 89
imp 3344 8425
imp 8426 89
imp 8427 89
imp 3154 8428
imp 8429 89
imp 8430 89
imp 5071 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 5070 8445
imp 8446 89
imp 8419 8447
imp 8448 89
= 3449 794
= 1107 1169
imp 8451 89
all 8452
imp 8453 89
+ 1174 590
= 17 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
imp 8462 89
imp 1165 8463
imp 8464 89
imp 8465 89
imp 247 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
* 324 583
= 8475 127
imp 8186 8476
imp 8384 8477
imp 8474 8478
imp 8450 8479
imp 8449 8480
= 590 0
imp 5115 8482
* 59 1045
= 8484 17
imp 8485 89
imp 1009 8486
imp 8487 89
imp 8488 89
imp 4041 8489
imp 8490 89
imp 8491 89
imp 5145 8492
imp 8493 89
imp 8494 89
imp 5121 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 5120 8509
imp 8510 89
imp 8483 8511
imp 8512 89
= 3444 904
= 2929 1132
imp 8515 89
all 8516
imp 8517 89
+ 1137 761
= 17 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8518 8524
imp 8525 89
imp 8526 89
imp 1128 8527
imp 8528 89
imp 8529 89
imp 247 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
= 4390 435
imp 4346 8539
imp 1194 8540
imp 8538 8541
imp 8514 8542
imp 8513 8543
all 8544
= 5186 1045
imp 8546 89
all 8547
imp 8548 89
= 761 0
imp 8549 8550
= 4109 1166
imp 8552 89
all 8553
imp 8554 89
= 4114 1121
* 59 1166
= 8557 17
imp 8558 89
imp 1009 8559
imp 8560 89
imp 8561 89
imp 4151 8562
imp 8563 89
imp 8564 89
imp 5232 8565
imp 8566 89
imp 8567 89
imp 8556 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8555 8582
imp 8583 89
imp 8551 8584
imp 8585 89
+ 904 590
= 8587 1045
imp 4373 1196
imp 2552 8589
imp 2963 8590
imp 8588 8591
imp 8586 8592
all 8593
all 8594
+ 1130 1
= 8596 1166
imp 8597 89
all 8598
imp 8599 89
= 794 0
imp 8600 8601
+ 1166 1
= 8603 1129
imp 8604 89
all 8605
imp 8606 89
+ 1121 112
= 8608 2830
v n21
= 169 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 286
all 8615
all 8616
s 4116
* 8618 5
s 8619
= 912 8620
imp 8621 89
all 8622
imp 8623 89
* 1 8620
+ 8625 435
= 17 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8624 8631
imp 8632 89
imp 8633 89
imp 8617 8634
imp 8635 89
imp 8636 89
imp 247 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
= 633 5207
imp 8646 89
all 8647
imp 8648 89
+ 5212 127
= 17 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8649 8655
imp 8656 89
imp 8657 89
imp 5204 8658
imp 8659 89
imp 8660 89
imp 247 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
* 59 1129
= 8670 17
imp 8671 89
imp 1009 8672
imp 8673 89
imp 8674 89
imp 8669 8675
imp 8676 89
imp 8677 89
imp 8645 8678
imp 8679 89
imp 8680 89
imp 8609 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8607 8695
imp 8696 89
imp 8602 8697
imp 8698 89
imp 1009 8389
imp 2865 8700
imp 3058 8701
imp 3022 8702
imp 8699 8703
all 8704
all 8705
all 8706
+ 2838 1
= 8708 1129
imp 8709 89
all 8710
imp 8711 89
imp 8712 1112
+ 1129 1
= 8714 1158
imp 8715 89
all 8716
imp 8717 89
+ 2830 112
= 8719 3023
v n22
= 169 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 286
all 8726
all 8727
s 5197
* 8729 5
s 8730
= 912 8731
imp 8732 89
all 8733
imp 8734 89
* 1 8731
+ 8736 435
= 17 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
imp 8744 89
imp 8728 8745
imp 8746 89
imp 8747 89
imp 247 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
= 633 8620
imp 8757 89
all 8758
imp 8759 89
+ 8625 127
= 17 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
imp 8768 89
imp 8617 8769
imp 8770 89
imp 8771 89
imp 247 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 1200
imp 8781 89
imp 8782 89
imp 8756 8783
imp 8784 89
imp 8785 89
imp 8720 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8718 8800
imp 8801 89
imp 8713 8802
imp 8803 89
imp 3344 1453
imp 3154 8805
imp 5071 8806
imp 8804 8807
all 8808
all 8809
all 8810
all 8811
+ 3031 1
= 8813 583
imp 8814 89
all 8815
imp 8816 89
imp 8817 1112
= 1114 1121
imp 8819 89
all 8820
imp 8821 89
= 1119 3119
v n23
= 169 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 286
all 8829
all 8830
s 8610
* 8832 5
s 8833
= 912 8834
imp 8835 89
all 8836
imp 8837 89
* 1 8834
+ 8839 435
= 17 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8838 8845
imp 8846 89
imp 8847 89
imp 8831 8848
imp 8849 89
imp 8850 89
imp 247 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 1203
imp 8860 89
imp 8861 89
imp 8823 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8822 8876
imp 8877 89
imp 8818 8878
imp 8879 89
= 1043 1158
imp 5145 1454
imp 8881 8882
imp 8880 8883
all 8884
all 8885
all 8886
all 8887
all 8888
spec 1463 761 2789
spec 8889 590 8890
spec 8812 435 8891
spec 8707 127 8892
spec 8595 112 8893
spec 8545 17 8894
spec 8481 5 8895
mp 8417 8896 2789
mp 8385 8897 2789
mp 8384 8898 2789
mp 1806 8899 2789
mp 975 8900 2789
subst 8360 8275 112 8901 8356
subst 5034 8275 8272 8359 8902
imp 3016 8418
imp 2865 8425
imp 8905 89
imp 8906 89
imp 3058 8907
imp 8908 89
imp 8909 89
imp 3022 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 3021 8924
imp 8925 89
imp 8904 8926
imp 8927 89
imp 5065 8482
imp 3344 8489
imp 8930 89
imp 8931 89
imp 3154 8932
imp 8933 89
imp 8934 89
imp 5071 8935
imp 8936 89
imp 8937 89
all 8938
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
imp 5070 8949
imp 8950 89
imp 8929 8951
imp 8952 89
* 324 590
= 8954 127
imp 8186 8955
imp 8384 8956
imp 8474 8957
imp 8450 8958
imp 8953 8959
imp 5115 8550
imp 4041 8562
imp 8962 89
imp 8963 89
imp 5145 8964
imp 8965 89
imp 8966 89
imp 5121 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 5120 8981
imp 8982 89
imp 8961 8983
imp 8984 89
= 1195 435
imp 4346 8986
imp 1194 8987
imp 8538 8988
imp 8514 8989
imp 8985 8990
all 8991
imp 8549 8601
imp 4151 8675
imp 8994 89
imp 8995 89
imp 5232 8996
imp 8997 89
imp 8998 89
imp 8556 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 8555 9013
imp 9014 89
imp 8993 9015
imp 9016 89
imp 4373 8389
imp 2552 9018
imp 2963 9019
imp 8588 9020
imp 9017 9021
all 9022
all 9023
= 904 0
imp 8600 9025
* 59 1158
= 9027 17
imp 9028 89
imp 1009 9029
imp 9030 89
imp 9031 89
imp 8669 9032
imp 9033 89
imp 9034 89
imp 8645 9035
imp 9036 89
imp 9037 89
imp 8609 9038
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
imp 9049 89
all 9050
imp 9051 89
imp 8607 9052
imp 9053 89
imp 9026 9054
imp 9055 89
imp 1009 8421
imp 2865 9057
imp 3058 9058
imp 3022 9059
imp 9056 9060
all 9061
all 9062
all 9063
spec 8812 583 8891
spec 9064 127 9065
spec 9024 112 9066
spec 8992 17 9067
spec 8960 5 9068
mp 8928 9069 2789
mp 8385 9070 2789
mp 8384 9071 2789
mp 1806 9072 2789
mp 975 9073 2789
subst 8274 112 8272 8903 9074
* 5 8302
= 1 8273
* 8283 583
spec 8351 583 8352
* 1 590
= 8273 9080
refl 8271
law 9082
subst 9081 69 8283 8342 9083
subst 8274 9078 9076 9079 9084
subst 9077 8271 9076 9085 9083
* 583 8283
* 590 8285
= 9088 1
* 5 8315
* 590 112
* 17 9091
= 9092 70
= 8266 9080
spec 66 583 2789
spec 9094 17 9095
refl 9090
law 9097
subst 9093 8315 8302 9096 9098
* 5 583
* 9100 17
* 17 590
* 9102 1
* 17 8266
= 9103 9104
spec 8309 583 8310
spec 9105 17 9106
* 583 5
* 9108 17
* 590 17
* 9110 112
= 9111 8317
spec 9094 5 9095
refl 9109
law 9114
subst 9112 9108 9100 9113 9115
= 1 9111
* 9110 1
* 590 70
= 9118 9119
* 761 5
* 9121 1
* 761 59
= 9122 9123
all 9124
spec 86 583 2789
spec 9125 5 9126
spec 9120 17 9127
subst 9117 9109 9087 9128 9115
subst 9089 9109 9101 9116 9129
subst 9089 9101 9090 9107 9130
subst 9089 9090 9076 9099 9131
= 8269 8266
* 583 69
refl 9134
law 9135
subst 9133 69 8283 8342 9136
subst 8270 9087 9076 9132 9137
subst 8270 9076 8271 9086 9138
subst 8270 8271 8272 9075 9139
subst 8268 69 193 2789 9140
mp 8253 8265 9141
mp 8250 2789 9142
intro 9143
gen 9144
mp 8194 8249 9145
intro 9146
dne 9147
mp 8191 2789 9148
intro 9149
gen 9150
mp 3674 3675 9151
intro 9152
dne 9153
mp 8190 2789 9154
intro 9155
gen 9156
mp 8188 8189 9157
intro 9158
dne 9159
mp 5033 2789 9160
intro 9161
gen 9162
mp 8188 8189 9163
intro 9164
dne 9165
mp 37 2789 9166
intro 9167
gen 9168
mp 1779 6925 9169
intro 9170
dne 9171
mp 104 2789 9172
intro 9173
spec 7801 1 7802
mp 1775 9175 2789
mp 1879 9176 2789
subst 4387 1 0 9177 4499
subst 4347 0 1 9178 7805
mp 104 2789 9179
intro 9180
mp 6904 9174 9181
intro 9182
dne 9183
intro 9184
intro 9185
gen 9186
gen 9187
gen 9188
gen 9189
mp 1885 8162 9190
intro 9191
mp 1742 2789 2789
intro 9193
intro 9194
mp 1765 2789 9195
intro 9196
dne 9197
mp 1741 9198 2789
intro 9199
intro 9200
gen 9201
gen 9202
gen 9203
mp 1771 9192 9204
intro 9205
imp 1378 315
all 9207
imp 1736 9208
all 9209
imp 1351 315
all 9211
ind 1736
spec 1353 1 2789
mp 1351 9214 2789
subst 4387 1 51 9215 4499
spec 306 0 2789
subst 315 51 1 9216 9217
intro 9218
gen 9219
mp 9212 9213 9220
= 169 948
imp 9222 89
all 9223
imp 9224 89
imp 9225 286
all 9226
all 9227
* 1653 5
s 9229
= 736 9230
imp 9231 89
all 9232
imp 9233 89
* 1 9230
+ 9235 112
= 17 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9234 9241
imp 9242 89
imp 9243 89
imp 9228 9244
imp 9245 89
imp 9246 89
imp 247 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
= 5 374
imp 9256 89
imp 1009 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9255 9262
spec 1422 5 2789
spec 9263 1 9264
mp 1378 9265 2789
subst 4298 5 1413 2789 4383
= 302 369
imp 9268 89
all 9269
imp 9270 89
= 302 632
imp 9272 89
all 9273
imp 9274 89
= 302 639
imp 9276 89
all 9277
imp 9278 89
imp 315 9279
imp 9275 9280
spec 322 168 2789
spec 9281 1 9282
spec 306 17 2789
mp 9271 9283 9284
imp 1009 315
spec 9286 1 2789
mp 1412 9287 2789
mp 315 9285 9288
subst 315 1413 5 9267 9289
intro 9290
mp 1414 2789 2789
intro 9292
intro 9293
mp 1416 2789 9294
intro 9295
dne 9296
mp 1414 9291 9297
intro 9298
mp 1412 2789 2789
intro 9300
intro 9301
mp 1416 2789 9302
intro 9303
dne 9304
mp 1412 9299 9305
intro 9306
mp 1417 9307 2789
mp 311 2789 9308
intro 9309
gen 9310
mp 1419 9266 9311
intro 9312
dne 9313
intro 9314
gen 9315
intro 9316
gen 9317
mp 9210 9221 9318
mp 1737 9206 9319
intro 9320
imp 7061 6300
imp 6533 6312
imp 9323 89
imp 9324 89
imp 6245 9325
imp 9326 89
imp 9327 89
imp 7068 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 7067 9342
imp 9343 89
imp 9322 9344
imp 9345 89
= 2057 0
imp 7189 9347
* 59 2505
= 9349 17
imp 9350 89
imp 1009 9351
imp 9352 89
imp 9353 89
imp 7161 9354
imp 9355 89
imp 9356 89
imp 6604 9357
imp 9358 89
imp 9359 89
imp 7195 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 7194 9374
imp 9375 89
imp 9348 9376
imp 9377 89
imp 7288 5921
* 59 2500
= 9380 17
imp 9381 89
imp 1009 9382
imp 9383 89
imp 9384 89
imp 7260 9385
imp 9386 89
imp 9387 89
imp 6736 9388
imp 9389 89
imp 9390 89
imp 7294 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
imp 7293 9405
imp 9406 89
imp 9379 9407
imp 9408 89
* 634 1
* 983 9410
* 9411 902
* 948 17
= 9412 9413
* 913 112
s 9415
+ 9416 1
= 9417 6810
imp 9418 89
all 9419
imp 9420 89
+ 6815 9415
= 17 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9421 9427
imp 9428 89
imp 9429 89
imp 6808 9430
imp 9431 89
imp 9432 89
imp 247 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
* 1053 127
s 9442
+ 9443 1
= 9444 1933
imp 9445 89
all 9446
imp 9447 89
+ 1938 9442
= 17 9449
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 9448 9454
imp 9455 89
imp 9456 89
imp 1930 9457
imp 9458 89
imp 9459 89
imp 247 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
* 1521 435
s 9469
+ 9470 1
= 9471 1599
imp 9472 89
all 9473
imp 9474 89
+ 1604 9469
= 17 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
imp 9483 89
imp 1596 9484
imp 9485 89
imp 9486 89
imp 247 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
+ 844 634
= 9496 948
+ 948 844
= 9498 913
* 1486 583
s 9500
+ 9501 1
= 9502 1670
imp 9503 89
all 9504
imp 9505 89
+ 1675 9500
= 17 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
imp 9514 89
imp 1667 9515
imp 9516 89
imp 9517 89
imp 247 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
= 736 1933
imp 9527 89
all 9528
imp 9529 89
+ 1938 112
= 17 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
imp 9538 89
imp 1930 9539
imp 9540 89
imp 9541 89
imp 247 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
* 9413 1
* 9551 1696
= 9552 9415
= 7387 913
imp 9554 89
all 9555
imp 9556 89
= 1696 0
imp 9557 9558
= 2929 1053
imp 9560 89
all 9561
imp 9562 89
+ 1486 112
= 9564 1167
= 633 6711
imp 9566 89
all 9567
imp 9568 89
+ 6716 127
= 17 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9569 9575
imp 9576 89
imp 9577 89
imp 6708 9578
imp 9579 89
imp 9580 89
imp 247 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
* 59 3843
= 9590 17
imp 9591 89
imp 1009 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 7432 9598
imp 9599 89
imp 9600 89
imp 9565 9601
imp 9602 89
imp 9603 89
all 9604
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
imp 9563 9615
imp 9616 89
imp 9559 9617
imp 9618 89
imp 9553 9619
imp 9550 9620
imp 9495 9621
imp 9526 9622
imp 9499 9623
+ 913 948
= 9625 1053
* 1167 590
s 9627
+ 9628 1
= 9629 6220
imp 9630 89
all 9631
imp 9632 89
+ 6225 9627
= 17 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9633 9639
imp 9640 89
imp 9641 89
imp 6217 9642
imp 9643 89
imp 9644 89
imp 247 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
= 736 1599
imp 9654 89
all 9655
imp 9656 89
+ 1604 112
= 17 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9657 9663
imp 9664 89
imp 9665 89
imp 1596 9666
imp 9667 89
imp 9668 89
imp 247 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
= 6307 9442
+ 1597 1
= 9679 1053
imp 9680 89
all 9681
imp 9682 89
= 2127 0
imp 9683 9684
= 3012 1521
imp 9686 89
all 9687
imp 9688 89
+ 1167 112
= 9690 1130
= 169 5205
imp 9692 89
all 9693
imp 9694 89
imp 9695 286
all 9696
all 9697
s 3127
* 9699 5
s 9700
= 912 9701
imp 9702 89
all 9703
imp 9704 89
* 1 9701
+ 9706 435
= 17 9707
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
imp 9705 9712
imp 9713 89
imp 9714 89
imp 9698 9715
imp 9716 89
imp 9717 89
imp 247 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
= 633 7407
imp 9727 89
all 9728
imp 9729 89
+ 7412 127
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 7404 9739
imp 9740 89
imp 9741 89
imp 247 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
* 59 3955
= 9751 17
imp 9752 89
imp 1009 9753
imp 9754 89
imp 9755 89
imp 9750 9756
imp 9757 89
imp 9758 89
imp 9726 9759
imp 9760 89
imp 9761 89
imp 9691 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9689 9776
imp 9777 89
imp 9685 9778
imp 9779 89
imp 9678 9780
imp 9677 9781
imp 6533 9782
imp 9653 9783
imp 9626 9784
all 9785
+ 1053 913
= 9787 1521
= 736 1670
imp 9789 89
all 9790
imp 9791 89
+ 1675 112
= 17 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9792 9798
imp 9799 89
imp 9800 89
imp 1667 9801
imp 9802 89
imp 9803 89
imp 247 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
+ 1668 1
= 9813 1521
imp 9814 89
all 9815
imp 9816 89
= 2505 0
imp 9817 9818
= 3108 1486
imp 9820 89
all 9821
imp 9822 89
+ 1130 112
= 9824 2838
= 169 8618
imp 9826 89
all 9827
imp 9828 89
imp 9829 286
all 9830
all 9831
s 4124
* 9833 5
s 9834
= 912 9835
imp 9836 89
all 9837
imp 9838 89
* 1 9835
+ 9840 435
= 17 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9839 9846
imp 9847 89
imp 9848 89
imp 9832 9849
imp 9850 89
imp 9851 89
imp 247 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
= 633 9701
imp 9861 89
all 9862
imp 9863 89
+ 9706 127
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
imp 9698 9873
imp 9874 89
imp 9875 89
imp 247 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
* 59 3991
= 9885 17
imp 9886 89
imp 1009 9887
imp 9888 89
imp 9889 89
imp 9884 9890
imp 9891 89
imp 9892 89
imp 9860 9893
imp 9894 89
imp 9895 89
imp 9825 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 9823 9910
imp 9911 89
imp 9819 9912
imp 9913 89
imp 9350 9914
imp 9812 9915
imp 7161 9916
imp 6604 9917
imp 9788 9918
all 9919
all 9920
+ 6218 1
= 9922 1486
imp 9923 89
all 9924
imp 9925 89
= 2500 0
imp 9926 9927
= 5111 1167
imp 9929 89
all 9930
imp 9931 89
+ 2838 112
= 9933 3031
= 169 8729
imp 9935 89
all 9936
imp 9937 89
imp 9938 286
all 9939
all 9940
s 5205
* 9942 5
s 9943
= 912 9944
imp 9945 89
all 9946
imp 9947 89
* 1 9944
+ 9949 435
= 17 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 9948 9955
imp 9956 89
imp 9957 89
imp 9941 9958
imp 9959 89
imp 9960 89
imp 247 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
= 633 9835
imp 9970 89
all 9971
imp 9972 89
+ 9840 127
= 17 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9973 9979
imp 9980 89
imp 9981 89
imp 9832 9982
imp 9983 89
imp 9984 89
imp 247 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
* 59 4089
= 9994 17
imp 9995 89
imp 1009 9996
imp 9997 89
imp 9998 89
imp 9993 9999
imp 10000 89
imp 10001 89
imp 9969 10002
imp 10003 89
imp 10004 89
imp 9934 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 9932 10019
imp 10020 89
imp 9928 10021
imp 10022 89
imp 9381 10023
imp 1009 10024
imp 7260 10025
imp 6736 10026
imp 7294 10027
all 10028
all 10029
all 10030
+ 6577 1
= 10032 1167
imp 10033 89
all 10034
imp 10035 89
imp 10036 1112
= 5186 1130
imp 10038 89
all 10039
imp 10040 89
+ 3031 112
= 10042 3127
= 169 8832
imp 10044 89
all 10045
imp 10046 89
imp 10047 286
all 10048
all 10049
s 8618
* 10051 5
s 10052
= 912 10053
imp 10054 89
all 10055
imp 10056 89
* 1 10053
+ 10058 435
= 17 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 10057 10064
imp 10065 89
imp 10066 89
imp 10050 10067
imp 10068 89
imp 10069 89
imp 247 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
= 633 9944
imp 10079 89
all 10080
imp 10081 89
+ 9949 127
= 17 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 10090 89
imp 9941 10091
imp 10092 89
imp 10093 89
imp 247 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 1200
imp 10103 89
imp 10104 89
imp 10078 10105
imp 10106 89
imp 10107 89
imp 10043 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10041 10122
imp 10123 89
imp 10037 10124
imp 10125 89
imp 1106 10126
imp 1009 10127
imp 9589 10128
imp 7432 10129
imp 9565 10130
all 10131
all 10132
all 10133
all 10134
= 1043 1130
+ 6709 1
= 10137 583
imp 10138 89
all 10139
imp 10140 89
imp 10141 1112
= 1114 2838
imp 10143 89
all 10144
imp 10145 89
= 1119 4124
s 8721
= 169 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 286
all 10153
all 10154
s 8729
* 10156 5
s 10157
= 912 10158
imp 10159 89
all 10160
imp 10161 89
* 1 10158
+ 10163 435
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10162 10169
imp 10170 89
imp 10171 89
imp 10155 10172
imp 10173 89
imp 10174 89
imp 247 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 1203
imp 10184 89
imp 10185 89
imp 10147 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10146 10200
imp 10201 89
imp 10142 10202
imp 10203 89
imp 1106 10204
imp 1009 10205
imp 1104 10206
imp 9726 10207
imp 10136 10208
all 10209
all 10210
all 10211
all 10212
all 10213
spec 1235 948 2789
spec 10214 844 10215
spec 10135 902 10216
spec 10031 634 10217
spec 9921 9413 10218
spec 9786 983 10219
spec 9624 9410 10220
= 9498 1
+ 844 435
s 10223
+ 948 583
s 10225
= 10226 193
refl 10224
law 10228
subst 10227 10223 590 2789 10229
+ 51 2723
+ 51 10231
= 1 10226
= 10226 1
+ 10231 51
+ 51 2718
+ 10236 51
= 10237 1
+ 2723 51
+ 51 10239
+ 2718 51
+ 51 10241
= 10242 302
= 10241 1
+ 51 583
+ 435 10245
+ 583 302
+ 51 1114
= 10247 10248
+ 590 8
+ 5 2522
= 10250 10251
all 10252
spec 34 435 2789
spec 10253 51 10254
spec 10249 583 10255
+ 583 51
+ 435 10257
+ 590 51
+ 583 10259
= 10260 1114
+ 1 590
= 2522 10262
spec 15 583 2789
spec 10263 51 10264
refl 10258
law 10266
subst 10261 10257 10245 10265 10267
+ 583 2522
= 2726 10269
+ 590 5
+ 10271 1
= 10272 10250
all 10273
spec 23 435 2789
spec 10274 583 10275
spec 10270 51 10276
subst 10244 10258 10246 10268 10277
subst 10244 10246 10231 10256 10278
refl 10240
law 10280
subst 10243 10239 10231 10279 10281
+ 10236 1
+ 51 2726
= 10283 10284
+ 4855 1
+ 51 8
= 10286 10287
all 10288
spec 23 51 2789
spec 10289 2723 10290
spec 10285 51 10291
subst 10238 10240 10232 10282 10292
s 10231
= 1 10237
+ 10231 0
s 10296
+ 10236 0
s 10298
= 10299 193
add0 10231
law 10301
refl 10297
law 10303
subst 10300 10296 10231 10302 10304
addS 10231 0
law 10306
subst 10238 10297 10294 10305 10307
refl 10235
law 10309
subst 10295 10235 10294 10308 10310
= 10225 1
+ 10245 435
+ 51 590
+ 10314 583
= 10315 1
+ 51 2127
+ 51 2505
= 10318 302
spec 10263 435 10264
refl 10317
law 10321
subst 10319 2127 2723 10320 10322
+ 10314 1
+ 51 2522
= 10324 10325
spec 10289 583 10290
spec 10326 435 10327
subst 10316 10317 10231 10323 10328
+ 1 583
= 10225 10330
= 948 1
= 1 10259
= 10259 1
+ 583 0
s 10335
+ 590 0
s 10337
= 10338 193
add0 583
law 10340
refl 10336
law 10342
subst 10339 10335 583 10341 10343
addS 583 0
law 10345
subst 10334 10336 844 10344 10346
refl 10257
law 10348
subst 10333 10257 844 10347 10349
subst 10332 10257 10245 10265 10350
refl 10223
law 10352
subst 10331 844 10245 10351 10353
subst 10312 10313 10231 10329 10354
subst 10227 10223 10231 10355 10229
subst 10234 10294 10235 10311 10356
subst 10234 10235 10232 10293 10357
subst 10233 10224 10232 10358 10229
+ 10245 3522
+ 10314 10245
= 10361 1
+ 583 3522
+ 51 10363
+ 590 10245
+ 51 10365
= 10366 302
= 10365 1
+ 590 302
= 10369 10325
+ 761 8
+ 5 2823
= 10371 10372
all 10373
spec 34 583 2789
spec 10374 51 10375
spec 10370 435 10376
subst 10368 10317 10231 10323 10377
refl 10364
law 10379
subst 10367 10363 10231 10378 10380
spec 10326 3522 10327
subst 10362 10364 10232 10381 10382
+ 10245 634
+ 10314 844
= 10385 10324
= 844 1
= 1114 10330
spec 15 435 2789
spec 10388 51 10389
= 1 10257
= 10257 1
+ 435 0
s 10393
= 10336 193
add0 435
law 10396
refl 10394
law 10398
subst 10395 10393 435 10397 10399
addS 435 0
law 10401
subst 10392 10394 634 10400 10402
refl 3525
law 10404
subst 10391 3525 634 10403 10405
subst 10387 3525 3522 10390 10406
refl 10384
law 10408
subst 10386 634 3522 10407 10409
+ 1 844
= 9498 10411
refl 9496
law 10413
subst 10412 844 10245 10351 10414
subst 10222 10384 10360 10410 10415
subst 10222 10360 10232 10383 10416
subst 10222 10232 10224 10359 10417
subst 10222 10224 948 10230 10418
mp 9497 10221 10419
= 736 1488
imp 10421 89
all 10422
imp 10423 89
+ 1493 112
= 17 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10424 10430
imp 10431 89
imp 10432 89
imp 1485 10433
imp 10434 89
imp 10435 89
imp 247 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
* 1486 112
s 10445
+ 10446 1
= 10447 1670
imp 10448 89
all 10449
imp 10450 89
+ 1675 10445
= 17 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10451 10457
imp 10458 89
imp 10459 89
imp 1667 10460
imp 10461 89
imp 10462 89
imp 247 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10444 10471
spec 884 590 2789
spec 10472 17 10473
mp 1806 10474 2789
mp 9495 10420 10475
* 1521 112
s 10477
+ 10478 1
= 10479 1599
imp 10480 89
all 10481
imp 10482 89
+ 1604 10477
= 17 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10483 10489
imp 10490 89
imp 10491 89
imp 1596 10492
imp 10493 89
imp 10494 89
imp 247 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 4373 10503
spec 884 583 2789
spec 10504 5 10505
mp 1830 10506 2789
mp 9468 10476 10507
* 1053 112
s 10509
+ 10510 1
= 10511 1933
imp 10512 89
all 10513
imp 10514 89
+ 1938 10509
= 17 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 89
imp 10515 10521
imp 10522 89
imp 10523 89
imp 1930 10524
imp 10525 89
imp 10526 89
imp 247 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 4346 10535
spec 884 435 2789
spec 10536 1 10537
mp 8186 10538 2789
mp 9441 10508 10539
* 9413 983
* 10541 1696
= 10542 1
* 5 9410
* 10544 127
* 844 10545
* 983 1
* 10547 112
* 634 10548
+ 10546 10549
* 17 983
* 10551 435
* 948 10552
* 9413 5
* 10554 127
* 844 10555
+ 10553 10556
= 10557 1
* 844 17
* 634 17
+ 10559 10560
* 948 112
* 844 112
+ 10562 10563
* 193 112
= 10564 10565
= 1 761
= 1 10225
subst 10568 10223 590 2789 10353
refl 590
law 10570
subst 10567 590 10223 10569 10571
= 10564 1
+ 8278 8302
+ 17 10574
+ 17 10575
* 10224 17
* 10226 112
= 1 10578
= 10578 1
* 10232 17
+ 51 10236
* 10582 112
= 10583 1
* 51 17
* 10231 17
+ 10585 10586
* 51 112
* 10236 112
+ 10588 10589
= 10590 1
+ 17 10586
+ 112 10589
= 10593 113
= 10589 1
* 2723 17
+ 10585 10596
* 2718 112
+ 10588 10598
= 10599 1
+ 17 10596
+ 112 10598
= 10602 113
= 10598 1
+ 8288 8315
+ 8290 9091
= 10606 1
+ 8278 8315
* 112 583
+ 10609 9091
+ 10609 1
= 10610 10611
refl 10608
law 10613
subst 10612 8315 8302 9096 10614
+ 1 9091
= 10606 10616
refl 10605
law 10618
subst 10617 8288 8278 8296 10619
subst 10607 10608 10574 10615 10620
* 2718 1
+ 8267 8266
= 10622 10623
* 10271 1
+ 8266 59
= 10625 10626
all 10627
spec 80 435 2789
spec 10628 583 10629
spec 10624 17 10630
subst 10604 10605 10574 10621 10631
refl 10601
law 10633
subst 10603 10596 10574 10632 10634
+ 1 10598
= 10599 10636
spec 56 17 2789
refl 10597
law 10639
subst 10637 10585 17 10638 10640
subst 10600 10601 10575 10635 10641
* 10236 1
+ 55 10622
= 10643 10644
* 4855 1
+ 55 59
= 10646 10647
all 10648
spec 80 51 2789
spec 10649 2723 10650
spec 10645 17 10651
subst 10595 10597 10575 10642 10652
refl 10592
law 10654
subst 10594 10586 10575 10653 10655
+ 1 10589
= 10590 10657
refl 10587
law 10659
subst 10658 10585 17 10638 10660
subst 10591 10592 10576 10656 10661
* 10582 1
+ 55 10643
= 10663 10664
spec 10649 10231 10650
spec 10665 17 10666
subst 10584 10587 10576 10662 10667
= 10578 8317
refl 10577
law 10670
subst 10669 10224 10232 10358 10671
subst 10580 10581 10576 10668 10672
subst 10579 10577 10576 10673 10671
+ 17 8302
+ 17 8278
+ 10675 10676
* 112 590
+ 112 10678
+ 112 10609
+ 10679 10680
= 10681 1
+ 8302 10676
+ 17 10683
+ 10678 10680
+ 112 10685
= 10686 113
= 10685 1
+ 8302 8278
+ 17 10689
+ 10678 10609
+ 112 10691
= 10692 113
+ 10678 1
+ 1 10678
= 10694 10695
spec 15 8302 2789
spec 10696 8278 10697
refl 10690
law 10699
subst 10693 10689 10574 10698 10700
+ 10678 113
+ 112 10694
= 10702 10703
* 127 761
+ 10705 8
+ 10705 1
+ 5 10707
= 10706 10708
all 10709
spec 34 8302 2789
spec 10710 17 10711
spec 10704 8278 10712
subst 10688 10690 10575 10701 10713
refl 10684
law 10715
subst 10687 10683 10575 10714 10716
+ 10679 1
= 10718 10703
+ 127 5
+ 10720 1
+ 127 8
= 10721 10722
all 10723
spec 23 17 2789
spec 10724 8302 10725
spec 10719 10676 10726
subst 10682 10684 10576 10717 10727
+ 10675 10560
+ 10679 10563
= 10730 10718
= 10563 1
* 3522 17
* 10245 112
= 10734 1
+ 10585 8288
+ 10588 8290
= 10737 1
+ 17 8288
+ 112 8290
= 10740 113
refl 10739
law 10742
subst 10741 8288 8278 8296 10743
+ 1 8290
= 10737 10745
refl 10736
law 10747
subst 10746 10585 17 10638 10748
subst 10738 10739 10676 10744 10749
* 10245 1
+ 55 8267
= 10751 10752
spec 10649 435 10650
spec 10753 17 10754
subst 10735 10736 10676 10750 10755
= 10563 8317
refl 10560
law 10758
subst 10757 634 3522 10407 10759
subst 10732 10733 10676 10756 10760
refl 10729
law 10762
subst 10731 10560 10676 10761 10763
+ 1 10563
= 10564 10765
= 10562 1
* 10245 17
* 10314 112
= 10769 1
+ 10585 8315
+ 10588 9091
= 10772 1
+ 17 8315
+ 112 9091
= 10775 113
refl 10774
law 10777
subst 10776 8315 8302 9096 10778
= 10772 10616
refl 10771
law 10781
subst 10780 10585 17 10638 10782
subst 10773 10774 10675 10779 10783
* 10314 1
+ 55 8266
= 10785 10786
spec 10649 583 10650
spec 10787 17 10788
subst 10770 10771 10675 10784 10789
= 10562 8317
refl 10559
law 10792
subst 10791 844 10245 10351 10793
subst 10767 10768 10675 10790 10794
refl 10561
law 10796
subst 10766 10559 10675 10795 10797
subst 10573 10729 10677 10764 10798
subst 10573 10677 10576 10728 10799
subst 10573 10576 10577 10674 10800
subst 10566 10223 590 10572 10801
* 948 1
+ 10803 10556
= 10804 10564
= 1 10552
+ 583 634
= 10807 590
imp 2933 1112
imp 2963 8059
imp 10810 89
imp 10811 89
imp 2939 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 2938 10826
imp 10827 89
imp 10809 10828
imp 10829 89
+ 590 844
= 10831 761
* 70 435
= 10833 112
imp 9550 10834
imp 1806 10835
imp 8384 10836
imp 10832 10837
imp 8417 10838
+ 761 948
= 10840 794
= 2424 127
imp 9677 10842
imp 2178 10843
imp 8474 10844
imp 10841 10845
imp 8449 10846
all 10847
+ 794 913
= 10849 904
imp 9812 4391
imp 1194 10851
imp 1157 10852
imp 10850 10853
imp 8513 10854
all 10855
all 10856
imp 1009 1196
imp 2552 10858
imp 2963 10859
imp 2939 10860
imp 8586 10861
all 10862
all 10863
all 10864
imp 8600 1112
imp 8669 1200
imp 10867 89
imp 10868 89
imp 8645 10869
imp 10870 89
imp 10871 89
imp 8609 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 8607 10886
imp 10887 89
imp 10866 10888
imp 10889 89
imp 2865 1453
imp 3058 10891
imp 3022 10892
imp 10890 10893
all 10894
all 10895
all 10896
all 10897
= 8708 583
imp 10899 89
all 10900
imp 10901 89
imp 10902 1112
= 1114 1158
imp 10904 89
all 10905
imp 10906 89
= 1119 3023
imp 8756 1203
imp 10909 89
imp 10910 89
imp 10908 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10907 10925
imp 10926 89
imp 10903 10927
imp 10928 89
= 1043 1129
imp 3154 1454
imp 10930 10931
imp 10929 10932
all 10933
all 10934
all 10935
all 10936
all 10937
spec 1463 590 2789
spec 10938 583 10939
spec 10898 127 10940
spec 10865 634 10941
spec 10857 17 10942
spec 10848 5 10943
spec 10839 9410 10944
mp 10830 10945 2789
= 10831 1
subst 10568 10223 10231 10355 10353
= 10831 2522
refl 10807
law 10950
subst 10949 634 3522 10407 10951
subst 10947 10363 10231 10378 10952
subst 10947 10231 10223 10948 10953
subst 10947 10223 590 2789 10954
mp 10808 10946 10955
mp 1806 10956 2789
mp 1830 10957 2789
mp 9441 10958 10539
refl 10545
law 10960
subst 10806 10545 17 10959 10961
* 844 1
+ 10562 10963
= 10964 10564
= 1 10555
= 10223 590
imp 7229 4388
imp 7260 4395
imp 10969 89
imp 10970 89
imp 2963 10971
imp 10972 89
imp 10973 89
imp 7236 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 7234 10988
imp 10989 89
imp 10968 10990
imp 10991 89
= 3012 913
imp 10993 89
all 10994
imp 10995 89
imp 10996 1112
= 2929 794
imp 10998 89
all 10999
imp 11000 89
= 9564 1166
imp 9589 1200
imp 11003 89
imp 11004 89
imp 3058 11005
imp 11006 89
imp 11007 89
imp 11002 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 11001 11022
imp 11023 89
imp 10997 11024
imp 11025 89
= 10225 761
* 9551 127
= 11028 112
imp 4346 11029
imp 9495 11030
imp 8384 11031
imp 11027 11032
imp 11026 11033
= 3108 1053
imp 11035 89
all 11036
imp 11037 89
imp 11038 8386
= 3012 904
imp 11040 89
all 11041
imp 11042 89
= 9690 1129
imp 9750 8393
imp 11045 89
imp 11046 89
imp 3154 11047
imp 11048 89
imp 11049 89
imp 11044 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11043 11064
imp 11065 89
imp 11039 11066
imp 11067 89
+ 913 590
= 11069 794
= 1549 127
imp 4373 11071
imp 6533 11072
imp 8474 11073
imp 11070 11074
imp 11068 11075
all 11076
= 5111 1521
imp 11078 89
all 11079
imp 11080 89
imp 11081 8418
= 3108 1045
imp 11083 89
all 11084
imp 11085 89
= 9824 1158
imp 9884 8425
imp 11088 89
imp 11089 89
imp 5145 11090
imp 11091 89
imp 11092 89
imp 11087 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11086 11107
imp 11108 89
imp 11082 11109
imp 11110 89
+ 1053 761
= 11112 904
imp 10444 2425
imp 7161 11114
imp 1157 11115
imp 11113 11116
imp 11111 11117
all 11118
all 11119
= 5186 1486
imp 11121 89
all 11122
imp 11123 89
imp 11124 8482
= 5111 1166
imp 11126 89
all 11127
imp 11128 89
= 9933 1121
imp 9993 8489
imp 11131 89
imp 11132 89
imp 5232 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11129 11150
imp 11151 89
imp 11125 11152
imp 11153 89
imp 1009 4391
imp 7260 11155
imp 2963 11156
imp 7236 11157
imp 11154 11158
all 11159
all 11160
all 11161
= 8596 1167
imp 11163 89
all 11164
imp 11165 89
imp 11166 1112
= 5186 1129
imp 11168 89
all 11169
imp 11170 89
= 10042 2830
imp 8645 10105
imp 11173 89
imp 11174 89
imp 11172 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11171 11189
imp 11190 89
imp 11167 11191
imp 11192 89
imp 9589 1453
imp 3058 11194
imp 11002 11195
imp 11193 11196
all 11197
all 11198
all 11199
all 11200
spec 10938 844 10939
spec 11201 112 11202
spec 11162 435 11203
spec 11120 17 11204
spec 11077 983 11205
spec 11034 1 11206
mp 10992 11207 2789
mp 10967 11208 2789
mp 1806 11209 2789
mp 9468 11210 10507
mp 8186 11211 2789
refl 10548
law 11213
subst 10966 10548 17 11212 11214
subst 10965 17 10548 11215 10797
subst 10805 17 10545 10962 11216
subst 10558 10561 9413 10802 11217
* 5 112
* 1 11219
* 112 435
* 5 11221
* 1 11222
* 435 583
* 112 11224
* 5 11225
* 1 11226
* 5 10609
* 1 11228
* 5 127
* 1 11230
* 127 435
* 5 11232
* 1 11233
* 127 11224
* 5 11235
* 1 11236
* 127 583
* 5 11238
* 1 11239
+ 11237 11240
+ 11234 11241
+ 11231 11242
+ 11229 11243
+ 11227 11244
+ 11223 11245
+ 11220 11246
= 1 10557
+ 11227 11229
+ 11223 11249
+ 11220 11250
+ 11243 11251
* 17 11224
* 5 11253
* 583 590
* 435 11255
* 17 11256
* 5 11257
* 435 590
* 17 11259
* 5 11260
+ 11258 11261
+ 11254 11262
+ 8279 11263
* 17 127
* 5 11265
* 17 11238
* 5 11267
* 127 11255
* 17 11269
* 5 11270
* 127 590
* 17 11272
* 5 11273
+ 11271 11274
+ 11268 11275
+ 11266 11276
+ 11264 11277
= 11278 1
+ 11229 11242
+ 11227 11280
+ 11223 11281
+ 11220 11282
+ 11231 11283
+ 11274 11263
+ 11271 11285
+ 11268 11286
+ 11266 11287
+ 8279 11288
= 11289 1
+ 11231 11282
+ 11220 11291
+ 8279 11287
+ 11266 11293
+ 11266 1
= 11294 11295
= 11293 1
+ 11231 11281
+ 11223 11298
+ 8279 11286
+ 11268 11300
+ 11268 1
= 11301 11302
= 11300 1
+ 11231 11280
+ 11227 11305
+ 8279 11285
+ 11271 11307
+ 11271 1
= 11308 11309
+ 11274 1
+ 8279 11311
+ 8279 1
+ 11274 11313
= 11312 11314
* 17 10609
+ 11316 8
+ 11316 1
+ 5 11318
= 11317 11319
all 11320
spec 34 11231 2789
spec 11321 11229 11322
spec 11315 11242 11323
refl 11306
law 11325
subst 11310 11305 11244 11324 11326
+ 8279 11309
+ 11271 11313
= 11328 11329
spec 11321 11227 11322
spec 11330 11280 11331
subst 11304 11306 11245 11327 11332
refl 11299
law 11334
subst 11303 11298 11245 11333 11335
+ 8279 11302
+ 11268 11313
= 11337 11338
spec 11321 11223 11322
spec 11339 11281 11340
subst 11297 11299 11246 11336 11341
refl 11292
law 11343
subst 11296 11291 11246 11342 11344
+ 8279 11295
+ 11266 11313
= 11346 11347
spec 11321 11220 11322
spec 11348 11282 11349
subst 11290 11292 11247 11345 11350
+ 11242 11251
+ 11231 11352
+ 11263 11277
+ 8279 11354
= 11355 11313
= 11354 1
+ 11229 11241
+ 11227 11358
+ 11223 11359
+ 11220 11360
+ 11234 11361
+ 11274 11262
+ 11271 11363
+ 11268 11364
+ 11266 11365
+ 11254 11366
= 11367 1
+ 11234 11360
+ 11220 11369
+ 11254 11365
+ 11266 11371
= 11372 11295
= 11371 1
+ 11234 11359
+ 11223 11375
+ 11254 11364
+ 11268 11377
= 11378 11302
= 11377 1
+ 11234 11358
+ 11227 11381
+ 11254 11363
+ 11271 11383
= 11384 11309
+ 11254 11311
+ 11254 1
+ 11274 11387
= 11386 11388
* 112 11255
* 17 11390
+ 11391 8
+ 11391 1
+ 5 11393
= 11392 11394
all 11395
spec 34 11234 2789
spec 11396 11229 11397
spec 11389 11241 11398
refl 11382
law 11400
subst 11385 11381 11280 11399 11401
+ 11254 11309
+ 11271 11387
= 11403 11404
spec 11396 11227 11397
spec 11405 11358 11406
subst 11380 11382 11281 11402 11407
refl 11376
law 11409
subst 11379 11375 11281 11408 11410
+ 11254 11302
+ 11268 11387
= 11412 11413
spec 11396 11223 11397
spec 11414 11359 11415
subst 11374 11376 11282 11411 11416
refl 11370
law 11418
subst 11373 11369 11282 11417 11419
+ 11254 11295
+ 11266 11387
= 11421 11422
spec 11396 11220 11397
spec 11423 11360 11424
subst 11368 11370 11283 11420 11425
+ 11241 11251
+ 11234 11427
+ 11262 11277
+ 11254 11429
= 11430 11387
= 11429 1
+ 11229 11240
+ 11227 11433
+ 11223 11434
+ 11220 11435
+ 11237 11436
+ 11274 11261
+ 11271 11438
+ 11268 11439
+ 11266 11440
+ 11258 11441
= 11442 1
+ 11237 11435
+ 11220 11444
+ 11258 11440
+ 11266 11446
= 11447 11295
= 11446 1
+ 11237 11434
+ 11223 11450
+ 11258 11439
+ 11268 11452
= 11453 11302
= 11452 1
+ 11237 11433
+ 11227 11456
+ 11258 11438
+ 11271 11458
= 11459 11309
+ 11258 11311
+ 11258 1
+ 11274 11462
= 11461 11463
* 590 761
* 583 11465
* 112 11466
* 17 11467
+ 11468 8
+ 11468 1
+ 5 11470
= 11469 11471
all 11472
spec 34 11237 2789
spec 11473 11229 11474
spec 11464 11240 11475
refl 11457
law 11477
subst 11460 11456 11358 11476 11478
+ 11258 11309
+ 11271 11462
= 11480 11481
spec 11473 11227 11474
spec 11482 11433 11483
subst 11455 11457 11359 11479 11484
refl 11451
law 11486
subst 11454 11450 11359 11485 11487
+ 11258 11302
+ 11268 11462
= 11489 11490
spec 11473 11223 11474
spec 11491 11434 11492
subst 11449 11451 11360 11488 11493
refl 11445
law 11495
subst 11448 11444 11360 11494 11496
+ 11258 11295
+ 11266 11462
= 11498 11499
spec 11473 11220 11474
spec 11500 11435 11501
subst 11443 11445 11361 11497 11502
+ 11240 11251
+ 11237 11504
+ 11261 11277
+ 11258 11506
= 11507 11462
= 11506 1
+ 11240 11250
+ 11220 11510
+ 11261 11276
+ 11266 11512
= 11513 11295
= 11512 1
+ 11240 11249
+ 11223 11516
+ 11261 11275
+ 11268 11518
= 11519 11302
= 11518 1
+ 11240 11229
+ 11227 11522
+ 11261 11274
+ 11271 11524
= 11525 11309
+ 11261 1
+ 1 11261
= 11527 11528
spec 15 11240 2789
spec 11529 11229 11530
refl 11523
law 11532
subst 11526 11522 11433 11531 11533
+ 11261 11309
+ 11271 11527
= 11535 11536
* 583 761
* 112 11538
* 17 11539
+ 11540 8
+ 11540 1
+ 5 11542
= 11541 11543
all 11544
spec 34 11240 2789
spec 11545 11227 11546
spec 11537 11229 11547
subst 11521 11523 11434 11534 11548
refl 11517
law 11550
subst 11520 11516 11434 11549 11551
+ 11261 11302
+ 11268 11527
= 11553 11554
spec 11545 11223 11546
spec 11555 11249 11556
subst 11515 11517 11435 11552 11557
refl 11511
law 11559
subst 11514 11510 11435 11558 11560
+ 11261 11295
+ 11266 11527
= 11562 11563
spec 11545 11220 11546
spec 11564 11250 11565
subst 11509 11511 11436 11561 11566
refl 11505
law 11568
subst 11508 11504 11436 11567 11569
+ 11262 1
+ 11258 11527
= 11571 11572
+ 11468 5
+ 11574 1
= 11575 11469
all 11576
spec 23 11237 2789
spec 11577 11240 11578
spec 11573 11251 11579
subst 11432 11505 11437 11570 11580
subst 11432 11437 11361 11503 11581
refl 11428
law 11583
subst 11431 11427 11361 11582 11584
+ 11263 1
+ 11254 11571
= 11586 11587
+ 11391 5
+ 11589 1
= 11590 11392
all 11591
spec 23 11234 2789
spec 11592 11241 11593
spec 11588 11251 11594
subst 11357 11428 11362 11585 11595
subst 11357 11362 11283 11426 11596
refl 11353
law 11598
subst 11356 11352 11283 11597 11599
+ 11264 1
+ 8279 11586
= 11601 11602
+ 11316 5
+ 11604 1
= 11605 11317
all 11606
spec 23 11231 2789
spec 11607 11242 11608
spec 11603 11251 11609
subst 11279 11353 11284 11600 11610
subst 11279 11284 11247 11351 11611
+ 11243 10549
+ 11264 10556
= 11614 11601
= 10556 1
+ 11220 11229
* 3522 11617
+ 11266 11274
* 10245 11619
= 11620 1
+ 11223 11227
+ 11617 11622
+ 11268 11271
+ 11619 11624
= 11625 1
+ 11229 11622
+ 11220 11627
+ 11274 11624
+ 11266 11629
= 11630 11295
= 11629 1
+ 11229 11227
+ 11223 11633
+ 11274 11271
+ 11268 11635
= 11636 11302
+ 1 11274
= 11311 11638
spec 15 11229 2789
spec 11639 11227 11640
refl 11634
law 11642
subst 11637 11633 11249 11641 11643
+ 11274 11302
+ 11268 11311
= 11645 11646
* 435 761
* 112 11648
* 17 11649
+ 11650 8
+ 11650 1
+ 5 11652
= 11651 11653
all 11654
spec 34 11229 2789
spec 11655 11223 11656
spec 11647 11227 11657
subst 11632 11634 11250 11644 11658
refl 11628
law 11660
subst 11631 11627 11250 11659 11661
+ 11619 1
+ 11266 11311
= 11663 11664
* 17 11221
+ 11666 5
+ 11667 1
+ 11666 8
= 11668 11669
all 11670
spec 23 11220 2789
spec 11671 11229 11672
spec 11665 11622 11673
subst 11626 11628 11251 11662 11674
* 51 11617
* 435 11617
+ 11676 11677
* 51 11619
* 583 11619
+ 11679 11680
= 11681 1
+ 11617 11677
+ 11619 11680
= 11684 11663
= 11680 1
* 435 11220
* 435 11229
+ 11687 11688
* 583 11266
* 583 11274
+ 11690 11691
= 11692 1
+ 11223 11688
+ 11268 11691
= 11695 11302
= 11691 1
* 435 11228
* 1 11698
* 583 11273
* 5 11700
= 11701 59
= 11700 1
* 435 10609
* 5 11704
* 583 11272
* 17 11706
= 11707 70
= 11706 1
* 11221 583
* 11238 1
* 127 8267
= 11711 11712
* 8313 1
* 435 59
= 11714 11715
all 11716
spec 86 112 2789
spec 11717 435 11718
spec 11713 583 11719
* 435 112
* 11721 583
* 583 127
* 11723 590
= 11724 9080
spec 8294 112 8295
refl 11722
law 11727
subst 11725 11721 11221 11726 11728
= 1 11724
* 11723 1
* 583 4385
= 11731 11732
spec 8331 112 8332
spec 11733 583 11734
subst 11730 11722 11704 11735 11728
subst 11709 11722 11710 11729 11736
subst 11709 11710 11225 11720 11737
refl 11705
law 11739
subst 11708 11704 11225 11738 11740
* 8300 10609
spec 8305 10609 8311
* 8313 10609
* 8315 11272
* 1 11272
= 11745 11746
refl 11744
law 11748
subst 11747 8313 8300 8319 11749
= 1 11745
spec 8326 10609 8333
subst 11751 11744 11698 11752 11749
subst 11703 11744 11742 11750 11753
subst 11703 11742 11705 11743 11754
subst 11703 11705 11226 11741 11755
refl 11699
law 11757
subst 11702 11698 11226 11756 11758
* 1 435
* 11760 11228
* 9100 1
* 5 8267
= 11762 11763
spec 86 1 2789
spec 85 435 11765
spec 11764 11228 11766
* 435 1
* 11768 11228
* 9108 11273
* 1 11273
= 11770 11771
spec 8294 1 8295
refl 11769
law 11774
subst 11772 11768 11760 11773 11775
= 1 11770
* 9108 1
* 583 59
= 11778 11779
spec 8331 1 8332
spec 11780 11228 11781
subst 11777 11769 11688 11782 11775
subst 11697 11769 11761 11776 11783
subst 11697 11761 11699 11767 11784
subst 11697 11699 11227 11759 11785
refl 11694
law 11787
subst 11696 11688 11227 11786 11788
+ 1 11691
= 11692 11790
= 11690 1
* 435 11219
* 1 11793
* 583 11265
* 5 11795
= 11796 59
= 11795 1
* 5 11721
* 17 11723
= 11800 70
refl 11799
law 11802
subst 11801 11721 11221 11726 11803
* 8300 112
spec 8305 112 8311
* 8313 112
* 8315 127
* 1 127
= 11808 11809
refl 11807
law 11811
subst 11810 8313 8300 8319 11812
= 1 11808
spec 8326 112 8333
subst 11814 11807 11793 11815 11812
subst 11798 11807 11805 11813 11816
subst 11798 11805 11799 11806 11817
subst 11798 11799 11222 11804 11818
refl 11794
law 11820
subst 11797 11793 11222 11819 11821
* 11760 11219
spec 11764 11219 11766
* 11768 11219
* 9108 11265
* 1 11265
= 11826 11827
refl 11825
law 11829
subst 11828 11768 11760 11773 11830
= 1 11826
spec 11780 11219 11781
subst 11832 11825 11687 11833 11830
subst 11792 11825 11823 11831 11834
subst 11792 11823 11794 11824 11835
subst 11792 11794 11223 11822 11836
refl 11689
law 11838
subst 11791 11687 11223 11837 11839
subst 11693 11694 11622 11789 11840
* 583 11295
+ 11690 8267
= 11842 11843
* 590 8
+ 8327 8266
= 11845 11846
all 11847
spec 74 435 2789
spec 11848 11220 11849
spec 11844 11229 11850
subst 11686 11689 11622 11841 11851
refl 11683
law 11853
subst 11685 11677 11622 11852 11854
+ 1 11680
= 11681 11856
= 11679 1
* 51 11220
* 51 11229
+ 11859 11860
* 51 11266
* 51 11274
+ 11862 11863
= 11864 1
+ 11220 11860
+ 11266 11863
= 11867 11295
spec 56 11229 2789
refl 11866
law 11870
subst 11868 11860 11229 11869 11871
+ 1 11863
= 11864 11873
spec 56 11220 2789
refl 11861
law 11876
subst 11874 11859 11220 11875 11877
subst 11865 11866 11617 11872 11878
* 51 11295
+ 11862 55
= 11880 11881
* 51 8
+ 233 55
= 11883 11884
all 11885
spec 74 51 2789
spec 11886 11220 11887
spec 11882 11229 11888
subst 11858 11861 11617 11879 11889
refl 11678
law 11891
subst 11857 11676 11617 11890 11892
subst 11682 11683 11623 11855 11893
spec 10753 11617 10754
subst 11621 11678 11623 11894 11895
subst 11621 11623 11251 11675 11896
* 3522 10548
* 10245 10555
= 11899 10751
= 10555 1
* 1 9100
+ 64 11902
* 11903 112
* 5 9102
+ 8283 11905
* 11906 127
= 11907 1
* 64 112
* 11902 112
+ 11909 11910
* 8283 127
* 11905 127
+ 11912 11913
= 11914 1
+ 11220 11910
+ 11266 11913
= 11917 11295
= 11913 1
* 9100 112
* 1 11920
* 9102 127
* 5 11922
= 11923 59
= 11922 1
* 5 8290
* 590 127
* 17 11927
= 11928 70
spec 9094 112 9095
refl 11926
law 11931
subst 11929 8290 10609 11930 11932
spec 9105 112 9106
subst 11925 11926 11228 11933 11934
refl 11921
law 11936
subst 11924 11920 11228 11935 11937
* 11905 1
* 5 9103
= 11939 11940
spec 85 9100 11765
spec 11941 112 11942
subst 11919 11921 11229 11938 11943
refl 11916
law 11945
subst 11918 11910 11229 11944 11946
+ 1 11913
= 11914 11948
* 8283 1
* 5 70
= 11950 11951
spec 85 5 11765
spec 11952 112 11953
refl 11911
law 11955
subst 11949 11909 11220 11954 11956
subst 11915 11916 11617 11947 11957
* 11906 1
+ 11950 11939
= 11959 11960
+ 8285 5
* 11962 1
+ 8349 59
= 11963 11964
all 11965
spec 80 64 2789
spec 11966 11902 11967
spec 11961 112 11968
subst 11908 11911 11617 11958 11969
= 10555 11809
= 10554 1
+ 5 9100
* 11973 1
+ 17 9102
* 11975 5
= 11976 1
+ 59 11762
* 9102 5
+ 69 11979
= 11980 1
+ 64 11762
+ 8283 11979
+ 8283 1
= 11983 11984
= 11979 1
* 5 8293
* 5 590
* 17 11988
= 11989 1
* 64 583
spec 11952 583 11953
* 69 590
= 11993 9080
* 1 17
= 70 11995
spec 66 5 2789
spec 11996 1 11997
refl 2424
law 11999
subst 11994 59 64 11998 12000
= 1 11993
spec 8309 1 8310
spec 84 583 12003
subst 12002 2424 11987 12004 12000
subst 11990 2424 11991 12001 12005
subst 11990 11991 11902 11992 12006
* 17 8327
= 12008 70
spec 9094 1 9095
refl 11763
law 12011
subst 12009 8267 8293 12010 12012
spec 9105 1 9106
subst 11986 11763 11987 12013 12014
subst 11986 11987 11902 12007 12015
refl 11982
law 12017
subst 11985 11762 11902 12016 12018
+ 1 11979
= 11980 12020
refl 11978
law 12022
subst 12021 59 64 11998 12023
subst 11981 11982 11903 12019 12024
* 11975 1
+ 70 9103
= 12026 12027
* 135 1
+ 324 59
= 12029 12030
all 12031
spec 80 5 2789
spec 12032 9100 12033
spec 12028 1 12034
subst 11977 11978 11903 12025 12035
= 10554 64
= 9413 1
* 10245 5
* 10314 17
= 12040 1
+ 233 9108
+ 10585 9110
= 12043 1
+ 5 9108
+ 17 9110
= 12046 25
refl 12045
law 12048
subst 12047 9108 9100 9113 12049
+ 1 9110
= 12043 12051
spec 56 5 2789
refl 12042
law 12054
subst 12052 233 5 12053 12055
subst 12044 12045 11973 12050 12056
spec 10787 5 10788
subst 12041 12042 11973 12057 12058
= 9413 11995
refl 983
law 12061
subst 12060 844 10245 10351 12062
subst 12038 12039 11973 12059 12063
refl 10547
law 12065
subst 12037 983 11973 12064 12066
subst 11972 11974 11903 12036 12067
subst 11971 10547 11903 12068 11214
subst 11901 11904 11617 11970 12069
refl 11898
law 12071
subst 11900 10548 11617 12070 12072
* 1 10555
= 10556 12074
refl 10549
law 12076
subst 12075 634 3522 10407 12077
subst 11616 11898 11618 12073 12078
subst 11616 11618 11251 11897 12079
refl 11613
law 12081
subst 11615 10549 11251 12080 12082
+ 1 10556
= 10557 12084
= 10553 1
+ 11231 11234
* 10245 12087
+ 8279 11254
* 10314 12089
= 12090 1
+ 12087 11241
+ 12089 1
+ 8279 11387
= 12093 12094
spec 11607 11234 11608
spec 12095 11241 12096
* 51 12087
* 583 12087
+ 12098 12099
* 51 12089
* 590 12089
+ 12101 12102
= 12103 1
+ 12087 12099
+ 12089 12102
= 12106 12093
= 12102 1
+ 11240 11237
spec 11529 11237 11530
* 583 11231
* 583 11234
+ 12111 12112
* 590 8279
* 590 11254
+ 12114 12115
= 12116 1
+ 11240 12112
+ 11261 12115
= 12119 11527
= 12115 1
* 583 11233
* 1 12122
* 590 11253
* 5 12124
= 12125 59
= 12124 1
* 583 11232
* 5 12128
* 590 11224
* 17 12130
= 12131 70
= 12130 1
* 583 435
* 127 12134
* 590 583
* 435 12136
= 12137 11768
spec 9094 435 9095
refl 12135
law 12140
subst 12138 12134 11224 12139 12141
* 11238 435
* 11259 1
* 435 8266
= 12144 12145
all 11780
spec 86 127 2789
spec 12147 583 12148
spec 12146 435 12149
* 11723 435
* 590 435
* 12152 583
= 12153 8293
spec 9094 127 9095
refl 12151
law 12156
subst 12154 11723 11238 12155 12157
= 1 12153
* 12152 1
* 590 11768
= 12160 12161
spec 9125 127 9126
spec 12162 435 12163
subst 12159 12151 12128 12164 12157
subst 12133 12151 12143 12158 12165
subst 12133 12143 12135 12150 12166
subst 12133 12135 11235 12142 12167
refl 12129
law 12169
subst 12132 12128 11235 12168 12170
* 9100 11232
spec 9105 11232 9106
* 9108 11232
* 9110 11224
* 1 11224
= 12175 12176
refl 12174
law 12178
subst 12177 9108 9100 9113 12179
= 1 12175
spec 9120 11232 9127
subst 12181 12174 12122 12182 12179
subst 12127 12174 12172 12180 12183
subst 12127 12172 12129 12173 12184
subst 12127 12129 11236 12171 12185
refl 12123
law 12187
subst 12126 12122 11236 12186 12188
* 8293 11233
* 11988 1
* 5 8266
= 12191 12192
spec 85 583 11765
spec 12193 11233 12194
* 8267 11233
* 8327 11253
* 1 11253
= 12197 12198
refl 12196
law 12200
subst 12199 8267 8293 12010 12201
= 1 12197
spec 9125 1 9126
spec 8330 11233 12204
subst 12203 12196 12112 12205 12201
subst 12121 12196 12190 12202 12206
subst 12121 12190 12123 12195 12207
subst 12121 12123 11237 12189 12208
refl 12118
law 12210
subst 12120 12112 11237 12209 12211
+ 1 12115
= 12116 12213
= 12114 1
* 583 11230
* 1 12216
* 590 8278
* 5 12218
= 12219 59
= 12218 1
* 5 11723
* 17 12152
= 12223 70
refl 12222
law 12225
subst 12224 11723 11238 12155 12226
* 9100 127
spec 9105 127 9106
* 9108 127
* 9110 435
= 12231 11760
refl 12230
law 12233
subst 12232 9108 9100 9113 12234
= 1 12231
spec 9120 127 9127
subst 12236 12230 12216 12237 12234
subst 12221 12230 12228 12235 12238
subst 12221 12228 12222 12229 12239
subst 12221 12222 11239 12227 12240
refl 12217
law 12242
subst 12220 12216 11239 12241 12243
* 8293 11230
spec 12193 11230 12194
* 8267 11230
* 8327 8278
* 1 8278
= 12248 12249
refl 12247
law 12251
subst 12250 8267 8293 12010 12252
= 1 12248
spec 8330 11230 12204
subst 12254 12247 12111 12255 12252
subst 12215 12247 12245 12253 12256
subst 12215 12245 12217 12246 12257
subst 12215 12217 11240 12244 12258
refl 12113
law 12260
subst 12214 12111 11240 12259 12261
subst 12117 12118 12109 12212 12262
* 590 11313
+ 12114 8266
= 12264 12265
* 761 8
* 761 1
+ 9121 12268
= 12267 12269
all 12270
spec 74 583 2789
spec 12271 11231 12272
spec 12266 11234 12273
subst 12108 12113 12109 12263 12274
subst 12108 12109 11241 12110 12275
refl 12105
law 12277
subst 12107 12099 11241 12276 12278
+ 1 12102
= 12103 12280
= 12101 1
* 51 11231
* 51 11234
+ 12283 12284
* 51 8279
* 51 11254
+ 12286 12287
= 12288 1
+ 11231 12284
+ 8279 12287
= 12291 11313
spec 56 11234 2789
refl 12290
law 12294
subst 12292 12284 11234 12293 12295
+ 1 12287
= 12288 12297
spec 56 11231 2789
refl 12285
law 12300
subst 12298 12283 11231 12299 12301
subst 12289 12290 12087 12296 12302
* 51 11313
+ 12286 55
= 12304 12305
spec 11886 11231 11887
spec 12306 11234 12307
subst 12282 12285 12087 12303 12308
refl 12100
law 12310
subst 12281 12098 12087 12309 12311
subst 12104 12105 12092 12279 12312
spec 10787 12087 10788
subst 12091 12100 12092 12313 12314
subst 12091 12092 11243 12097 12315
* 10245 10545
* 10314 10552
= 12318 10785
= 10552 1
* 1 8300
+ 64 12321
* 12322 127
+ 8283 9076
* 12324 435
= 12325 1
* 64 127
* 12321 127
+ 12327 12328
* 9076 435
+ 8348 12330
= 12331 1
+ 11231 12328
+ 8279 12330
= 12334 11313
= 12330 1
* 8300 127
* 1 12337
* 8302 435
* 5 12339
= 12340 59
= 12339 1
* 435 127
* 5 12343
* 17 12134
= 12345 70
spec 8294 127 8295
refl 12344
law 12348
subst 12346 12343 11232 12347 12349
spec 8305 127 8311
subst 12342 12344 11233 12350 12351
refl 12338
law 12353
subst 12341 12337 11233 12352 12354
* 9076 1
* 5 8303
= 12356 12357
spec 85 8300 11765
spec 12358 127 12359
subst 12336 12338 11234 12355 12360
refl 12333
law 12362
subst 12335 12328 11234 12361 12363
+ 1 12330
= 12331 12365
spec 11952 127 11953
refl 12329
law 12368
subst 12366 12327 11231 12367 12369
subst 12332 12333 12087 12364 12370
* 12324 1
+ 11950 12356
= 12372 12373
spec 11966 12321 11967
spec 12374 127 12375
subst 12326 12329 12087 12371 12376
= 10552 11760
= 10551 1
+ 1 11760
* 5 12380
* 17 11973
= 12382 1
* 5 11760
+ 59 12384
* 17 9100
+ 69 12386
= 12387 1
+ 64 12384
+ 8283 12386
= 12390 11984
= 12386 1
* 64 435
spec 11952 435 11953
= 8271 8293
refl 1549
law 12396
subst 12395 59 64 11998 12397
= 1 8271
spec 84 435 12003
subst 12399 1549 12384 12400 12397
subst 12392 1549 12393 12398 12401
subst 12392 12393 12321 12394 12402
refl 12389
law 12404
subst 12391 12384 12321 12403 12405
+ 1 12386
= 12387 12407
refl 12385
law 12409
subst 12408 59 64 11998 12410
subst 12388 12389 12322 12406 12411
* 112 8
+ 148 324
= 12413 12414
all 12415
spec 74 5 2789
spec 12416 1 12417
spec 72 11760 12418
subst 12383 12385 12322 12412 12419
= 10551 70
= 983 1
* 3522 1
= 12039 1
+ 55 11768
= 12042 1
+ 1 11768
= 12045 8
refl 12427
law 12429
subst 12428 11768 11760 11773 12430
+ 1 9108
= 12042 12432
spec 56 1 2789
refl 12425
law 12435
subst 12433 55 1 12434 12436
subst 12426 12427 12380 12431 12437
spec 10753 1 10754
subst 12424 12425 12380 12438 12439
= 983 64
refl 9410
law 12442
subst 12441 634 3522 10407 12443
subst 12422 12423 12380 12440 12444
refl 10544
law 12446
subst 12421 9410 12380 12445 12447
subst 12379 12381 12322 12420 12448
subst 12378 10544 12322 12449 10961
subst 12320 12323 12087 12377 12450
refl 12317
law 12452
subst 12319 10545 12087 12451 12453
* 1 10552
= 10553 12455
refl 10546
law 12457
subst 12456 844 10245 10351 12458
subst 12086 12317 12088 12454 12459
subst 12086 12088 11243 12316 12460
refl 10550
law 12462
subst 12085 10546 11243 12461 12463
subst 10558 11613 11252 12083 12464
subst 10558 11252 11247 11612 12465
subst 11248 10550 11247 12466 12463
* 5 11224
* 1 12468
+ 12469 11902
+ 12321 12470
+ 64 12471
* 12472 3206
* 17 11255
* 5 12474
+ 12475 11905
+ 9076 12476
+ 8283 12477
* 12478 3235
= 12479 1
+ 11220 11231
+ 12481 11282
+ 11266 8279
+ 12483 11287
= 12484 1
+ 12483 1
= 12486 11347
spec 11671 11231 11672
spec 12487 11282 12488
subst 12485 11292 11247 11345 12489
* 64 3206
* 12471 3206
+ 12491 12492
* 8283 3235
* 12477 3235
+ 12494 12495
= 12496 1
+ 12481 12492
+ 12483 12495
= 12499 12486
= 12495 1
+ 11223 11234
+ 12502 11359
+ 11268 11254
+ 12504 11364
= 12505 1
+ 12504 1
= 12507 11413
* 112 11259
* 17 12509
+ 12510 5
+ 12511 1
+ 12510 8
= 12512 12513
all 12514
spec 23 11223 2789
spec 12515 11234 12516
spec 12508 11359 12517
subst 12506 11376 11282 11411 12518
* 12321 3206
* 12470 3206
+ 12520 12521
* 9076 3235
* 12476 3235
+ 12523 12524
= 12525 1
+ 12502 12521
+ 12504 12524
= 12528 12507
= 12524 1
+ 11227 11237
+ 12531 11433
+ 11271 11258
+ 12533 11438
= 12534 1
+ 12533 1
= 12536 11481
* 435 11465
* 112 12538
* 17 12539
+ 12540 5
+ 12541 1
+ 12540 8
= 12542 12543
all 12544
spec 23 11227 2789
spec 12545 11237 12546
spec 12537 11433 12547
subst 12535 11457 11359 11479 12548
* 12469 3206
* 11902 3206
+ 12550 12551
* 12475 3235
* 11905 3235
+ 12553 12554
= 12555 1
+ 12531 12551
+ 12533 12554
= 12558 12536
= 12554 1
* 11902 127
+ 11910 12561
* 11905 435
+ 11913 12563
= 12564 1
+ 11229 12561
+ 11274 12563
= 12567 11311
= 12563 1
* 1 12228
* 9102 435
* 5 12571
= 12572 59
= 12571 1
subst 12574 12222 11239 12227 12229
refl 12570
law 12576
subst 12573 12228 11239 12575 12577
spec 11941 127 11942
subst 12569 12570 11240 12578 12579
refl 12566
law 12581
subst 12568 12561 11240 12580 12582
+ 1 12563
= 12564 12584
refl 12562
law 12586
subst 12585 11910 11229 11944 12587
subst 12565 12566 11433 12583 12588
* 11905 128
+ 11913 11939
= 12590 12591
* 112 761
* 17 12593
* 12594 8
* 12594 5
* 12594 1
+ 12596 12597
= 12595 12598
all 12599
spec 74 11902 2789
spec 12600 112 12601
spec 12592 127 12602
subst 12560 12562 11433 12589 12603
refl 12557
law 12605
subst 12559 12551 11433 12604 12606
+ 1 12554
= 12555 12608
= 12553 1
* 12469 112
* 12469 127
+ 12611 12612
* 12475 127
* 12475 435
+ 12614 12615
= 12616 1
+ 11227 12612
+ 11271 12615
= 12619 11309
= 12615 1
* 12468 127
* 1 12622
* 12474 435
* 5 12624
= 12625 59
= 12624 1
* 11224 127
* 5 12628
* 11255 435
* 17 12630
= 12631 70
= 12630 1
* 435 11238
* 583 11259
= 12635 1
* 11232 583
* 11224 1
* 435 8267
= 12638 12639
spec 12147 435 12148
spec 12640 583 12641
* 12343 583
* 12134 590
= 12644 9080
refl 12643
law 12646
subst 12645 12343 11232 12347 12647
= 1 12644
* 12134 1
* 583 11768
= 12650 12651
spec 8331 127 8332
spec 12652 583 12653
subst 12649 12643 12634 12654 12647
subst 12636 12643 12637 12648 12655
subst 12636 12637 11235 12642 12656
* 435 11723
* 583 12152
= 12659 8267
refl 12658
law 12661
subst 12660 11723 11238 12155 12662
* 11255 1
* 583 8266
= 12664 12665
spec 8331 583 8332
spec 12666 127 12667
subst 12633 12658 12634 12663 12668
subst 12633 12634 11235 12657 12669
refl 12629
law 12671
subst 12632 12628 11235 12670 12672
* 12474 1
* 17 12664
= 12674 12675
spec 8309 11224 8310
spec 12676 127 12677
subst 12627 12629 11236 12673 12678
refl 12623
law 12680
subst 12626 12622 11236 12679 12681
* 12475 1
* 5 12674
= 12683 12684
spec 85 12468 11765
spec 12685 127 12686
subst 12621 12623 11237 12682 12687
refl 12618
law 12689
subst 12620 12612 11237 12688 12690
+ 1 12615
= 12616 12692
= 12614 1
* 12468 112
* 1 12695
* 12474 127
* 5 12697
= 12698 59
= 12697 1
* 11224 112
* 5 12701
* 11255 127
* 17 12703
= 12704 70
= 12703 1
* 435 8290
* 583 11927
= 12708 8267
refl 12707
law 12710
subst 12709 8290 10609 11930 12711
spec 12666 112 12667
subst 12706 12707 11704 12712 12713
subst 12706 11704 11225 11738 12714
refl 12702
law 12716
subst 12705 12701 11225 12715 12717
spec 12676 112 12677
subst 12700 12702 11226 12718 12719
refl 12696
law 12721
subst 12699 12695 11226 12720 12722
spec 12685 112 12686
subst 12694 12696 11227 12723 12724
refl 12613
law 12726
subst 12693 12611 11227 12725 12727
subst 12617 12618 12531 12691 12728
* 12475 128
+ 12614 12683
= 12730 12731
* 112 11465
* 17 12733
* 12734 8
* 12734 5
* 12734 1
+ 12736 12737
= 12735 12738
all 12739
spec 74 12469 2789
spec 12740 112 12741
spec 12732 127 12742
subst 12610 12613 12531 12729 12743
refl 12552
law 12745
subst 12609 12550 12531 12744 12746
subst 12556 12557 12532 12607 12747
* 12476 1
+ 12683 11939
= 12749 12750
+ 12734 5
* 12752 1
+ 12737 59
= 12753 12754
all 12755
spec 80 12469 2789
spec 12756 11902 12757
spec 12751 3206 12758
subst 12530 12552 12532 12748 12759
subst 12530 12532 11359 12549 12760
refl 12527
law 12762
subst 12529 12521 11359 12761 12763
+ 1 12524
= 12525 12765
= 12523 1
* 12321 112
+ 12768 12328
* 9076 127
+ 12770 12330
= 12771 1
+ 11223 12328
+ 11268 12330
= 12774 11302
refl 12773
law 12776
subst 12775 12328 11234 12361 12777
= 12771 12365
= 12770 1
* 1 11805
* 8302 127
* 5 12782
= 12783 59
= 12782 1
subst 12785 11799 11222 11804 11806
refl 12781
law 12787
subst 12784 11805 11222 12786 12788
spec 12358 112 12359
subst 12780 12781 11223 12789 12790
refl 12769
law 12792
subst 12779 12768 11223 12791 12793
subst 12772 12773 12502 12778 12794
* 9076 128
+ 12770 12356
= 12796 12797
* 17 10678
* 12799 8
* 12799 5
* 12799 1
+ 12801 12802
= 12800 12803
all 12804
spec 74 12321 2789
spec 12805 112 12806
spec 12798 127 12807
subst 12767 12769 12502 12795 12808
refl 12522
law 12810
subst 12766 12520 12502 12809 12811
subst 12526 12527 12503 12764 12812
* 12477 1
+ 12356 12749
= 12814 12815
+ 12799 5
* 12817 1
+ 12802 59
= 12818 12819
all 12820
spec 80 12321 2789
spec 12821 12470 12822
spec 12816 3206 12823
subst 12501 12522 12503 12813 12824
subst 12501 12503 11282 12519 12825
refl 12498
law 12827
subst 12500 12492 11282 12826 12828
+ 1 12495
= 12496 12830
= 12494 1
+ 11909 12327
+ 11912 8348
= 12834 1
+ 11220 12327
+ 11266 8348
= 12837 11295
refl 12836
law 12839
subst 12838 12327 11231 12367 12840
+ 1 8348
= 12834 12842
refl 12833
law 12844
subst 12843 11909 11220 11954 12845
subst 12835 12836 12481 12841 12846
* 8283 128
+ 11912 11950
= 12848 12849
* 8285 8
* 8285 5
+ 12852 8349
= 12851 12853
all 12854
spec 74 64 2789
spec 12855 112 12856
spec 12850 127 12857
subst 12832 12833 12481 12847 12858
refl 12493
law 12860
subst 12831 12491 12481 12859 12861
subst 12497 12498 12482 12829 12862
* 12478 1
+ 11950 12814
= 12864 12865
spec 11966 12471 11967
spec 12866 3206 12867
subst 12480 12493 12482 12863 12868
subst 12480 12482 11247 12490 12869
* 12472 902
* 12478 1696
= 12872 12864
spec 3583 112 3584
refl 12871
law 12875
subst 12873 902 3206 12874 12876
* 1 1696
= 10542 12878
= 10541 1
* 11973 12380
* 11975 11973
= 12882 1
+ 12322 12470
+ 12324 1
+ 9076 1
+ 8283 12886
= 12885 12887
+ 11962 1
+ 8285 8
= 12889 12890
all 12891
spec 23 64 2789
spec 12892 12321 12893
spec 12888 12470 12894
* 9100 12380
+ 12381 12896
* 9102 11973
+ 12382 12898
= 12899 1
+ 12322 12896
+ 12324 12898
= 12902 12885
= 12898 1
+ 11902 12469
+ 11905 1
+ 1 11905
= 12906 12907
spec 15 11902 2789
spec 12908 12469 12909
* 9100 11760
+ 11762 12911
* 9102 9100
+ 11979 12913
= 12914 1
+ 11902 12911
+ 11905 12913
= 12917 12906
= 12913 1
* 5 12176
* 5 11255
* 17 12921
= 12922 1
* 64 11224
spec 11952 11224 11953
* 59 11224
* 69 11255
* 1 11255
= 12927 12928
refl 12926
law 12930
subst 12929 59 64 11998 12931
= 1 12927
spec 84 11224 12003
subst 12933 12926 12920 12934 12931
subst 12923 12926 12924 12932 12935
subst 12923 12924 12469 12925 12936
* 583 11760
* 5 12938
* 590 9100
* 17 12940
= 12941 70
= 12940 1
* 1 12134
* 5 12136
= 12945 59
refl 12944
law 12947
subst 12946 12134 11224 12139 12948
* 8293 435
spec 12193 435 12194
* 8267 435
* 8327 583
= 12953 8293
refl 12952
law 12955
subst 12954 8267 8293 12010 12956
= 1 12953
spec 8330 435 12204
subst 12958 12952 12938 12959 12956
subst 12943 12952 12950 12957 12960
subst 12943 12950 12944 12951 12961
subst 12943 12944 12176 12949 12962
refl 12939
law 12964
subst 12942 12938 12176 12963 12965
spec 9105 11760 9106
subst 12919 12939 12920 12966 12967
subst 12919 12920 12469 12937 12968
refl 12916
law 12970
subst 12918 12911 12469 12969 12971
+ 1 12913
= 12914 12973
refl 12912
law 12975
subst 12974 11762 11902 12016 12976
subst 12915 12916 12905 12972 12977
* 9102 8
+ 11979 9103
= 12979 12980
* 12593 8
* 12593 5
* 12593 1
+ 12983 12984
= 12982 12985
all 12986
spec 74 9100 2789
spec 12987 1 12988
spec 12981 11760 12989
subst 12904 12912 12905 12978 12990
subst 12904 12905 12470 12910 12991
refl 12901
law 12993
subst 12903 12896 12470 12992 12994
+ 1 12898
= 12899 12996
refl 12897
law 12998
subst 12997 12381 12322 12420 12999
subst 12900 12901 12884 12995 13000
spec 12028 12380 12034
subst 12883 12897 12884 13001 13002
subst 12883 12884 12472 12895 13003
* 11973 9410
* 11975 983
= 13006 12026
refl 13005
law 13008
subst 13007 9410 12380 12445 13009
* 1 983
= 10541 13011
refl 9411
law 13013
subst 13012 983 11973 12064 13014
subst 12880 13005 12881 13010 13015
subst 12880 12881 12472 13004 13016
refl 9412
law 13018
subst 12879 9411 12472 13017 13019
subst 10543 12871 12473 12877 13020
subst 10543 12473 11247 12870 13021
subst 10543 11247 10550 12467 13022
subst 10543 10550 9413 11218 13023
mp 9414 10540 13024
mp 9409 2789 13025
intro 13026
gen 13027
mp 8188 8189 13028
intro 13029
dne 13030
mp 9378 2789 13031
intro 13032
gen 13033
mp 8188 8189 13034
intro 13035
dne 13036
mp 9346 2789 13037
intro 13038
gen 13039
mp 8188 8189 13040
intro 13041
dne 13042
intro 13043
intro 13044
intro 13045
gen 13046
gen 13047
gen 13048
gen 13049
gen 13050
mp 1734 9321 13051
intro 13052
mp 1221 2789 2789
intro 13054
intro 13055
mp 1223 2789 13056
intro 13057
dne 13058
spec 1116 112 2789
mp 1044 13060 2789
intro 13061
mp 1118 13059 13062
= 8275 112
= 8276 127
* 4296 590
= 13066 435
* 12343 761
= 13068 583
* 12134 794
= 13070 1
= 1 590
= 3012 1132
imp 13073 89
all 13074
imp 13075 89
+ 1137 794
= 17 13077
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
imp 13076 13082
imp 13083 89
imp 13084 89
imp 1128 13085
imp 13086 89
imp 13087 89
imp 247 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
= 3108 2840
imp 13097 89
all 13098
imp 13099 89
+ 2845 904
= 17 13101
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
imp 13100 13106
imp 13107 89
imp 13108 89
imp 2837 13109
imp 13110 89
imp 13111 89
imp 247 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
all 13118
imp 13119 89
= 736 2840
imp 13121 89
all 13122
imp 13123 89
+ 2845 112
= 17 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13124 13130
imp 13131 89
imp 13132 89
imp 2837 13133
imp 13134 89
imp 13135 89
imp 247 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
= 590 1
imp 13144 13145
imp 13120 13146
= 736 3033
imp 13148 89
all 13149
imp 13150 89
+ 3038 112
= 17 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13151 13157
imp 13158 89
imp 13159 89
imp 3030 13160
imp 13161 89
imp 13162 89
imp 247 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 104
imp 3344 13172
all 13173
spec 1451 904 2789
spec 13174 583 13175
spec 13147 17 13176
mp 13096 13177 2789
mp 1157 13178 2789
refl 583
law 13180
subst 13072 583 17 13179 13181
* 11760 794
= 13183 112
= 1 583
= 2929 1169
imp 13186 89
all 13187
imp 13188 89
+ 1174 761
= 17 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
imp 13197 89
imp 1165 13198
imp 13199 89
imp 13200 89
imp 247 13201
imp 13202 89
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
= 736 1132
imp 13210 89
all 13211
imp 13212 89
+ 1137 112
= 17 13214
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13213 13219
imp 13220 89
imp 13221 89
imp 1128 13222
imp 13223 89
imp 13224 89
imp 247 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
= 583 1
imp 13233 13234
imp 13096 13235
imp 13144 104
imp 2865 13237
all 13238
spec 1451 794 2789
spec 13239 435 13240
spec 13236 5 13241
mp 13209 13242 2789
mp 1194 13243 2789
refl 435
law 13245
subst 13185 435 5 13244 13246
* 70 794
= 13248 112
= 1 435
= 1107 1523
imp 13251 89
all 13252
imp 13253 89
+ 1528 590
= 17 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13254 13260
imp 13261 89
imp 13262 89
imp 1520 13263
imp 13264 89
imp 13265 89
imp 247 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
= 2929 1488
imp 13275 89
all 13276
imp 13277 89
+ 1493 761
= 17 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13278 13284
imp 13285 89
imp 13286 89
imp 1485 13287
imp 13288 89
imp 13289 89
imp 247 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 10444 4295
imp 13298 13299
= 736 1169
imp 13301 89
all 13302
imp 13303 89
+ 1174 112
= 17 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13304 13310
imp 13311 89
imp 13312 89
imp 1165 13313
imp 13314 89
imp 13315 89
imp 247 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 104
imp 1194 13325
all 13326
spec 1451 590 2789
spec 13327 127 13328
spec 13300 1 13329
mp 13274 13330 2789
imp 582 286
all 13332
all 13333
* 369 5
s 13335
= 633 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 127
= 17 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
imp 13349 89
imp 13334 13350
imp 13351 89
imp 13352 89
imp 247 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
+ 794 590
= 1119 13362
+ 1 761
= 3527 13364
= 127 761
imp 13365 13366
= 3582 13
= 435 5
imp 13368 13369
all 13370
spec 46 112 2789
spec 13371 590 13372
spec 13367 794 13373
= 3892 1
+ 904 761
= 1 13376
refl 13362
law 13378
subst 13377 13362 904 2789 13379
subst 13375 904 13362 13380 2789
mp 13363 13374 13381
subst 13361 112 590 13382 2789
mp 4373 13331 13383
refl 127
law 13385
subst 13250 127 1 13384 13386
subst 13249 1 127 13387 2789
subst 13184 5 435 13247 13388
subst 13071 17 583 13182 13389
intro 13390
mp 1196 2789 2789
intro 13392
intro 13393
mp 1198 2789 13394
intro 13395
dne 13396
mp 1196 13391 13397
intro 13398
mp 1009 2789 2789
intro 13400
intro 13401
mp 1198 2789 13402
intro 13403
dne 13404
mp 1009 13399 13405
intro 13406
mp 1199 2789 2789
intro 13408
intro 13409
mp 1201 2789 13410
intro 13411
dne 13412
mp 1199 13407 13413
intro 13414
mp 1194 2789 2789
intro 13416
intro 13417
mp 1201 2789 13418
intro 13419
dne 13420
mp 1194 13415 13421
intro 13422
mp 1202 2789 2789
intro 13424
intro 13425
mp 1204 2789 13426
intro 13427
dne 13428
mp 1202 13423 13429
intro 13430
mp 1157 2789 2789
intro 13432
intro 13433
mp 1204 2789 13434
intro 13435
dne 13436
mp 1157 13431 13437
intro 13438
mp 1205 2789 2789
intro 13440
intro 13441
mp 1207 2789 13442
intro 13443
dne 13444
mp 1205 13439 13445
intro 13446
mp 1120 2789 2789
intro 13448
intro 13449
mp 1207 2789 13450
intro 13451
dne 13452
mp 1120 13447 13453
intro 13454
mp 1208 13455 2789
mp 13069 2789 13456
intro 13457
gen 13458
mp 1210 2789 13459
intro 13460
dne 13461
mp 13067 2789 13462
intro 13463
gen 13464
mp 1213 2789 13465
intro 13466
dne 13467
mp 13065 2789 13468
intro 13469
gen 13470
mp 1216 2789 13471
intro 13472
dne 13473
mp 13064 2789 13474
intro 13475
gen 13476
mp 1219 13063 13477
intro 13478
dne 13479
intro 13480
intro 13481
intro 13482
intro 13483
intro 13484
gen 13485
gen 13486
gen 13487
gen 13488
gen 13489
gen 13490
gen 13491
mp 1464 13053 13492
intro 13493
= 633 9230
imp 13495 89
all 13496
imp 13497 89
+ 9235 127
= 17 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13498 13504
imp 13505 89
imp 13506 89
imp 9228 13507
imp 13508 89
imp 13509 89
imp 247 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 9255 104
imp 13518 13519
all 13520
all 13521
imp 1451 13522
all 13523
imp 1351 104
imp 1292 13525
all 13526
all 13527
ind 1451
spec 1353 5 2789
mp 1292 13530 2789
subst 4347 51 1 9216 13531
intro 13532
intro 13533
gen 13534
gen 13535
mp 13528 13529 13536
= 17 374
imp 13538 89
imp 1009 13539
imp 13540 89
imp 13541 89
all 13542
= 169 913
imp 13544 89
all 13545
imp 13546 89
imp 13547 286
all 13548
all 13549
* 6199 5
s 13551
= 736 13552
imp 13553 89
all 13554
imp 13555 89
* 1 13552
+ 13557 112
= 17 13558
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 13556 13563
imp 13564 89
imp 13565 89
imp 13550 13566
imp 13567 89
imp 13568 89
imp 247 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
= 5 642
imp 13578 89
imp 8238 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13577 13584
spec 1422 17 2789
spec 13585 5 13586
mp 13518 13587 2789
= 17 642
imp 13589 89
imp 8238 13590
imp 13591 89
imp 13592 89
all 13593
= 633 13552
imp 13595 89
all 13596
imp 13597 89
+ 13557 127
= 17 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 89
imp 13550 13607
imp 13608 89
imp 13609 89
imp 247 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
= 169 1053
imp 13619 89
all 13620
imp 13621 89
imp 13622 286
all 13623
all 13624
* 6558 5
s 13626
= 736 13627
imp 13628 89
all 13629
imp 13630 89
* 1 13627
+ 13632 112
= 17 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13631 13638
imp 13639 89
imp 13640 89
imp 13625 13641
imp 13642 89
imp 13643 89
imp 247 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
= 5 9410
imp 13653 89
imp 8186 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13652 13659
spec 1422 112 2789
spec 13660 5 13661
mp 13618 13662 2789
= 10560 1
mp 13589 2789 2789
intro 13665
intro 13666
mp 13591 2789 13667
intro 13668
dne 13669
subst 5035 17 642 13670 5311
= 10560 9410
imp 8186 4347
imp 940 13673
imp 4346 104
imp 1830 13675
all 13676
spec 13677 5 2789
spec 13674 1 13678
= 112 639
imp 13680 89
imp 975 13681
intro 3802
intro 13683
mp 13682 2789 13684
intro 13685
dne 13686
mp 975 13679 13687
mp 8238 2789 2789
intro 13689
intro 13690
mp 13591 2789 13691
intro 13692
dne 13693
mp 8238 13688 13694
refl 639
law 13696
subst 13672 5 1 13695 13697
subst 13664 642 17 13671 13698
mp 13680 2789 2789
intro 13700
intro 13701
mp 13682 2789 13702
intro 13703
dne 13704
subst 5034 639 17 13699 13705
mp 5033 2789 13706
intro 13707
gen 13708
mp 13594 13663 13709
intro 13710
dne 13711
mp 37 2789 13712
intro 13713
gen 13714
mp 13543 13588 13715
intro 13716
dne 13717
intro 13718
intro 13719
gen 13720
gen 13721
intro 13722
gen 13723
mp 13524 13537 13724
mp 1452 13494 13725
intro 13726
imp 13543 89
= 112 642
imp 13729 89
imp 8238 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
s 10560
= 7 13736
imp 13737 89
all 13738
imp 13739 89
* 1 13736
+ 13741 5
= 112 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13740 13747
imp 13748 89
imp 13749 89
all 13750
= 435 259
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 257 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
all 13761
spec 406 5 2789
spec 13762 1 13763
spec 404 112 13764
= 127 9410
imp 13766 89
imp 8186 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
spec 13770 1 2789
= 127 240
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 238 13778
imp 13779 89
= 583 259
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 257 13785
imp 13786 89
= 583 278
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 276 13792
imp 13793 89
imp 13787 13794
imp 979 13795
all 13796
all 13797
= 169 984
imp 13799 89
all 13800
imp 13801 89
+ 989 17
= 127 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
imp 13810 89
imp 13798 13811
imp 13812 89
imp 13813 89
imp 13780 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
spec 8236 17 2789
s 10585
= 232 13821
imp 13822 89
all 13823
imp 13824 89
* 1 13821
+ 13826 51
= 112 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13825 13832
imp 13833 89
* 270 127
s 13835
= 269 13836
imp 13837 89
all 13838
imp 13839 89
* 1 13836
+ 13841 267
= 435 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
imp 818 13849
imp 1382 13850
all 13851
all 13852
imp 13853 13750
imp 13854 89
imp 13855 89
imp 13834 13856
imp 13857 89
spec 13817 5 2789
mp 13834 2789 2789
= 7 455
imp 13861 89
all 13862
imp 13863 89
* 1 455
+ 13865 5
= 583 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13864 13871
imp 13872 89
+ 13336 1
* 5798 435
s 13875
= 13874 13876
imp 13877 89
all 13878
imp 13879 89
* 1 13876
+ 13881 13335
= 583 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13880 13887
imp 13888 89
imp 13873 13889
imp 6700 13890
* 270 583
s 13892
= 269 13893
imp 13894 89
all 13895
imp 13896 89
* 1 13893
+ 13898 267
= 590 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 13897 13904
imp 13905 89
imp 599 13906
imp 13622 13907
all 13908
spec 13909 5 2789
spec 13891 1 13910
= 2522 948
imp 13912 89
all 13913
imp 13914 89
= 736 5
imp 13916 89
all 13917
imp 13918 89
imp 2827 13919
imp 3402 13920
imp 108 6912
imp 6040 13922
all 13923
spec 125 6 2789
spec 13924 583 13925
spec 13921 844 13926
mp 1382 13927 2789
spec 102 583 2789
mp 13915 13928 13929
mp 9225 13911 13930
mp 818 13931 2789
intro 13932
intro 13933
gen 13934
gen 13935
mp 13853 2789 13936
mp 13749 13937 2789
intro 13938
mp 13855 13860 13939
intro 13940
mp 13858 13859 13941
intro 13942
mp 13819 13820 13943
intro 13944
mp 8238 2789 13945
+ 1387 1
* 1653 17
s 13948
= 13947 13949
imp 13950 89
all 13951
imp 13952 89
* 1 13949
+ 13954 1386
= 112 13955
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13953 13960
imp 13961 89
= 633 13949
imp 13963 89
all 13964
imp 13965 89
+ 13954 127
= 112 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13966 13972
imp 13973 89
* 6199 112
s 13975
= 912 13976
imp 13977 89
all 13978
imp 13979 89
* 1 13976
+ 13981 435
= 127 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
= 7 13976
imp 13990 89
all 13991
imp 13992 89
+ 13981 5
= 127 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13993 13999
imp 14000 89
imp 14001 5034
imp 13989 14002
* 6558 127
s 14004
= 169 14005
imp 14006 89
all 14007
imp 14008 89
* 1 14005
+ 14010 17
= 435 14011
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 14009 14016
imp 14017 89
= 7 14005
imp 14019 89
all 14020
imp 14021 89
+ 14010 5
= 435 14023
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 14022 14028
imp 14029 89
imp 14030 104
imp 14018 14031
all 14032
= 169 455
imp 14034 89
all 14035
imp 14036 89
+ 13865 17
= 583 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 14037 14043
imp 14044 89
imp 13873 104
imp 14045 14046
all 14047
all 14048
= 590 533
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 531 14054
imp 14055 89
= 590 688
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
imp 687 14061
imp 14062 89
imp 14063 104
imp 14056 14064
all 14065
all 14066
all 14067
spec 701 17 2789
spec 14068 5 14069
spec 14049 632 14070
spec 14033 112 14071
spec 14003 642 14072
mp 13974 14073 2789
= 912 634
imp 14075 89
all 14076
imp 14077 89
= 2298 844
imp 14079 89
all 14080
imp 14081 89
s 10563
= 7 14083
imp 14084 89
all 14085
imp 14086 89
* 1 14083
+ 14088 5
= 127 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14087 14094
imp 14095 89
+ 984 1
= 14097 13976
imp 14098 89
all 14099
imp 14100 89
+ 13981 983
= 127 14102
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 14101 14107
imp 14108 89
imp 14096 14109
imp 14082 14110
imp 9225 13850
all 14112
spec 14113 127 2789
spec 14111 1 14114
spec 92 632 2789
mp 14078 14115 14116
mp 13749 14117 2789
mp 13962 14074 14118
mp 13729 13946 14119
intro 14120
mp 13732 13773 14121
intro 14122
mp 13772 2789 14123
intro 14124
gen 14125
mp 13751 13765 14126
intro 14127
dne 14128
intro 14129
mp 1366 2789 2789
intro 14131
intro 14132
mp 1368 2789 14133
intro 14134
dne 14135
mp 1366 14130 14136
intro 14137
mp 851 2789 2789
intro 14139
intro 14140
mp 1368 2789 14141
intro 14142
dne 14143
mp 851 14138 14144
intro 14145
mp 1369 2789 2789
intro 14147
intro 14148
mp 1371 2789 14149
intro 14150
dne 14151
mp 1369 14146 14152
intro 14153
mp 247 2789 2789
intro 14155
intro 14156
mp 1371 2789 14157
intro 14158
dne 14159
mp 247 14154 14160
intro 14161
mp 1372 14162 2789
mp 13735 2789 14163
intro 14164
gen 14165
mp 1374 2789 14166
intro 14167
dne 14168
mp 13728 2789 14169
intro 14170
gen 14171
mp 1377 2789 14172
intro 14173
dne 14174
intro 14175
gen 14176
gen 14177
mp 1423 13727 14178
intro 14179
= 5 51
= 17 51
= 633 13821
imp 14183 89
all 14184
imp 14185 89
+ 13826 127
= 112 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14186 14192
imp 14193 89
= 7 13821
imp 14195 89
all 14196
imp 14197 89
+ 13826 5
= 112 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14198 14204
imp 14205 89
imp 14206 4610
imp 14194 14207
s 10588
= 169 14209
imp 14210 89
all 14211
imp 14212 89
* 1 14209
+ 14214 17
= 127 14215
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 14213 14220
imp 14221 89
= 7 14209
imp 14223 89
all 14224
imp 14225 89
+ 14214 5
= 127 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14226 14232
imp 14233 89
imp 14234 104
imp 14222 14235
all 14236
= 583 533
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 531 14242
imp 14243 89
= 583 688
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 687 14249
imp 14250 89
imp 14251 104
imp 14244 14252
all 14253
all 14254
all 14255
spec 701 5 2789
spec 14256 1 14257
spec 699 0 14258
spec 14237 17 14259
spec 14208 51 14260
mp 1339 14261 2789
mp 247 14262 2789
intro 14263
mp 1339 2789 2789
intro 14265
intro 14266
mp 1341 2789 14267
intro 14268
dne 14269
mp 1339 14264 14270
intro 14271
mp 289 2789 2789
intro 14273
intro 14274
mp 1341 2789 14275
intro 14276
dne 14277
mp 289 14272 14278
intro 14279
mp 1342 2789 2789
intro 14281
intro 14282
mp 1344 2789 14283
intro 14284
dne 14285
mp 1342 14280 14286
intro 14287
mp 1344 2789 14157
intro 14289
dne 14290
mp 247 14288 14291
intro 14292
mp 1345 14293 2789
mp 14182 2789 14294
intro 14295
gen 14296
mp 1347 2789 14297
intro 14298
dne 14299
mp 14181 2789 14300
intro 14301
gen 14302
mp 1350 2789 14303
intro 14304
dne 14305
intro 14306
gen 14307
mp 1354 14180 14308
intro 14309
imp 204 89
spec 630 1 2789
spec 629 5 14312
mp 14311 14313 2789
mp 186 2789 14314
intro 14315
dne 14316
intro 14317
gen 14318
gen 14319
mp 1327 14310 14320
intro 14321
imp 251 1241
= 2 17
imp 14324 89
all 14325
imp 14326 89
= 1243 435
imp 940 1301
imp 14329 89
imp 14330 89
imp 14328 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14327 14345
imp 14346 89
imp 14323 14347
imp 14348 89
* 55 51
= 14350 1
+ 0 5
= 14352 5
+ 0 17
= 14354 17
= 14350 5
= 736 0
imp 14357 89
all 14358
imp 14359 89
imp 14360 1241
= 2 112
imp 14362 89
all 14363
imp 14364 89
= 1243 583
imp 1080 1301
imp 14367 89
imp 14368 89
imp 14366 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14365 14383
imp 14384 89
imp 14361 14385
imp 14386 89
imp 14356 14387
imp 1412 14388
imp 301 14389
imp 1447 14390
imp 14355 14391
= 1243 112
= 633 0
imp 14394 89
all 14395
imp 14396 89
imp 14397 1241
= 2 127
imp 14399 89
all 14400
imp 14401 89
= 1243 590
imp 1806 1301
imp 14404 89
imp 14405 89
imp 14403 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14402 14420
imp 14421 89
imp 14398 14422
imp 14423 89
imp 1294 14424
imp 1009 14425
imp 1292 14426
imp 5649 14427
imp 14393 14428
all 14429
+ 0 127
= 14431 127
= 912 0
imp 14433 89
all 14434
imp 14435 89
imp 14436 1241
= 2 435
imp 14438 89
all 14439
imp 14440 89
= 1243 761
imp 1513 1301
imp 14443 89
imp 14444 89
imp 14442 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14441 14459
imp 14460 89
imp 14437 14461
imp 14462 89
imp 1294 14463
imp 8238 14464
imp 1292 14465
imp 1268 14466
imp 14432 14467
all 14468
all 14469
= 2298 0
imp 14471 89
all 14472
imp 14473 89
imp 14474 1241
= 2 583
imp 14476 89
all 14477
imp 14478 89
= 1243 794
imp 2332 1301
imp 14481 89
imp 14482 89
imp 14480 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14479 14497
imp 14498 89
imp 14475 14499
imp 14500 89
imp 1294 14501
imp 1009 14502
imp 1292 14503
imp 940 14504
imp 14328 14505
all 14506
all 14507
all 14508
= 1107 0
imp 14510 89
all 14511
imp 14512 89
imp 14513 1112
= 2 590
imp 14515 89
all 14516
imp 14517 89
= 1243 904
imp 1292 1200
imp 14520 89
imp 14521 89
imp 1157 14522
imp 14523 89
imp 14524 89
imp 14519 14525
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14518 14539
imp 14540 89
imp 14514 14541
imp 14542 89
imp 1106 14543
imp 1009 14544
imp 1292 14545
imp 1080 14546
imp 14366 14547
all 14548
all 14549
all 14550
all 14551
spec 8130 0 8131
spec 14552 51 14553
spec 14509 5 14554
spec 14470 1 14555
spec 14430 51 14556
spec 14392 1 14557
spec 3 5 2789
mp 14353 14558 14559
mp 843 14560 2789
mp 301 14561 2789
mp 843 14562 2789
* 233 51
= 14564 1
= 14564 52
refl 14350
law 14567
subst 14566 55 1 12434 14568
subst 14565 52 1 8147 14569
mp 14351 14563 14570
mp 14349 2789 14571
intro 14572
gen 14573
mp 887 5571 14574
intro 14575
dne 14576
gen 14577
mp 1323 14322 14578
intro 14579
spec 181 583 2789
= 2929 5
imp 14582 89
all 14583
imp 14584 89
imp 2526 14585
imp 2933 14586
= 3012 17
imp 14588 89
all 14589
imp 14590 89
= 3012 5
imp 14592 89
all 14593
imp 14594 89
imp 108 14595
imp 14591 14596
all 14597
spec 125 844 2789
spec 14598 435 14599
spec 14587 583 14600
mp 1111 14601 2789
mp 1118 14602 13062
mp 8050 14581 14603
intro 14604
dne 14605
intro 14606
mp 1113 2789 14607
+ 761 583
= 14609 794
imp 4346 4392
imp 14611 89
imp 14612 89
imp 2178 14613
imp 14614 89
imp 14615 89
imp 2332 14616
imp 14617 89
imp 14618 89
imp 14610 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
spec 1218 112 2789
= 2753 761
= 1107 1488
imp 14633 89
all 14634
imp 14635 89
+ 1493 590
= 17 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14636 14642
imp 14643 89
imp 14644 89
imp 1485 14645
imp 14646 89
imp 14647 89
imp 247 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
imp 10842 89
imp 8186 14657
imp 14658 89
imp 14659 89
imp 1548 14660
imp 14661 89
imp 14662 89
imp 14656 14663
imp 14664 89
imp 14665 89
imp 14632 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
spec 14628 17 2789
= 2758 590
= 2298 1523
imp 14677 89
all 14678
imp 14679 89
+ 1528 583
= 17 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
imp 14688 89
imp 1520 14689
imp 14690 89
imp 14691 89
imp 247 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 10834 89
imp 8238 14701
imp 14702 89
imp 14703 89
imp 1080 14704
imp 14705 89
imp 14706 89
imp 14700 14707
imp 14708 89
imp 14709 89
imp 14676 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
spec 14672 5 2789
spec 14713 1 2789
mp 1044 2789 2789
mp 1080 2789 2789
mp 1106 13400 2789
intro 14720
mp 1627 4531 14721
intro 14722
mp 1744 14719 14723
intro 14724
mp 1747 14718 14725
intro 14726
mp 1750 14717 14727
intro 14728
mp 14715 14716 14729
intro 14730
mp 14674 14675 14731
intro 14732
mp 14630 14631 14733
intro 14734
intro 14735
mp 1221 14608 14736
intro 14737
intro 14738
intro 14739
intro 14740
intro 14741
intro 14742
gen 14743
gen 14744
gen 14745
gen 14746
gen 14747
gen 14748
gen 14749
mp 1236 14580 14750
intro 14751
intro 5956
mp 901 2789 14753
spec 181 5 2789
imp 108 13919
imp 1741 14756
spec 13924 1 13925
spec 14757 5 14758
mp 186 14759 2789
mp 204 14760 2789
mp 7895 14755 14761
intro 14762
dne 14763
intro 14764
mp 1036 14754 14765
intro 14766
intro 14767
gen 14768
gen 14769
mp 1042 14752 14770
intro 14771
imp 358 350
spec 206 5 2789
spec 14773 1 14774
mp 200 14775 2789
imp 3608 89
spec 3607 1 2789
intro 2789
mp 890 2789 14779
mp 117 2789 2789
intro 14781
dne 14782
intro 14783
mp 891 14780 14784
intro 14785
mp 894 14778 14786
intro 14787
mp 14777 2789 14788
intro 14789
gen 14790
mp 203 14776 14791
intro 14792
dne 14793
mp 897 2789 14794
intro 14795
+ 1 0
= 14797 5
imp 204 14798
imp 108 900
imp 14800 89
imp 14799 14801
imp 14802 89
spec 895 0 2789
= 7928 1
spec 214 1 2789
spec 213 5 14806
mp 204 14807 2789
mp 108 14808 2789
add0 1
law 14810
subst 14805 1 5 14809 14811
intro 14812
mp 14799 2789 14813
mp 14800 14814 14753
intro 14815
mp 14803 14804 14816
intro 14817
mp 897 2789 14818
intro 14819
mp 200 14796 14820
intro 14821
dne 14822
gen 14823
gen 14824
mp 899 14772 14825
intro 14826
imp 1378 89
all 14828
imp 14829 89
imp 888 14830
all 14831
imp 1351 89
all 14833
imp 14834 89
ind 888
spec 14833 51 2789
mp 301 14837 2789
intro 14838
mp 14835 14836 14839
imp 9255 89
all 14841
imp 14842 89
spec 14841 58 2789
* 634 112
s 14845
+ 14846 1
= 14847 9230
imp 14848 89
all 14849
imp 14850 89
+ 9235 14845
= 17 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 14851 14857
imp 14858 89
imp 14859 89
imp 9228 14860
imp 14861 89
imp 14862 89
imp 247 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 1412 14871
spec 884 5 2789
spec 14872 1 14873
mp 843 14874 2789
mp 882 14844 14875
intro 14876
mp 14843 2789 14877
intro 14878
gen 14879
mp 887 2789 14880
intro 14881
dne 14882
intro 14883
gen 14884
mp 14832 14840 14885
mp 889 14827 14886
intro 14887
* 634 127
s 14889
+ 14890 1
= 14891 9230
imp 14892 89
all 14893
imp 14894 89
+ 9235 14889
= 17 14896
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
imp 14895 14901
imp 14902 89
imp 14903 89
imp 9228 14904
imp 14905 89
imp 14906 89
imp 247 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
* 844 435
s 14916
+ 14917 1
= 14918 13552
imp 14919 89
all 14920
imp 14921 89
+ 13557 14916
= 17 14923
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 14922 14928
imp 14929 89
imp 14930 89
imp 13550 14931
imp 14932 89
imp 14933 89
imp 247 14934
imp 14935 89
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
= 7 452
imp 14943 89
all 14944
imp 14945 89
* 1 452
+ 14947 5
= 583 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 14946 14953
imp 14954 89
imp 14955 266
imp 13547 14956
all 14957
all 14958
imp 14959 89
imp 14930 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 599 266
imp 13622 14968
all 14969
all 14970
imp 14971 89
imp 13640 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
* 369 17
= 794 763
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 760 14986
imp 14987 89
imp 14988 266
imp 754 14989
all 14990
all 14991
imp 14992 89
imp 750 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
all 15001
all 15002
spec 786 5 2789
spec 15003 1 15004
spec 784 369 15005
spec 14980 14981 15006
* 948 583
s 15008
+ 15009 1
= 15010 13627
imp 15011 89
all 15012
imp 15013 89
+ 13632 15008
= 17 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 15014 15020
imp 15021 89
imp 15022 89
imp 13625 15023
imp 15024 89
imp 15025 89
imp 247 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
* 913 590
s 15035
+ 15036 1
= 15037 6810
imp 15038 89
all 15039
imp 15040 89
+ 6815 15035
= 17 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15041 15047
imp 15048 89
imp 15049 89
imp 6808 15050
imp 15051 89
imp 15052 89
imp 247 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
= 112 240
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 238 15066
imp 15067 89
= 435 278
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 276 15073
imp 15074 89
imp 13758 15075
imp 13622 15076
all 15077
all 15078
= 112 15015
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15014 15084
imp 15085 89
imp 15086 89
imp 15079 15087
imp 15088 89
imp 15089 89
imp 15068 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
spec 15059 5 2789
spec 15093 1 2789
= 232 14209
imp 15098 89
all 15099
imp 15100 89
+ 14214 51
= 127 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15101 15107
imp 15108 89
= 302 844
imp 15110 89
all 15111
imp 15112 89
= 302 948
imp 15114 89
all 15115
imp 15116 89
* 51 127
s 15118
= 7 15119
imp 15120 89
all 15121
imp 15122 89
* 1 15119
+ 15124 5
= 435 15125
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15123 15130
imp 15131 89
imp 15132 14206
imp 15117 15133
spec 14958 0 2789
spec 15134 51 15135
spec 306 435 2789
mp 15113 15136 15137
mp 15109 15138 2789
mp 247 2789 15139
= 5 590
imp 15141 89
* 270 435
s 15143
= 269 15144
imp 15145 89
all 15146
imp 15147 89
* 1 15144
+ 15149 267
= 583 15150
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 15148 15155
imp 15156 89
= 6791 913
imp 15158 89
all 15159
imp 15160 89
= 5799 1053
imp 15162 89
all 15163
imp 15164 89
* 5798 583
s 15166
= 7 15167
imp 15168 89
all 15169
imp 15170 89
* 1 15167
+ 15172 5
= 590 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15171 15178
imp 15179 89
* 5798 127
s 15181
= 7 15182
imp 15183 89
all 15184
imp 15185 89
* 1 15182
+ 15187 5
= 435 15188
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
imp 15186 15193
imp 15194 89
imp 15180 15195
imp 15165 15196
imp 770 14955
imp 6805 15198
all 15199
spec 15200 6 2789
spec 15197 58 15201
= 5799 6
imp 15203 89
all 15204
imp 15205 89
imp 13919 15206
spec 175 6 2789
spec 15207 590 15208
mp 979 15209 2789
mp 15161 15202 15210
= 736 794
imp 15212 89
all 15213
imp 15214 89
* 369 583
s 15216
= 7 15217
imp 15218 89
all 15219
imp 15220 89
* 1 15217
+ 15222 5
= 590 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15221 15228
imp 15229 89
= 13874 15167
imp 15231 89
all 15232
imp 15233 89
+ 15172 13335
= 590 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15234 15240
imp 15241 89
imp 15230 15242
imp 15215 15243
* 270 590
s 15245
= 269 15246
imp 15247 89
all 15248
imp 15249 89
* 1 15246
+ 15251 267
= 761 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15250 15257
imp 15258 89
imp 770 15259
imp 908 15260
all 15261
spec 15262 5 2789
spec 15244 1 15263
mp 979 15264 2789
all 15200
imp 1927 804
all 15267
all 15268
= 736 1053
imp 15270 89
all 15271
imp 15272 89
imp 695 15230
imp 15273 15274
imp 15269 15275
* 168 794
s 15277
= 7 15278
imp 15279 89
all 15280
imp 15281 89
* 1 15278
+ 15283 5
= 904 15284
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 15282 15289
imp 15290 89
imp 15291 770
imp 1593 15292
all 15293
all 15294
imp 14955 770
imp 6805 15296
imp 15295 15297
all 15298
* 168 904
s 15300
= 7 15301
imp 15302 89
all 15303
imp 15304 89
* 1 15301
+ 15306 5
= 1045 15307
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 15305 15312
imp 15313 89
imp 15314 803
imp 582 15315
all 15316
all 15317
imp 599 803
imp 811 15319
imp 15318 15320
all 15321
all 15322
* 168 1045
s 15324
= 7 15325
imp 15326 89
all 15327
imp 15328 89
* 1 15325
+ 15330 5
= 1166 15331
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 15329 15336
imp 15337 89
= 904 592
imp 15339 89
all 15340
imp 15341 89
imp 15342 89
imp 589 15343
imp 15344 89
imp 15338 15345
imp 582 15346
all 15347
all 15348
= 761 714
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 712 15354
imp 15355 89
imp 15356 15291
imp 811 15357
imp 15349 15358
all 15359
all 15360
all 15361
* 168 1166
s 15363
= 7 15364
imp 15365 89
all 15366
imp 15367 89
* 1 15364
+ 15369 5
= 1129 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15368 15375
imp 15376 89
imp 15377 599
imp 582 15378
all 15379
all 15380
imp 818 15314
imp 811 15382
imp 15381 15383
all 15384
all 15385
all 15386
all 15387
= 1158 796
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
imp 793 15393
imp 15394 89
imp 15395 599
imp 582 15396
all 15397
all 15398
= 1166 592
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 589 15404
imp 15405 89
imp 818 15406
imp 811 15407
imp 15399 15408
all 15409
all 15410
all 15411
all 15412
all 15413
spec 827 435 2789
spec 15414 127 15415
spec 15388 112 15416
spec 15362 17 15417
spec 15323 948 15418
spec 15299 5 15419
spec 15276 1 15420
mp 15266 15421 2789
mp 13547 15422 2789
mp 266 15423 2789
mp 14955 15265 15424
mp 15157 15211 15425
intro 15426
= 25 761
imp 15428 89
all 15429
imp 15430 89
imp 4347 89
imp 15432 13919
imp 121 15433
spec 210 5 2789
spec 15434 590 15435
= 736 6
imp 15437 89
all 15438
imp 15439 89
imp 15440 121
spec 338 5 2789
spec 15441 590 15442
mp 13547 15443 2789
mp 15431 15436 15444
mp 15142 15445 2789
mp 979 15427 15446
mp 285 2789 15447
intro 15448
* 6 17
s 15450
+ 15451 1
s 6
* 15453 127
s 15454
= 15452 15455
imp 15456 89
all 15457
imp 15458 89
* 1 15455
+ 15460 15450
= 435 15461
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
subst 4298 5 590 2789 4383
+ 1055 1
* 1931 127
s 15471
= 15470 15472
imp 15473 89
all 15474
imp 15475 89
* 1 15472
+ 15477 1054
= 435 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 15476 15483
imp 15484 89
= 7 9416
imp 15486 89
all 15487
imp 15488 89
* 1 9416
+ 15490 5
= 127 15491
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 15489 15496
imp 15497 89
= 1107 9416
imp 15499 89
all 15500
imp 15501 89
+ 15490 590
= 127 15503
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 15502 15508
imp 15509 89
= 2929 9443
imp 15511 89
all 15512
imp 15513 89
* 1 9443
+ 15515 761
= 435 15516
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15514 15521
imp 15522 89
= 7 9443
imp 15524 89
all 15525
imp 15526 89
+ 15515 5
= 435 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15527 15533
imp 15534 89
imp 15535 13145
imp 15523 15536
= 169 9470
imp 15538 89
all 15539
imp 15540 89
* 1 9470
+ 15542 17
= 583 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15541 15548
imp 15549 89
= 7 9470
imp 15551 89
all 15552
imp 15553 89
+ 15542 5
= 583 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 15554 15560
imp 15561 89
imp 15562 104
imp 15550 15563
all 15564
= 169 15217
imp 15566 89
all 15567
imp 15568 89
+ 15222 17
= 590 15570
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 15569 15575
imp 15576 89
imp 15230 104
imp 15577 15578
all 15579
all 15580
= 761 533
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
imp 531 15586
imp 15587 89
= 761 688
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
imp 687 15593
imp 15594 89
imp 15595 104
imp 15588 15596
all 15597
all 15598
all 15599
spec 701 112 2789
spec 15600 17 15601
spec 15581 590 15602
spec 15565 583 15603
spec 15537 1 15604
* 913 435
s 15606
= 1107 15607
imp 15608 89
all 15609
imp 15610 89
* 1 15607
+ 15612 590
= 583 15613
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 15611 15618
imp 15619 89
= 2929 913
imp 15621 89
all 15622
imp 15623 89
= 3012 1053
imp 15625 89
all 15626
imp 15627 89
* 1053 583
s 15629
= 7 15630
imp 15631 89
all 15632
imp 15633 89
* 1 15630
+ 15635 5
= 590 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15634 15641
imp 15642 89
imp 15643 15535
imp 15628 15644
spec 15200 590 2789
spec 15645 583 15646
spec 92 948 2789
mp 15624 15647 15648
mp 15620 15649 2789
mp 15510 15605 15650
= 169 496
imp 15652 89
all 15653
imp 15654 89
* 1 496
+ 15656 17
= 435 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15655 15662
imp 15663 89
subst 15664 5 590 2789 2789
mp 15498 15651 15665
subst 15485 583 1 15666 2789
subst 15468 590 5 15469 15667
mp 285 2789 15668
intro 15669
mp 15142 15449 15670
intro 15671
dne 15672
intro 15673
intro 15674
gen 15675
gen 15676
mp 13550 2789 15677
mp 14930 15678 2789
intro 15679
mp 14933 15140 15680
intro 15681
mp 14936 15097 15682
intro 15683
mp 15095 15096 15684
intro 15685
intro 15686
mp 14959 2789 2789
intro 15688
intro 15689
mp 14961 2789 15690
intro 15691
dne 15692
mp 14959 15687 15693
intro 15694
mp 14930 2789 2789
intro 15696
intro 15697
mp 14961 2789 15698
intro 15699
dne 15700
mp 14930 15695 15701
intro 15702
mp 14962 15703 2789
mp 15061 2789 15704
intro 15705
gen 15706
mp 14964 2789 15707
intro 15708
dne 15709
mp 15034 2789 15710
intro 15711
gen 15712
mp 14967 15007 15713
intro 15714
dne 15715
intro 15716
mp 750 2789 2789
intro 15718
intro 15719
mp 833 2789 15720
intro 15721
dne 15722
mp 750 15717 15723
intro 15724
mp 831 2789 2789
intro 15726
intro 15727
mp 833 2789 15728
intro 15729
dne 15730
mp 831 15725 15731
intro 15732
mp 834 2789 2789
intro 15734
intro 15735
mp 836 2789 15736
intro 15737
dne 15738
mp 834 15733 15739
intro 15740
mp 836 2789 14157
intro 15742
dne 15743
mp 247 15741 15744
intro 15745
mp 837 15746 2789
mp 14942 2789 15747
intro 15748
gen 15749
mp 839 2789 15750
intro 15751
dne 15752
mp 14915 2789 15753
intro 15754
gen 15755
mp 842 2789 15756
intro 15757
dne 15758
intro 15759
gen 15760
gen 15761
mp 885 14888 15762
intro 15763
* 369 590
s 15765
= 7 15766
imp 15767 89
all 15768
imp 15769 89
* 1 15766
+ 15771 5
= 761 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15770 15777
imp 15778 89
imp 15779 89
all 15780
imp 803 89
all 15782
imp 15783 89
= 904 259
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 257 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
all 15794
spec 406 583 2789
spec 15795 435 15796
spec 15784 5 15797
= 169 15766
imp 15799 89
all 15800
imp 15801 89
+ 15771 17
= 761 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15802 15808
imp 15809 89
* 632 761
s 15811
= 7 15812
imp 15813 89
all 15814
imp 15815 89
* 1 15812
+ 15817 5
= 794 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15816 15823
imp 15824 89
* 632 583
s 15826
= 169 15827
imp 15828 89
all 15829
imp 15830 89
* 1 15827
+ 15832 17
= 590 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15831 15838
imp 15839 89
= 7 15827
imp 15841 89
all 15842
imp 15843 89
+ 15832 5
= 590 15845
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 15844 15850
imp 15851 89
imp 15852 104
imp 15840 15853
* 634 590
s 15855
= 169 15856
imp 15857 89
all 15858
imp 15859 89
* 1 15856
+ 15861 17
= 761 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15860 15867
imp 15868 89
= 7 15856
imp 15870 89
all 15871
imp 15872 89
+ 15861 5
= 761 15874
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 15873 15879
imp 15880 89
imp 15881 104
imp 15869 15882
all 15883
* 369 761
s 15885
= 169 15886
imp 15887 89
all 15888
imp 15889 89
* 1 15886
+ 15891 17
= 794 15892
imp 15893 89
all 15894
imp 15895 89
imp 15896 89
imp 15890 15897
imp 15898 89
= 7 15886
imp 15900 89
all 15901
imp 15902 89
+ 15891 5
= 794 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 15903 15909
imp 15910 89
imp 15911 104
imp 15899 15912
all 15913
all 15914
= 904 533
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 531 15920
imp 15921 89
= 904 688
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 687 15927
imp 15928 89
imp 15929 104
imp 15922 15930
all 15931
all 15932
all 15933
spec 701 435 2789
spec 15934 127 15935
spec 15915 17 15936
spec 15884 1 15937
spec 15854 5 15938
imp 15825 15852
imp 1587 15940
imp 754 15292
all 15942
spec 15943 17 2789
spec 15941 1 15944
mp 1921 15945 2789
mp 15779 15946 2789
mp 13873 15939 15947
mp 14045 15948 2789
subst 15825 1 5 15949 2789
mp 15810 2789 15950
intro 15951
gen 15952
mp 15781 15798 15953
intro 15954
dne 15955
intro 15956
intro 15957
intro 15958
gen 15959
gen 15960
gen 15961
gen 15962
gen 15963
gen 15964
gen 15965
mp 828 15764 15966
intro 15967
imp 434 354
imp 315 15969
all 15970
+ 3481 1
= 15972 5
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15971 15977
imp 15978 89
imp 15979 89
imp 315 15980
imp 15981 89
imp 15982 89
all 15983
= 3484 5
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 357 15989
imp 15990 89
imp 15991 89
imp 315 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
spec 367 113 2789
spec 15997 5 15998
imp 803 266
imp 1382 16000
all 16001
all 16002
imp 16003 89
imp 1435 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 770 721
imp 754 16013
all 16014
all 16015
imp 16016 89
all 16017
imp 4946 354
imp 315 16019
all 16020
imp 803 721
imp 1382 16022
all 16023
all 16024
imp 16025 89
all 16026
imp 16027 89
imp 2623 16028
imp 16021 16029
imp 315 16030
imp 15291 721
imp 582 16032
all 16033
all 16034
imp 16035 89
all 16036
imp 16037 89
imp 2526 16038
imp 357 16039
imp 315 16040
all 16041
= 1045 592
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 589 16047
imp 16048 89
imp 16049 721
imp 582 16050
all 16051
all 16052
imp 16053 89
all 16054
imp 16055 89
imp 2827 16056
imp 357 16057
imp 315 16058
all 16059
all 16060
spec 734 127 2789
spec 16061 112 16062
spec 16042 17 16063
spec 16031 1 16064
mp 315 16065 2789
mp 15971 16066 2789
= 2148 3481
imp 16068 89
all 16069
imp 16070 89
= 1114 1781
imp 16072 89
all 16073
imp 16074 89
imp 15988 2623
imp 16075 16076
= 2522 17
imp 16078 89
all 16079
imp 16080 89
imp 108 2526
imp 16081 16082
all 16083
spec 125 127 2789
spec 16084 10720 16085
spec 16077 1 16086
= 10720 10720
spec 16069 5 2789
refl 10720
law 16090
mp 16088 16089 16091
intro 16092
mp 16071 16087 16093
mp 15976 16094 2789
mp 2152 16067 16095
imp 15291 266
imp 979 16097
all 16098
all 16099
imp 16100 89
imp 5637 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
= 633 14846
imp 16110 89
all 16111
imp 16112 89
* 1 14846
+ 16114 127
= 5 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 16113 16120
imp 16121 89
= 127 14948
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 14946 16127
imp 16128 89
= 112 14948
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 14946 16134
imp 16135 89
imp 16129 16136
imp 1382 16137
all 16138
all 16139
imp 16140 89
imp 16122 16141
imp 16142 89
imp 16143 89
all 16144
imp 4946 487
imp 315 16146
all 16147
= 8 583
imp 16149 89
all 16150
imp 16151 89
imp 16152 568
imp 315 16153
all 16154
* 844 127
s 16156
= 169 16157
imp 16158 89
all 16159
imp 16160 89
* 1 16157
+ 16162 17
= 5 16163
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
imp 16161 16168
imp 16169 89
= 435 592
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
imp 589 16175
imp 16176 89
imp 16177 606
imp 979 16178
all 16179
all 16180
imp 16181 89
imp 16170 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 350 16187
imp 16155 16188
imp 564 16189
imp 350 439
imp 315 16191
all 16192
= 5 14038
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 14037 16198
imp 16199 89
= 583 763
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
imp 760 16205
imp 16206 89
= 112 763
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 760 16212
imp 16213 89
imp 16207 16214
imp 582 16215
all 16216
all 16217
imp 16218 89
imp 16200 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 434 16224
imp 16193 16225
imp 430 16226
all 16227
spec 622 1 2789
spec 621 5 16229
spec 16228 112 16230
spec 16190 17 16231
mp 311 16232 2789
mp 16148 16233 2789
= 3484 17
imp 16235 89
all 16236
imp 16237 89
= 113 1781
imp 16239 89
all 16240
imp 16241 89
= 128 7069
imp 16243 89
all 16244
imp 16245 89
+ 7069 1
= 16247 5
imp 16248 89
all 16249
imp 16250 89
imp 16251 706
imp 16246 16252
imp 108 2152
imp 3617 16254
all 16255
spec 125 17 2789
spec 16256 3481 16257
spec 16253 5 16258
+ 17 435
= 16260 3481
spec 16240 435 2789
= 113 4932
spec 15 17 2789
spec 16263 435 16264
mp 16261 16262 16265
intro 16266
mp 16242 16259 16267
mp 16238 16268 2789
mp 117 16234 16269
= 2298 950
imp 16271 89
all 16272
imp 16273 89
+ 955 583
= 17 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16274 16280
imp 16281 89
imp 15314 266
imp 944 16283
all 16284
all 16285
imp 16286 89
imp 16282 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
spec 16293 1 2789
imp 803 16136
imp 1382 16297
all 16298
all 16299
imp 16300 89
imp 16122 16301
imp 16302 89
spec 16104 17 2789
mp 16122 2789 2789
= 435 15223
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
imp 15221 16310
imp 16311 89
= 127 15223
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 15221 16317
imp 16318 89
imp 16312 16319
imp 3402 16320
= 435 763
imp 16322 89
all 16323
imp 16324 89
imp 16325 89
imp 760 16326
imp 16327 89
imp 16207 16328
imp 944 16329
all 16330
spec 16331 5 2789
spec 16321 1 16332
mp 1382 16333 2789
* 369 794
s 16335
= 7 16336
imp 16337 89
all 16338
imp 16339 89
* 1 16336
+ 16341 5
= 904 16342
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 16340 16347
imp 16348 89
imp 16349 16312
imp 3402 16350
imp 15314 16207
imp 944 16352
all 16353
spec 16354 5 2789
spec 16351 1 16355
mp 1382 16356 2789
mp 803 16357 2789
mp 16129 16334 16358
intro 16359
intro 16360
gen 16361
gen 16362
mp 16300 16305 16363
intro 16364
mp 16303 16304 16365
intro 16366
mp 16106 16296 16367
intro 16368
intro 16369
mp 16140 2789 2789
intro 16371
intro 16372
mp 16142 2789 16373
intro 16374
dne 16375
mp 16140 16370 16376
intro 16377
intro 16305
intro 16379
mp 16142 2789 16380
intro 16381
dne 16382
mp 16122 16378 16383
intro 16384
mp 16143 16385 2789
mp 16295 2789 16386
intro 16387
gen 16388
mp 16145 16270 16389
intro 16390
dne 16391
mp 16109 2789 16392
intro 16393
gen 16394
mp 16018 16096 16395
intro 16396
dne 16397
intro 16398
mp 15976 2789 2789
intro 16400
intro 16401
mp 15978 2789 16402
intro 16403
dne 16404
mp 15976 16399 16405
intro 16406
mp 15971 2789 2789
intro 16408
intro 16409
mp 15978 2789 16410
intro 16411
dne 16412
mp 15971 16407 16413
intro 16414
mp 15979 2789 2789
intro 16416
intro 16417
mp 15981 2789 16418
intro 16419
dne 16420
mp 15979 16415 16421
intro 16422
mp 315 2789 2789
intro 16424
intro 16425
mp 15981 2789 16426
intro 16427
dne 16428
mp 315 16423 16429
intro 16430
mp 15982 16431 2789
mp 16012 2789 16432
intro 16433
gen 16434
mp 15984 15999 16435
intro 16436
dne 16437
gen 16438
gen 16439
gen 16440
gen 16441
mp 787 15968 16442
intro 16443
imp 770 16136
imp 4805 16445
all 16446
all 16447
imp 16448 89
all 16449
imp 16450 89
imp 350 16451
all 16452
spec 16452 5 2789
spec 92 5 2789
mp 7900 16454 16455
intro 16456
= 169 632
imp 16458 89
all 16459
imp 16460 89
imp 16461 16445
all 16462
all 16463
imp 16464 89
all 16465
imp 16466 89
imp 494 16467
imp 16452 16468
all 16469
imp 251 722
all 16471
all 16472
imp 16473 89
all 16474
imp 16475 89
imp 14327 16476
ind 16452
= 0 259
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 257 16483
imp 16484 89
imp 14955 16485
imp 251 16486
all 16487
all 16488
spec 16474 0 2789
imp 97 13919
imp 14360 16491
spec 13924 0 13925
spec 16492 5 16493
mp 251 16494 2789
spec 97 5 2789
mp 14327 16495 16496
mp 7895 14755 16497
intro 16498
dne 16499
intro 16500
intro 16501
gen 16502
gen 16503
mp 16489 16490 16504
intro 16505
intro 16506
mp 16477 16478 16507
mp 350 2789 2789
= 169 634
imp 16510 89
all 16511
imp 16512 89
imp 803 606
imp 16513 16514
all 16515
all 16516
imp 16517 89
all 16518
imp 16519 89
imp 15230 89
all 16521
imp 770 89
all 16523
imp 16524 89
= 794 259
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 257 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
all 16535
spec 406 435 2789
spec 16536 127 16537
spec 16525 5 16538
imp 15291 16214
imp 848 16540
all 16541
all 16542
imp 16543 89
all 16544
imp 16545 89
* 632 435
s 16547
= 169 16548
imp 16549 89
all 16550
imp 16551 89
* 1 16548
+ 16553 17
= 5 16554
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 16552 16559
imp 16560 89
imp 16328 16214
imp 754 16562
all 16563
all 16564
imp 16565 89
imp 16561 16566
imp 16567 89
imp 16568 89
all 16569
= 302 435
imp 16571 89
all 16572
imp 16573 89
= 59 583
imp 16575 89
all 16576
imp 16577 89
imp 4946 16578
imp 315 16579
all 16580
* 634 583
s 16582
= 169 16583
imp 16584 89
all 16585
imp 16586 89
* 1 16583
+ 16588 17
= 5 16589
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 16587 16594
imp 16595 89
= 583 796
imp 16597 89
all 16598
imp 16599 89
imp 16600 89
imp 793 16601
imp 16602 89
= 112 796
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 793 16608
imp 16609 89
imp 16603 16610
imp 1382 16611
all 16612
all 16613
imp 16614 89
imp 16596 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
imp 4946 16620
imp 16581 16621
imp 16574 16622
= 302 583
imp 16624 89
all 16625
imp 16626 89
= 59 590
imp 16628 89
all 16629
imp 16630 89
imp 350 16631
imp 315 16632
all 16633
= 5 15803
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 15802 16639
imp 16640 89
= 590 15284
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
imp 15282 16646
imp 16647 89
= 112 15284
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 15282 16653
imp 16654 89
imp 16648 16655
imp 582 16656
all 16657
all 16658
imp 16659 89
imp 16641 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16152 16665
imp 16634 16666
imp 16627 16667
all 16668
= 761 592
imp 16670 89
all 16671
imp 16672 89
imp 16673 89
imp 589 16674
imp 16675 89
imp 16676 606
imp 582 16677
all 16678
all 16679
imp 16680 89
imp 578 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 350 16686
imp 571 16687
imp 564 16688
all 16689
all 16690
spec 622 5 2789
spec 16691 112 16692
spec 16669 17 16693
spec 16623 1 16694
mp 430 16695 2789
= 8 590
imp 16697 89
all 16698
imp 16699 89
imp 16700 16578
imp 315 16701
spec 16702 1 2789
mp 315 16703 2789
imp 2152 108
imp 3612 16705
spec 125 1 2789
spec 124 112 16707
spec 16706 435 16708
mp 434 16709 2789
mp 6380 16710 2789
mp 16152 16704 16711
intro 16712
intro 16713
gen 16714
mp 442 16696 16715
= 2522 127
imp 16717 89
all 16718
imp 16719 89
imp 2827 108
imp 15431 16721
spec 124 583 16707
spec 16722 112 16723
* 632 590
s 16725
= 7 16726
imp 16727 89
all 16728
imp 16729 89
* 1 16726
+ 16731 5
= 761 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16730 16737
imp 16738 89
= 8 761
imp 16740 89
all 16741
imp 16742 89
imp 16739 16743
= 8 794
imp 16745 89
all 16746
imp 16747 89
imp 803 16748
all 16749
= 8 904
imp 16751 89
all 16752
imp 16753 89
imp 15791 16754
all 16755
all 16756
spec 627 583 2789
spec 16757 435 16758
spec 16750 17 16759
spec 16744 1 16760
mp 15230 16761 2789
mp 16700 16724 16762
mp 16720 16763 2789
mp 434 16716 16764
imp 15314 16610
imp 9225 16766
all 16767
all 16768
imp 16769 89
all 16770
imp 16771 89
spec 16770 1 2789
= 5 435
imp 16774 89
= 583 15904
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 15903 16780
imp 16781 89
= 127 15904
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 15903 16787
imp 16788 89
imp 16782 16789
imp 3253 16790
= 435 15284
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 15282 16796
imp 16797 89
imp 16648 16798
imp 979 16799
all 16800
spec 16801 5 2789
spec 16791 1 16802
mp 754 16803 2789
* 369 904
s 16805
= 7 16806
imp 16807 89
all 16808
imp 16809 89
* 1 16806
+ 16811 5
= 1045 16812
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 16810 16817
imp 16818 89
imp 16819 16782
imp 3253 16820
imp 15338 16648
imp 979 16822
all 16823
spec 16824 5 2789
spec 16821 1 16825
mp 754 16826 2789
mp 15291 16827 2789
mp 16328 16804 16828
intro 16829
spec 15434 435 15435
spec 15441 435 15442
mp 848 16832 2789
mp 6172 16831 16833
mp 16775 16834 2789
mp 754 16830 16835
mp 16214 2789 16836
intro 16837
* 6 761
s 16839
= 169 16840
imp 16841 89
all 16842
imp 16843 89
* 1 16840
+ 16845 17
= 127 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16844 16851
imp 16852 89
subst 4298 5 435 2789 4383
* 844 794
s 16855
= 7 16856
imp 16857 89
all 16858
imp 16859 89
* 1 16856
+ 16861 5
= 904 16862
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 16860 16867
imp 16868 89
* 948 761
s 16870
= 7 16871
imp 16872 89
all 16873
imp 16874 89
* 1 16871
+ 16876 5
= 127 16877
imp 16878 89
all 16879
imp 16880 89
imp 16881 89
imp 16875 16882
imp 16883 89
= 633 16856
imp 16885 89
all 16886
imp 16887 89
+ 16861 127
= 904 16889
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
imp 16888 16894
imp 16895 89
* 948 904
s 16897
= 912 16898
imp 16899 89
all 16900
imp 16901 89
* 1 16898
+ 16903 435
= 1045 16904
imp 16905 89
all 16906
imp 16907 89
imp 16908 89
imp 16902 16909
imp 16910 89
= 7 16898
imp 16912 89
all 16913
imp 16914 89
+ 16903 5
= 1045 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16915 16921
imp 16922 89
imp 16923 5034
imp 16911 16924
* 913 1045
s 16926
= 169 16927
imp 16928 89
all 16929
imp 16930 89
* 1 16927
+ 16932 17
= 1166 16933
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16931 16938
imp 16939 89
= 7 16927
imp 16941 89
all 16942
imp 16943 89
+ 16932 5
= 1166 16945
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
imp 16944 16950
imp 16951 89
imp 16952 104
imp 16940 16953
all 16954
* 369 1166
s 16956
= 169 16957
imp 16958 89
all 16959
imp 16960 89
* 1 16957
+ 16962 17
= 1129 16963
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 16961 16968
imp 16969 89
= 7 16957
imp 16971 89
all 16972
imp 16973 89
+ 16962 5
= 1129 16975
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16974 16980
imp 16981 89
imp 16982 104
imp 16970 16983
all 16984
all 16985
= 1158 533
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
imp 531 16991
imp 16992 89
= 1158 688
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 687 16998
imp 16999 89
imp 17000 104
imp 16993 17001
all 17002
all 17003
all 17004
spec 701 794 2789
spec 17005 761 17006
spec 16986 435 17007
spec 16955 112 17008
spec 16925 1 17009
mp 16896 17010 2789
mp 16869 17011 2789
subst 16884 112 1 17012 2789
intro 17013
* 6 904
s 17015
= 169 17016
imp 17017 89
all 17018
imp 17019 89
* 1 17016
+ 17021 17
= 1045 17022
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
imp 17020 17027
imp 17028 89
subst 13185 435 5 16854 13246
subst 17029 5 435 17030 2789
mp 16869 17014 17031
subst 16853 435 5 16854 17032
mp 16214 2789 17033
intro 17034
mp 16775 16838 17035
intro 17036
dne 17037
intro 17038
intro 17039
gen 17040
gen 17041
mp 16543 16773 17042
intro 17043
intro 17044
mp 16565 2789 2789
intro 17046
intro 17047
mp 16567 2789 17048
intro 17049
dne 17050
mp 16565 17045 17051
intro 17052
mp 16561 2789 2789
intro 17054
intro 17055
mp 16567 2789 17056
intro 17057
dne 17058
mp 16561 17053 17059
intro 17060
mp 16568 17061 2789
mp 16772 2789 17062
intro 17063
gen 17064
mp 16570 16765 17065
intro 17066
dne 17067
mp 16546 2789 17068
intro 17069
gen 17070
mp 16522 16539 17071
intro 17072
dne 17073
mp 16520 2789 17074
intro 17075
gen 17076
mp 16450 16509 17077
intro 17078
dne 17079
intro 17080
= 25 168
imp 17082 89
all 17083
imp 17084 89
imp 186 108
imp 17085 17086
spec 124 193 16707
spec 17087 17 17088
spec 102 1 2789
mp 102 17089 17090
mp 494 17091 2789
mp 350 17081 17092
intro 17093
intro 17094
gen 17095
mp 16470 16508 17096
mp 16453 16457 17097
intro 17098
intro 17099
intro 17100
gen 17101
gen 17102
gen 17103
gen 17104
mp 735 16444 17105
intro 17106
+ 541 5
= 17108 435
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 687 17113
imp 17114 89
+ 541 17
= 17116 435
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 531 17121
imp 17122 89
= 736 16548
imp 17124 89
all 17125
imp 17126 89
* 16548 1
+ 17128 112
= 17129 583
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17127 17134
imp 17135 89
= 7 16548
imp 17137 89
all 17138
imp 17139 89
+ 17128 5
= 17141 583
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
imp 17140 17146
imp 17147 89
imp 17148 4347
imp 17136 17149
* 16583 1
+ 17151 17
= 17152 590
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 16587 17157
imp 17158 89
= 7 16583
imp 17160 89
all 17161
imp 17162 89
+ 17151 5
= 17164 590
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 17163 17169
imp 17170 89
imp 17171 104
imp 17159 17172
all 17173
= 658 761
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 657 17179
imp 17180 89
= 375 761
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 373 17186
imp 17187 89
imp 17188 104
imp 17181 17189
all 17190
all 17191
spec 677 127 2789
spec 17192 252 17193
spec 17174 5 17194
spec 17150 1 17195
+ 16553 5
= 583 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
imp 17140 17202
imp 17203 89
imp 17204 17148
* 585 1
+ 17206 5
= 17207 590
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 589 17212
imp 17213 89
imp 599 17214
all 17215
= 761 259
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 257 17221
imp 17222 89
= 389 761
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
imp 257 17228
imp 17229 89
imp 17223 17230
all 17231
all 17232
spec 682 127 2789
spec 17233 112 17234
spec 17216 17 17235
spec 17205 5 17236
mp 540 17237 2789
mp 17123 17196 17238
spec 17205 1 17236
mp 695 17240 2789
mp 17115 17239 17241
intro 17242
intro 17243
gen 17244
gen 17245
gen 17246
gen 17247
gen 17248
mp 702 17107 17249
intro 17250
mp 257 2789 2789
intro 17252
intro 17253
mp 265 2789 17254
intro 17255
dne 17256
mp 257 2789 17257
mp 263 2789 2789
intro 17259
intro 17260
mp 265 2789 17261
intro 17262
dne 17263
spec 17118 1 2789
* 499 5
+ 17266 17
= 17267 1
subst 13250 127 259 2789 13386
= 17267 42
= 541 532
spec 66 253 2789
spec 17271 1 17272
refl 389
law 17274
subst 17270 388 258 17273 17275
subst 17268 259 127 17269 17276
mp 390 17265 17277
intro 17278
mp 17120 2789 17279
intro 17280
gen 17281
mp 262 17264 17282
intro 17283
dne 17284
mp 393 17258 17285
intro 17286
intro 17287
gen 17288
gen 17289
gen 17290
gen 17291
mp 683 17251 17292
intro 17293
imp 644 89
all 17295
+ 639 17
= 640 17297
= 3527 4932
imp 17299 8190
spec 13371 17 13372
spec 17300 639 17301
+ 10560 127
= 17303 1
+ 9410 112
+ 10560 112
= 17305 17306
imp 350 4347
imp 121 17308
spec 214 5 2789
spec 17309 1 17310
= 736 634
imp 17312 89
all 17313
imp 17314 89
+ 1386 112
= 17316 583
+ 9410 127
= 17318 583
imp 17319 204
imp 17317 17320
imp 6438 17321
+ 983 127
= 17323 590
+ 10963 435
= 17325 590
imp 17326 204
imp 17324 17327
imp 6568 17328
all 17329
= 2298 913
imp 17331 89
all 17332
imp 17333 89
+ 949 435
= 17335 761
+ 10803 17
= 17337 761
imp 17338 204
imp 17336 17339
imp 17334 17340
all 17341
all 17342
+ 914 112
= 17344 794
* 913 1
+ 17346 17
= 17347 794
imp 17348 204
imp 17345 17349
imp 7396 17350
all 17351
all 17352
all 17353
= 640 904
= 643 904
imp 17356 204
imp 17355 17357
imp 638 17358
all 17359
all 17360
all 17361
all 17362
spec 652 435 2789
spec 17363 127 17364
spec 17354 17 17365
spec 17343 112 17366
spec 17330 1 17367
spec 17322 5 17368
mp 17315 17369 2789
mp 644 17370 2789
mp 641 17371 2789
mp 108 17311 17372
= 17303 583
= 17305 583
imp 17375 350
imp 17374 17376
imp 7067 17377
+ 983 435
= 17379 590
+ 10963 127
= 17381 590
imp 17382 204
imp 17380 17383
imp 7194 17384
all 17385
+ 949 583
= 17387 761
imp 17388 17339
imp 7293 17389
all 17390
all 17391
spec 17354 112 17365
spec 17392 17 17393
spec 17386 5 17394
spec 17378 1 17395
mp 638 17396 2789
mp 641 17397 2789
mp 644 17398 2789
mp 204 17373 17399
subst 4298 5 1 17400 4383
subst 4387 1 5 17401 4499
refl 17297
law 17403
subst 17307 5 1 17402 17404
= 1 17316
refl 643
law 17407
subst 17406 643 435 2789 17408
subst 13234 643 17297 17405 17409
subst 17304 435 17297 17410 2789
mp 17298 17302 17411
mp 5033 2789 17412
intro 17413
gen 17414
mp 17296 2789 17415
intro 17416
dne 17417
mp 37 2789 17418
intro 17419
gen 17420
mp 661 2789 17421
intro 17422
dne 17423
intro 17424
mp 669 2789 2789
intro 17426
intro 17427
mp 671 2789 17428
intro 17429
dne 17430
mp 669 17425 17431
intro 17432
mp 373 2789 2789
intro 17434
intro 17435
mp 671 2789 17436
intro 17437
dne 17438
mp 373 17433 17439
intro 17440
mp 672 17441 2789
intro 17442
mp 662 2789 2789
intro 17444
intro 17445
mp 664 2789 17446
intro 17447
dne 17448
mp 662 17443 17449
intro 17450
mp 657 2789 2789
intro 17452
intro 17453
mp 664 2789 17454
intro 17455
dne 17456
mp 657 17451 17457
intro 17458
mp 665 17459 2789
intro 17460
intro 17461
gen 17462
gen 17463
gen 17464
gen 17465
mp 678 17294 17466
intro 17467
s 17303
+ 17469 1
= 17470 17303
imp 17471 89
all 17472
imp 17473 89
spec 181 640 2789
+ 17316 1
= 17476 17303
imp 17477 89
all 17478
imp 17479 89
= 17470 17316
imp 17481 89
all 17482
imp 17483 89
+ 10563 435
s 17485
+ 17486 1
+ 10559 127
= 17487 17488
imp 17489 89
all 17490
imp 17491 89
+ 17488 1
= 17493 5
imp 17494 89
all 17495
imp 17496 89
= 17487 5
imp 17498 89
all 17499
imp 17500 89
imp 17497 17501
imp 17492 17502
* 948 127
+ 17504 583
s 17505
+ 17506 1
= 17507 17
imp 17508 89
all 17509
imp 17510 89
= 17507 5
imp 17512 89
all 17513
imp 17514 89
imp 108 17515
imp 17511 17516
all 17517
s 640
spec 125 17519 2789
spec 17518 643 17520
spec 17503 640 17521
+ 10560 634
+ 17523 1
= 17524 17316
imp 17525 89
all 17526
imp 17527 89
= 17470 17523
imp 17529 89
all 17530
imp 17531 89
+ 10563 844
= 17487 17533
imp 17534 89
all 17535
imp 17536 89
+ 17533 1
= 17538 5
imp 17539 89
all 17540
imp 17541 89
imp 17542 17501
imp 17537 17543
+ 639 632
spec 17518 17545 17520
spec 17544 643 17546
+ 10560 632
+ 17548 1
= 17549 17523
imp 17550 89
all 17551
imp 17552 89
= 17470 17548
imp 17554 89
all 17555
imp 17556 89
+ 10563 634
= 17487 17558
imp 17559 89
all 17560
imp 17561 89
+ 17558 1
= 17563 5
imp 17564 89
all 17565
imp 17566 89
imp 17567 17501
imp 17562 17568
+ 639 369
spec 17518 17570 17520
spec 17569 17545 17571
= 17519 17570
= 17469 1
imp 17574 17501
spec 110 17519 2789
spec 17575 17570 17576
= 1 17548
addS 639 112
law 17579
refl 17570
law 17581
subst 17578 17570 17519 17580 17582
mp 17573 17577 17583
mp 17557 17572 17584
+ 10560 1
= 17586 10560
imp 17587 89
all 17588
imp 17589 89
+ 10563 1
= 17591 10563
imp 17592 89
all 17593
imp 17594 89
+ 10563 5
= 17563 17596
imp 17597 89
all 17598
imp 17599 89
imp 6920 17600
imp 17595 17601
+ 17504 1
= 17603 17504
imp 17604 89
all 17605
imp 17606 89
+ 17504 17
+ 17608 1
+ 17504 5
= 17609 17610
imp 17611 89
all 17612
imp 17613 89
imp 108 17614
imp 17607 17615
all 17616
+ 15606 1
= 17618 112
imp 17619 89
all 17620
imp 17621 89
+ 15606 17
+ 17623 1
= 17624 135
imp 17625 89
all 17626
imp 17627 89
imp 108 17628
imp 17622 17629
all 17630
all 17631
spec 144 639 2789
spec 17632 639 17633
spec 17617 369 17634
spec 17602 632 17635
spec 92 639 2789
mp 17590 17636 17637
mp 638 17638 2789
mp 17553 17585 17639
mp 17532 17547 17640
+ 1386 1
= 17642 17316
imp 17643 89
all 17644
imp 17645 89
= 17524 1386
imp 17647 89
all 17648
imp 17649 89
= 17538 10559
imp 17651 89
all 17652
imp 17653 89
+ 10559 1
= 17655 5
imp 17656 89
all 17657
imp 17658 89
imp 17659 17542
imp 17654 17660
+ 17504 948
+ 17662 1
= 17663 17
imp 17664 89
all 17665
imp 17666 89
= 17663 5
imp 17668 89
all 17669
imp 17670 89
imp 108 17671
imp 17667 17672
all 17673
spec 125 17545 2789
spec 17674 642 17675
spec 17661 643 17676
* 634 168
+ 17678 1
= 17679 1386
imp 17680 89
all 17681
imp 17682 89
= 17524 17678
imp 17684 89
all 17685
imp 17686 89
* 844 369
= 17538 17688
imp 17689 89
all 17690
imp 17691 89
+ 17688 1
= 17693 5
imp 17694 89
all 17695
imp 17696 89
imp 17697 17542
imp 17692 17698
* 632 6
spec 17674 17700 17675
spec 17699 642 17701
= 17545 17700
= 17523 1
imp 17704 17542
spec 110 17545 2789
spec 17705 17700 17706
= 1 17678
mulS 632 5
law 17709
refl 17700
law 17711
subst 17708 17700 17545 17710 17712
mp 17703 17707 17713
mp 17687 17702 17714
= 17693 983
imp 17716 89
all 17717
imp 17718 89
imp 13919 17719
imp 14082 17720
= 1107 948
imp 17722 89
all 17723
imp 17724 89
+ 9413 1
= 17726 949
imp 17727 89
all 17728
imp 17729 89
imp 108 17730
imp 17725 17731
all 17732
* 913 17
+ 17734 1
= 17735 148
imp 17736 89
all 17737
imp 17738 89
imp 108 17739
imp 6635 17740
all 17741
all 17742
spec 157 632 2789
spec 17743 632 17744
spec 17733 6 17745
spec 17721 1 17746
mp 14078 17747 14116
mp 186 17748 2789
mp 17683 17715 17749
mp 17650 17677 17750
= 643 643
spec 17644 17 2789
mp 17752 17753 17408
intro 17754
mp 17646 17751 17755
mp 17528 17641 17756
mp 17484 17522 17757
= 643 640
= 17316 1
imp 17760 17497
spec 110 643 2789
spec 17761 640 17762
= 1 17303
refl 640
law 17765
subst 17764 640 435 2789 17766
subst 17760 435 640 17767 2789
mp 17759 17763 17768
mp 17480 17758 17769
mp 17474 17475 17770
intro 17771
mp 186 17772 14314
intro 17773
dne 17774
intro 17775
intro 17776
intro 17777
gen 17778
gen 17779
gen 17780
gen 17781
gen 17782
gen 17783
mp 653 17468 17784
intro 17785
imp 4387 89
spec 210 1 2789
spec 209 5 17788
mp 204 17789 14776
imp 4347 121
spec 110 5 2789
spec 17791 1 17792
subst 4387 1 5 2789 4499
mp 104 17793 17794
mp 108 2789 17795
intro 17796
mp 17787 17790 17797
intro 17798
gen 17799
gen 17800
mp 631 17786 17801
intro 17802
+ 5 258
= 17804 127
spec 3610 258 2789
* 5 499
+ 17 17807
= 17808 1
= 25 42
spec 15 5 2789
spec 17810 258 17811
subst 17809 259 127 17269 17812
mp 17805 17806 17813
intro 17814
mp 3612 2789 17815
intro 17816
gen 17817
mp 262 17264 17818
intro 17819
dne 17820
intro 17821
gen 17822
gen 17823
gen 17824
gen 17825
mp 628 17803 17826
intro 17827
* 6 435
s 17829
* 17830 1
* 16548 17
s 17832
= 17831 17833
imp 17834 89
all 17835
imp 17836 89
imp 2420 17837
all 17838
imp 17839 89
all 17840
imp 204 439
imp 315 17842
all 17843
* 6 583
s 17845
* 17846 1
* 15217 17
s 17848
= 17847 17849
imp 17850 89
all 17851
imp 17852 89
imp 494 17853
all 17854
imp 17855 89
all 17856
imp 17857 89
imp 17844 17858
imp 430 17859
spec 513 17 2789
spec 17860 5 17861
mp 564 17862 2789
mp 571 17863 2789
+ 16553 112
= 5 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17127 17870
imp 17871 89
imp 770 16214
imp 754 17873
all 17874
all 17875
imp 17876 89
imp 17872 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
s 17266
* 498 435
+ 17884 17
* 17883 17885
+ 435 17886
= 17887 533
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 531 17892
imp 17893 89
* 16583 112
s 17895
* 16582 590
+ 17897 127
* 17896 17898
+ 590 17899
= 17900 592
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 589 17905
imp 17906 89
imp 599 17907
imp 582 17908
all 17909
all 17910
imp 17911 89
imp 17894 17912
imp 17913 89
s 388
* 252 127
+ 17916 5
* 17915 17917
+ 127 17918
spec 17880 17919 2789
= 25 498
imp 17921 89
all 17922
imp 17923 89
imp 121 15440
spec 175 5 2789
spec 17925 252 17926
= 128 498
imp 17928 89
all 17929
imp 17930 89
imp 2152 121
imp 6349 17932
imp 108 706
imp 4810 17934
all 17935
spec 125 5 2789
spec 17936 112 17937
spec 17933 252 17938
mp 6045 17939 2789
+ 15118 1
= 17941 498
imp 17942 89
all 17943
imp 17944 89
= 128 15118
imp 17946 89
all 17947
imp 17948 89
* 51 435
= 2148 17950
imp 17951 89
all 17952
imp 17953 89
+ 17950 1
= 17955 5
imp 17956 89
all 17957
imp 17958 89
imp 17959 2152
imp 17954 17960
spec 3564 10588 3565
spec 17961 252 17962
= 112 10588
imp 5034 2152
spec 110 112 2789
spec 17965 10588 17966
= 1 15118
spec 56 112 2789
refl 10588
law 17970
subst 17968 10588 112 17969 17971
mp 17964 17967 17972
mp 17949 17963 17973
= 17955 639
imp 17975 89
all 17976
imp 17977 89
imp 2152 17978
imp 9275 17979
= 302 634
imp 17981 89
all 17982
imp 17983 89
+ 10585 1
= 17985 1386
imp 17986 89
all 17987
imp 17988 89
imp 108 17989
imp 17984 17990
all 17991
= 17985 148
imp 17993 89
all 17994
imp 17995 89
imp 108 17996
imp 564 17997
all 17998
all 17999
spec 157 51 2789
spec 18000 168 18001
spec 17992 112 18002
spec 17980 112 18003
mp 9271 18004 9284
spec 92 112 2789
mp 7564 18005 18006
mp 17945 17974 18007
mp 17931 17940 18008
mp 17924 17927 18009
mp 531 2789 18010
* 1 17917
+ 18012 127
* 18013 253
+ 18014 5
= 17919 18015
spec 17889 18013 2789
s 541
* 18018 17885
+ 435 18019
* 1 17885
+ 18021 435
* 18022 499
+ 18023 17
= 18020 18024
s 17128
* 16547 583
+ 18027 5
* 18026 18028
+ 583 18029
* 1 18028
+ 18031 583
* 18032 16548
+ 18033 5
= 18030 18034
all 18035
s 17151
* 16582 17
+ 18038 5
* 18037 18039
+ 17 18040
* 1 18039
+ 18042 17
* 18043 16583
+ 18044 5
= 18041 18045
all 18046
all 18047
spec 526 252 2789
spec 18048 127 18049
spec 18036 5 18050
spec 18025 1 18051
mp 18016 18017 18052
intro 18053
mp 17891 18011 18054
intro 18055
mp 17894 2789 18056
= 17206 17899
imp 18058 89
all 18059
imp 18060 89
* 15766 1
= 18062 5
imp 18063 89
all 18064
imp 18065 89
+ 761 5
= 18067 15803
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 15802 18072
imp 18073 89
imp 18066 18074
imp 15810 18075
+ 18027 112
* 17833 18077
= 169 15812
imp 18079 89
all 18080
imp 18081 89
+ 15817 17
= 794 18083
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 18082 18088
imp 18089 89
* 15812 1
= 18091 5
imp 18092 89
all 18093
imp 18094 89
+ 794 5
= 18096 18083
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
imp 18082 18101
imp 18102 89
imp 18095 18103
imp 18090 18104
all 18105
= 169 16336
imp 18107 89
all 18108
imp 18109 89
+ 16341 17
= 904 18111
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 18110 18116
imp 18117 89
* 16336 1
= 18119 5
imp 18120 89
all 18121
imp 18122 89
+ 904 5
= 18124 18111
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18110 18129
imp 18130 89
imp 18123 18131
imp 18118 18132
all 18133
all 18134
= 1045 533
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 531 18140
imp 18141 89
+ 1045 5
= 18143 533
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 531 18148
imp 18149 89
imp 545 18150
imp 18142 18151
all 18152
all 18153
all 18154
spec 559 583 2789
spec 18155 435 18156
spec 18135 5 18157
spec 18106 1 18158
spec 18076 18078 18159
mp 599 18160 2789
= 17206 17896
imp 18162 89
all 18163
imp 18164 89
* 844 590
s 18166
* 18167 127
s 18168
= 18062 18169
imp 18170 89
all 18171
imp 18172 89
* 18169 5
= 18062 18174
imp 18175 89
all 18176
imp 18177 89
imp 18173 18178
= 18091 17
imp 18180 89
all 18181
imp 18182 89
= 18091 69
imp 18184 89
all 18185
imp 18186 89
imp 18183 18187
all 18188
spec 335 17830 2789
spec 18189 17833 18190
spec 18179 18077 18191
* 6 590
s 18193
* 18194 1
= 18195 18169
imp 18196 89
all 18197
imp 18198 89
imp 2618 18199
spec 18200 5 2789
mp 582 18201 2789
mp 18165 18192 18202
mp 18061 18161 18203
intro 18204
intro 18205
gen 18206
gen 18207
mp 17911 18057 18208
intro 18209
mp 17914 17920 18210
intro 18211
mp 17882 2789 18212
intro 18213
gen 18214
mp 17841 17864 18215
intro 18216
dne 18217
intro 18218
intro 18219
intro 18220
gen 18221
gen 18222
gen 18223
gen 18224
mp 623 17828 18225
intro 18226
mp 531 2789 2789
intro 18228
intro 18229
mp 539 2789 18230
intro 18231
dne 18232
mp 531 2789 18233
mp 537 2789 2789
intro 18235
intro 18236
mp 539 2789 18237
intro 18238
dne 18239
+ 583 17
= 18241 17865
imp 18242 89
all 18243
imp 18244 89
= 17128 17
imp 18246 89
all 18247
+ 16588 127
= 1477 18249
imp 18250 89
all 18251
imp 18252 89
* 8 16548
+ 18254 112
= 18241 18255
spec 18251 8 2789
* 18 16583
+ 18258 127
= 4932 18259
* 5 16548
+ 18261 112
subst 13072 583 18262 2789 13181
* 17 16583
+ 18264 127
+ 18265 1
= 18266 18259
* 16583 5
= 1 18268
refl 17128
law 18270
subst 18269 17128 17 2789 18271
subst 5035 17 17128 18272 5311
+ 18265 18268
= 18274 1
* 1 11232
+ 8300 112
+ 11233 18277
+ 5 18278
+ 11760 18279
+ 18276 18280
+ 1 18281
= 1 18259
= 18259 1
+ 11233 8300
+ 5 18285
+ 11760 18286
+ 18276 18287
+ 1 18288
+ 18289 112
+ 11253 8302
+ 17 18291
+ 9100 18292
+ 12468 18293
+ 5 18294
+ 18295 127
= 18296 1
+ 18288 112
+ 1 18298
+ 18294 127
+ 5 18300
= 18301 8
= 18300 1
+ 18287 112
+ 18276 18304
+ 18293 127
+ 12468 18306
+ 12468 1
= 18307 18308
= 18306 1
+ 18286 112
+ 11760 18311
+ 18292 127
+ 9100 18313
+ 9100 1
= 18314 18315
= 18313 1
+ 18285 112
+ 5 18318
+ 18291 127
+ 17 18320
= 18321 25
+ 18291 1
+ 8302 1
+ 11253 18324
= 18323 18325
+ 11390 5
+ 18327 1
+ 11390 8
= 18328 18329
all 18330
spec 23 11233 2789
spec 18331 8300 18332
spec 18326 112 18333
refl 18319
law 18335
subst 18322 18318 18278 18334 18336
+ 18292 1
+ 17 18323
= 18338 18339
+ 112 8
= 159 18341
all 18342
spec 23 5 2789
spec 18343 18285 18344
spec 18340 112 18345
subst 18317 18319 18279 18337 18346
refl 18312
law 18348
subst 18316 18311 18279 18347 18349
+ 18293 1
+ 9100 18338
= 18351 18352
+ 9102 5
+ 18354 1
+ 9102 8
= 18355 18356
all 18357
spec 23 11760 2789
spec 18358 18286 18359
spec 18353 112 18360
subst 18310 18312 18280 18350 18361
refl 18305
law 18363
subst 18309 18304 18280 18362 18364
+ 18294 1
+ 12468 18351
= 18366 18367
+ 12474 5
+ 18369 1
+ 12474 8
= 18370 18371
all 18372
spec 23 18276 2789
spec 18373 18287 18374
spec 18368 112 18375
subst 18303 18305 18281 18365 18376
refl 18299
law 18378
subst 18302 18298 18281 18377 18379
+ 18295 1
+ 5 18366
= 18381 18382
spec 23 1 2789
spec 22 18288 18384
spec 18383 112 18385
subst 18297 18299 18282 18380 18386
= 18259 3527
= 18258 1
+ 11232 435
+ 51 18390
* 13 18391
+ 5 17
+ 11224 583
+ 51 18394
* 18393 18395
= 18396 1
+ 18276 11760
+ 1 18398
+ 18399 18286
+ 12468 9100
+ 5 18401
+ 18402 18292
= 18403 1
+ 18398 18286
+ 1 18405
+ 18401 18292
+ 5 18407
= 18408 8
+ 18401 1
+ 12468 18315
= 18410 18411
spec 18373 11760 18374
spec 18412 18286 18413
refl 18406
law 18415
subst 18409 18405 18288 18414 18416
+ 18402 1
+ 5 18410
= 18418 18419
spec 22 18398 18384
spec 18420 18286 18421
subst 18404 18406 18289 18417 18422
* 1 18391
* 5 18391
+ 18424 18425
* 5 18395
* 17 18395
+ 18427 18428
= 18429 1
+ 18399 18425
+ 18402 18428
= 18432 18418
= 18428 1
* 5 18390
+ 8144 18435
* 17 51
* 17 18394
+ 18437 18438
= 18439 1
+ 5 18435
+ 17 18438
= 18442 25
+ 11224 1
* 17 18444
+ 11253 70
= 18445 18446
spec 12416 11232 12417
spec 18447 435 18448
refl 18441
law 18450
subst 18443 18435 18285 18449 18451
+ 1 18438
= 18439 18453
spec 53 5 2789
refl 18436
law 18456
subst 18454 8144 5 18455 18457
subst 18440 18441 18286 18452 18458
* 17 302
+ 18437 70
= 18460 18461
spec 12416 51 12417
spec 18462 18390 18463
subst 18434 18436 18286 18459 18464
refl 18431
law 18466
subst 18433 18425 18286 18465 18467
+ 1 18428
= 18429 18469
= 18427 1
* 1 18390
+ 52 18472
* 5 18394
+ 8144 18474
= 18475 1
+ 1 18472
+ 5 18474
= 18478 8
* 5 18444
+ 12468 59
= 18480 18481
spec 74 1 2789
spec 73 11232 18483
spec 18482 435 18484
refl 18477
law 18486
subst 18479 18472 18398 18485 18487
+ 1 18474
= 18475 18489
refl 18473
law 18491
subst 18490 52 1 8147 18492
subst 18476 18477 18399 18488 18493
* 5 302
+ 8144 59
= 18495 18496
spec 73 51 18483
spec 18497 18390 18498
subst 18471 18473 18399 18494 18499
refl 18426
law 18501
subst 18470 18424 18399 18500 18502
subst 18430 18431 18400 18468 18503
* 18393 1
+ 59 70
= 18505 18506
spec 80 1 2789
spec 79 5 18508
spec 18507 18391 18509
subst 18397 18426 18400 18504 18510
subst 18397 18400 18289 18423 18511
* 13 16548
* 18393 16583
= 18514 18505
= 16583 1
+ 18390 51
+ 18394 51
= 18518 1
+ 11232 3522
+ 11224 302
+ 51 18444
= 18521 18522
+ 11255 8
+ 11255 1
+ 5 18525
= 18524 18526
all 18527
spec 34 11232 2789
spec 18528 51 18529
spec 18523 435 18530
+ 11232 3525
+ 11224 10257
= 18533 18444
refl 18532
law 18535
subst 18534 3525 3522 10390 18536
+ 18394 1
+ 11224 1114
= 18538 18539
+ 11255 5
+ 18541 1
= 18542 18524
all 18543
spec 23 11232 2789
spec 18544 435 18545
spec 18540 51 18546
subst 18519 18532 18520 18537 18547
subst 18519 18520 18391 18531 18548
s 18390
= 1 18518
+ 18390 0
s 18552
+ 18394 0
s 18554
= 18555 193
add0 18390
law 18557
refl 18553
law 18559
subst 18556 18552 18390 18558 18560
addS 18390 0
law 18562
subst 18519 18553 18550 18561 18563
refl 18517
law 18565
subst 18551 18517 18550 18564 18566
= 16583 193
= 16582 1
* 3211 435
* 3522 583
= 18571 1
+ 435 11232
spec 10388 11232 10389
+ 17950 11232
* 51 583
+ 18576 11224
+ 1 11224
= 18577 18578
spec 56 435 2789
refl 18575
law 18581
subst 18579 17950 435 18580 18582
= 12423 12425
spec 10649 127 10650
spec 18584 435 18585
subst 18572 18575 18573 18583 18586
subst 18572 18573 18390 18574 18587
= 16582 8293
= 634 1
s 7971
= 10394 193
add0 127
law 18593
refl 18591
law 18595
subst 18592 7971 127 18594 18596
addS 127 0
law 18598
subst 3526 18591 632 18597 18599
subst 3581 3524 632 18600 3572
subst 18590 3524 3211 3585 18601
refl 16547
law 18603
subst 18589 632 3211 18602 18604
subst 18569 18570 18390 18588 18605
refl 16548
law 18607
subst 18568 16547 18390 18606 18608
subst 18516 18550 18517 18567 18609
subst 18516 18517 18391 18549 18610
refl 18513
law 18612
subst 18515 16548 18391 18611 18613
= 18258 16588
spec 17810 1 17811
refl 18254
law 18617
subst 18615 8 13 18616 18618
subst 18389 18513 18392 18614 18619
subst 18389 18392 18289 18512 18620
refl 18255
law 18622
subst 18388 18254 18289 18621 18623
subst 18284 18290 18282 18387 18624
subst 18283 18255 18282 18625 18623
+ 18279 18399
+ 8302 127
+ 11253 18628
+ 17 18629
+ 18630 18402
= 18631 1
+ 11760 18278
+ 18276 18633
+ 1 18634
+ 5 18635
+ 9100 18629
+ 12468 18637
+ 5 18638
+ 17 18639
= 18640 1
+ 5 18634
+ 1 18642
+ 17 18638
+ 5 18644
= 18645 8
= 18644 1
+ 5 18633
+ 18276 18648
+ 17 18637
+ 12468 18650
= 18651 18308
+ 17 18315
+ 9100 25
= 18653 18654
+ 5 113
= 18341 18656
all 18657
spec 34 5 2789
spec 18658 11760 18659
spec 18655 18278 18660
refl 18649
law 18662
subst 18652 18648 18280 18661 18663
+ 17 18308
+ 12468 25
= 18665 18666
spec 18658 18276 18659
spec 18667 18633 18668
subst 18647 18649 18281 18664 18669
refl 18643
law 18671
subst 18646 18642 18281 18670 18672
spec 18658 1 18659
spec 32 18634 18674
subst 18641 18643 18282 18673 18675
+ 18278 18399
+ 5 18677
+ 18629 18402
+ 17 18679
= 18680 25
= 18679 1
+ 11760 18277
+ 18276 18683
+ 1 18684
+ 11233 18685
+ 9100 18628
+ 12468 18687
+ 5 18688
+ 11253 18689
= 18690 1
+ 11233 18684
+ 1 18692
+ 11253 18688
+ 5 18694
= 18695 8
= 18694 1
+ 11233 18683
+ 18276 18698
+ 11253 18687
+ 12468 18700
= 18701 18308
+ 11253 18315
+ 11253 1
+ 9100 18704
= 18703 18705
+ 11390 1
+ 5 18707
= 18329 18708
all 18709
spec 34 11233 2789
spec 18710 11760 18711
spec 18706 18277 18712
refl 18699
law 18714
subst 18702 18698 18633 18713 18715
+ 11253 18308
+ 12468 18704
= 18717 18718
spec 18710 18276 18711
spec 18719 18683 18720
subst 18697 18699 18634 18716 18721
refl 18693
law 18723
subst 18696 18692 18634 18722 18724
+ 11253 8
+ 5 18704
= 18726 18727
spec 18710 1 18711
spec 18728 18684 18729
subst 18691 18693 18635 18725 18730
+ 18277 18399
+ 11233 18732
+ 18628 18402
+ 11253 18734
= 18735 18704
= 18734 1
+ 11760 112
+ 18276 18738
+ 1 18739
+ 8300 18740
+ 9100 127
+ 12468 18742
+ 5 18743
+ 8302 18744
= 18745 1
+ 8300 18739
+ 1 18747
+ 8302 18743
+ 5 18749
= 18750 8
= 18749 1
+ 8300 18738
+ 18276 18753
+ 8302 18742
+ 12468 18755
= 18756 18308
+ 8302 18315
+ 9100 18324
= 18758 18759
+ 10678 8
+ 5 10694
= 18761 18762
all 18763
spec 34 8300 2789
spec 18764 11760 18765
spec 18760 112 18766
refl 18754
law 18768
subst 18757 18753 18683 18767 18769
+ 8302 18308
+ 12468 18324
= 18771 18772
spec 18764 18276 18765
spec 18773 18738 18774
subst 18752 18754 18684 18770 18775
refl 18748
law 18777
subst 18751 18747 18684 18776 18778
+ 8302 8
+ 5 18324
= 18780 18781
spec 18764 1 18765
spec 18782 18739 18783
subst 18746 18748 18685 18779 18784
+ 112 18399
+ 8300 18786
+ 127 18402
+ 8302 18788
= 18789 18324
= 18788 1
+ 112 18398
+ 1 18792
+ 127 18401
+ 5 18794
= 18795 8
= 18794 1
+ 112 11760
+ 18276 18798
+ 127 9100
+ 12468 18800
= 18801 18308
spec 3528 11760 3529
refl 18799
law 18804
subst 18802 18798 18738 18803 18805
+ 127 18308
+ 12468 128
= 18807 18808
+ 435 8
+ 5 2148
= 18810 18811
all 18812
spec 34 112 2789
spec 18813 18276 18814
spec 18809 11760 18815
subst 18797 18799 18739 18806 18816
refl 18793
law 18818
subst 18796 18792 18739 18817 18819
+ 5 128
= 10722 18821
spec 18813 1 18814
spec 18822 18398 18823
subst 18791 18793 18740 18820 18824
refl 18787
law 18826
subst 18790 18786 18740 18825 18827
+ 18628 1
+ 8302 128
= 18829 18830
+ 10678 5
+ 18832 1
= 18833 18761
all 18834
spec 23 8300 2789
spec 18835 112 18836
spec 18831 18399 18837
subst 18737 18787 18741 18828 18838
subst 18737 18741 18685 18785 18839
refl 18733
law 18841
subst 18736 18732 18685 18840 18842
+ 18629 1
+ 11253 18829
= 18844 18845
spec 18331 18277 18332
spec 18846 18399 18847
subst 18682 18733 18686 18843 18848
subst 18682 18686 18635 18731 18849
refl 18678
law 18851
subst 18681 18677 18635 18850 18852
+ 18630 1
+ 17 18844
= 18854 18855
spec 18343 18278 18344
spec 18856 18399 18857
subst 18632 18678 18636 18853 18858
subst 18632 18636 18282 18676 18859
+ 18279 17128
+ 18630 18268
= 18862 18854
= 18268 1
* 18391 1
* 18395 5
= 18866 1
* 18390 1
+ 55 18868
* 18394 5
+ 233 18870
= 18871 1
+ 1 18868
+ 5 18870
= 18874 8
= 18870 1
* 11232 1
+ 18877 11768
* 11224 5
+ 18879 9108
= 18880 1
+ 18276 11768
+ 12468 9108
= 18883 18308
refl 18882
law 18885
subst 18884 11768 11760 11773 18886
= 18880 12432
= 18879 1
* 127 11760
* 435 9100
= 18891 1
* 11809 435
* 8300 1
* 5 11768
= 18894 18895
spec 85 127 11765
spec 18896 435 18897
* 4385 435
* 8313 583
= 18900 8293
= 11768 11760
spec 66 127 2789
spec 18902 1 18903
refl 18899
law 18905
subst 18901 4385 11809 18904 18906
= 1 18900
spec 12147 1 12148
spec 11716 435 18909
subst 18908 18899 18890 18910 18906
subst 18892 18899 18893 18907 18911
subst 18892 18893 18276 18898 18912
* 127 11768
* 435 9108
= 18915 11768
refl 18914
law 18917
subst 18916 11768 11760 11773 18918
spec 12640 1 12641
subst 18889 18914 18890 18919 18920
subst 18889 18890 18276 18913 18921
refl 18878
law 18923
subst 18888 18877 18276 18922 18924
subst 18881 18882 18398 18887 18925
* 18394 1
+ 12638 8267
= 18927 18928
* 18541 1
+ 12664 59
= 18930 18931
all 18932
spec 80 11232 2789
spec 18933 435 18934
spec 18929 1 18935
subst 18876 18878 18398 18926 18936
refl 18873
law 18938
subst 18875 18868 18398 18937 18939
+ 1 18870
= 18871 18941
refl 18869
law 18943
subst 18942 55 1 12434 18944
subst 18872 18873 18399 18940 18945
* 18395 1
+ 55 18927
= 18947 18948
spec 10649 18390 10650
spec 18949 1 18950
subst 18867 18869 18399 18946 18951
= 18268 64
subst 18953 16548 18391 18611 18271
subst 18864 18865 18399 18952 18954
refl 18861
law 18956
subst 18863 17128 18399 18955 18957
+ 1 18268
= 18274 18959
= 18265 1
= 18265 3527
= 18264 1
= 18264 70
refl 18261
law 18965
subst 18964 16548 18391 18611 18966
subst 18963 18425 18286 18465 18967
refl 18262
law 18969
subst 18962 18261 18286 18968 18970
subst 18961 18311 18279 18347 18971
+ 18262 17128
refl 18973
law 18974
subst 18960 18262 18279 18972 18975
subst 18275 18861 18627 18958 18976
subst 18275 18627 18282 18860 18977
subst 18275 18282 18255 18626 18978
subst 18267 17128 17 18273 18979
subst 18260 18262 583 18263 18980
mp 18256 18257 18981
intro 18982
mp 18253 2789 18983
intro 18984
gen 18985
mp 18248 2789 18986
intro 18987
dne 18988
mp 18245 2789 18989
intro 18990
gen 18991
mp 536 18240 18992
intro 18993
dne 18994
mp 550 18234 18995
intro 18996
intro 18997
intro 18998
gen 18999
gen 19000
gen 19001
gen 19002
gen 19003
mp 560 18227 19004
intro 19005
+ 4296 17
* 737 19007
+ 112 19008
= 19009 1
* 1 8285
* 112 112
* 17 19012
* 1 19013
+ 17 8285
+ 5 19015
+ 19014 19016
+ 19011 19017
+ 11220 19018
+ 64 19019
* 5 19007
+ 19021 112
* 19022 632
+ 19023 17
= 1 19024
= 19024 1
+ 19014 19015
+ 19011 19027
+ 11220 19028
+ 64 19029
+ 19030 5
* 112 127
* 5 19032
* 127 127
* 112 19034
* 5 19035
+ 112 19032
+ 19036 19037
+ 19033 19038
+ 11266 19039
+ 8283 19040
+ 19041 17
= 19042 1
+ 19029 5
+ 64 19044
+ 19040 17
+ 8283 19046
= 19047 11984
= 19046 1
+ 19028 5
+ 11220 19050
+ 19039 17
+ 11266 19052
= 19053 11295
= 19052 1
+ 19027 5
+ 19011 19056
+ 19038 17
+ 19033 19058
+ 19033 1
= 19059 19060
= 19058 1
+ 19015 5
+ 19014 19063
+ 19037 17
+ 19036 19065
+ 19036 1
= 19066 19067
= 19065 1
+ 5 8285
+ 17 19070
+ 112 25
+ 17 113
= 19072 19073
all 18822
spec 34 17 2789
spec 19075 5 19076
spec 19074 8285 19077
+ 17 11962
+ 19032 17
+ 112 19080
= 19081 113
+ 19032 1
+ 1 19032
= 19083 19084
spec 15 8285 2789
spec 19085 5 19086
refl 19079
law 19088
subst 19082 11962 19070 19087 19089
+ 19037 1
+ 112 19083
= 19091 19092
spec 10724 8285 10725
spec 19093 5 19094
subst 19069 19079 19071 19090 19095
subst 19069 19071 19016 19078 19096
refl 19064
law 19098
subst 19068 19063 19016 19097 19099
+ 19038 1
+ 19036 19091
= 19101 19102
* 435 435
* 127 19104
* 17 19105
+ 19106 5
+ 19107 1
+ 19106 8
= 19108 19109
all 19110
spec 23 19014 2789
spec 19111 19015 19112
spec 19103 5 19113
subst 19062 19064 19017 19100 19114
refl 19057
law 19116
subst 19061 19056 19017 19115 19117
+ 19039 1
+ 19033 19101
= 19119 19120
* 17 11232
+ 19122 5
+ 19123 1
+ 19122 8
= 19124 19125
all 19126
spec 23 19011 2789
spec 19127 19027 19128
spec 19121 5 19129
subst 19055 19057 19018 19118 19130
refl 19051
law 19132
subst 19054 19050 19018 19131 19133
+ 19040 1
+ 11266 19119
= 19135 19136
spec 11671 19028 11672
spec 19137 5 19138
subst 19049 19051 19019 19134 19139
refl 19045
law 19141
subst 19048 19044 19019 19140 19142
+ 19041 1
+ 8283 19135
= 19144 19145
spec 12892 19029 12893
spec 19146 5 19147
subst 19043 19045 19020 19143 19148
= 19024 42
= 19023 1
+ 19011 17
+ 64 19152
+ 51 112
* 19153 19154
+ 19033 112
+ 8283 19156
* 19157 3211
= 19158 1
+ 64 11220
+ 19160 19028
+ 8283 11266
+ 19162 1
+ 8283 11295
= 19163 19164
spec 12892 11220 12893
spec 19165 19028 19166
* 64 19154
* 19152 19154
+ 19168 19169
* 8283 3211
* 19156 3211
+ 19171 19172
= 19173 1
+ 19160 19169
+ 19162 19172
= 19176 19163
= 19172 1
+ 19011 19014
+ 19179 19015
+ 19033 19036
+ 19181 1
+ 19033 19067
= 19182 19183
spec 19127 19014 19128
spec 19184 19015 19185
* 19011 19154
* 17 19154
+ 19187 19188
* 19033 3211
* 112 3211
+ 19190 19191
= 19192 1
+ 19179 19188
+ 19181 19191
= 19195 19182
= 19191 1
+ 18437 8285
* 112 51
+ 19199 19032
= 19200 19084
spec 53 17 2789
refl 19198
law 19203
subst 19201 18437 17 19202 19204
* 112 302
+ 19199 324
= 19206 19207
* 127 8
* 127 5
+ 19210 4385
= 19209 19211
all 19212
spec 74 17 2789
spec 19213 51 19214
spec 19208 112 19215
subst 19197 19198 19015 19205 19216
refl 19194
law 19218
subst 19196 19188 19015 19217 19219
+ 1 19191
= 19192 19221
= 19190 1
* 19011 51
* 19011 112
+ 19224 19225
* 19033 51
* 19033 127
+ 19227 19228
= 19229 1
+ 19011 19225
+ 19033 19228
= 19232 19060
= 19228 1
* 8285 112
* 1 19235
* 19032 127
* 5 19237
= 19238 59
* 19032 1
* 112 4385
= 19240 19241
* 19210 1
* 127 59
= 19243 19244
all 19245
spec 86 17 2789
spec 19246 112 19247
spec 19242 112 19248
refl 19236
law 19250
subst 19239 19235 19013 19249 19251
* 19033 1
* 5 19240
= 19253 19254
spec 85 8285 11765
spec 19255 112 19256
subst 19234 19236 19014 19252 19257
refl 19231
law 19259
subst 19233 19225 19014 19258 19260
+ 1 19228
= 19229 19262
spec 53 19011 2789
refl 19226
law 19265
subst 19263 19224 19011 19264 19266
subst 19230 19231 19179 19261 19267
* 19033 302
+ 19227 19253
= 19269 19270
* 19122 8
* 19122 5
* 19122 1
+ 19273 19274
= 19272 19275
all 19276
spec 74 19011 2789
spec 19277 51 19278
spec 19271 112 19279
subst 19223 19226 19179 19268 19280
refl 19189
law 19282
subst 19222 19187 19179 19281 19283
subst 19193 19194 19180 19220 19284
* 19156 1
+ 19253 324
= 19286 19287
* 19123 1
+ 19274 59
= 19289 19290
all 19291
spec 80 19011 2789
spec 19292 17 19293
spec 19288 19154 19294
subst 19178 19189 19180 19285 19295
subst 19178 19180 19028 19186 19296
refl 19175
law 19298
subst 19177 19169 19028 19297 19299
+ 1 19172
= 19173 19301
= 19171 1
* 64 51
+ 19304 11909
* 8283 51
+ 19306 11912
= 19307 1
+ 64 11909
+ 8283 11912
= 19310 11984
refl 19309
law 19312
subst 19311 11909 11220 11954 19313
+ 1 11912
= 19307 19315
spec 53 64 2789
refl 19305
law 19318
subst 19316 19304 64 19317 19319
subst 19308 19309 19160 19314 19320
* 8283 302
+ 19306 11950
= 19322 19323
spec 12855 51 12856
spec 19324 112 19325
subst 19303 19305 19160 19321 19326
refl 19170
law 19328
subst 19302 19168 19160 19327 19329
subst 19174 19175 19161 19300 19330
* 19157 1
+ 11950 19286
= 19332 19333
spec 11966 19152 11967
spec 19334 19154 19335
subst 19159 19170 19161 19331 19336
subst 19159 19161 19030 19167 19337
* 19153 369
* 19157 632
= 19340 19332
= 632 1
+ 112 51
spec 3528 51 3529
= 1 3524
= 3524 1
s 7938
= 18591 193
add0 112
law 19349
refl 19347
law 19351
subst 19348 7938 112 19350 19352
addS 112 0
law 19354
subst 19346 19347 369 19353 19355
refl 19343
law 19357
subst 19345 19343 369 19356 19358
subst 19342 19343 19154 19344 19359
refl 19339
law 19361
subst 19341 369 19154 19360 19362
* 1 632
= 19023 19364
= 19022 1
+ 64 19011
+ 19367 17
+ 8283 19033
+ 19369 1
+ 8283 19060
= 19370 19371
spec 12892 19011 12893
spec 19372 17 19373
= 19022 4932
= 19021 1
* 1 19070
* 5 25
+ 8283 59
= 19378 19379
spec 73 5 18483
spec 19380 8285 19381
= 19021 59
= 19007 1
= 19007 42
= 4385 11809
spec 66 112 2789
spec 19386 17 19387
refl 516
law 19389
subst 19385 419 8285 19388 19390
subst 19384 11962 19070 19087 19391
refl 519
law 19393
subst 19383 516 19070 19392 19394
subst 19376 19377 19367 19382 19395
refl 520
law 19397
subst 19375 519 19367 19396 19398
subst 19366 19368 19153 19374 19399
refl 521
law 19401
subst 19365 520 19153 19400 19402
subst 19151 19339 19155 19363 19403
subst 19151 19155 19030 19338 19404
refl 522
law 19406
subst 19150 521 19030 19405 19407
subst 19026 19031 19020 19149 19408
subst 19025 522 19020 19409 19407
+ 19014 19070
+ 19011 19411
+ 11220 19412
+ 64 19413
+ 17 19414
+ 17 19032
+ 19036 19416
+ 19033 19417
+ 11266 19418
+ 8283 19419
+ 112 19420
= 19421 1
+ 17 19413
+ 64 19423
+ 112 19419
+ 8283 19425
= 19426 11984
= 19425 1
+ 17 19412
+ 11220 19429
+ 112 19418
+ 11266 19431
= 19432 11295
= 19431 1
+ 17 19411
+ 19011 19435
+ 112 19417
+ 19033 19437
= 19438 19060
= 19437 1
+ 19014 19071
+ 112 19416
+ 19036 19442
= 19443 19067
refl 19441
law 19445
subst 19444 19071 19016 19078 19446
+ 112 19067
+ 19036 113
= 19448 19449
spec 19075 19014 19076
spec 19450 19070 19451
subst 19440 19441 19017 19447 19452
refl 19436
law 19454
subst 19439 19435 19017 19453 19455
+ 112 19060
+ 19033 113
= 19457 19458
spec 19075 19011 19076
spec 19459 19411 19460
subst 19434 19436 19018 19456 19461
refl 19430
law 19463
subst 19433 19429 19018 19462 19464
+ 112 11295
+ 11266 113
= 19466 19467
spec 19075 11220 19076
spec 19468 19412 19469
subst 19428 19430 19019 19465 19470
refl 19424
law 19472
subst 19427 19423 19019 19471 19473
+ 112 11984
+ 8283 113
= 19475 19476
spec 19075 64 19076
spec 19477 19413 19478
subst 19422 19424 19020 19474 19479
= 19009 113
= 19008 1
+ 1 8317
+ 51 19483
* 19484 19070
+ 5 11230
+ 51 19486
* 19487 19416
= 19488 1
+ 11220 19179
+ 64 19490
+ 19070 19491
+ 11266 19181
+ 8283 19493
+ 19416 19494
= 19495 1
+ 19014 8285
+ 19011 19497
+ 11220 19498
+ 64 19499
+ 5 19500
+ 19036 19032
+ 19033 19502
+ 11266 19503
+ 8283 19504
+ 17 19505
= 19506 1
+ 5 19499
+ 64 19508
+ 17 19504
+ 8283 19510
= 19511 11984
= 19510 1
+ 5 19498
+ 11220 19514
+ 17 19503
+ 11266 19516
= 19517 11295
= 19516 1
+ 5 19497
+ 19011 19520
+ 17 19502
+ 19033 19522
= 19523 19060
+ 17 19067
+ 19036 25
= 19525 19526
spec 18658 19014 18659
spec 19527 8285 19528
refl 19521
law 19530
subst 19524 19520 19411 19529 19531
+ 17 19060
+ 19033 25
= 19533 19534
spec 18658 19011 18659
spec 19535 19497 19536
subst 19519 19521 19412 19532 19537
refl 19515
law 19539
subst 19518 19514 19412 19538 19540
+ 17 11295
+ 11266 25
= 19542 19543
spec 18658 11220 18659
spec 19544 19498 19545
subst 19513 19515 19413 19541 19546
refl 19509
law 19548
subst 19512 19508 19413 19547 19549
+ 17 11984
+ 8283 25
= 19551 19552
spec 18658 64 18659
spec 19553 19499 19554
subst 19507 19509 19414 19550 19555
+ 8285 19491
+ 5 19557
+ 19032 19494
+ 17 19559
= 19560 25
= 19559 1
+ 8285 19490
+ 64 19563
+ 19032 19493
+ 8283 19565
= 19566 11984
= 19565 1
+ 8285 19179
+ 11220 19569
+ 19032 19181
+ 11266 19571
= 19572 11295
= 19571 1
+ 8285 19014
+ 19011 19575
+ 19032 19036
+ 19033 19577
= 19578 19060
spec 19085 19014 19086
refl 19576
law 19581
subst 19579 19575 19497 19580 19582
+ 19032 19060
+ 19033 19083
= 19584 19585
+ 11232 8
+ 11232 1
+ 5 19588
= 19587 19589
all 19590
spec 34 8285 2789
spec 19591 19011 19592
spec 19586 19014 19593
subst 19574 19576 19498 19583 19594
refl 19570
law 19596
subst 19573 19569 19498 19595 19597
+ 19032 11295
+ 11266 19083
= 19599 19600
spec 19591 11220 19592
spec 19601 19179 19602
subst 19568 19570 19499 19598 19603
refl 19564
law 19605
subst 19567 19563 19499 19604 19606
+ 19032 11984
+ 8283 19083
= 19608 19609
spec 19591 64 19592
spec 19610 19490 19611
subst 19562 19564 19500 19607 19612
refl 19558
law 19614
subst 19561 19557 19500 19613 19615
+ 19416 1
+ 17 19083
= 19617 19618
spec 18343 8285 18344
spec 19619 19491 19620
subst 19496 19558 19501 19616 19621
subst 19496 19501 19414 19556 19622
* 51 19070
* 19483 19070
+ 19624 19625
* 51 19416
* 19486 19416
+ 19627 19628
= 19629 1
+ 19070 19625
+ 19416 19628
= 19632 19617
= 19628 1
+ 11220 19014
+ 19367 19635
+ 11266 19036
+ 19369 19637
= 19638 1
+ 19011 19635
+ 64 19640
+ 19033 19637
+ 8283 19642
= 19643 11984
+ 19033 11295
+ 11266 19060
= 19645 19646
+ 19122 1
+ 5 19648
= 19125 19649
all 19650
spec 34 19011 2789
spec 19651 11220 19652
spec 19647 19014 19653
refl 19641
law 19655
subst 19644 19640 19490 19654 19656
spec 19372 19635 19373
subst 19639 19641 19491 19657 19658
* 8317 19070
+ 19377 19660
* 5 19416
* 11230 19416
+ 19662 19663
= 19664 1
+ 19367 19660
+ 19369 19663
= 19667 19370
= 19663 1
* 8317 5
* 8317 8285
+ 19670 19671
* 11230 17
* 11230 19032
+ 19673 19674
= 19675 1
+ 11220 19671
+ 11266 19674
= 19678 11295
= 19674 1
* 112 8285
* 1 19681
* 127 19032
* 5 19683
= 19684 59
= 19683 1
* 419 112
* 4296 127
= 19688 11809
refl 19687
law 19690
subst 19689 419 8285 19388 19691
= 1 19688
* 4296 1
* 127 324
= 19694 19695
spec 11717 17 11718
spec 19696 112 19697
subst 19693 19687 19681 19698 19691
subst 19686 19687 19235 19692 19699
subst 19686 19235 19013 19249 19700
refl 19682
law 19702
subst 19685 19681 19013 19701 19703
* 11230 1
* 5 4385
= 19705 19706
spec 85 112 11765
spec 19707 8285 19708
subst 19680 19682 19014 19704 19709
refl 19677
law 19711
subst 19679 19671 19014 19710 19712
+ 1 19674
= 19675 19714
= 19673 1
* 1 148
* 5 146
= 19718 59
spec 19386 5 19387
refl 19717
law 19721
subst 19719 148 11219 19720 19722
spec 19707 5 19708
subst 19716 19717 11220 19723 19724
refl 19672
law 19726
subst 19715 19670 11220 19725 19727
subst 19676 19677 19635 19713 19728
* 11230 25
+ 19673 19705
= 19730 19731
* 8278 8
* 8278 5
* 8278 1
+ 19734 19735
= 19733 19736
all 19737
spec 74 8317 2789
spec 19738 5 19739
spec 19732 8285 19740
subst 19669 19672 19635 19729 19741
refl 19666
law 19743
subst 19668 19660 19635 19742 19744
+ 1 19663
= 19664 19746
refl 19661
law 19748
subst 19747 19377 19367 19382 19749
subst 19665 19666 19636 19745 19750
* 19486 1
+ 59 19705
= 19752 19753
spec 79 8317 18508
spec 19754 19070 19755
subst 19634 19661 19636 19751 19756
subst 19634 19636 19491 19659 19757
refl 19631
law 19759
subst 19633 19625 19491 19758 19760
+ 1 19628
= 19629 19762
= 19627 1
* 51 8285
+ 233 19765
* 51 19032
+ 10585 19767
= 19768 1
+ 5 19765
+ 17 19767
= 19771 25
spec 56 8285 2789
refl 19770
law 19774
subst 19772 19765 8285 19773 19775
+ 1 19767
= 19768 19777
refl 19766
law 19779
subst 19778 233 5 12053 19780
subst 19769 19770 19070 19776 19781
* 51 25
+ 10585 55
= 19783 19784
spec 11886 5 11887
spec 19785 8285 19786
subst 19764 19766 19070 19782 19787
refl 19626
law 19789
subst 19763 19624 19070 19788 19790
subst 19630 19631 19492 19761 19791
* 19487 1
+ 55 19752
= 19793 19794
spec 10649 19483 10650
spec 19795 19070 19796
subst 19489 19626 19492 19792 19797
subst 19489 19492 19414 19623 19798
* 19484 516
* 19487 19007
= 19801 19793
refl 19800
law 19803
subst 19802 516 19070 19392 19804
* 1 19007
= 19008 19806
= 737 1
+ 19483 51
+ 19486 51
= 19810 1
+ 51 8317
+ 1 19812
+ 5 302
= 19814 10287
spec 34 1 2789
spec 33 51 19816
spec 19815 8317 19817
+ 8317 51
+ 1 19819
+ 11230 51
+ 5 19821
= 19822 8
+ 11230 1
+ 1 11230
= 19824 19825
spec 15 8317 2789
spec 19826 51 19827
refl 19820
law 19829
subst 19823 19819 19812 19828 19830
+ 19486 1
+ 5 19824
= 19832 19833
spec 22 8317 18384
spec 19834 51 19835
subst 19811 19820 19813 19831 19836
subst 19811 19813 19484 19818 19837
s 19483
= 1 19810
+ 19483 0
s 19841
+ 19486 0
s 19843
= 19844 193
add0 19483
law 19846
refl 19842
law 19848
subst 19845 19841 19483 19847 19849
addS 19483 0
law 19851
subst 19811 19842 19839 19850 19852
refl 19809
law 19854
subst 19840 19809 19839 19853 19855
= 737 193
= 639 1
* 19154 1
* 3211 5
= 19860 1
+ 55 324
+ 233 19210
= 19863 1
+ 1 324
+ 5 19210
= 19866 8
spec 19386 1 19387
refl 19865
law 19869
subst 19867 324 8317 19868 19870
+ 1 19210
= 19863 19872
refl 19862
law 19874
subst 19873 55 1 12434 19875
subst 19864 19865 19483 19871 19876
* 3211 1
+ 55 4385
= 19878 19879
spec 10649 112 10650
spec 19880 1 19881
subst 19861 19862 19483 19877 19882
= 639 64
refl 374
law 19885
subst 19884 369 19154 19360 19886
subst 19858 19859 19483 19883 19887
refl 515
law 19889
subst 19857 374 19483 19888 19890
subst 19808 19839 19809 19856 19891
subst 19808 19809 19484 19838 19892
refl 517
law 19894
subst 19807 515 19484 19893 19895
subst 19482 19800 19485 19805 19896
subst 19482 19485 19414 19799 19897
refl 518
law 19899
subst 19481 517 19414 19898 19900
subst 19010 19415 19020 19480 19901
subst 19010 19020 522 19410 19902
gen 19903
gen 19904
gen 19905
gen 19906
mp 527 19006 19907
intro 19908
imp 494 17837
all 19910
imp 19911 89
all 19912
imp 19913 89
imp 204 19914
all 19915
spec 19915 1 2789
spec 92 1 2789
mp 92 19917 19918
intro 19919
imp 373 17837
all 19921
imp 19922 89
all 19923
imp 19924 89
imp 450 19925
imp 19915 19926
all 19927
imp 1240 505
all 19929
imp 19930 89
all 19931
imp 19932 89
imp 97 19933
ind 19915
* 6 112
s 19936
* 19937 1
* 253 0
s 19939
= 19938 19940
imp 19941 89
all 19942
imp 19943 89
imp 1240 19944
all 19945
spec 19931 0 2789
spec 181 1 2789
imp 97 186
imp 251 19949
all 14757
spec 125 193 2789
spec 19951 0 19952
spec 19950 1 19953
mp 1240 19954 2789
mp 97 19955 5953
mp 180 19948 19956
intro 19957
dne 19958
intro 19959
gen 19960
mp 19946 19947 19961
intro 19962
intro 19963
mp 19934 19935 19964
spec 17087 5 17088
mp 102 19966 17090
mp 450 19967 2789
mp 204 2789 19968
* 16583 17
s 19970
= 17847 19971
imp 19972 89
all 19973
imp 19974 89
imp 7745 19975
all 19976
imp 19977 89
all 19978
imp 19979 89
* 455 5
= 19981 18026
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
all 19986
* 585 5
= 19988 18037
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 2420 19995
imp 7564 19996
imp 16581 19997
imp 16574 19998
imp 16152 16631
imp 315 20000
all 20001
* 756 5
s 18062
= 20003 20004
imp 20005 89
all 20006
imp 20007 89
imp 20008 89
all 20009
imp 20010 89
imp 450 20011
imp 3612 20012
imp 20002 20013
imp 16627 20014
all 20015
= 302 590
imp 20017 89
all 20018
imp 20019 89
= 59 761
imp 20021 89
all 20022
imp 20023 89
imp 434 20024
imp 315 20025
all 20026
* 789 5
* 15886 1
s 20029
= 20028 20030
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 450 20037
imp 446 20038
imp 20027 20039
imp 20020 20040
all 20041
all 20042
spec 471 112 2789
spec 20043 17 20044
spec 20016 17 20045
spec 19999 5 20046
mp 430 20047 2789
mp 442 20048 2789
spec 92 17 2789
mp 7508 20049 20050
mp 811 20051 2789
= 7 634
imp 20053 89
all 20054
imp 20055 89
* 18167 17
s 20057
= 18195 20058
imp 20059 89
all 20060
imp 20061 89
imp 20056 20062
all 20063
imp 20064 89
all 20065
imp 20066 89
= 7 844
imp 20068 89
all 20069
imp 20070 89
* 16840 1
* 16871 17
s 20073
= 20072 20074
imp 20075 89
all 20076
imp 20077 89
imp 20071 20078
all 20079
imp 20080 89
all 20081
imp 20082 89
* 127 20058
+ 20084 17
* 18167 20085
s 20086
= 18195 20087
imp 20088 89
all 20089
imp 20090 89
imp 20056 20091
all 20092
* 17 18026
+ 20094 1
spec 20081 20095 2789
* 789 1
= 20097 5
imp 20098 89
all 20099
imp 20100 89
s 18268
* 17896 20102
* 112 20102
+ 20104 5
* 16583 20105
s 20106
= 1 20087
* 18167 1
s 20109
* 127 20110
+ 20111 1
* 18167 20112
s 20113
* 18169 20110
= 20114 20115
* 16871 1
s 20117
* 5 20118
+ 20119 1
* 16871 20120
s 20121
* 16871 5
s 20123
* 20124 20118
= 20122 20125
all 20126
spec 482 16583 2789
spec 20127 112 20128
spec 20116 5 20129
refl 20107
law 20131
subst 20108 20107 20103 20130 20132
imp 6337 89
* 18169 20058
= 18195 20135
imp 20136 89
all 20137
imp 20138 89
* 16871 435
s 20140
= 20097 20141
imp 20142 89
all 20143
imp 20144 89
* 20141 5
= 20097 20146
imp 20147 89
all 20148
imp 20149 89
imp 20145 20150
= 18119 17
imp 20152 89
all 20153
imp 20154 89
= 18119 69
imp 20156 89
all 20157
imp 20158 89
imp 20155 20159
all 20160
* 193 583
s 20162
spec 335 20163 2789
spec 20161 17896 20164
spec 20151 20102 20165
= 20072 20141
imp 20167 89
all 20168
imp 20169 89
imp 2618 20170
spec 20171 1 2789
spec 209 127 17788
spec 338 1 2789
spec 337 127 20174
mp 20056 20175 2789
mp 4946 20173 20176
mp 20134 20177 2789
mp 2146 20172 20178
mp 18199 20166 20179
mp 20139 2789 20180
intro 20181
* 16871 112
s 20183
* 20141 20184
= 20072 20185
imp 20186 89
all 20187
imp 20188 89
subst 4387 1 127 2789 4499
* 844 761
s 20191
* 20192 1
= 20193 5
imp 20194 89
all 20195
imp 20196 89
* 20102 17896
= 1 20135
* 18169 1
* 1 18169
= 20200 20201
spec 66 17896 2789
spec 20202 20102 20203
refl 20103
law 20205
subst 20199 20103 20198 20204 20206
* 15856 1
= 20208 20058
imp 20209 89
all 20210
imp 20211 89
= 20193 20184
imp 20213 89
all 20214
imp 20215 89
* 20184 5
= 20193 20217
imp 20218 89
all 20219
imp 20220 89
imp 20216 20221
* 948 794
s 20223
* 20224 1
= 20225 17
imp 20226 89
all 20227
imp 20228 89
= 20225 69
imp 20230 89
all 20231
imp 20232 89
imp 20229 20233
all 20234
spec 335 15827 2789
spec 20235 20102 20236
spec 20222 17896 20237
* 15827 17
= 20239 20102
spec 20210 17 2789
mp 20240 20241 2789
intro 20242
mp 20212 20238 20243
subst 20197 20198 20103 20207 20244
subst 20189 127 1 20190 20245
mp 20139 2789 20246
intro 20247
mp 20134 20182 20248
intro 20249
dne 20250
subst 20101 20103 20107 20133 20251
intro 20252
gen 20253
mp 20093 20096 20254
intro 20255
mp 20083 2789 20256
intro 20257
gen 20258
mp 19984 2789 20259
intro 20260
dne 20261
mp 20067 2789 20262
intro 20263
gen 20264
mp 19987 20052 20265
intro 20266
dne 20267
mp 19980 2789 20268
intro 20269
gen 20270
mp 19913 19969 20271
intro 20272
dne 20273
intro 20274
intro 20275
gen 20276
mp 19928 19965 20277
mp 19916 19920 20278
intro 20279
intro 20280
gen 20281
gen 20282
mp 514 19909 20283
intro 20284
s 148
* 17 20286
+ 20287 5
* 112 20288
s 20289
= 20290 1
* 17 17
* 5 20292
* 1 20293
+ 11995 8283
+ 20294 20295
+ 51 20296
s 419
* 20298 20286
= 1 20299
= 20299 1
+ 51 8283
+ 51 11995
* 20302 20303
+ 51 8285
+ 51 11219
* 20305 20306
= 20307 1
+ 20294 8283
+ 20303 20309
* 5 19013
+ 20311 8285
+ 20306 20312
= 20313 1
+ 11995 20309
+ 51 20315
+ 11219 20312
+ 51 20317
= 20318 302
+ 20311 1
+ 11219 20320
+ 11219 1
+ 20311 20322
= 20321 20323
+ 11265 8
+ 11265 1
+ 5 20326
= 20325 20327
all 20328
spec 34 11995 2789
spec 20329 20294 20330
spec 20324 8283 20331
refl 20316
law 20333
subst 20319 20315 20296 20332 20334
+ 20306 1
+ 51 20322
= 20336 20337
spec 10289 11995 10290
spec 20338 20309 20339
subst 20314 20316 20297 20335 20340
* 51 20303
* 8283 20303
+ 20342 20343
* 51 20306
* 8285 20306
+ 20345 20346
= 20347 1
+ 20303 20343
+ 20306 20346
= 20350 20336
= 20346 1
+ 8283 20294
+ 8285 1
+ 1 8285
= 20354 20355
spec 15 8283 2789
spec 20356 20294 20357
* 8283 11995
+ 19306 20359
* 8285 51
* 8285 11219
+ 20361 20362
= 20363 1
+ 8283 20359
+ 8285 20362
= 20366 20354
= 20362 1
* 1 20292
* 5 20369
* 5 19012
* 17 20371
= 20372 1
* 64 20292
spec 11952 20292 11953
* 59 20292
* 69 19012
* 1 19012
= 20377 20378
refl 20376
law 20380
subst 20379 59 64 11998 20381
= 1 20377
spec 84 20292 12003
subst 20383 20376 20370 20384 20381
subst 20373 20376 20374 20382 20385
subst 20373 20374 20294 20375 20386
* 17 11995
* 5 20388
* 112 11219
* 17 20390
= 20391 70
= 20390 1
* 11995 17
* 11219 1
* 5 324
= 20395 20396
spec 85 17 11765
spec 20397 17 20398
* 70 17
* 148 112
= 20401 8317
spec 8340 1 8341
refl 20400
law 20404
subst 20402 70 11995 20403 20405
= 1 20401
spec 19246 1 19247
spec 8308 17 20408
subst 20407 20400 20388 20409 20405
subst 20393 20400 20394 20406 20410
subst 20393 20394 20369 20399 20411
refl 20389
law 20413
subst 20392 20388 20369 20412 20414
spec 8351 11995 8352
subst 20368 20389 20370 20415 20416
subst 20368 20370 20294 20387 20417
refl 20365
law 20419
subst 20367 20359 20294 20418 20420
+ 1 20362
= 20363 20422
spec 53 8283 2789
refl 20360
law 20425
subst 20423 19306 8283 20424 20426
subst 20364 20365 20353 20421 20427
* 8285 302
+ 20361 8349
= 20429 20430
* 19032 8
* 19032 5
+ 20433 19240
= 20432 20434
all 20435
spec 74 8283 2789
spec 20436 51 20437
spec 20431 11995 20438
subst 20352 20360 20353 20428 20439
subst 20352 20353 20309 20358 20440
refl 20349
law 20442
subst 20351 20343 20309 20441 20443
+ 1 20346
= 20347 20445
= 20345 1
* 51 51
* 51 11995
+ 20448 20449
* 51 11219
+ 20448 20451
= 20452 1
+ 51 20449
+ 51 20451
= 20455 302
spec 56 11995 2789
refl 20454
law 20458
subst 20456 20449 11995 20457 20459
+ 1 20451
= 20452 20461
spec 56 51 2789
refl 20450
law 20464
subst 20462 20448 51 20463 20465
subst 20453 20454 20303 20460 20466
* 51 302
+ 20448 55
= 20468 20469
spec 11886 51 11887
spec 20470 11995 20471
subst 20447 20450 20303 20467 20472
refl 20344
law 20474
subst 20446 20342 20303 20473 20475
subst 20348 20349 20310 20444 20476
* 20305 1
+ 55 8349
= 20478 20479
spec 10649 8283 10650
spec 20480 20303 20481
subst 20308 20344 20310 20477 20482
subst 20308 20310 20297 20341 20483
* 20302 473
* 20305 20286
= 20486 20478
= 20286 1
+ 11995 51
+ 1 11219
= 20322 20490
spec 15 11995 2789
spec 20491 51 20492
s 11995
+ 11219 51
= 1 20495
= 20495 1
+ 11995 0
s 20498
+ 11219 0
s 20500
= 20501 193
add0 11995
law 20503
refl 20499
law 20505
subst 20502 20498 11995 20504 20506
addS 11995 0
law 20508
subst 20497 20499 20494 20507 20509
refl 20489
law 20511
subst 20496 20489 20494 20510 20512
= 20286 193
refl 473
law 20515
subst 20514 70 11995 20403 20516
subst 20488 20494 20489 20513 20517
subst 20488 20489 20303 20493 20518
refl 20485
law 20520
subst 20487 473 20303 20519 20521
* 1 20286
= 20299 20523
= 20298 1
+ 8283 51
spec 20356 51 20357
s 8283
+ 8285 51
= 1 20529
= 20529 1
+ 8283 0
s 20532
+ 8285 0
s 20534
= 20535 193
add0 8283
law 20537
refl 20533
law 20539
subst 20536 20532 8283 20538 20540
addS 8283 0
law 20542
subst 20531 20533 20528 20541 20543
refl 20526
law 20545
subst 20530 20526 20528 20544 20546
= 20298 193
refl 478
law 20549
subst 20548 69 8283 8342 20550
subst 20525 20528 20526 20547 20551
subst 20525 20526 20302 20527 20552
refl 479
law 20554
subst 20524 478 20302 20553 20555
subst 20301 20485 20304 20522 20556
subst 20301 20304 20297 20484 20557
subst 20300 479 20297 20558 20555
+ 20296 51
+ 11219 8285
+ 20311 20561
+ 20562 51
= 20563 1
+ 51 20295
+ 20294 20565
+ 20311 302
+ 51 20320
= 20567 20568
* 17 19035
+ 20570 8
+ 20570 1
+ 5 20572
= 20571 20573
all 20574
spec 34 20294 2789
spec 20575 51 20576
spec 20569 20295 20577
+ 20295 51
+ 20294 20579
+ 20561 51
+ 20311 20581
= 20582 20320
= 20581 1
+ 11995 20302
+ 11219 302
= 20586 20337
spec 20329 51 20330
spec 20587 8283 20588
+ 11995 20526
+ 11219 20529
= 20591 20322
refl 20590
law 20593
subst 20592 20526 20302 20527 20594
+ 20561 1
+ 11219 20354
= 20596 20597
+ 11265 5
+ 20599 1
= 20600 20325
all 20601
spec 23 11995 2789
spec 20602 8283 20603
spec 20598 51 20604
subst 20584 20590 20585 20595 20605
subst 20584 20585 20565 20589 20606
refl 20580
law 20608
subst 20583 20579 20565 20607 20609
+ 20562 1
+ 20311 20596
= 20611 20612
+ 20570 5
+ 20614 1
= 20615 20571
all 20616
spec 23 20294 2789
spec 20617 20295 20618
spec 20613 51 20619
subst 20564 20580 20566 20610 20620
subst 20564 20566 20297 20578 20621
s 20296
= 1 20563
+ 20296 0
s 20625
+ 20562 0
s 20627
= 20628 193
add0 20296
law 20630
refl 20626
law 20632
subst 20629 20625 20296 20631 20633
addS 20296 0
law 20635
subst 20564 20626 20623 20634 20636
refl 20560
law 20638
subst 20624 20560 20623 20637 20639
= 20290 193
= 20289 1
* 1 8283
+ 20643 5
+ 1 20644
* 17 20645
* 5 8285
+ 20647 17
+ 5 20648
* 112 20649
= 20650 1
* 17 20644
+ 70 20652
* 112 20648
+ 148 20654
= 20655 1
+ 11995 20652
+ 11219 20654
= 20658 20322
= 20654 1
* 17 20643
+ 20661 69
* 112 20647
+ 20663 419
= 20664 1
+ 20294 69
+ 20311 419
= 20667 20320
refl 20666
law 20669
subst 20668 69 8283 8342 20670
+ 1 419
= 20664 20672
= 20663 1
* 17 8283
* 1 20675
* 5 19681
= 20677 59
= 19681 1
* 8283 17
spec 8351 17 8352
* 69 17
= 19687 8317
refl 20682
law 20684
subst 20683 69 8283 8342 20685
= 1 19687
* 419 1
* 112 70
= 20688 20689
spec 19246 5 19247
spec 20690 17 20691
subst 20687 20682 20675 20692 20685
subst 20679 20682 20680 20686 20693
subst 20679 20680 20293 20681 20694
refl 20676
law 20696
subst 20678 20675 20293 20695 20697
* 11995 8283
spec 20397 8283 20398
* 70 8283
* 148 8285
= 20702 19011
refl 20701
law 20704
subst 20703 70 11995 20403 20705
= 1 20702
spec 8308 8283 20408
subst 20707 20701 20661 20708 20705
subst 20674 20701 20699 20706 20709
subst 20674 20699 20676 20700 20710
subst 20674 20676 20294 20698 20711
refl 20662
law 20713
subst 20673 20661 20294 20712 20714
subst 20665 20666 20309 20671 20715
+ 20647 1
* 112 20717
+ 20663 324
= 20718 20719
spec 19213 20643 19214
spec 20720 5 20721
subst 20660 20662 20309 20716 20722
refl 20657
law 20724
subst 20659 20652 20309 20723 20725
+ 1 20654
= 20655 20727
refl 20653
law 20729
subst 20728 70 11995 20403 20730
subst 20656 20657 20315 20726 20731
spec 19213 1 19214
spec 12415 20644 20733
subst 20651 20653 20315 20732 20734
subst 20651 20315 20296 20332 20735
= 20289 324
= 20288 1
+ 20644 1
+ 20648 5
= 20740 1
+ 20643 13
+ 20647 8
+ 5 20717
= 20743 20744
* 17 19032
+ 20746 8
+ 20746 1
+ 5 20748
= 20747 20749
all 20750
spec 34 20643 2789
spec 20751 1 20752
spec 20745 5 20753
+ 20643 8
+ 20647 18
= 20756 20717
refl 20755
law 20758
subst 20757 8 13 18616 20759
+ 20648 1
+ 20647 25
= 20761 20762
+ 20746 5
+ 20764 1
= 20765 20747
all 20766
spec 23 20643 2789
spec 20767 5 20768
spec 20763 1 20769
subst 20741 20755 20742 20760 20770
subst 20741 20742 20645 20754 20771
= 20288 13
= 20287 1
* 5 20303
* 17 20306
= 20776 1
+ 5 20643
spec 17810 20643 17811
* 5 11995
+ 8144 20780
* 17 11219
+ 18437 20782
= 20783 1
+ 5 20780
+ 17 20782
= 20786 25
= 20782 1
* 64 17
spec 11952 17 11953
* 59 17
* 69 112
= 20792 8317
refl 20791
law 20794
subst 20793 59 64 11998 20795
= 1 20792
spec 84 17 12003
subst 20797 20791 20780 20798 20795
subst 20788 20791 20789 20796 20799
subst 20788 20789 20643 20790 20800
refl 20785
law 20802
subst 20787 20780 20643 20801 20803
+ 1 20782
= 20783 20805
refl 20781
law 20807
subst 20806 8144 5 18455 20808
subst 20784 20785 20778 20804 20809
spec 18462 11995 18463
subst 20777 20781 20778 20810 20811
subst 20777 20778 20644 20779 20812
= 20287 70
refl 474
law 20815
subst 20814 473 20303 20519 20816
subst 20774 20775 20644 20813 20817
refl 475
law 20819
subst 20773 474 20644 20818 20820
subst 20738 20739 20645 20772 20821
refl 476
law 20823
subst 20737 475 20645 20822 20824
subst 20642 20646 20296 20736 20825
refl 477
law 20827
subst 20641 476 20296 20826 20828
subst 20291 20623 20560 20640 20829
subst 20291 20560 20297 20622 20830
subst 20291 20297 479 20559 20831
gen 20832
gen 20833
gen 20834
mp 483 20285 20835
intro 20836
* 15217 5
* 15827 1
s 20839
= 20838 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
= 58 435
imp 20848 89
all 20849
spec 16580 193 2789
spec 306 1 2789
mp 306 20851 20852
imp 706 186
imp 4805 20854
spec 19951 17 19952
spec 20855 112 20856
+ 193 5
= 20858 17
spec 492 5 2789
+ 6 17
= 20861 1
+ 51 13
+ 168 5
= 1 20864
= 20864 1
+ 3803 5
= 20867 1
+ 51 18
= 20869 302
refl 10287
law 20871
subst 20870 8 13 18616 20872
+ 3803 1
+ 51 25
= 20874 20875
spec 10289 5 10290
spec 20876 1 20877
subst 20868 10287 20863 20873 20878
= 20864 13
= 168 1
+ 5 51
spec 17810 51 17811
+ 17 51
= 1 20884
= 20884 1
s 7928
s 7930
= 20888 193
refl 20887
law 20890
subst 20889 7928 5 8139 20891
addS 5 0
law 20893
subst 20886 20887 6 20892 20894
refl 20882
law 20896
subst 20885 20882 6 20895 20897
subst 20881 20882 4855 20883 20898
refl 7
law 20900
subst 20880 6 4855 20899 20901
subst 20866 10286 20863 20879 20902
subst 20865 7 20863 20903 20901
+ 302 5
spec 10289 1 10290
spec 10288 5 20906
= 20861 42
= 6 1
+ 1 51
spec 15 1 2789
spec 14 51 20911
= 1 20882
= 20882 1
s 14797
= 20887 193
refl 20915
law 20917
subst 20916 14797 1 14811 20918
addS 1 0
law 20920
subst 20914 20915 193 20919 20921
refl 20910
law 20923
subst 20913 20910 193 20922 20924
subst 20909 20910 302 20912 20925
refl 20858
law 20927
subst 20908 193 302 20926 20928
subst 20862 20905 20863 20907 20929
subst 20862 20863 7 20904 20930
subst 20862 7 17 2789 20931
mp 20859 20860 20932
intro 20933
mp 494 20857 20934
mp 1780 20935 2789
mp 2420 20853 20936
* 16726 5
s 20208
= 20938 20939
imp 20940 89
all 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
* 15217 1
* 15216 15216
* 15216 20948
s 20949
= 20947 20950
imp 20951 89
all 20952
= 302 15216
imp 20954 89
all 20955
imp 20956 89
spec 417 451 2789
spec 9281 435 9282
mp 9271 20959 9284
mp 16627 20960 2789
mp 20957 20958 20961
* 634 761
s 20963
* 20964 5
s 20193
= 20965 20966
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
all 20971
imp 20972 89
* 632 17
* 632 16725
* 20974 20975
+ 20976 5
* 16726 20977
= 20978 20939
imp 20979 89
all 20980
imp 20981 89
* 369 15216
* 13335 20983
+ 20984 1
spec 20971 20985 2789
* 15217 20985
* 15827 20984
s 20988
= 20987 20989
spec 20980 20984 2789
= 20978 1
* 15217 20984
+ 20993 20947
* 16726 20976
+ 20995 20938
= 20996 1
+ 20993 20950
* 16725 16725
* 16725 20999
s 21000
+ 20995 21001
= 21002 1
* 584 20984
s 21004
+ 20993 21005
* 15765 20976
s 21007
+ 20995 21008
= 21009 1
+ 15217 584
* 21011 20984
s 21012
+ 16726 15765
* 21014 20976
s 21015
* 1 20976
s 21017
= 21016 21018
= 1 15856
= 15856 1
+ 369 168
* 21022 583
s 21023
+ 632 369
* 21025 590
s 21026
= 21027 1
+ 15216 584
s 21029
= 1 21014
+ 16726 1
+ 16725 1
s 21033
= 21032 21034
spec 11 15216 2789
spec 21035 584 21036
refl 21011
law 21038
subst 21031 21011 21030 21037 21039
= 21027 193
* 21025 1
+ 642 374
= 21042 21043
+ 634 5
* 21045 1
+ 9410 59
= 21046 21047
all 21048
spec 80 369 2789
spec 21049 168 21050
spec 21044 583 21051
refl 21024
law 21053
subst 21041 21023 21029 21052 21054
subst 21028 21030 21011 21040 21055
s 9080
= 15856 21057
s 1465
= 1 21025
addS 369 17
law 21061
refl 21022
law 21063
subst 21060 21022 21059 21062 21064
= 634 193
+ 632 112
= 1 21067
refl 1465
law 21069
subst 21068 1465 127 2789 21070
refl 632
law 21072
subst 21066 127 1465 21071 21073
subst 18590 21059 21022 21065 21074
refl 15827
law 21076
subst 21058 632 21022 21075 21077
subst 21021 21024 21011 21056 21078
subst 21020 15827 21011 21079 21077
refl 21013
law 21081
subst 21019 21011 15827 21080 21082
+ 20993 21004
s 21084
+ 20995 21007
s 21086
= 21087 193
= 1 21015
* 21014 1
* 16726 1
* 15765 1
+ 21091 21092
= 21090 21093
+ 20964 5
* 21095 1
* 20964 1
+ 21097 59
= 21096 21098
all 21099
spec 80 15217 2789
spec 21100 584 21101
spec 21094 20984 21102
refl 21012
law 21104
subst 21089 21012 21084 21103 21105
refl 21085
law 21107
subst 21088 21084 21012 21106 21108
addS 20993 21004
law 21110
subst 21010 21085 21013 21109 21111
subst 21010 21013 20989 21083 21112
+ 20995 193
= 21002 21114
= 1 21007
= 21007 1
* 168 13335
* 583 20983
* 21118 21119
* 590 20975
* 1 21121
= 21122 21000
* 369 20974
= 1 21124
= 21124 1
* 369 267
* 632 14981
= 21128 642
refl 21127
law 21130
subst 21129 267 583 2789 21131
+ 20647 11219
+ 8283 21133
+ 5 21134
= 1 21128
= 21128 1
+ 5 8283
* 19154 21138
* 3211 19015
= 21140 1
+ 21138 21133
+ 19015 1
+ 17 20354
= 21143 21144
spec 18343 8283 18344
spec 21145 21133 21146
* 51 21138
* 112 21138
+ 21148 21149
* 51 19015
* 127 19015
+ 21151 21152
= 21153 1
+ 21138 21149
+ 19015 21152
= 21156 21143
= 21152 1
+ 11219 20647
+ 1 11265
= 20326 21160
spec 15 11219 2789
spec 21161 20647 21162
* 112 8283
+ 148 21164
* 127 8285
+ 146 21166
= 21167 1
+ 11219 21164
+ 11265 21166
= 21170 20326
= 21166 1
* 5 419
* 17 4296
= 21174 70
refl 21173
law 21176
subst 21175 419 8285 19388 21177
* 11219 17
* 11265 1
* 17 4385
= 21180 21181
spec 8309 112 8310
spec 21182 17 21183
* 148 17
* 146 112
= 21186 8317
refl 21185
law 21188
subst 21187 148 11219 19720 21189
= 1 21186
* 146 1
* 127 70
= 21192 21193
spec 11717 5 11718
spec 21194 17 21195
subst 21191 21185 21164 21196 21189
subst 21172 21185 21179 21190 21197
subst 21172 21179 21173 21184 21198
subst 21172 21173 20647 21178 21199
refl 21169
law 21201
subst 21171 21164 20647 21200 21202
+ 1 21166
= 21167 21204
refl 21165
law 21206
subst 21205 148 11219 19720 21207
subst 21168 21169 21159 21203 21208
* 127 25
+ 146 4385
= 21210 21211
* 435 8
+ 8313 11768
= 21213 21214
all 21215
spec 74 112 2789
spec 21216 5 21217
spec 21212 8283 21218
subst 21158 21165 21159 21209 21219
subst 21158 21159 21133 21163 21220
refl 21155
law 21222
subst 21157 21149 21133 21221 21223
+ 1 21152
= 21153 21225
= 21151 1
* 51 8283
+ 233 21228
+ 10585 19765
= 21230 1
+ 5 21228
+ 17 19765
= 21233 25
spec 56 8283 2789
refl 21232
law 21236
subst 21234 21228 8283 21235 21237
+ 1 19765
= 21230 21239
refl 21229
law 21241
subst 21240 233 5 12053 21242
subst 21231 21232 21138 21238 21243
spec 19785 8283 19786
subst 21227 21229 21138 21244 21245
refl 21150
law 21247
subst 21226 21148 21138 21246 21248
subst 21154 21155 21142 21224 21249
spec 19880 21138 19881
subst 21141 21150 21142 21250 21251
subst 21141 21142 21135 21147 21252
* 19154 267
* 3211 14981
= 21255 19878
= 14981 1
* 3803 5
* 19154 17
= 21259 1
+ 233 69
+ 10585 419
= 21262 1
+ 5 69
+ 17 419
= 21265 25
refl 21264
law 21267
subst 21266 69 8283 8342 21268
= 21262 20672
refl 21261
law 21271
subst 21270 233 5 12053 21272
subst 21263 21264 21138 21269 21273
= 19859 19862
spec 10649 17 10650
spec 21275 5 21276
subst 21260 21261 21138 21274 21277
= 14981 11995
= 369 1
spec 16263 51 16264
= 1 19343
= 19343 1
= 19347 193
add0 17
law 21285
refl 20888
law 21287
subst 21284 7930 17 21286 21288
addS 17 0
law 21290
subst 21283 20888 168 21289 21291
refl 20884
law 21293
subst 21282 20884 168 21292 21294
subst 21280 20884 3803 21281 21295
refl 267
law 21297
subst 21279 168 3803 21296 21298
subst 21257 21258 21138 21278 21299
refl 21254
law 21301
subst 21256 267 21138 21300 21302
* 1 14981
= 21128 21304
subst 21305 369 19154 19360 21131
subst 21137 21254 21139 21303 21306
subst 21137 21139 21135 21253 21307
subst 21136 21127 21135 21308 21131
+ 5 11219
* 3803 21310
+ 17 11265
* 19154 21312
= 21313 1
+ 8283 20647
+ 21310 21315
+ 8285 20746
+ 21312 21317
= 21318 1
+ 11219 21315
+ 5 21320
+ 11265 21317
+ 17 21322
= 21323 25
= 21322 1
+ 8283 21159
+ 11265 20746
+ 8285 21327
= 21328 20354
refl 21326
law 21330
subst 21329 21159 21133 21163 21331
+ 11265 20354
+ 8285 20326
= 21333 21334
+ 11221 8
+ 11221 1
+ 5 21337
= 21336 21338
all 21339
spec 34 11219 2789
spec 21340 8283 21341
spec 21335 20647 21342
subst 21325 21326 21134 21332 21343
refl 21321
law 21345
subst 21324 21320 21134 21344 21346
+ 21312 1
+ 17 20326
= 21348 21349
spec 18343 11219 18344
spec 21350 21315 21351
subst 21319 21321 21135 21347 21352
* 51 21310
* 17 21310
+ 21354 21355
* 51 21312
* 112 21312
+ 21357 21358
= 21359 1
+ 21310 21355
+ 21312 21358
= 21362 21348
= 21358 1
+ 69 20782
* 112 11265
+ 419 21366
= 21367 1
+ 8283 20782
+ 8285 21366
= 21370 20354
= 21366 1
* 8283 112
spec 8351 112 8352
* 419 127
= 21375 11809
refl 20792
law 21377
subst 21376 69 8283 8342 21378
= 1 21375
spec 20690 112 20691
subst 21380 20792 20782 21381 21378
subst 21372 20792 21373 21379 21382
subst 21372 21373 20647 21374 21383
refl 21369
law 21385
subst 21371 20782 20647 21384 21386
+ 1 21366
= 21367 21388
refl 21365
law 21390
subst 21389 69 8283 8342 21391
subst 21368 21369 21315 21387 21392
* 112 25
+ 419 324
= 21394 21395
spec 19213 5 19214
spec 21396 11219 21397
subst 21364 21365 21315 21393 21398
refl 21361
law 21400
subst 21363 21355 21315 21399 21401
+ 1 21358
= 21359 21403
= 21357 1
+ 233 20451
* 51 11265
+ 10585 21407
= 21408 1
+ 5 20451
+ 17 21407
= 21411 25
spec 56 11219 2789
refl 21410
law 21414
subst 21412 20451 11219 21413 21415
+ 1 21407
= 21408 21417
refl 21406
law 21419
subst 21418 233 5 12053 21420
subst 21409 21410 21310 21416 21421
spec 19785 11219 19786
subst 21405 21406 21310 21422 21423
refl 21356
law 21425
subst 21404 21354 21310 21424 21426
subst 21360 21361 21316 21402 21427
spec 21275 21310 21276
subst 21314 21356 21316 21428 21429
subst 21314 21316 21135 21353 21430
* 3803 13335
* 19154 20974
= 21433 19859
= 20974 1
* 19154 5
* 3211 17
= 21437 1
+ 233 148
+ 10585 146
= 21440 1
+ 5 148
+ 17 146
= 21443 25
refl 21442
law 21445
subst 21444 148 11219 19720 21446
+ 1 146
= 21440 21448
refl 21439
law 21450
subst 21449 233 5 12053 21451
subst 21441 21442 21310 21447 21452
spec 19880 5 19881
subst 21438 21439 21310 21453 21454
= 20974 11995
refl 13335
law 21457
subst 21456 369 19154 19360 21458
subst 21435 21436 21310 21455 21459
refl 21432
law 21461
subst 21434 13335 21310 21460 21462
* 1 20974
= 21124 21464
refl 21118
law 21466
subst 21465 168 3803 21296 21467
subst 21126 21432 21311 21463 21468
subst 21126 21311 21135 21431 21469
subst 21126 21135 21127 21309 21470
subst 21126 21127 15216 21132 21471
subst 21125 21118 15216 21472 21467
* 16725 1
= 21474 21000
= 1 21121
= 21121 1
* 583 369
* 21478 15216
* 590 632
* 21480 16725
* 1 16725
= 21481 21482
spec 9094 369 9095
refl 21479
law 21485
subst 21483 21478 15216 21484 21486
= 1 21481
* 21480 1
* 590 642
= 21489 21490
spec 9125 369 9126
spec 21491 15216 21492
subst 21488 21479 21119 21493 21486
subst 21477 21479 20948 21487 21494
refl 21119
law 21496
subst 21476 21119 20948 21495 21497
refl 20949
law 21499
subst 21475 20948 21119 21498 21500
subst 21123 15216 21118 21473 21501
* 20974 1
* 15765 21503
* 21124 8266
= 21504 21505
* 15811 59
* 639 12268
= 21507 21508
all 21509
* 10560 59
* 1386 70
= 21511 21512
all 21513
all 21514
spec 425 168 2789
spec 21515 583 21516
spec 21510 13335 21517
spec 21506 20983 21518
subst 21117 21120 20949 21502 21519
refl 21004
law 21521
subst 21116 21004 20949 21520 21522
refl 20998
law 21524
subst 21115 20949 21004 21523 21525
subst 21003 21006 20989 21113 21526
+ 20995 1
= 20996 21528
refl 20994
law 21530
subst 21529 20947 20950 2789 21531
subst 20997 20998 20989 21527 21532
+ 20976 1
* 16726 21534
+ 20995 21091
= 21535 21536
* 20964 8
+ 20965 21097
= 21538 21539
all 21540
spec 74 15217 2789
spec 21541 20984 21542
spec 21537 1 21543
subst 20992 20994 20989 21533 21544
mp 20990 20991 21545
intro 21546
mp 20982 20986 21547
intro 21548
mp 20973 2789 21549
intro 21550
gen 21551
mp 20953 20962 21552
intro 21553
dne 21554
mp 20946 2789 21555
intro 21556
gen 21557
mp 20850 20937 21558
intro 21559
dne 21560
mp 20847 2789 21561
intro 21562
gen 21563
mp 449 2789 21564
intro 21565
dne 21566
intro 21567
intro 21568
intro 21569
intro 21570
gen 21571
gen 21572
gen 21573
gen 21574
mp 472 20837 21575
intro 21576
* 4296 69
= 21578 1
* 112 83
* 112 69
* 127 21581
= 21582 1
* 112 11951
* 146 148
= 1 21585
spec 21194 70 21195
refl 421
law 21588
subst 21586 421 21584 21587 21589
= 21582 4385
= 21581 1
* 17 148
= 1 21593
= 21593 1
= 21593 70
refl 11951
law 21597
subst 21596 70 11995 20403 21598
subst 21595 20780 20643 20801 21599
subst 21594 11951 20643 21600 21598
* 17 64
= 21164 1
* 1 69
= 21173 59
refl 21604
law 21606
subst 21605 69 8283 8342 21607
* 11995 5
spec 20397 5 20398
* 70 5
= 21185 11995
refl 21611
law 21613
subst 21612 70 11995 20403 21614
= 1 21185
spec 8308 5 20408
subst 21616 21611 21602 21617 21614
subst 21603 21611 21609 21615 21618
subst 21603 21609 21604 21610 21619
subst 21603 21604 20643 21608 21620
= 21581 324
refl 83
law 21623
subst 21622 59 64 11998 21624
subst 21592 21602 20643 21621 21625
subst 21592 20643 11951 21601 21626
refl 21580
law 21628
subst 21591 83 11951 21627 21629
subst 21583 21584 421 21590 21630
spec 19696 59 19697
subst 21579 21580 421 21631 21632
gen 21633
gen 21634
gen 21635
gen 21636
mp 426 21577 21637
intro 21638
spec 408 1 2789
mp 315 21640 2789
* 17 20292
s 21642
= 1413 21643
imp 21644 89
all 21645
imp 21646 89
s 59
* 6 21648
= 21649 412
spec 21645 21648 2789
s 64
* 193 21652
* 1 1
* 1 21654
s 21655
= 21653 21656
subst 4298 5 193 2789 4383
* 6 5
s 21659
* 15453 21660
= 21661 1
+ 21654 21655
+ 21654 21663
+ 21654 21664
+ 1 21665
+ 1 21666
+ 1 21667
+ 51 21668
+ 51 21669
* 193 193
* 193 21671
s 21672
* 6 6
* 6 21674
s 21675
= 1 21676
= 21676 1
+ 21669 51
+ 410 411
+ 410 21680
+ 410 21681
+ 5 21682
+ 5 21683
+ 5 21684
+ 51 21685
+ 21686 51
= 21687 1
+ 21668 51
+ 51 21689
+ 21685 51
+ 51 21691
= 21692 302
= 21691 1
+ 51 21667
+ 1 21695
spec 19815 21667 19817
+ 21667 51
+ 1 21698
+ 21684 51
+ 5 21700
= 21701 8
= 21700 1
+ 51 21666
+ 1 21704
spec 19815 21666 19817
+ 21666 51
+ 1 21707
+ 21683 51
+ 5 21709
= 21710 8
= 21709 1
+ 51 21665
+ 1 21713
spec 19815 21665 19817
+ 21665 51
+ 1 21716
+ 21682 51
+ 5 21718
= 21719 8
= 21718 1
+ 51 21664
+ 21654 21722
+ 410 302
+ 410 1
+ 51 21725
= 21724 21726
+ 20292 8
+ 20292 1
+ 5 21729
= 21728 21730
all 21731
spec 34 21654 2789
spec 21732 51 21733
spec 21727 21664 21734
+ 21664 51
+ 21654 21736
+ 21681 51
+ 410 21738
= 21739 21725
= 21738 1
+ 51 21663
+ 21654 21742
spec 21727 21663 21734
+ 21663 51
+ 21654 21745
+ 21680 51
+ 410 21747
= 21748 21725
= 21747 1
+ 51 21655
+ 21654 21751
spec 21727 21655 21734
+ 21655 51
+ 21654 21754
+ 411 51
+ 410 21756
= 21757 21725
+ 411 1
+ 1 411
= 21759 21760
spec 15 21655 2789
spec 21761 51 21762
refl 21755
law 21764
subst 21758 21754 21751 21763 21765
+ 21680 1
+ 410 21759
= 21767 21768
+ 20292 5
+ 21770 1
= 21771 21728
all 21772
spec 23 21654 2789
spec 21773 21655 21774
spec 21769 51 21775
subst 21750 21755 21752 21766 21776
subst 21750 21752 21742 21753 21777
refl 21746
law 21779
subst 21749 21745 21742 21778 21780
+ 21681 1
+ 410 21767
= 21782 21783
spec 21773 21663 21774
spec 21784 51 21785
subst 21741 21746 21743 21781 21786
subst 21741 21743 21722 21744 21787
refl 21737
law 21789
subst 21740 21736 21722 21788 21790
+ 21682 1
+ 410 21782
= 21792 21793
spec 21773 21664 21774
spec 21794 51 21795
subst 21721 21737 21723 21791 21796
subst 21721 21723 21713 21735 21797
refl 21717
law 21799
subst 21720 21716 21713 21798 21800
+ 21683 1
+ 5 21792
= 21802 21803
spec 22 21665 18384
spec 21804 51 21805
subst 21712 21717 21714 21801 21806
subst 21712 21714 21704 21715 21807
refl 21708
law 21809
subst 21711 21707 21704 21808 21810
+ 21684 1
+ 5 21802
= 21812 21813
spec 22 21666 18384
spec 21814 51 21815
subst 21703 21708 21705 21811 21816
subst 21703 21705 21695 21706 21817
refl 21699
law 21819
subst 21702 21698 21695 21818 21820
+ 21685 1
+ 5 21812
= 21822 21823
spec 22 21667 18384
spec 21824 51 21825
subst 21694 21699 21696 21821 21826
subst 21694 21696 21669 21697 21827
refl 21690
law 21829
subst 21693 21689 21669 21828 21830
+ 21686 1
+ 51 21822
= 21832 21833
spec 10289 21668 10290
spec 21834 51 21835
subst 21688 21690 21670 21831 21836
s 21669
= 1 21687
+ 21669 0
s 21840
+ 21686 0
s 21842
= 21843 193
add0 21669
law 21845
refl 21841
law 21847
subst 21844 21840 21669 21846 21848
addS 21669 0
law 21850
subst 21688 21841 21838 21849 21851
refl 21679
law 21853
subst 21839 21679 21838 21852 21854
= 21676 193
= 21675 1
+ 1 21654
+ 1 21858
+ 51 21859
* 302 21860
+ 5 410
+ 5 21862
+ 51 21863
* 4855 21864
= 21865 1
+ 1 21664
+ 21860 21867
+ 5 21681
+ 21864 21869
= 21870 1
+ 21859 21867
+ 51 21872
+ 21863 21869
+ 51 21874
= 21875 302
= 21874 1
+ 21858 21867
+ 1 21878
+ 21862 21869
+ 5 21880
= 21881 8
= 21880 1
+ 21654 21867
+ 1 21884
+ 410 21869
+ 5 21886
= 21887 8
+ 410 8
+ 5 21725
= 21889 21890
spec 21732 1 21733
spec 21891 21664 21892
refl 21885
law 21894
subst 21888 21884 21666 21893 21895
+ 21862 1
= 21897 21890
spec 22 21654 18384
spec 21898 21867 21899
subst 21883 21885 21667 21896 21900
refl 21879
law 21902
subst 21882 21878 21667 21901 21903
+ 21863 1
+ 5 21897
= 21905 21906
spec 22 21858 18384
spec 21907 21867 21908
subst 21877 21879 21668 21904 21909
refl 21873
law 21911
subst 21876 21872 21668 21910 21912
+ 21864 1
+ 51 21905
= 21914 21915
spec 10289 21859 10290
spec 21916 21867 21917
subst 21871 21873 21669 21913 21918
* 51 21860
* 1 21860
+ 21920 21921
* 51 21864
* 5 21864
+ 21923 21924
= 21925 1
+ 21860 21921
+ 21864 21924
= 21928 21914
= 21924 1
* 1 21859
+ 52 21931
* 5 21863
+ 8144 21933
= 21934 1
+ 1 21931
+ 5 21933
= 21937 8
= 21933 1
* 1 21858
+ 21654 21940
* 5 21862
+ 410 21942
= 21943 21725
* 5 8
+ 410 59
= 21945 21946
spec 73 1 18483
spec 21947 21654 21948
refl 21941
law 21950
subst 21944 21940 21663 21949 21951
spec 21947 21858 21948
subst 21939 21941 21664 21952 21953
refl 21936
law 21955
subst 21938 21931 21664 21954 21956
+ 1 21933
= 21934 21958
refl 21932
law 21960
subst 21959 52 1 8147 21961
subst 21935 21936 21867 21957 21962
spec 18497 21859 18498
subst 21930 21932 21867 21963 21964
refl 21927
law 21966
subst 21929 21921 21867 21965 21967
+ 1 21924
= 21925 21969
= 21923 1
* 51 21859
+ 20448 21972
* 51 21863
+ 20448 21974
= 21975 1
+ 51 21972
+ 51 21974
= 21978 302
= 21974 1
* 51 21858
+ 55 21981
* 51 21862
+ 233 21983
= 21984 1
+ 1 21981
+ 5 21983
= 21987 8
= 21983 1
* 51 21654
+ 55 21990
* 51 410
+ 233 21992
= 21993 1
+ 1 21990
+ 5 21992
= 21996 8
spec 56 21654 2789
refl 21995
law 21999
subst 21997 21990 21654 21998 22000
+ 1 21992
= 21993 22002
refl 21991
law 22004
subst 22003 55 1 12434 22005
subst 21994 21995 21858 22001 22006
spec 11886 1 11887
spec 11885 21654 22008
subst 21989 21991 21858 22007 22009
refl 21986
law 22011
subst 21988 21981 21858 22010 22012
+ 1 21983
= 21984 22014
refl 21982
law 22016
subst 22015 55 1 12434 22017
subst 21985 21986 21859 22013 22018
spec 11885 21858 22008
subst 21980 21982 21859 22019 22020
refl 21977
law 22022
subst 21979 21972 21859 22021 22023
+ 1 21974
= 21975 22025
refl 21973
law 22027
subst 22026 20448 51 20463 22028
subst 21976 21977 21860 22024 22029
spec 20470 21859 20471
subst 21971 21973 21860 22030 22031
refl 21922
law 22033
subst 21970 21920 21860 22032 22034
subst 21926 21927 21868 21968 22035
spec 10649 1 10650
spec 10648 21860 22037
subst 21866 21922 21868 22036 22038
subst 21866 21868 21669 21919 22039
* 302 21671
* 4855 21674
= 22042 10646
= 21674 1
* 302 302
* 4855 4855
= 22046 1
+ 302 21858
spec 10288 21858 20906
* 1 302
+ 20468 22050
* 51 4855
* 5 4855
+ 22052 22053
= 22054 1
+ 302 22050
+ 4855 22053
= 22057 10286
= 22053 1
+ 52 21654
+ 8144 410
+ 1 410
= 22061 22062
refl 22060
law 22064
subst 22063 52 1 8147 22065
spec 18497 1 18498
subst 22059 22060 21858 22066 22067
refl 22056
law 22069
subst 22058 22050 21858 22068 22070
+ 1 22053
= 22054 22072
= 22052 1
+ 20448 233
= 22075 1
+ 51 55
+ 51 233
= 22078 302
refl 22077
law 22080
subst 22079 55 1 12434 22081
+ 1 233
= 22075 22083
refl 20469
law 22085
subst 22084 20448 51 20463 22086
subst 22076 22077 302 22082 22087
spec 20470 1 20471
subst 22074 20469 302 22088 22089
refl 22051
law 22091
subst 22073 20468 302 22090 22092
subst 22055 22056 22048 22071 22093
spec 10648 302 22037
subst 22047 22051 22048 22094 22095
subst 22047 22048 21860 22049 22096
* 302 193
* 4855 6
= 22099 10646
refl 22098
law 22101
subst 22100 193 302 20926 22102
* 1 6
= 21674 22104
refl 21671
law 22106
subst 22105 193 302 20926 22107
subst 22044 22098 22045 22103 22108
subst 22044 22045 21860 22097 22109
refl 22041
law 22111
subst 22043 21671 21860 22110 22112
* 1 21674
= 21675 22114
refl 21672
law 22116
subst 22115 193 302 20926 22117
subst 21857 22041 21861 22113 22118
subst 21857 21861 21669 22040 22119
refl 21673
law 22121
subst 21856 21672 21669 22120 22122
subst 21678 21838 21679 21855 22123
subst 21678 21679 21670 21837 22124
subst 21677 21673 21670 22125 22122
+ 51 302
+ 51 21858
* 22127 22128
+ 51 4855
+ 51 21862
* 22130 22131
= 22132 1
+ 1 21867
+ 51 22134
+ 22128 22135
+ 5 21869
+ 51 22137
+ 22131 22138
= 22139 1
+ 21858 22135
+ 51 22141
+ 21862 22138
+ 51 22143
= 22144 302
= 22143 1
+ 21654 22135
+ 1 22147
+ 410 22138
+ 5 22149
= 22150 8
= 22149 1
+ 21654 22134
+ 51 22153
+ 410 22137
+ 51 22155
= 22156 302
= 22155 1
spec 21891 21867 21892
subst 22158 21885 21667 21896 22159
refl 22154
law 22161
subst 22157 22153 21667 22160 22162
spec 21727 22134 21734
subst 22152 22154 21695 22163 22164
refl 22148
law 22166
subst 22151 22147 21695 22165 22167
spec 21898 22135 21899
subst 22146 22148 21696 22168 22169
subst 22146 21696 21669 21697 22170
refl 22142
law 22172
subst 22145 22141 21669 22171 22173
+ 22131 1
+ 51 21897
= 22175 22176
spec 10289 21858 10290
spec 22177 22135 22178
subst 22140 22142 21670 22174 22179
* 51 22128
* 302 22128
+ 22181 22182
* 51 22131
* 4855 22131
+ 22184 22185
= 22186 1
+ 22128 22182
+ 22131 22185
= 22189 22175
= 22185 1
+ 1 21663
+ 22128 22192
+ 5 21680
+ 22131 22194
= 22195 1
+ 21858 22192
+ 51 22197
+ 21862 22194
+ 51 22199
= 22200 302
= 22199 1
+ 21654 22192
+ 1 22203
+ 410 22194
+ 5 22205
= 22206 8
spec 21891 21663 21892
refl 22204
law 22209
subst 22207 22203 21867 22208 22210
spec 21898 22192 21899
subst 22202 22204 22134 22211 22212
refl 22198
law 22214
subst 22201 22197 22134 22213 22215
spec 22177 22192 22178
subst 22196 22198 22135 22216 22217
* 1 22128
+ 22181 22219
* 5 22131
+ 22184 22221
= 22222 1
+ 22128 22219
+ 22131 22221
= 22225 22175
= 22221 1
+ 52 21940
+ 8144 21942
= 22229 1
+ 1 21940
+ 5 21942
= 22232 8
refl 22231
law 22234
subst 22233 21940 21663 21949 22235
+ 1 21942
= 22229 22237
refl 22228
law 22239
subst 22238 52 1 8147 22240
subst 22230 22231 22192 22236 22241
spec 18497 21858 18498
subst 22227 22228 22192 22242 22243
refl 22224
law 22245
subst 22226 22219 22192 22244 22246
+ 1 22221
= 22222 22248
= 22184 1
+ 20448 21981
+ 20448 21983
= 22252 1
+ 51 21981
+ 51 21983
= 22255 302
refl 22254
law 22257
subst 22256 21981 21858 22010 22258
= 22252 22014
refl 22251
law 22261
subst 22260 20448 51 20463 22262
subst 22253 22254 22128 22259 22263
spec 20470 21858 20471
subst 22250 22251 22128 22264 22265
refl 22220
law 22267
subst 22249 22181 22128 22266 22268
subst 22223 22224 22193 22247 22269
spec 10648 22128 22037
subst 22191 22220 22193 22270 22271
subst 22191 22193 22135 22218 22272
refl 22188
law 22274
subst 22190 22182 22135 22273 22275
+ 1 22185
= 22186 22277
refl 22183
law 22279
subst 22278 22181 22128 22266 22280
subst 22187 22188 22136 22276 22281
* 22130 1
+ 55 10646
= 22283 22284
spec 10649 302 10650
spec 22285 22128 22286
subst 22133 22183 22136 22282 22287
subst 22133 22136 21670 22180 22288
* 193 1
s 22290
* 22127 22291
* 22130 21660
= 22293 22283
= 21660 1
+ 21858 51
+ 21862 51
= 22297 1
+ 51 21654
+ 1 22299
spec 19815 21654 19817
+ 21654 51
+ 1 22302
+ 410 51
+ 5 22304
= 22305 8
= 21725 22062
spec 15 21654 2789
spec 22307 51 22308
refl 22303
law 22310
subst 22306 22302 22299 22309 22311
spec 21898 51 21899
subst 22298 22303 22300 22312 22313
subst 22298 22300 22128 22301 22314
s 21858
= 1 22297
+ 21858 0
s 22318
+ 21862 0
s 22320
= 22321 193
add0 21858
law 22323
refl 22319
law 22325
subst 22322 22318 21858 22324 22326
addS 21858 0
law 22328
subst 22298 22319 22316 22327 22329
refl 22296
law 22331
subst 22317 22296 22316 22330 22332
= 21660 193
= 21659 1
* 302 1
* 4855 5
= 22337 1
+ 55 21654
+ 233 410
= 22340 22062
refl 22339
law 22342
subst 22341 55 1 12434 22343
spec 10648 1 22037
subst 22338 22339 21858 22344 22345
= 21659 64
refl 22290
law 22348
subst 22347 193 302 20926 22349
subst 22335 22336 21858 22346 22350
refl 22291
law 22352
subst 22334 22290 21858 22351 22353
subst 22295 22316 22296 22333 22354
subst 22295 22296 22128 22315 22355
refl 22292
law 22357
subst 22294 22291 22128 22356 22358
* 1 21660
= 21661 22360
s 193
= 15453 1
+ 302 51
+ 4855 51
= 22365 1
+ 51 20910
+ 51 20882
= 22368 302
refl 22367
law 22370
subst 22369 20910 302 20912 22371
spec 10288 51 20906
subst 22366 22367 22127 22372 22373
s 302
= 1 22365
+ 302 0
s 22377
+ 4855 0
s 22379
= 22380 193
add0 302
law 22382
refl 22378
law 22384
subst 22381 22377 302 22383 22385
addS 302 0
law 22387
subst 22366 22378 22375 22386 22388
refl 22364
law 22390
subst 22376 22364 22375 22389 22391
= 15453 193
refl 22362
law 22394
subst 22393 193 302 20926 22395
subst 22363 22375 22364 22392 22396
subst 22363 22364 22127 22374 22397
* 22362 22291
refl 22399
law 22400
subst 22361 22362 22127 22398 22401
subst 21662 22292 22129 22359 22402
subst 21662 22129 21670 22289 22403
subst 21662 21670 21673 22126 22404
subst 21657 193 5 21658 22405
mp 21650 21651 22406
intro 22407
mp 21647 2789 22408
intro 22409
gen 22410
mp 196 21641 22411
intro 22412
dne 22413
intro 22414
gen 22415
mp 418 21639 22416
intro 22417
spec 8199 1 8200
mp 315 22419 2789
mp 5947 22420 5989
intro 22421
mp 192 6001 22422
intro 22423
gen 22424
mp 409 22418 22425
intro 22426
imp 396 89
all 22428
= 17108 17
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
imp 687 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
* 193 5
spec 386 22440 2789
spec 22439 17 22441
imp 695 89
all 22443
imp 22444 89
spec 22443 1 2789
imp 17115 695
* 452 1
+ 22448 5
= 22449 583
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
imp 14946 22454
imp 22455 89
imp 22456 14955
all 22457
= 389 590
imp 22459 89
all 22460
imp 22461 89
imp 22462 89
imp 257 22463
imp 22464 89
= 590 259
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
imp 257 22470
imp 22471 89
imp 22465 22472
all 22473
all 22474
spec 400 112 2789
spec 22475 17 22476
spec 22458 5 22477
spec 22447 1 22478
mp 396 22479 2789
mp 266 22446 22480
intro 22481
mp 22445 2789 22482
intro 22483
gen 22484
mp 22429 22442 22485
intro 22486
dne 22487
gen 22488
gen 22489
gen 22490
mp 407 22427 22491
intro 22492
mp 395 2789 17254
intro 22494
dne 22495
mp 257 2789 22496
mp 393 2789 2789
intro 22498
intro 22499
mp 395 2789 22500
intro 22501
dne 22502
spec 535 1 2789
= 1 17267
subst 22505 389 127 2789 17275
subst 4295 389 259 17276 22506
mp 260 22504 22507
intro 22508
mp 537 2789 22509
intro 22510
gen 22511
mp 392 22503 22512
intro 22513
dne 22514
mp 263 22497 22515
intro 22516
intro 22517
gen 22518
gen 22519
gen 22520
gen 22521
mp 401 22493 22522
intro 22523
= 375 168
imp 22525 89
all 22526
imp 22527 89
imp 22528 89
imp 373 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
imp 385 22534
all 22535
= 7 168
imp 22537 89
all 22538
imp 22539 89
+ 1413 5
= 22541 0
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
imp 22540 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
ind 385
+ 58 0
= 22553 0
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
imp 306 22558
imp 22559 89
spec 22549 0 2789
mp 306 2789 20852
* 193 0
+ 22563 0
= 22564 0
spec 22555 0 2789
* 6 0
+ 22567 0
= 22568 1
mul0 193
law 22570
add0 22563
law 22572
subst 22569 22563 0 22571 22573
mp 22565 22566 22574
intro 22575
mp 22557 22562 22576
intro 22577
mp 22560 22561 22578
intro 22579
mp 22551 22552 22580
+ 642 5
= 22582 369
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 7745 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
mp 379 2789 2789
intro 22593
intro 22594
mp 381 2789 22595
intro 22596
dne 22597
+ 9410 5
= 22599 632
imp 22600 89
all 22601
imp 22602 89
imp 22603 89
imp 20056 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
= 6 369
imp 22610 89
= 6791 632
imp 22612 89
all 22613
imp 22614 89
+ 642 168
= 22616 369
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
imp 22615 22621
imp 22622 89
spec 22607 6 2789
imp 20881 89
imp 22625 6861
imp 13919 22626
spec 210 6 2789
spec 22627 369 22628
mp 16461 22629 2789
mp 22611 22630 2789
mp 22615 2789 22631
+ 374 6
= 22633 168
spec 22618 1 2789
+ 639 168
= 22636 1
s 375
s 17297
= 22639 193
refl 22638
law 22641
subst 22640 375 17 2789 22642
addS 374 5
law 22644
subst 22637 22638 168 22643 22645
mp 22634 22635 22646
intro 22647
mp 22620 22632 22648
intro 22649
mp 22623 22624 22650
intro 22651
mp 22609 2789 22652
intro 22653
+ 642 0
= 22655 369
imp 22656 89
all 22657
imp 22658 89
imp 22659 89
imp 9275 22660
imp 22661 89
spec 22607 0 2789
spec 306 112 2789
mp 9275 2789 22664
* 369 193
+ 22666 0
= 22667 168
spec 22657 193 2789
+ 17700 0
= 22670 1
+ 374 369
= 17545 1
+ 64 1
+ 64 168
= 22674 22675
= 1 632
= 1 168
refl 6
law 22679
subst 22678 6 369 2789 22680
refl 369
law 22682
subst 22677 369 6 22681 22683
+ 58 6
refl 22685
law 22686
subst 22676 6 369 22684 22687
subst 22673 22633 168 22646 22688
mulS 369 1
law 22690
add0 22666
law 22692
subst 22671 22666 22672 22691 22693
subst 22671 22672 168 22689 22694
mp 22668 22669 22695
intro 22696
mp 22659 22665 22697
intro 22698
mp 22662 22663 22699
intro 22700
mp 22609 2789 22701
intro 22702
mp 22611 22654 22703
intro 22704
dne 22705
mp 22609 2789 22706
intro 22707
gen 22708
mp 378 22598 22709
intro 22710
dne 22711
intro 22712
mp 381 2789 17436
intro 22714
dne 22715
mp 373 22713 22716
mp 22592 2789 22717
intro 22718
gen 22719
mp 384 2789 22720
intro 22721
dne 22722
intro 22723
gen 22724
mp 22536 22581 22725
gen 22726
mp 387 22524 22727
intro 22728
imp 6866 354
imp 315 22730
all 22731
imp 22732 358
imp 22733 89
imp 22734 89
imp 315 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 366 22740
all 22741
imp 5920 354
imp 315 22743
all 22744
imp 22745 200
imp 22746 89
imp 22747 89
imp 315 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
ind 366
= 59 168
imp 22755 89
all 22756
imp 22757 89
imp 5920 22758
imp 315 22759
all 22760
imp 102 89
imp 22761 22762
imp 22763 89
imp 22764 89
imp 306 22765
imp 22766 89
spec 22751 193 2789
= 302 0
imp 22769 89
all 22770
imp 22771 89
spec 181 0 2789
imp 108 315
imp 311 22774
all 22775
spec 125 51 2789
spec 22776 1 22777
spec 22775 0 22778
mp 315 22779 2789
mp 5920 22780 2789
mp 22772 22773 22781
intro 22782
dne 22783
intro 22784
intro 22785
gen 22786
mp 22761 2789 22787
mp 102 22788 17090
intro 22789
mp 22764 22562 22790
intro 22791
mp 22767 22768 22792
intro 22793
mp 22753 22754 22794
= 8 632
imp 22796 89
all 22797
imp 22798 89
imp 22799 354
imp 315 22800
all 22801
imp 706 89
imp 22802 22803
imp 22804 89
imp 22805 89
imp 315 22806
imp 22807 89
imp 22808 89
all 22809
imp 22810 89
* 5 168
= 302 22812
imp 22813 89
all 22814
imp 22815 89
* 17 369
= 59 22817
imp 22818 89
all 22819
imp 22820 89
imp 6866 22821
imp 315 22822
all 22823
= 113 22812
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
imp 22824 22829
imp 22830 89
imp 22831 89
imp 22816 22832
imp 22833 89
spec 22809 22104 2789
= 302 168
imp 22836 89
all 22837
imp 22838 89
spec 322 1 2789
spec 321 6 22840
mp 315 22841 2789
spec 306 5 2789
mp 22839 22842 22843
mp 22816 2789 22844
imp 22678 89
= 70 112
imp 22847 89
all 22848
imp 22849 89
= 70 148
imp 22851 89
all 22852
imp 22853 89
imp 22850 22854
spec 335 1 2789
spec 334 5 22856
spec 22855 168 22857
imp 434 487
imp 315 22859
spec 22860 1 2789
mp 315 22861 2789
spec 337 17 20174
spec 209 168 17788
mp 6866 22864 2789
mp 22846 22865 2789
mp 373 22863 22866
mp 350 22862 22867
mp 354 22858 22868
mp 22821 2789 22869
intro 22870
= 64 22812
spec 22819 5 2789
= 11995 22817
subst 4387 1 168 2789 4499
* 1 369
= 374 22876
spec 66 168 2789
spec 22877 5 22878
subst 22874 168 1 22875 22879
mp 22872 22873 22880
intro 22881
mp 22821 2789 22882
intro 22883
mp 22846 22871 22884
intro 22885
dne 22886
intro 22887
intro 22888
gen 22889
mp 22824 2789 22890
= 8 22812
imp 22892 89
all 22893
imp 22894 89
spec 16256 1 16257
spec 17935 22104 22896
mp 121 22897 2789
spec 345 1 2789
spec 344 6 22899
mp 22839 22900 22843
mp 22895 22898 22901
mp 22828 22891 22902
intro 22903
mp 22831 22845 22904
intro 22905
mp 22834 22835 22906
intro 22907
intro 22908
mp 121 2789 2789
intro 22910
intro 22911
mp 359 2789 22912
intro 22913
dne 22914
mp 121 22909 22915
intro 22916
mp 357 2789 2789
intro 22918
intro 22919
mp 359 2789 22920
intro 22921
dne 22922
mp 357 22917 22923
intro 22924
mp 360 2789 2789
intro 22926
intro 22927
mp 362 2789 22928
intro 22929
dne 22930
mp 360 22925 22931
intro 22932
mp 362 2789 16426
intro 22934
dne 22935
mp 315 22933 22936
intro 22937
mp 363 22938 2789
mp 22811 2789 22939
intro 22940
gen 22941
mp 365 2789 22942
intro 22943
dne 22944
intro 22945
gen 22946
mp 22742 22795 22947
gen 22948
mp 368 22729 22949
intro 22950
+ 18437 1
= 22952 69
imp 22953 89
all 22954
imp 22955 89
= 25 18437
imp 22957 89
all 22958
imp 22959 89
= 113 19199
imp 22961 89
all 22962
imp 22963 89
+ 19199 1
= 22965 5
imp 22966 89
all 22967
imp 22968 89
imp 22969 121
imp 22964 22970
spec 17936 8144 17937
spec 22971 59 22972
= 5 8144
spec 17791 8144 17792
= 1 18437
refl 8144
law 22977
subst 22976 8144 5 18455 22978
mp 22974 22975 22979
mp 22960 22973 22980
= 22965 148
imp 22982 89
all 22983
imp 22984 89
imp 315 22985
imp 7508 22986
= 147 19210
imp 22988 89
all 22989
imp 22990 89
imp 108 22991
imp 7564 22992
all 22993
+ 8288 1
= 22995 148
imp 22996 89
all 22997
imp 22998 89
imp 108 22999
imp 2674 23000
all 23001
all 23002
spec 157 5 2789
spec 23003 5 23004
spec 22994 51 23005
spec 22987 1 23006
mp 7900 23007 16455
mp 315 23008 2789
mp 22956 22981 23009
intro 23010
gen 23011
gen 23012
mp 346 22951 23013
intro 23014
+ 20884 1
= 23016 20882
imp 23017 89
all 23018
imp 23019 89
= 10721 18
imp 23021 89
all 23022
imp 23023 89
imp 23024 4810
all 23025
spec 166 5 2789
spec 23026 1 23027
spec 164 51 23028
= 169 20882
imp 23030 89
all 23031
imp 23032 89
= 23016 168
imp 23034 89
all 23035
imp 23036 89
+ 19343 1
= 23038 369
imp 23039 89
all 23040
imp 23041 89
= 23038 5
imp 23043 89
all 23044
imp 23045 89
imp 13919 23046
imp 23042 23047
+ 3524 1
= 23049 17
imp 23050 89
all 23051
imp 23052 89
= 23049 5
imp 23054 89
all 23055
imp 23056 89
imp 108 23057
imp 23053 23058
all 23059
spec 125 20882 2789
spec 23060 6 23061
spec 23048 20910 23062
= 20882 6
imp 20886 23046
spec 110 20882 2789
spec 23065 6 23066
subst 22678 6 4855 20899 22680
subst 20886 4855 6 23068 20883
mp 23064 23067 23069
mp 23037 23063 23070
= 7 20882
imp 23072 89
all 23073
imp 23074 89
= 736 168
imp 23076 89
all 23077
imp 23078 89
imp 186 13919
imp 23079 23080
spec 13924 193 13925
spec 23081 20910 23082
mp 173 23083 2789
= 193 20910
imp 20909 186
spec 110 193 2789
spec 23086 20910 23087
subst 20913 20910 302 20912 20924
subst 20909 302 20910 23089 20926
mp 23085 23088 23090
mp 23075 23084 23091
mp 23033 23071 23092
mp 23020 23029 23093
intro 23094
gen 23095
gen 23096
mp 339 23015 23097
intro 23098
= 4385 419
imp 23100 89
all 23101
imp 23102 89
* 112 64
= 23104 69
spec 23101 64 2789
* 127 8283
= 23107 1
* 324 5
* 19210 17
= 23110 11995
refl 23109
law 23112
subst 23111 324 17 2789 23113
= 1 23110
spec 11717 1 11718
spec 19245 5 23116
subst 23115 23109 23104 23117 23113
subst 23108 23109 69 23114 23118
mp 23105 23106 23119
intro 23120
mp 23103 2789 23121
intro 23122
gen 23123
mp 327 2789 23124
intro 23125
dne 23126
intro 23127
gen 23128
gen 23129
gen 23130
mp 336 23099 23131
intro 23132
+ 20448 1
= 23134 69
imp 23135 89
all 23136
imp 23137 89
= 302 20448
imp 23139 89
all 23140
imp 23141 89
= 23134 5
imp 23143 89
all 23144
imp 23145 89
imp 23146 315
imp 23142 23147
spec 22776 20448 22777
spec 23148 59 23149
= 51 20448
= 51 1
imp 23152 315
spec 110 51 2789
spec 23153 20448 23154
= 1 20448
refl 20448
law 23157
subst 23156 20448 51 20463 23158
mp 23151 23155 23159
mp 23142 23150 23160
= 23134 148
imp 23162 89
all 23163
imp 23164 89
imp 315 23165
imp 564 23166
= 17985 19210
imp 23168 89
all 23169
imp 23170 89
imp 108 23171
imp 430 23172
all 23173
spec 18000 5 18001
spec 23174 51 23175
spec 23167 1 23176
mp 311 23177 2789
mp 315 23178 2789
mp 23138 23161 23179
intro 23180
intro 23181
gen 23182
gen 23183
mp 323 23133 23184
intro 23185
imp 97 306
spec 175 0 2789
spec 23187 1 23188
mp 97 23189 5953
gen 23190
mp 307 23186 23191
intro 23192
= 51 240
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
imp 238 23198
imp 23199 89
= 51 259
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 257 23205
imp 23206 89
= 51 278
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
imp 276 23212
imp 23213 89
imp 23207 23214
imp 251 23215
all 23216
all 23217
imp 23200 89
imp 23218 23219
imp 23220 89
imp 23221 89
imp 23200 23222
imp 23223 89
imp 23224 89
all 23225
imp 23226 89
spec 299 51 2789
s 20448
= 232 23229
imp 23230 89
all 23231
imp 23232 89
* 1 23229
+ 23234 51
= 51 23235
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
imp 23233 23240
imp 23241 89
* 168 51
s 23243
= 7 23244
imp 23245 89
all 23246
imp 23247 89
* 1 23244
+ 23249 5
= 51 23250
imp 23251 89
all 23252
imp 23253 89
imp 23254 89
imp 23248 23255
imp 23256 89
* 270 51
s 23258
= 269 23259
imp 23260 89
all 23261
imp 23262 89
* 1 23259
+ 23264 267
= 51 23265
imp 23266 89
all 23267
imp 23268 89
imp 23269 89
imp 23263 23270
imp 23271 89
imp 23257 23272
imp 251 23273
all 23274
all 23275
imp 23242 89
imp 23276 23277
imp 23278 89
imp 23279 89
imp 23242 23280
imp 23281 89
spec 23225 51 2789
+ 231 0
= 23284 23229
spec 23231 0 2789
= 23284 1
+ 51 51
= 1 23229
= 23229 1
= 1 23288
= 23288 1
+ 51 0
s 23293
= 23294 193
refl 23294
law 23296
subst 23295 23293 51 7753 23297
addS 51 0
law 23299
subst 23292 23294 231 23298 23300
refl 23288
law 23302
subst 23291 23288 231 23301 23303
= 23229 193
refl 23229
law 23306
subst 23305 20448 51 20463 23307
subst 23290 231 23288 23304 23308
subst 23289 23229 23288 23309 23307
+ 23288 0
add0 23288
law 23312
= 23284 14797
refl 23284
law 23315
subst 23314 231 23288 23304 23316
subst 23287 23311 23288 23313 23317
subst 23287 23288 23229 23310 23318
mp 23285 23286 23319
intro 23320
mp 23233 2789 23321
* 0 23229
+ 23323 51
= 51 23324
spec 23237 0 2789
= 1 23324
= 23324 1
+ 0 51
spec 3 51 2789
= 23324 20910
= 23323 1
* 0 23288
spec 49 23288 2789
= 23323 48
refl 23323
law 23336
subst 23335 23229 23288 23309 23337
subst 23332 23333 0 23334 23338
refl 23324
law 23340
subst 23331 23323 0 23339 23341
subst 23328 23329 51 23330 23342
subst 23327 23324 51 23343 23341
mp 23325 23326 23344
intro 23345
mp 23239 23322 23346
intro 23347
mp 23242 2789 23348
mp 23276 2789 16504
mp 23242 23350 23348
intro 23351
mp 23279 23349 23352
intro 23353
mp 23282 23283 23354
intro 23355
mp 23227 23228 23356
intro 23357
mp 301 23193 23358
intro 23359
imp 117 89
= 221 220
* 112 193
= 220 23363
imp 23364 6906
imp 1780 23365
= 23363 221
imp 23367 4934
imp 4810 23368
all 23369
spec 226 5 2789
spec 23370 17 23371
spec 23366 1 23372
imp 22803 434
spec 206 17 2789
spec 23374 5 23375
mp 23361 23376 2789
mp 446 23373 23377
* 112 6
= 1 23379
refl 220
law 23381
subst 23380 220 221 2789 23382
mp 23362 23378 23383
subst 4298 5 17 23384 4383
mp 37 2789 23385
intro 23386
= 23363 220
imp 23388 5033
imp 132 23389
* 127 193
= 23391 221
= 127 5
imp 23392 23393
imp 3617 23394
all 23395
spec 226 17 2789
spec 23396 5 23397
spec 23390 1 23398
mp 117 23399 2789
mp 222 23400 2789
mp 37 2789 23401
intro 23402
mp 23361 23387 23403
intro 23404
dne 23405
intro 23406
gen 23407
gen 23408
gen 23409
mp 230 23360 23410
intro 23411
= 22104 0
= 127 128
= 1 7971
refl 7938
law 23416
subst 23415 7938 112 19350 23417
subst 23414 0 1 5989 23418
subst 5034 113 17 2789 23419
intro 23420
= 22674 0
= 11984 0
imp 23423 191
spec 218 64 2789
spec 23424 1 23425
+ 8283 5
= 23427 1
= 1 22812
mulS 1 5
law 23430
refl 22104
law 23432
subst 23429 22104 22674 23431 23433
subst 23428 22104 0 2789 23434
mp 23422 23426 23435
mp 191 23421 23436
intro 23437
+ 23379 22104
+ 23379 0
= 23439 23440
+ 1 22812
= 23442 14797
= 22812 0
imp 23443 23444
+ 1 22817
= 23446 13
= 22817 5
imp 23447 23448
all 23449
spec 46 22104 2789
spec 23450 0 23451
spec 23445 23379 23452
* 127 168
+ 23454 22812
= 23455 1
* 113 6
* 10720 168
= 23458 1
* 17 6
* 112 168
= 23461 1
+ 23454 0
= 1 23463
add0 23379
law 23465
refl 23440
law 23467
subst 23464 23440 23379 23466 23468
= 1 23454
refl 23379
law 23471
subst 23470 23379 23460 2789 23472
subst 23462 23379 23440 23469 23473
* 1 168
= 23458 23475
refl 23457
law 23477
subst 23476 113 17 2789 23478
subst 23459 23460 23440 23474 23479
+ 11219 112
+ 64 23481
+ 1 23482
= 1 23458
* 4932 4855
+ 5 127
* 23486 3803
= 23487 1
+ 1 64
+ 23489 23481
+ 21138 1
+ 5 11984
= 23491 23492
spec 22 64 18384
spec 23493 23481 23494
* 1 4855
* 112 4855
+ 23496 23497
* 5 3803
* 127 3803
+ 23499 23500
= 23501 1
+ 23489 23497
+ 21138 23500
= 23504 23491
= 23500 1
+ 112 11219
spec 3528 11219 3529
+ 19199 148
* 127 51
+ 23510 146
= 23511 1
+ 112 148
+ 127 146
= 23514 128
refl 23513
law 23516
subst 23515 148 11219 19720 23517
= 23511 21448
spec 53 112 2789
refl 23509
law 23521
subst 23519 19199 112 23520 23522
subst 23512 23513 23507 23518 23523
* 127 302
+ 23510 4385
= 23525 23526
spec 21216 51 21217
spec 23527 5 23528
subst 23506 23509 23507 23524 23529
subst 23506 23507 23481 23508 23530
refl 23503
law 23532
subst 23505 23497 23481 23531 23533
+ 1 23500
= 23501 23535
= 23499 1
+ 52 64
+ 8144 8283
+ 1 8283
= 23539 23540
refl 23538
law 23542
subst 23541 52 1 8147 23543
spec 18497 5 18498
subst 23537 23538 23489 23544 23545
refl 23498
law 23547
subst 23536 23496 23489 23546 23548
subst 23502 23503 23490 23534 23549
* 23486 1
+ 59 4385
= 23551 23552
spec 79 112 18508
spec 23553 4855 23554
subst 23488 23498 23490 23550 23555
subst 23488 23490 23483 23495 23556
* 4932 6
* 23486 168
= 23559 23551
refl 23558
law 23561
subst 23560 6 4855 20899 23562
spec 3528 1 3529
subst 23476 113 4932 23564 23478
subst 23459 23558 23485 23563 23565
subst 23459 23485 23483 23557 23566
subst 23484 23457 23483 23567 23478
+ 23481 23489
+ 11265 127
+ 23570 21138
= 23571 1
+ 64 112
+ 1 23573
+ 11219 23574
+ 8283 127
+ 5 23576
+ 11265 23577
= 23578 1
+ 11219 23573
+ 1 23580
+ 11265 23576
+ 5 23582
= 23583 8
+ 11265 11984
+ 8283 20326
= 23585 23586
spec 21340 64 21341
spec 23587 112 23588
refl 23581
law 23590
subst 23584 23580 23482 23589 23591
spec 21340 1 21341
spec 20328 23573 23593
subst 23579 23581 23483 23592 23594
+ 112 23489
+ 11219 23596
+ 127 21138
+ 11265 23598
= 23599 20326
= 23598 1
+ 112 64
+ 1 23602
+ 127 8283
+ 5 23604
= 23605 8
spec 3528 64 3529
refl 23603
law 23608
subst 23606 23602 23573 23607 23609
spec 18822 64 18823
subst 23601 23603 23574 23610 23611
refl 23597
law 23613
subst 23600 23596 23574 23612 23614
+ 23570 1
+ 11265 128
= 23616 23617
+ 11221 5
+ 23619 1
= 23620 21336
all 23621
spec 23 11219 2789
spec 23622 112 23623
spec 23618 23489 23624
subst 23572 23597 23575 23615 23625
subst 23572 23575 23483 23595 23626
+ 23481 22104
+ 23570 22812
= 23629 23616
= 22812 1
= 22812 59
subst 23632 6 4855 20899 23433
subst 23631 23496 23489 23546 23633
refl 23628
law 23635
subst 23630 22104 23489 23634 23636
= 23455 23442
= 23454 1
= 23454 4385
subst 23640 6 4855 20899 23472
subst 23639 23497 23481 23531 23641
refl 23439
law 23643
subst 23638 23379 23481 23642 23644
subst 23456 23628 23569 23637 23645
subst 23456 23569 23483 23627 23646
subst 23456 23483 23457 23568 23647
subst 23456 23457 23440 23480 23648
mp 23441 23453 23649
mp 23413 23438 23650
mp 5033 2789 23651
intro 23652
gen 23653
mp 116 2789 23654
intro 23655
dne 23656
intro 23657
intro 23658
gen 23659
gen 23660
gen 23661
mp 227 23412 23662
intro 23663
+ 5 193
= 23665 0
= 193 0
imp 23666 23667
imp 217 23668
all 23669
= 14797 0
imp 23671 900
ind 217
mp 23672 23673 14753
= 9 0
nz 8
law 23676
s 18
= 23678 1
+ 17 6
= 1 23680
addS 5 1
law 23682
refl 23665
law 23684
subst 23681 23665 9 23683 23685
subst 23679 23665 0 2789 23686
mp 23675 23677 23687
intro 23688
dne 23689
intro 23690
intro 23691
gen 23692
mp 23670 23674 23693
gen 23694
mp 219 23664 23695
intro 23696
spec 15434 1 15435
mp 108 23698 2789
mp 187 23699 2789
mp 186 14759 23700
mp 204 23701 2789
mp 7895 14755 23702
intro 23703
dne 23704
intro 23705
intro 23706
gen 23707
gen 23708
mp 215 23697 23709
intro 23710
spec 1773 1 2789
= 7003 1
= 1 133
refl 135
law 23715
subst 23714 135 17 2789 23716
subst 5035 17 135 23717 5311
= 7003 128
+ 51 4932
+ 112 193
+ 127 6
= 1 23722
= 23722 1
+ 112 302
+ 127 4855
= 23726 1
+ 51 113
+ 51 10720
= 23729 302
refl 23728
law 23731
subst 23730 113 4932 23564 23732
+ 127 302
+ 51 128
= 23734 23735
spec 18813 51 18814
spec 23736 1 23737
subst 23727 23728 23720 23733 23738
= 23722 128
refl 23721
law 23741
subst 23740 193 302 20926 23742
subst 23724 23725 23720 23739 23743
subst 23723 23721 23720 23744 23742
+ 19154 1
+ 3211 5
= 23747 1
+ 3211 1
= 23749 23735
spec 10289 112 10290
spec 23750 1 23751
subst 23748 23728 23720 23733 23752
= 7003 13
refl 736
law 23755
subst 23754 369 19154 19360 23756
subst 23713 23746 23720 23753 23757
subst 23713 23720 23721 23745 23758
subst 23719 193 5 21658 23759
subst 23713 135 17 23718 23760
mp 1738 23712 23761
intro 23762
mp 1775 2789 23763
intro 23764
gen 23765
mp 196 6002 23766
intro 23767
dne 23768
mp 1741 2789 23769
intro 23770
= 112 113
= 1 7938
refl 7930
law 23774
subst 23773 7930 17 21286 23775
subst 23772 0 1 5989 23776
subst 4610 25 5 2789 23777
mp 37 2789 23778
intro 23779
dne 23780
mp 1741 2789 23781
intro 23782
mp 192 23771 23783
intro 23784
dne 23785
mp 1741 2789 23786
intro 23787
gen 23788
mp 107 2789 23789
intro 23790
dne 23791
intro 23792
intro 23793
gen 23794
gen 23795
mp 211 23711 23796
intro 23797
imp 1324 6800
all 23799
imp 206 23800
all 23801
imp 97 89
imp 23803 5920
all 23804
ind 206
mp 97 2789 5953
intro 23807
dne 23808
intro 23809
gen 23810
mp 23805 23806 23811
spec 175 1 2789
spec 174 17 23813
spec 23374 1 2789
= 633 6
imp 23816 89
all 23817
imp 23818 89
imp 706 23819
spec 175 17 2789
spec 23820 1 23821
mp 121 23822 2789
subst 6912 193 5 21658 23823
mp 1741 2789 23824
intro 23825
mp 358 23815 23826
mp 350 23814 23827
subst 22799 193 5 21658 23828
mp 5808 2789 23829
intro 23830
gen 23831
mp 196 6002 23832
intro 23833
dne 23834
mp 6800 2789 23835
intro 23836
spec 97 6 2789
subst 6866 0 1 5989 23838
mp 6800 2789 23839
intro 23840
mp 192 23837 23841
intro 23842
dne 23843
intro 23844
gen 23845
intro 23846
gen 23847
mp 23802 23812 23848
mp 207 23798 23849
intro 23850
imp 23667 89
= 6 193
imp 23853 89
all 23854
imp 23855 89
imp 23852 23856
imp 198 23857
all 23858
imp 900 89
= 0 193
imp 23861 89
all 23862
imp 23863 89
imp 23860 23864
ind 198
mp 900 2789 5956
intro 23867
dne 23868
intro 23869
mp 23865 23866 23870
= 193 193
spec 23854 1 2789
refl 193
law 23874
mp 23872 23873 23875
intro 23876
intro 23877
intro 23878
gen 23879
mp 23859 23871 23880
mp 199 23851 23881
intro 23882
spec 110 1 2789
spec 109 5 23884
subst 4298 5 1 2789 4383
mp 4387 23885 23886
mp 204 14760 23887
mp 7895 14755 23888
intro 23889
intro 23890
gen 23891
gen 23892
mp 190 23883 23893
intro 23894
nz 1
law 23896
= 23665 7928
+ 1 6
= 23899 14797
= 6 0
imp 23900 23901
+ 1 168
= 23903 13
= 168 5
imp 23904 23905
all 23906
spec 46 193 2789
spec 23907 0 23908
spec 23902 5 23909
= 23680 1
= 1 7930
refl 7928
law 23913
subst 23912 7928 5 8139 23914
subst 20866 5 7928 23915 2789
+ 17 4855
= 23917 1
+ 17 302
= 23919 20875
spec 18658 51 18659
spec 23920 1 23921
subst 23918 10287 20863 20873 23922
= 23680 25
subst 23924 193 302 20926 23685
subst 23911 19814 20863 23923 23925
subst 23911 20863 7 20904 23926
subst 23911 7 7928 23916 23927
mp 23898 23910 23928
mp 23667 23897 23929
mp 89 2789 23930
intro 23931
gen 23932
mp 179 2789 23933
intro 23934
dne 23935
intro 23936
gen 23937
mp 182 23895 23938
intro 23939
spec 23077 1 2789
+ 369 5
= 23942 193
subst 4941 25 5 2789 4953
subst 4298 5 25 23944 4383
= 23942 1
+ 51 42
s 25
s 135
= 1 23949
= 23949 1
+ 42 51
+ 5 112
+ 23953 51
= 23954 1
+ 1 3803
spec 19815 17 19817
+ 1 20884
+ 5 19343
= 23959 8
refl 23958
law 23961
subst 23960 20884 3803 21281 23962
+ 23953 1
= 23964 18656
spec 22 17 18384
spec 23965 51 23966
subst 23955 23958 23956 23963 23967
subst 23955 23956 23947 23957 23968
s 42
= 1 23954
+ 42 0
s 23972
+ 23953 0
s 23974
= 23975 193
add0 42
law 23977
refl 23973
law 23979
subst 23976 23972 42 23978 23980
addS 42 0
law 23982
subst 23955 23973 23970 23981 23983
refl 23952
law 23985
subst 23971 23952 23970 23984 23986
= 23949 193
spec 16263 1 16264
refl 23948
law 23990
subst 23988 25 42 23989 23991
subst 23951 23970 23952 23987 23992
subst 23951 23952 23947 23969 23993
subst 23950 23948 23947 23994 23991
+ 19154 5
= 23996 1
+ 51 135
= 23998 302
refl 20875
law 24000
subst 23999 25 42 23989 24001
= 23746 23728
spec 10289 17 10290
spec 24003 1 24004
subst 23997 20875 23947 24002 24005
= 23942 13
refl 169
law 24008
subst 24007 168 3803 21296 24009
subst 23946 20874 23947 24006 24010
subst 23946 23947 23948 23995 24011
subst 23943 25 5 23945 24012
mp 170 23941 24013
intro 24014
mp 23079 2789 24015
intro 24016
gen 24017
mp 107 2789 24018
intro 24019
dne 24020
intro 24021
gen 24022
gen 24023
mp 176 23940 24024
intro 24025
spec 130 1 2789
+ 113 5
= 24028 18
= 10721 113
= 10720 112
imp 24030 24031
= 15972 8
= 3481 5
imp 24033 24034
all 24035
spec 40 113 2789
spec 24036 17 24037
spec 24032 5 24038
+ 10720 17
= 24040 1
+ 1 23953
+ 133 5
= 1 24043
= 24043 1
+ 17 127
+ 24046 5
= 24047 1
+ 5 4932
spec 32 112 18674
+ 17 10720
= 24051 25
refl 18656
law 24053
subst 24052 113 4932 23564 24054
+ 24046 1
+ 17 128
= 24056 24057
spec 18343 112 18344
spec 24058 1 24059
subst 24048 18656 24049 24055 24060
subst 24048 24049 24042 24050 24061
= 24043 13
spec 3528 5 3529
refl 159
law 24065
subst 24063 135 23953 24064 24066
subst 24045 23964 24042 24062 24067
subst 24044 159 24042 24068 24066
+ 4932 5
+ 23486 17
= 24071 1
+ 1 135
+ 5 133
= 24074 8
refl 24073
law 24076
subst 24075 135 23953 24064 24077
+ 23486 1
= 24079 18821
spec 22 112 18384
spec 24080 5 24081
subst 24072 24073 24042 24078 24082
= 24040 42
refl 24028
law 24085
subst 24084 113 4932 23564 24086
subst 24041 24070 24042 24083 24087
subst 24041 24042 159 24069 24088
subst 24041 159 18 2789 24089
mp 24029 24039 24090
mp 114 24027 24091
intro 24092
mp 132 2789 24093
intro 24094
gen 24095
mp 162 2789 24096
intro 24097
dne 24098
intro 24099
gen 24100
gen 24101
gen 24102
mp 167 24026 24103
intro 24104
+ 11721 1
= 24106 146
imp 24107 89
all 24108
imp 24109 89
+ 11723 1
= 24111 11721
imp 24112 89
all 24113
imp 24114 89
+ 11219 4385
+ 11721 24116
= 24117 146
spec 24113 24116 2789
+ 11265 64
+ 11723 24120
= 24121 8317
= 1 18241
refl 546
law 24124
subst 24123 546 127 2789 24125
subst 13250 127 546 24126 13386
* 18241 5
+ 11265 24128
+ 11723 24129
* 18241 1
= 24130 24131
= 1 10720
refl 113
law 24134
subst 24133 113 17 2789 24135
subst 5035 17 113 24136 5311
= 24130 1
+ 11219 11221
+ 11760 24139
+ 64 24140
* 546 113
* 18241 10720
= 1 24143
= 24143 1
+ 5 435
* 24146 4932
+ 17 583
* 24148 23486
= 24149 1
+ 64 11219
+ 11760 11221
+ 24151 24152
+ 8283 11265
+ 9100 11238
+ 24154 24155
= 24156 1
+ 11219 24152
+ 64 24158
+ 11265 24155
+ 8283 24160
= 24161 11984
+ 11265 18315
+ 9100 20326
= 24163 24164
spec 21340 11760 21341
spec 24165 11221 24166
refl 24159
law 24168
subst 24162 24158 24140 24167 24169
+ 24154 1
= 24171 23586
spec 12892 11219 12893
spec 24172 24152 24173
subst 24157 24159 24141 24170 24174
* 5 4932
* 435 4932
+ 24176 24177
* 17 23486
* 583 23486
+ 24179 24180
= 24181 1
+ 24151 24177
+ 24154 24180
= 24184 24171
= 24180 1
+ 11768 11721
+ 9108 11723
= 24188 1
+ 11760 11721
+ 9100 11723
= 24191 18315
refl 24190
law 24193
subst 24192 11721 11221 11726 24194
+ 1 11723
= 24188 24196
refl 24187
law 24198
subst 24197 11768 11760 11773 24199
subst 24189 24190 24152 24195 24200
* 583 8
+ 9108 8267
= 24202 24203
spec 11848 1 11849
spec 24204 112 24205
subst 24186 24187 24152 24201 24206
refl 24183
law 24208
subst 24185 24177 24152 24207 24209
+ 1 24180
= 24181 24211
= 24179 1
+ 59 11219
+ 69 11265
= 24215 21160
refl 24214
law 24217
subst 24216 59 64 11998 24218
spec 72 112 12418
subst 24213 24214 24151 24219 24220
refl 24178
law 24222
subst 24212 24176 24151 24221 24223
subst 24182 24183 24153 24210 24224
* 24148 1
+ 70 8267
= 24226 24227
spec 12032 435 12033
spec 24228 4932 24229
subst 24150 24178 24153 24225 24230
subst 24150 24153 24141 24175 24231
* 24146 113
* 24148 10720
= 24234 24226
refl 24233
law 24236
subst 24235 113 4932 23564 24237
* 1 10720
= 24143 24239
spec 10388 5 10389
refl 24142
law 24242
subst 24240 546 24146 24241 24243
subst 24145 24233 24147 24238 24244
subst 24145 24147 24141 24232 24245
subst 24144 24142 24141 24246 24243
+ 11760 11219
+ 64 24248
+ 11221 24249
+ 9100 11265
+ 8283 24251
+ 11238 24252
= 24253 1
+ 11221 24248
+ 64 24255
+ 11238 24251
+ 8283 24257
= 24258 11984
= 24257 1
+ 11221 11219
+ 11760 24261
+ 11238 11265
+ 9100 24263
= 24264 18315
+ 11238 1
+ 1 11238
= 24266 24267
spec 15 11221 2789
spec 24268 11219 24269
refl 24262
law 24271
subst 24265 24261 24139 24270 24272
+ 11238 18315
+ 9100 24266
= 24274 24275
+ 11259 8
+ 11259 1
+ 5 24278
= 24277 24279
all 24280
spec 34 11221 2789
spec 24281 11760 24282
spec 24276 11219 24283
subst 24260 24262 24140 24273 24284
refl 24256
law 24286
subst 24259 24255 24140 24285 24287
+ 11238 11984
+ 8283 24266
= 24289 24290
spec 24281 64 24282
spec 24291 24248 24292
subst 24254 24256 24141 24288 24293
* 546 1
+ 11219 24295
+ 11221 24296
+ 11238 24129
= 24298 24266
= 24129 1
+ 64 11760
+ 11219 24301
+ 8283 9100
+ 11265 24303
= 24304 1
+ 11219 11760
+ 64 24306
+ 11265 9100
+ 8283 24308
= 24309 11984
spec 21161 11760 21162
refl 24307
law 24312
subst 24310 24306 24248 24311 24313
spec 23587 11760 23588
subst 24305 24307 24249 24314 24315
= 24129 20326
= 24128 1
* 24146 1
* 24148 5
= 24320 1
+ 59 11768
+ 69 9108
= 24323 1
+ 64 11768
+ 8283 9108
= 24326 11984
refl 24325
law 24328
subst 24327 11768 11760 11773 24329
= 24323 12432
refl 24322
law 24332
subst 24331 59 64 11998 24333
subst 24324 24325 24301 24330 24334
spec 24228 1 24229
subst 24321 24322 24301 24335 24336
= 24128 64
refl 24295
law 24339
subst 24338 546 24146 24241 24340
subst 24318 24319 24301 24337 24341
refl 24296
law 24343
subst 24317 24295 24301 24342 24344
subst 24300 24302 24249 24316 24345
refl 24297
law 24347
subst 24299 24296 24249 24346 24348
+ 1 24129
= 24130 24350
+ 11721 24296
refl 24352
law 24353
subst 24351 11721 11221 11726 24354
subst 24138 24297 24250 24349 24355
subst 24138 24250 24141 24294 24356
subst 24138 24141 24142 24247 24357
subst 24132 113 17 24137 24358
subst 24122 546 127 24127 24359
mp 24118 24119 24360
intro 24361
mp 24115 2789 24362
intro 24363
gen 24364
mp 116 2789 24365
intro 24366
dne 24367
mp 24110 2789 24368
intro 24369
gen 24370
mp 131 2789 24371
intro 24372
dne 24373
intro 24374
intro 24375
gen 24376
gen 24377
gen 24378
gen 24379
mp 158 24105 24380
intro 24381
+ 1043 1
= 24383 133
imp 24384 89
all 24385
imp 24386 89
+ 2758 1
= 24388 1043
imp 24389 89
all 24390
imp 24391 89
+ 1043 8
= 24393 133
spec 24390 8 2789
+ 2758 18
= 24396 4932
+ 18241 1
= 24396 24398
= 24396 1
+ 112 435
+ 5 24401
+ 1 24402
+ 546 113
+ 18241 10720
= 1 24405
= 24405 1
+ 24146 4932
+ 24148 23486
= 24409 1
+ 1 24401
+ 5 24411
spec 32 24401 18674
+ 435 4932
+ 5 24414
+ 583 23486
+ 17 24416
= 24417 25
= 24416 1
+ 1 1043
+ 5 2758
= 24421 8
spec 10388 112 10389
refl 24420
law 24424
subst 24422 1043 24401 24423 24425
+ 583 8
+ 5 1114
= 24427 24428
spec 10253 1 10254
spec 24429 112 24430
subst 24419 24420 24411 24426 24431
refl 24415
law 24433
subst 24418 24414 24411 24432 24434
+ 24148 1
+ 17 1114
= 24436 24437
spec 18343 435 18344
spec 24438 4932 24439
subst 24410 24415 24412 24435 24440
subst 24410 24412 24403 24413 24441
+ 24146 113
+ 24148 10720
= 24444 24436
refl 24443
law 24446
subst 24445 113 4932 23564 24447
+ 1 10720
= 24405 24449
refl 24404
law 24451
subst 24450 546 24146 24241 24452
subst 24407 24443 24408 24448 24453
subst 24407 24408 24403 24442 24454
subst 24406 24404 24403 24455 24452
+ 24401 13
+ 127 583
+ 24458 18393
= 24459 1
+ 1 24146
+ 112 24461
+ 5 24148
+ 127 24463
= 24464 1
+ 112 24146
+ 1 24466
+ 127 24148
+ 5 24468
= 24469 8
+ 127 25
= 24471 24057
spec 18813 5 18814
spec 24472 435 24473
refl 24467
law 24475
subst 24470 24466 24402 24474 24476
spec 18822 24146 18823
subst 24465 24467 24403 24477 24478
+ 435 13
+ 112 24480
+ 583 18393
+ 127 24482
= 24483 128
= 24482 1
+ 1 546
+ 5 18241
= 24487 8
refl 24486
law 24489
subst 24488 546 24146 24241 24490
spec 24429 5 24430
subst 24485 24486 24461 24491 24492
refl 24481
law 24494
subst 24484 24480 24461 24493 24495
+ 24458 1
+ 127 1114
= 24497 24498
+ 546 1
= 24500 18810
all 24501
spec 23 112 2789
spec 24502 435 24503
spec 24499 13 24504
subst 24460 24481 24462 24496 24505
subst 24460 24462 24403 24479 24506
+ 24401 8
+ 24458 18
= 24509 24497
refl 24508
law 24511
subst 24510 8 13 18616 24512
+ 1 18
= 24396 24514
refl 24393
law 24516
subst 24515 1043 24401 24423 24517
subst 24400 24508 24457 24513 24518
subst 24400 24457 24403 24507 24519
subst 24400 24403 24404 24456 24520
subst 24399 113 17 24137 24521
subst 24397 546 127 24127 24522
mp 24394 24395 24523
intro 24524
mp 24392 2789 24525
intro 24526
gen 24527
mp 116 2789 24528
intro 24529
dne 24530
mp 24387 2789 24531
intro 24532
gen 24533
mp 131 2789 24534
intro 24535
dne 24536
intro 24537
intro 24538
gen 24539
gen 24540
gen 24541
gen 24542
mp 145 24382 24543
intro 24544
= 10722 17
spec 2672 8 2789
+ 435 18
= 24548 1
= 24548 13
= 1 3481
subst 24551 10720 112 2789 16091
subst 6337 112 10720 24552 6339
+ 1 23486
+ 3481 5
= 1 24555
= 24555 1
+ 16260 5
= 24558 1
+ 5 3527
spec 32 127 18674
+ 17 546
= 24562 25
spec 3583 1 3584
refl 18821
law 24565
subst 24563 128 3527 24564 24566
+ 16260 1
+ 17 2148
= 24568 24569
spec 18343 127 18344
spec 24570 1 24571
subst 24559 18821 24560 24567 24572
subst 24559 24560 24554 24561 24573
= 24555 13
spec 3583 5 3584
refl 10721
law 24577
subst 24575 10720 23486 24576 24578
subst 24557 24079 24554 24574 24579
subst 24556 10721 24554 24580 24578
+ 127 13
+ 435 18393
= 24583 1
+ 5 3481
= 24585 8
refl 24449
law 24587
subst 24586 10720 23486 24576 24588
all 24429
spec 34 127 2789
spec 24590 1 24591
spec 18812 5 24592
subst 24584 24449 24554 24589 24593
= 24548 2148
refl 10722
law 24596
subst 24595 8 13 18616 24597
subst 24549 24582 24554 24594 24598
subst 24549 24554 10721 24581 24599
subst 24550 10720 112 24553 24600
subst 24549 113 17 24137 24601
mp 24546 24547 24602
intro 24603
mp 2674 2789 24604
intro 24605
gen 24606
mp 116 2789 24607
intro 24608
dne 24609
mp 4810 2789 24610
intro 24611
gen 24612
mp 116 2789 24613
intro 24614
dne 24615
intro 24616
intro 24617
gen 24618
gen 24619
gen 24620
mp 126 24545 24621
intro 24622
spec 106 0 2789
= 7930 1
subst 24625 5 1 2789 8139
mp 14805 24624 24626
intro 24627
intro 24628
gen 24629
gen 24630
mp 111 24623 24631
intro 24632
= 20910 193
spec 100 51 2789
= 1 6
subst 24636 193 302 20926 23875
subst 20914 302 193 24637 20912
mp 24634 24635 24638
intro 24639
gen 24640
mp 103 24633 24641
intro 24642
spec 95 1 2789
spec 3 1 2789
mp 3 24644 24645
intro 24646
gen 24647
mp 98 24643 24648
intro 24649
= 14797 1
spec 90 0 2789
mp 24651 24652 14811
intro 24653
gen 24654
mp 93 24650 24655
intro 24656
* 69 193
* 17 221
= 24658 24659
imp 84 24660
all 24661
* 1 0
* 5 24663
= 1010 24664
ind 84
* 69 0
= 24667 1
* 5 0
* 17 0
= 24670 70
= 1 24669
mul0 1
law 24673
refl 24663
law 24675
subst 24672 24663 0 24674 24676
refl 24669
law 24678
subst 24671 0 24663 24677 24679
= 1 24670
mul0 5
law 24682
subst 24681 24669 0 24683 24679
subst 5947 24669 24664 24680 24684
mul0 59
law 24686
subst 24668 0 24664 24685 24687
mp 24665 24666 24688
* 419 6
= 24690 1
+ 82 69
* 419 5
+ 24693 419
= 24694 1
+ 83 69
+ 21581 419
= 24697 1
+ 59 5
* 17 24699
+ 69 17
* 112 24701
= 24702 324
= 1 23460
mulS 5 1
law 24705
refl 221
law 24707
subst 24704 221 24699 24706 24708
refl 24700
law 24710
subst 24703 24699 221 24709 24711
= 1 24702
+ 69 1
* 112 24714
+ 21581 324
= 24715 24716
spec 19213 59 19214
spec 24717 5 24718
subst 24713 24700 24696 24719 24711
subst 24698 24700 24659 24712 24720
= 24694 20672
refl 24692
law 24723
subst 24722 82 83 2789 24724
subst 24695 24696 24659 24721 24725
mulS 69 1
law 24727
subst 24691 24692 24659 24726 24728
intro 24729
gen 24730
mp 24662 24689 24731
gen 24732
gen 24733
mp 87 24657 24734
intro 24735
* 2057 5
= 24737 1
* 1 18
* 5 2057
= 24740 1
+ 11995 64
+ 11219 8283
= 24743 1
+ 70 64
+ 148 8283
+ 148 1
= 24746 24747
spec 66 1 2789
spec 65 5 24749
refl 24745
law 24751
subst 24748 64 59 24750 24752
= 24743 23540
spec 65 17 24749
refl 24742
law 24756
subst 24754 11995 70 24755 24757
subst 24744 24745 77 24753 24758
* 5 113
+ 11219 59
= 24760 24761
spec 73 17 18483
spec 24762 5 24763
subst 24741 24742 77 24759 24764
* 2057 1
* 1 2057
= 24766 24767
spec 66 18 2789
spec 24768 1 24769
subst 24738 24739 77 24765 24770
gen 24771
gen 24772
gen 24773
mp 81 24736 24774
intro 24775
* 17 23665
+ 69 220
= 24777 24778
imp 72 24779
all 24780
* 5 14797
+ 59 24669
= 24782 24783
ind 72
* 17 7928
= 24786 1
= 69 1
+ 59 0
+ 69 0
= 24790 24714
refl 24789
law 24792
subst 24791 0 24669 24684 24793
= 1 24790
add0 59
law 24796
subst 24795 24789 59 24797 24793
subst 24788 24789 24783 24794 24798
= 24786 70
refl 24782
law 24801
subst 24800 14797 1 14811 24802
subst 24787 59 24783 24799 24803
mp 24784 24785 24804
* 112 23680
= 24806 1
* 17 9
* 112 23678
= 24809 1
+ 68 17
* 112 18
+ 24812 112
= 24813 1
+ 71 17
+ 419 148
+ 24816 112
= 24817 1
+ 70 17
+ 69 24819
+ 148 112
+ 419 24821
+ 419 1
= 24822 24823
mulS 17 1
law 24825
subst 23380 220 24819 24826 23382
refl 24820
law 24828
subst 24824 24819 220 24827 24829
+ 24816 1
+ 419 24747
= 24831 24832
+ 4296 5
+ 24834 1
+ 4296 8
= 24835 24836
all 24837
spec 23 69 2789
spec 24838 70 24839
spec 24833 17 24840
subst 24818 24820 24778 24830 24841
= 24813 4932
refl 24811
law 24844
subst 24843 68 71 2789 24845
subst 24814 24815 24778 24842 24846
mulS 17 8
law 24848
subst 24810 24811 24778 24847 24849
= 24806 324
refl 24777
law 24852
subst 24851 23665 9 23683 24853
subst 24807 24808 24778 24850 24854
intro 24855
gen 24856
mp 24781 24805 24857
gen 24858
gen 24859
mp 75 24776 24860
intro 24861
= 221 22440
imp 65 24863
all 24864
= 24663 48
ind 65
= 24669 1
* 0 5
= 1 24869
spec 49 1 2789
refl 48
law 24872
subst 24870 48 0 24871 24873
subst 24868 0 48 24874 24674
mp 24866 24867 24875
= 23460 1
= 24701 1
+ 64 5
= 1 15450
spec 62 1 2789
spec 61 5 24881
refl 22440
law 24883
subst 24880 22440 24879 24882 24884
= 24701 42
refl 24699
law 24887
subst 24886 59 64 2789 24888
subst 24878 24879 22440 24885 24889
subst 24877 24699 22440 24890 24706
intro 24891
gen 24892
mp 24865 24876 24893
gen 24894
mp 67 24862 24895
intro 24896
* 6 193
+ 221 193
= 24898 24899
imp 61 24900
all 24901
+ 24663 0
= 22563 24903
ind 61
= 22567 1
+ 24669 0
= 1 24907
add0 24663
law 24909
refl 24903
law 24911
subst 24908 24903 24663 24910 24912
subst 5947 24663 24903 24913 24677
subst 24906 0 24903 24914 22571
mp 24904 24905 24915
* 168 6
= 24917 1
+ 267 168
= 24919 1
+ 60 6
+ 69 5
+ 24922 168
= 24923 1
+ 60 5
s 24925
+ 24922 17
s 24927
= 24928 1
+ 24699 1
s 24930
+ 24701 5
s 24932
= 24933 1
+ 24699 193
+ 24701 6
= 24936 23899
refl 24935
law 24938
subst 24937 24699 221 24709 24939
= 1 24936
addS 24699 1
law 24942
subst 24941 24935 24931 24943 24939
subst 24934 24935 24899 24940 24944
= 24928 193
+ 24922 1
+ 24714 5
= 24947 24948
+ 516 1
+ 24823 5
= 24950 24951
all 24952
spec 29 59 2789
spec 24953 1 24954
spec 24949 5 24955
refl 24926
law 24957
subst 24946 24925 24930 24956 24958
subst 24929 24931 24899 24945 24959
addS 60 5
law 24961
subst 24924 24926 24899 24960 24962
= 24919 23903
subst 24964 58 60 2789 22687
subst 24920 24921 24899 24963 24965
mulS 6 1
law 24967
subst 24918 22685 24899 24966 24968
intro 24969
gen 24970
mp 24902 24916 24971
gen 24972
mp 63 24897 24973
intro 24974
* 51 193
= 24976 193
imp 56 24977
all 24978
* 51 0
= 24980 0
ind 56
mul0 51
law 24983
mp 24981 24982 24984
* 51 6
= 24986 1
+ 55 51
+ 233 51
= 24989 1
+ 55 0
s 24991
+ 233 0
s 24993
= 24994 1
s 55
= 234 193
refl 24996
law 24998
subst 24997 55 1 2789 24999
= 24994 193
add0 55
law 25002
refl 24992
law 25004
subst 25001 24991 55 25003 25005
subst 24995 24996 193 25000 25006
addS 55 0
law 25008
subst 24990 24992 193 25007 25009
mulS 51 1
law 25011
subst 24987 24988 193 25010 25012
intro 25013
gen 25014
mp 24979 24985 25015
mp 57 24975 25016
intro 25017
= 8144 1
+ 24663 1
+ 24669 5
= 25021 1
= 25021 13
refl 25020
law 25024
subst 25023 24663 0 24674 25025
subst 25022 2 1 24645 25026
mulS 1 0
law 25028
subst 25019 25020 1 25027 25029
gen 25030
mp 54 25018 25031
intro 25032
* 0 193
= 25034 0
imp 49 25035
all 25036
* 0 0
= 25038 0
ind 49
mul0 0
law 25041
mp 25039 25040 25042
* 0 6
= 25044 1
+ 48 0
+ 24869 0
= 25047 1
add0 48
law 25049
subst 25048 48 0 2789 25050
mulS 0 1
law 25052
subst 25045 25046 0 25051 25053
intro 25054
gen 25055
mp 25037 25043 25056
mp 50 25033 25057
intro 25058
= 113 25
imp 25060 5033
= 128 8
imp 25062 23393
all 25063
spec 40 17 2789
spec 25064 5 25065
spec 25061 1 25066
= 23953 1
spec 14 5 20911
subst 25068 13 8 25069 2789
subst 3643 42 8 25070 23989
mp 36 25067 25071
intro 25072
gen 25073
gen 25074
gen 25075
mp 47 25059 25076
intro 25077
+ 17 193
= 25079 23665
imp 25080 37
imp 38 25081
all 25082
= 7928 14797
imp 25084 104
ind 38
subst 24625 14797 1 14811 2789
subst 4347 7928 1 25087 23915
intro 25088
mp 25085 25086 25089
= 23948 9
inj 25 8
law 25092
+ 112 6
= 25094 1
subst 25095 23665 9 23683 2789
= 1 25094
addS 17 1
law 25098
refl 25079
law 25100
subst 25097 25079 23948 25099 25101
subst 23951 25079 9 25096 25102
mp 25091 25093 25103
mp 36 2789 25104
intro 25105
intro 25106
gen 25107
mp 25083 25090 25108
gen 25109
gen 25110
mp 41 25078 25111
intro 25112
+ 112 18
= 25114 1
+ 2057 5
= 25116 1
+ 18393 1
+ 3212 1
= 25119 19073
spec 18343 17 18344
spec 25120 1 25121
= 25116 13
spec 16263 5 16264
refl 19
law 25125
subst 25123 18 18393 25124 25126
subst 25117 25118 31 25122 25127
= 1 25116
= 5704 19072
spec 10724 5 10725
spec 25130 1 25131
subst 25129 19 20 25132 25126
subst 25115 19 31 25128 25133
gen 25134
gen 25135
gen 25136
mp 35 25113 25137
intro 25138
+ 17 13
+ 135 17
= 1 25141
spec 10724 1 10725
spec 18342 5 25143
refl 26
law 25145
subst 25142 26 25140 25144 25146
= 25114 113
refl 20
law 25149
subst 25148 8 13 18616 25150
subst 25115 25140 26 25147 25151
subst 25117 20 26 25152 25132
gen 25153
gen 25154
gen 25155
mp 30 25139 25156
intro 25157
+ 18 193
+ 17 23665
= 25159 25160
imp 21 25161
all 25162
+ 8 0
+ 5 14797
= 25164 25165
ind 21
+ 18 0
= 25168 1
= 1 7928
refl 14797
law 25171
subst 25170 14797 1 14811 25172
subst 4931 1 14797 25173 7757
add0 8
law 25175
subst 25169 8 25165 25174 25176
mp 25166 25167 25177
+ 2057 6
= 25179 1
s 19
s 25116
= 25182 1
s 20
s 25114
= 25185 1
+ 17 9
+ 112 23678
= 25188 113
refl 25187
law 25190
subst 25189 9 23665 23686 25191
= 1 25188
addS 17 8
law 25194
subst 25193 25187 25184 25195 25191
subst 25186 25187 25160 25192 25196
= 25182 193
refl 25181
law 25199
subst 25198 19 20 2789 25200
subst 25183 25184 25160 25197 25201
addS 18 1
law 25203
subst 25180 25181 25160 25202 25204
intro 25205
gen 25206
mp 25163 25178 25207
gen 25208
gen 25209
mp 24 25158 25210
intro 25211
= 23665 20858
imp 14 25213
all 25214
= 14797 2
ind 14
= 1 14352
refl 2
law 25219
subst 25218 2 1 24645 25220
subst 14805 1 2 25221 14811
mp 25216 25217 25222
s 13
= 1 20861
spec 11 1 2789
spec 10 5 25226
subst 25225 20858 25224 25227 20928
= 23678 193
refl 9
law 25230
subst 25229 8 13 2789 25231
subst 23679 25224 20858 25228 25232
subst 23911 9 20858 25233 23683
intro 25234
gen 25235
mp 25215 25223 25236
gen 25237
mp 16 25212 25238
intro 25239
+ 6 193
s 23665
= 25241 25242
imp 10 25243
all 25244
+ 193 0
= 25246 20915
ind 10
+ 6 0
= 25249 1
subst 23853 1 14797 25173 23875
add0 193
law 25252
subst 25250 193 20915 25251 25253
mp 25247 25248 25254
+ 168 6
= 25256 1
s 7
s 20864
= 25259 1
s 9
s 23678
= 25262 193
refl 25261
law 25264
subst 25263 9 23665 23686 25265
= 25259 193
refl 25258
law 25268
subst 25267 7 9 2789 25269
subst 25260 25261 25242 25266 25270
addS 6 1
law 25272
subst 25257 25258 25242 25271 25273
intro 25274
gen 25275
mp 25245 25255 25276
gen 25277
mp 12 25240 25278
intro 25279
+ 0 193
= 25281 193
imp 3 25282
all 25283
+ 0 0
= 25285 0
ind 3
mp 25286 25287 7831
+ 0 6
= 25289 1
s 2
s 14352
= 25292 193
refl 25291
law 25294
subst 25293 2 1 2789 25295
addS 0 1
law 25297
subst 25290 25291 193 25296 25298
intro 25299
gen 25300
mp 25284 25288 25301
mp 4 25280 25302"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 7 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, (((n1 + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n4 : Nat, ((((n0 + (Nat.succ 0)) + n4) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n2 + n1)) → False)) → False) → (((Nat.succ 0) + n6) = (n2 + n1))) → ((((∀ n7 : Nat, ((((n2 + n1) + n7) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n6) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n5) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((((∃ n4 : Nat, ((n1 + n4) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (((n0 + (Nat.succ 0)) + n4) = n1)) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n2 + n1))) → (((Nat.succ 0) + n6) = (n2 + n1))) ∧ ((∃ n7 : Nat, (((n2 + n1) + n7) = (Nat.succ 0))) → (n6 = 0))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n6)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n6) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n5) = n8))))))))))))) ∧ (n3 = (n4 * n5))))))))))))) :=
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
