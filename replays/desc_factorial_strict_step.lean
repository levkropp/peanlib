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
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
= 3 10
imp 11 6
all 12
imp 13 6
s 1
+ 15 2
v n1
* 1 17
s 18
= 16 19
imp 20 6
all 21
imp 22 6
v n2
* 2 19
+ 25 1
= 24 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 23 31
imp 32 6
s 24
+ 34 2
v n9
s 36
= 35 37
imp 38 6
all 39
imp 40 6
s 17
+ 42 2
* 34 10
s 44
= 43 45
imp 46 6
all 47
imp 48 6
* 2 45
+ 50 17
= 4 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 49 56
imp 57 6
* 34 17
s 59
+ 60 2
s 34
* 62 10
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 2 64
+ 69 59
= 4 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 58 77
imp 41 78
all 79
all 80
s 4
+ 82 2
v n7
s 84
s 85
* 86 17
s 87
= 83 88
imp 89 6
all 90
imp 91 6
* 2 88
+ 93 4
= 24 94
imp 95 6
all 96
imp 97 6
imp 98 6
imp 92 99
imp 100 6
imp 101 6
imp 81 102
imp 103 6
imp 104 6
imp 33 105
imp 106 6
imp 107 6
all 108
imp 109 6
imp 110 6
all 111
imp 112 6
v n6
s 114
+ 115 2
v n5
s 117
= 116 118
imp 119 6
all 120
imp 121 6
= 2 0
imp 122 123
+ 118 2
= 125 114
imp 126 6
all 127
imp 128 6
v n8
s 130
+ 131 10
= 132 36
v n14
= 35 134
imp 135 6
all 136
imp 137 6
imp 138 78
all 139
all 140
v n12
s 142
* 143 17
s 144
= 125 145
imp 146 6
all 147
imp 148 6
* 2 145
+ 150 117
= 24 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 149 156
imp 157 6
imp 158 6
imp 141 159
imp 160 6
imp 161 6
imp 33 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
v n13
s 171
= 35 172
imp 173 6
all 174
imp 175 6
imp 176 78
all 177
all 178
v n11
s 180
s 181
* 182 17
s 183
= 83 184
imp 185 6
all 186
imp 187 6
* 2 184
+ 189 4
= 24 190
imp 191 6
all 192
imp 193 6
imp 194 6
imp 188 195
imp 196 6
imp 197 6
imp 179 198
imp 199 6
imp 200 6
imp 33 201
imp 202 6
imp 203 6
all 204
imp 205 6
imp 206 6
all 207
imp 208 6
= 35 130
imp 210 6
all 211
imp 212 6
imp 213 78
all 214
all 215
s 10
+ 217 2
* 115 17
s 219
= 218 220
imp 221 6
all 222
imp 223 6
* 2 220
+ 225 10
= 24 226
imp 227 6
all 228
imp 229 6
imp 230 6
imp 224 231
imp 232 6
imp 233 6
imp 216 234
imp 235 6
imp 236 6
imp 33 237
imp 238 6
imp 239 6
all 240
imp 241 6
imp 242 6
all 243
imp 244 6
* 17 2
* 246 4
= 247 24
imp 248 6
imp 245 249
imp 250 6
imp 251 6
imp 209 252
imp 253 6
imp 254 6
imp 170 255
imp 256 6
imp 257 6
imp 133 258
imp 259 6
imp 260 6
all 261
imp 262 6
imp 263 6
all 264
imp 265 6
imp 266 6
all 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 129 272
imp 273 6
imp 124 274
imp 275 6
= 10 246
imp 277 6
imp 276 278
imp 279 6
imp 280 6
imp 113 281
imp 282 6
imp 283 6
all 284
imp 285 6
imp 286 6
all 287
imp 288 6
= 35 85
imp 290 6
all 291
imp 292 6
* 17 130
s 294
+ 295 2
= 296 64
imp 297 6
all 298
imp 299 6
+ 69 294
= 4 301
imp 302 6
all 303
imp 304 6
imp 305 6
imp 300 306
imp 307 6
imp 58 308
imp 293 309
all 310
all 311
s 118
* 313 17
s 314
= 218 315
imp 316 6
all 317
imp 318 6
* 2 315
+ 320 10
= 24 321
imp 322 6
all 323
imp 324 6
imp 325 6
imp 319 326
imp 327 6
imp 328 6
imp 312 329
imp 330 6
imp 331 6
imp 33 332
imp 333 6
imp 334 6
all 335
imp 336 6
imp 337 6
all 338
imp 339 6
= 35 17
imp 341 6
all 342
imp 343 6
imp 340 344
imp 289 345
imp 14 346
imp 9 347
all 348
all 349
all 350
all 351"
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
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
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
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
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
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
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
= 267 534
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
+ 267 5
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
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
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
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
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
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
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
imp 771 266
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
= 267 715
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
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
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
* 112 267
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
imp 247 891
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
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
imp 927 291
imp 928 89
imp 929 89
imp 247 930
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
imp 247 944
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
imp 247 974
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
= 0 0
imp 186 990
+ 127 112
= 992 267
v n10
= 169 994
imp 995 89
all 996
imp 997 89
imp 998 924
all 999
all 1000
+ 635 1
s 762
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 267
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 1001 1019
imp 1020 89
imp 1021 89
imp 247 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 169 795
imp 1031 89
all 1032
imp 1033 89
imp 1034 924
all 1035
all 1036
s 591
* 1038 5
s 1039
= 634 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 247 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 762
imp 1066 89
all 1067
imp 1068 89
imp 1069 924
all 1070
all 1071
* 861 5
s 1073
= 737 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 247 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 0
= 1100 17
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
imp 1065 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 993 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 204 1125
imp 1126 89
imp 991 1127
imp 1128 89
imp 186 1129
all 1130
all 1131
+ 267 112
= 1133 584
v n11
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 924
all 1140
all 1141
s 795
* 1143 5
s 1144
= 1002 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 267
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 247 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 634 1005
imp 1171 89
all 1172
imp 1173 89
+ 1010 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1001 1183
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
* 59 127
= 1195 17
+ 1038 1
= 1197 584
imp 1198 89
all 1199
imp 1200 89
= 127 0
imp 1201 1202
+ 584 1
= 1204 591
imp 1205 89
all 1206
imp 1207 89
+ 795 112
= 1209 994
v n15
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 924
all 1216
all 1217
v n13
s 1219
* 1220 5
s 1221
= 1002 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 267
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1218 1236
imp 1237 89
imp 1238 89
imp 247 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n14
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 924
all 1253
all 1254
v n12
s 1256
* 1257 5
s 1258
= 634 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 247 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 59 762
= 1285 17
imp 1286 89
imp 1099 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1247 1293
imp 1294 89
imp 1295 89
imp 1210 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1208 1310
imp 1311 89
imp 1203 1312
imp 1313 89
imp 1196 1314
imp 1099 1315
imp 1194 1316
imp 1170 1317
imp 1134 1318
all 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
= 7 0
imp 1327 89
all 1328
imp 1329 89
= 51 0
imp 1330 1331
+ 0 112
= 1333 127
= 1002 1040
imp 1335 89
all 1336
imp 1337 89
+ 1045 267
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 89
imp 1037 1347
imp 1348 89
imp 1349 89
imp 247 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 634 234
imp 1359 89
all 1360
imp 1361 89
+ 239 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 927 1371
imp 1372 89
imp 1373 89
imp 247 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 51
= 1383 17
imp 1384 89
imp 1099 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1334 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 97 1408
imp 1409 89
imp 1332 1410
imp 1411 89
all 1412
imp 186 89
imp 1414 204
all 1415
all 1416
= 737 234
imp 1418 89
all 1419
imp 1420 89
+ 239 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 927 1430
imp 1431 89
imp 1432 89
imp 247 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1 51
imp 1441 1442
all 1443
= 737 874
imp 1445 89
all 1446
imp 1447 89
+ 879 112
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 955 1457
imp 1458 89
imp 1459 89
imp 247 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 169 591
imp 1469 89
all 1470
imp 1471 89
imp 1472 924
all 1473
all 1474
* 635 5
s 1476
= 737 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 112
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 247 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 168 1
= 5 1503
imp 1504 89
imp 1502 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1468 1510
all 1511
all 1512
= 634 1477
imp 1514 89
all 1515
imp 1516 89
+ 1482 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1475 1526
imp 1527 89
imp 1528 89
imp 247 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1502 104
imp 1537 1538
all 1539
all 1540
all 1541
imp 1099 1196
imp 1194 1543
imp 1170 1544
imp 1134 1545
imp 1314 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
+ 371 17
= 1555 127
= 1002 127
imp 1557 89
all 1558
imp 1559 89
= 5 0
imp 1560 1561
= 128 267
imp 1563 89
all 1564
imp 1565 89
+ 591 112
= 1567 762
= 169 1219
imp 1569 89
all 1570
imp 1571 89
imp 1572 924
all 1573
all 1574
s 1135
* 1576 5
s 1577
= 1002 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 267
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
imp 247 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 169 1256
imp 1604 89
all 1605
imp 1606 89
imp 1607 924
all 1608
all 1609
s 994
* 1611 5
s 1612
= 634 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 247 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 59 267
= 1639 17
imp 1640 89
imp 1099 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1603 1647
imp 1648 89
imp 1649 89
imp 1568 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1566 1664
imp 1665 89
imp 1562 1666
imp 1667 89
= 1002 633
imp 1669 89
all 1670
imp 1671 89
imp 1672 191
= 634 267
imp 1674 89
all 1675
imp 1676 89
+ 1038 112
= 1678 762
= 169 1257
imp 1680 89
all 1681
imp 1682 89
imp 1683 924
all 1684
all 1685
s 1611
* 1687 5
s 1688
= 634 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 247 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1196 89
imp 1099 1715
imp 1716 89
imp 1717 89
imp 1714 1718
imp 1719 89
imp 1720 89
imp 1603 1721
imp 1722 89
imp 1723 89
imp 1679 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1677 1738
imp 1739 89
imp 1673 1740
imp 1741 89
s 635
+ 1743 1
= 1744 633
imp 1745 89
all 1746
imp 1747 89
imp 1748 216
= 1678 1003
= 169 1220
imp 1751 89
all 1752
imp 1753 89
imp 1754 924
all 1755
all 1756
s 1576
* 1758 5
s 1759
= 1002 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 267
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 247 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 267 127
* 59 1786
= 1787 17
imp 1788 89
imp 1099 1789
imp 1790 89
imp 1791 89
imp 1714 1792
imp 1793 89
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
imp 1750 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 639 1812
imp 1813 89
imp 1749 1814
imp 1815 89
imp 1742 1816
imp 1668 1817
imp 1556 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 952 317
all 1825
all 1826
= 737 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 191
imp 1194 1718
imp 1833 89
imp 1834 89
imp 1170 1835
imp 1836 89
imp 1837 89
imp 1134 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 447 1852
imp 1853 89
imp 1832 1854
imp 1855 89
imp 1856 191
imp 1831 1857
all 1858
all 1859
all 1860
= 634 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1561
= 113 127
imp 1867 89
all 1868
imp 1869 89
+ 584 112
= 1871 591
= 1002 1613
imp 1873 89
all 1874
imp 1875 89
+ 1618 267
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1610 1885
imp 1886 89
imp 1887 89
imp 247 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 634 1145
imp 1897 89
all 1898
imp 1899 89
+ 1150 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1142 1909
imp 1910 89
imp 1911 89
imp 247 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1644
imp 1921 89
imp 1922 89
imp 1896 1923
imp 1924 89
imp 1925 89
imp 1872 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1870 1940
imp 1941 89
imp 1866 1942
imp 1943 89
imp 1865 191
imp 1920 1718
imp 1946 89
imp 1947 89
imp 1896 1948
imp 1949 89
imp 1950 89
imp 1872 1951
imp 1952 89
imp 1953 89
all 1954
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
imp 1870 1965
imp 1966 89
imp 1945 1967
imp 1968 89
imp 1969 104
imp 1944 1970
all 1971
all 1972
all 1973
all 1974
imp 180 1331
= 992 127
imp 1065 1388
imp 1978 89
imp 1979 89
imp 1358 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 92 1997
imp 1998 89
imp 1976 1999
imp 2000 89
all 2001
= 634 371
imp 2003 89
all 2004
imp 2005 89
imp 2006 191
= 737 127
imp 2008 89
all 2009
imp 2010 89
+ 861 112
= 2012 591
= 169 1576
imp 2014 89
all 2015
imp 2016 89
imp 2017 924
all 2018
all 2019
s 1143
* 2021 5
s 2022
= 634 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 247 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1718
imp 2049 89
imp 2050 89
imp 1896 2051
imp 2052 89
imp 2053 89
imp 2013 2054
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
imp 2011 2068
imp 2069 89
imp 2007 2070
imp 2071 89
+ 872 1
= 2073 371
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 737 633
imp 2079 89
all 2080
imp 2081 89
= 2012 1038
= 1002 1689
imp 2084 89
all 2085
imp 2086 89
+ 1694 267
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1686 2096
imp 2097 89
imp 2098 89
imp 247 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2048 1792
imp 2108 89
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
imp 2083 2113
imp 2114 89
imp 2115 89
all 2116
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
imp 2082 2127
imp 2128 89
imp 2078 2129
imp 2130 89
imp 2072 2131
imp 1944 2132
all 2133
all 2134
all 2135
all 2136
imp 1856 89
all 2138
imp 2139 89
all 2140
all 2141
= 634 1074
imp 2143 89
all 2144
imp 2145 89
+ 1079 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1072 2155
imp 2156 89
imp 2157 89
imp 247 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1560 191
imp 1638 1718
imp 2168 89
imp 2169 89
imp 1603 2170
imp 2171 89
imp 2172 89
imp 1568 2173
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
imp 1566 2187
imp 2188 89
imp 2167 2189
imp 2190 89
= 17 59
imp 2192 89
imp 2191 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
all 2207
all 2208
imp 447 201
imp 117 191
imp 2211 89
imp 2210 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
all 2217
all 2218
imp 1201 191
imp 1284 1718
imp 2221 89
imp 2222 89
imp 1247 2223
imp 2224 89
imp 2225 89
imp 1210 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1208 2240
imp 2241 89
imp 2220 2242
imp 2243 89
= 127 59
imp 2245 89
imp 2244 2246
imp 2247 89
imp 2248 89
imp 1194 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2191 2192
imp 2166 2258
imp 2257 2259
all 2260
all 2261
all 2262
all 2263
all 2264
imp 2077 191
imp 2107 2051
imp 2267 89
imp 2268 89
imp 2083 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2082 2283
imp 2284 89
imp 2266 2285
imp 2286 89
* 371 5
* 1 168
= 2288 2289
imp 2287 2290
imp 1944 2291
all 2292
all 2293
all 2294
all 2295
= 17 0
imp 1560 2297
* 59 584
= 2299 17
imp 2300 89
imp 1099 2301
imp 2302 89
imp 2303 89
imp 1638 2304
imp 2305 89
imp 2306 89
imp 1603 2307
imp 2308 89
imp 2309 89
imp 1568 2310
imp 2311 89
imp 2312 89
all 2313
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
imp 1566 2324
imp 2325 89
imp 2298 2326
imp 2327 89
imp 1672 1561
imp 1714 1644
imp 2330 89
imp 2331 89
imp 1603 2332
imp 2333 89
imp 2334 89
imp 1679 2335
imp 2336 89
imp 2337 89
all 2338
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
imp 1677 2349
imp 2350 89
imp 2329 2351
imp 2352 89
imp 1566 1867
+ 267 1
= 2355 127
imp 2356 89
all 2357
imp 2358 89
imp 2359 191
imp 2360 89
imp 2354 2361
imp 2362 89
* 5 371
= 2364 70
imp 2363 2365
imp 2353 2366
imp 2328 2367
all 2368
all 2369
all 2370
all 2371
all 2372
+ 994 51
= 169 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 924
all 2379
all 2380
+ 762 51
s 2382
* 2383 5
s 2384
= 634 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 127
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2381 2399
imp 2400 89
imp 2401 89
imp 247 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 584 51
= 1197 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 191
+ 2411 1
= 2417 591
imp 2418 89
all 2419
imp 2420 89
+ 795 51
+ 2422 112
= 2423 994
+ 1248 51
= 169 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 924
all 2430
all 2431
+ 1256 51
s 2433
* 2434 5
s 2435
= 634 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 127
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2432 2450
imp 2451 89
imp 2452 89
imp 247 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 1718
imp 2462 89
imp 2463 89
imp 1247 2464
imp 2465 89
imp 2466 89
imp 2424 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2421 2481
imp 2482 89
imp 2416 2483
imp 2484 89
imp 2485 2246
imp 2486 89
imp 2487 89
imp 2410 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 135 127
imp 1566 2497
imp 2359 1561
imp 2499 89
imp 2498 2500
imp 2501 89
imp 2244 2193
imp 2503 89
imp 2504 89
imp 1194 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 2192
imp 2502 2514
imp 2496 2515
all 2516
all 2517
all 2518
all 2519
all 2520
= 634 0
imp 2522 89
all 2523
imp 2524 89
imp 2525 191
= 2 127
imp 2527 89
all 2528
imp 2529 89
= 1333 591
imp 1382 1718
imp 2532 89
imp 2533 89
imp 1896 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2530 2551
imp 2552 89
imp 2526 2553
imp 2554 89
imp 2555 2193
imp 2556 89
imp 2557 89
imp 1382 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 1442
all 2567
all 2568
* 5 584
s 2570
+ 2571 1
= 2572 273
imp 2573 89
all 2574
imp 2575 89
+ 278 2570
= 127 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 266 2584
imp 251 2585
all 2586
all 2587
imp 2588 1430
imp 2589 89
imp 2590 89
imp 247 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1442
all 2600
all 2601
imp 2214 352
all 2603
all 2604
all 2605
imp 868 1457
imp 2607 89
imp 2608 89
imp 247 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 5 762
s 2618
+ 2619 1
= 2620 273
imp 2621 89
all 2622
imp 2623 89
+ 278 2618
= 127 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 266 2632
imp 1472 2633
all 2634
all 2635
imp 2636 1491
imp 2637 89
imp 2638 89
imp 247 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 1 112
= 5 2648
imp 2649 89
imp 2647 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2617 2655
all 2656
all 2657
all 2658
imp 2636 1526
imp 2660 89
imp 2661 89
imp 247 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2647 104
imp 2670 2671
all 2672
all 2673
all 2674
all 2675
= 169 1038
imp 2677 89
all 2678
imp 2679 89
imp 2680 2633
all 2681
all 2682
* 1743 5
s 2684
= 737 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 112
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2683 2699
imp 2700 89
imp 2701 89
imp 247 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
* 5 112
= 1 2711
imp 2710 2712
imp 2670 2713
all 2714
all 2715
all 2716
all 2717
+ 861 1
= 2719 267
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 2355 584
imp 2725 89
all 2726
imp 2727 89
+ 762 112
= 2729 795
= 1002 1259
imp 2731 89
all 2732
imp 2733 89
+ 1264 267
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 1255 2743
imp 2744 89
imp 2745 89
imp 247 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 634 1578
imp 2755 89
all 2756
imp 2757 89
+ 1583 127
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 1575 2767
imp 2768 89
imp 2769 89
imp 247 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1718
imp 2779 89
imp 2780 89
imp 2754 2781
imp 2782 89
imp 2783 89
imp 2730 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2728 2798
imp 2799 89
imp 2724 2800
imp 2801 89
= 112 59
imp 2803 89
imp 2802 2804
imp 2805 89
imp 2806 89
imp 1065 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2647 108
imp 2815 2816
all 2817
all 2818
all 2819
all 2820
s 146
+ 2822 1
= 2823 148
imp 2824 89
all 2825
imp 2826 89
imp 108 2827
imp 313 2828
imp 1865 2829
all 2830
all 2831
all 2832
all 2833
s 133
+ 2835 1
= 2836 135
imp 2837 89
all 2838
imp 2839 89
imp 108 2840
imp 1865 2841
all 2842
all 2843
all 2844
all 2845
imp 860 317
all 2847
all 2848
imp 317 2849
all 2850
* 5 795
s 2852
+ 2853 1
= 2854 273
imp 2855 89
all 2856
imp 2857 89
+ 278 2852
= 127 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 266 2866
imp 1069 2867
all 2868
all 2869
imp 2870 1088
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
imp 2881 89
all 2882
* 5 994
s 2884
+ 2885 1
= 2886 273
imp 2887 89
all 2888
imp 2889 89
+ 278 2884
= 127 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 266 2898
imp 755 2899
all 2900
all 2901
imp 2902 849
imp 2903 89
imp 2904 89
imp 247 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
hyp
spec 907 112 2917
spec 2916 17 2918
+ 1003 1
= 2920 591
imp 2921 89
all 2922
imp 2923 89
imp 2924 191
+ 591 1
= 2926 762
imp 2927 89
all 2928
imp 2929 89
+ 994 112
= 2931 1135
v n16
= 169 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 924
all 2938
all 2939
s 1248
* 2941 5
s 2942
= 1002 2943
imp 2944 89
all 2945
imp 2946 89
* 1 2943
+ 2948 267
= 17 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2947 2954
imp 2955 89
imp 2956 89
imp 2940 2957
imp 2958 89
imp 2959 89
imp 247 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
= 634 1222
imp 2969 89
all 2970
imp 2971 89
+ 1227 127
= 17 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2972 2978
imp 2979 89
imp 2980 89
imp 1218 2981
imp 2982 89
imp 2983 89
imp 247 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 1718
imp 2993 89
imp 2994 89
imp 2968 2995
imp 2996 89
imp 2997 89
imp 2932 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 2930 3012
imp 3013 89
imp 2925 3014
imp 3015 89
imp 3016 2193
imp 3017 89
imp 3018 89
imp 1920 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
+ 1143 1
= 3030 127
imp 3031 89
all 3032
imp 3033 89
imp 3034 191
= 128 795
imp 3036 89
all 3037
imp 3038 89
= 1567 1256
v n17
= 169 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 924
all 3046
all 3047
s 1211
* 3049 5
s 3050
= 1002 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 267
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3048 3065
imp 3066 89
imp 3067 89
imp 247 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 2170
imp 3077 89
imp 3078 89
imp 3040 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3039 3093
imp 3094 89
imp 3035 3095
imp 3096 89
imp 3097 2193
imp 3098 89
imp 3099 89
imp 2166 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
spec 2208 127 2917
spec 3111 112 3112
imp 1208 2725
= 2926 584
imp 3115 89
all 3116
imp 3117 89
imp 3118 191
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 89
all 3123
= 25 762
imp 3125 89
all 3126
imp 3127 89
= 8 591
imp 3128 3129
+ 762 1
= 3131 17
imp 3132 89
all 3133
imp 3134 89
imp 3135 191
imp 3136 89
imp 3130 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
spec 2218 267 2917
spec 3142 127 3143
* 5 17
s 3145
+ 3146 1
= 3147 127
imp 3148 89
all 3149
imp 3150 89
= 1002 3146
imp 3152 89
all 3153
imp 3154 89
* 17 112
s 3156
= 2719 3157
imp 3158 89
all 3159
imp 3160 89
+ 3157 1
= 3162 5
imp 3163 89
all 3164
imp 3165 89
= 2719 5
imp 3167 89
all 3168
imp 3169 89
imp 3166 3170
imp 3161 3171
= 1197 17
imp 3173 89
all 3174
imp 3175 89
= 1197 5
imp 3177 89
all 3178
imp 3179 89
imp 108 3180
imp 3176 3181
all 3182
s 64
spec 125 633 2917
spec 3183 3184 3185
spec 3172 112 3186
= 633 3184
= 635 1
imp 3189 3170
spec 110 633 2917
spec 3190 3184 3191
= 635 193
= 3030 762
imp 3194 89
all 3195
imp 3196 89
imp 3197 191
= 3131 795
imp 3199 89
all 3200
imp 3201 89
+ 1135 112
= 3203 1256
= 634 2943
imp 3205 89
all 3206
imp 3207 89
+ 2948 127
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 3216 89
imp 2940 3217
imp 3218 89
imp 3219 89
imp 247 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 1718
imp 3229 89
imp 3230 89
imp 3076 3231
imp 3232 89
imp 3233 89
imp 3204 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3202 3248
imp 3249 89
imp 3198 3250
imp 3251 89
imp 3252 2804
imp 3253 89
imp 3254 89
imp 1638 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
= 169 2433
imp 3264 89
all 3265
imp 3266 89
imp 3267 924
all 3268
all 3269
s 2374
* 3271 5
s 3272
= 634 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 127
= 17 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 89
imp 3270 3287
imp 3288 89
imp 3289 89
imp 247 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
= 3030 2382
imp 3299 89
all 3300
imp 3301 89
imp 3302 191
+ 2382 1
= 3304 795
imp 3305 89
all 3306
imp 3307 89
+ 1135 51
+ 3309 112
= 3310 1256
+ 2933 51
= 169 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 924
all 3317
all 3318
s 2425
* 3320 5
s 3321
= 634 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 127
= 17 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
imp 3335 89
imp 3319 3336
imp 3337 89
imp 3338 89
imp 247 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 1718
imp 3348 89
imp 3349 89
imp 3076 3350
imp 3351 89
imp 3352 89
imp 3311 3353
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
imp 3364 89
all 3365
imp 3366 89
imp 3308 3367
imp 3368 89
imp 3303 3369
imp 3370 89
= 584 59
imp 3372 89
imp 3371 3373
imp 3374 89
imp 3375 89
imp 3298 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
+ 1219 51
= 169 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 924
all 3390
all 3391
s 3309
* 3393 5
s 3394
= 634 3395
imp 3396 89
all 3397
imp 3398 89
* 1 3395
+ 3400 127
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3399 3406
imp 3407 89
imp 3408 89
imp 3392 3409
imp 3410 89
imp 3411 89
imp 247 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
+ 1611 1
= 3421 2422
imp 3422 89
all 3423
imp 3424 89
imp 3425 191
+ 2422 1
= 3427 994
imp 3428 89
all 3429
imp 3430 89
+ 2433 112
= 3432 1219
v n18
= 169 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 924
all 3439
all 3440
s 2933
* 3442 5
s 3443
= 1002 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 267
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 89
imp 3441 3458
imp 3459 89
imp 3460 89
imp 247 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
+ 3041 51
= 169 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 924
all 3475
all 3476
+ 1211 51
s 3478
* 3479 5
s 3480
= 634 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 127
= 17 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3494 89
imp 3477 3495
imp 3496 89
imp 3497 89
imp 247 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 1718
imp 3507 89
imp 3508 89
imp 3469 3509
imp 3510 89
imp 3511 89
imp 3433 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3431 3526
imp 3527 89
imp 3426 3528
imp 3529 89
= 591 59
imp 3531 89
imp 3530 3532
imp 3533 89
imp 3534 89
imp 3420 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
+ 584 5
= 3544 591
imp 2930 3545
= 3131 591
imp 3547 89
all 3548
imp 3549 89
imp 3550 1561
imp 3551 89
imp 3546 3552
imp 3553 89
= 3421 795
imp 3555 89
all 3556
imp 3557 89
imp 3558 191
+ 795 1
= 3560 994
imp 3561 89
all 3562
imp 3563 89
+ 1256 112
= 3565 1219
= 634 3051
imp 3567 89
all 3568
imp 3569 89
+ 3056 127
= 17 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3570 3576
imp 3577 89
imp 3578 89
imp 3048 3579
imp 3580 89
imp 3581 89
imp 247 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 1718
imp 3591 89
imp 3592 89
imp 3469 3593
imp 3594 89
imp 3595 89
imp 3566 3596
imp 3597 89
imp 3598 89
all 3599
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
imp 3564 3610
imp 3611 89
imp 3559 3612
imp 3613 89
imp 3614 2193
imp 3615 89
imp 3616 89
imp 2778 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 267 59
imp 3625 3626
imp 3554 3627
imp 3543 3628
+ 1576 1
= 3630 2374
imp 3631 89
all 3632
imp 3633 89
imp 3634 191
+ 2374 1
= 3636 1135
imp 3637 89
all 3638
imp 3639 89
+ 3385 112
= 3641 1248
v n19
= 169 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 924
all 3648
all 3649
s 3041
* 3651 5
s 3652
= 1002 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 267
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3650 3667
imp 3668 89
imp 3669 89
imp 247 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
+ 3434 51
= 169 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 924
all 3684
all 3685
s 3312
* 3687 5
s 3688
= 634 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 127
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
imp 3702 89
imp 3686 3703
imp 3704 89
imp 3705 89
imp 247 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 1718
imp 3715 89
imp 3716 89
imp 3678 3717
imp 3718 89
imp 3719 89
imp 3642 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3640 3734
imp 3735 89
imp 3635 3736
imp 3737 89
= 762 59
imp 3739 89
imp 3738 3740
imp 3741 89
imp 3742 89
imp 2461 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
+ 591 5
= 3752 762
imp 3202 3753
= 3560 762
imp 3755 89
all 3756
imp 3757 89
imp 3758 1561
imp 3759 89
imp 3754 3760
imp 3761 89
= 3630 994
imp 3763 89
all 3764
imp 3765 89
imp 3766 191
+ 994 1
= 3768 1135
imp 3769 89
all 3770
imp 3771 89
+ 1219 112
= 3773 1248
= 634 3444
imp 3775 89
all 3776
imp 3777 89
+ 3449 127
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3441 3787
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
imp 3798 1718
imp 3799 89
imp 3800 89
imp 3678 3801
imp 3802 89
imp 3803 89
imp 3774 3804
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
imp 3815 89
all 3816
imp 3817 89
imp 3772 3818
imp 3819 89
imp 3767 3820
imp 3821 89
imp 3822 2193
imp 3823 89
imp 3824 89
imp 1284 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 3372
imp 3762 3834
imp 3751 3835
all 3836
= 169 3478
imp 3838 89
all 3839
imp 3840 89
imp 3841 924
all 3842
all 3843
s 3385
* 3845 5
s 3846
= 634 3847
imp 3848 89
all 3849
imp 3850 89
* 1 3847
+ 3852 127
= 17 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3851 3858
imp 3859 89
imp 3860 89
imp 3844 3861
imp 3862 89
imp 3863 89
imp 247 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
+ 1257 1
= 3873 3309
imp 3874 89
all 3875
imp 3876 89
imp 3877 191
+ 3309 1
= 3879 1256
imp 3880 89
all 3881
imp 3882 89
+ 2425 112
= 3884 1211
v n20
= 169 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 924
all 3891
all 3892
s 3434
* 3894 5
s 3895
= 1002 3896
imp 3897 89
all 3898
imp 3899 89
* 1 3896
+ 3901 267
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3900 3907
imp 3908 89
imp 3909 89
imp 3893 3910
imp 3911 89
imp 3912 89
imp 247 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
+ 3643 51
= 169 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 924
all 3927
all 3928
s 3470
* 3930 5
s 3931
= 634 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 127
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 89
imp 3929 3946
imp 3947 89
imp 3948 89
imp 247 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 1718
imp 3958 89
imp 3959 89
imp 3921 3960
imp 3961 89
imp 3962 89
imp 3885 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3883 3977
imp 3978 89
imp 3878 3979
imp 3980 89
imp 3981 2246
imp 3982 89
imp 3983 89
imp 3872 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
+ 762 5
= 3993 795
imp 3564 3994
= 3768 795
imp 3996 89
all 3997
imp 3998 89
imp 3999 1561
imp 4000 89
imp 3995 4001
imp 4002 89
= 3873 1135
imp 4004 89
all 4005
imp 4006 89
imp 4007 191
+ 1135 1
= 4009 1256
imp 4010 89
all 4011
imp 4012 89
+ 1248 112
= 4014 1211
= 634 3653
imp 4016 89
all 4017
imp 4018 89
+ 3658 127
= 17 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
imp 4027 89
imp 3650 4028
imp 4029 89
imp 4030 89
imp 247 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 1718
imp 4040 89
imp 4041 89
imp 3921 4042
imp 4043 89
imp 4044 89
imp 4015 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4013 4059
imp 4060 89
imp 4008 4061
imp 4062 89
imp 4063 2193
imp 4064 89
imp 4065 89
imp 2992 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 2192
imp 4003 4075
imp 3992 4076
all 4077
all 4078
+ 1220 1
= 4080 2411
imp 4081 89
all 4082
imp 4083 89
imp 4084 191
= 2417 1219
imp 4086 89
all 4087
imp 4088 89
= 2423 2933
v n21
= 169 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 924
all 4096
all 4097
s 3643
* 4099 5
s 4100
= 1002 4101
imp 4102 89
all 4103
imp 4104 89
* 1 4101
+ 4106 267
= 17 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4105 4112
imp 4113 89
imp 4114 89
imp 4098 4115
imp 4116 89
imp 4117 89
imp 247 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 2464
imp 4127 89
imp 4128 89
imp 4090 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4089 4143
imp 4144 89
imp 4085 4145
imp 4146 89
imp 4147 2246
imp 4148 89
imp 4149 89
imp 2410 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
= 128 1135
imp 4159 89
all 4160
imp 4161 89
= 135 994
imp 4162 4163
= 4009 127
imp 4165 89
all 4166
imp 4167 89
imp 4168 1561
imp 4169 89
imp 4164 4170
imp 4171 89
= 4080 584
imp 4173 89
all 4174
imp 4175 89
imp 4176 191
= 1204 1219
imp 4178 89
all 4179
imp 4180 89
= 1209 2933
imp 4126 2223
imp 4183 89
imp 4184 89
imp 4182 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4181 4199
imp 4200 89
imp 4177 4201
imp 4202 89
imp 4203 2193
imp 4204 89
imp 4205 89
imp 1194 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 2192
imp 4172 4215
imp 4158 4216
all 4217
all 4218
all 4219
spec 2520 584 2917
spec 4220 267 4221
spec 4079 127 4222
spec 3837 1 4223
spec 3629 5 4224
= 3421 112
imp 4226 89
all 4227
imp 4228 89
imp 4229 191
= 113 994
imp 4231 89
all 4232
imp 4233 89
= 1871 1219
imp 3469 1948
imp 4236 89
imp 4237 89
imp 4235 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4234 4252
imp 4253 89
imp 4230 4254
imp 4255 89
imp 4256 3532
imp 4257 89
imp 4258 89
imp 1537 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
+ 267 51
= 861 1
+ 51 267
= 1 2411
+ 1 584
= 1204 4272
spec 15 267 2917
spec 4273 51 4274
refl 4268
law 4276
subst 4271 4268 4270 4275 4277
= 2411 1
+ 267 0
s 4280
+ 584 0
s 4282
= 4283 193
add0 267
law 4285
refl 4281
law 4287
subst 4284 4280 267 4286 4288
addS 267 0
law 4290
subst 4279 4281 635 4289 4291
subst 4271 4268 635 4292 4277
subst 4269 4268 4270 4275 4293
subst 4269 4270 4268 4278 4294
subst 4267 635 4268 4295 2917
mp 3384 4225 4296
mp 3122 4297 2917
mp 3263 4298 2917
refl 633
law 4300
subst 3193 127 64 4299 4301
mp 3188 3192 4302
mp 3155 3187 4303
* 591 112
+ 4305 1
= 4306 127
imp 4307 89
all 4308
imp 4309 89
= 3147 4305
imp 4311 89
all 4312
imp 4313 89
* 762 127
= 3162 4315
imp 4316 89
all 4317
imp 4318 89
+ 4315 1
= 4320 5
imp 4321 89
all 4322
imp 4323 89
imp 4324 3166
imp 4319 4325
* 112 127
s 4327
+ 4328 1
= 4329 17
imp 4330 89
all 4331
imp 4332 89
= 4329 5
imp 4334 89
all 4335
imp 4336 89
imp 108 4337
imp 4333 4338
all 4339
* 584 17
spec 125 3184 2917
spec 4340 4341 4342
spec 4326 112 4343
s 2711
+ 4345 1
= 4346 4305
imp 4347 89
all 4348
imp 4349 89
= 3147 4345
imp 4351 89
all 4352
imp 4353 89
* 17 127
s 4355
= 3162 4356
imp 4357 89
all 4358
imp 4359 89
+ 4356 1
= 4361 5
imp 4362 89
all 4363
imp 4364 89
imp 4365 3166
imp 4360 4366
* 1 17
s 4368
spec 4340 4369 4342
spec 4367 4341 4370
+ 3145 1
= 4372 2711
imp 4373 89
all 4374
imp 4375 89
+ 3156 1
= 4377 5
imp 4378 89
all 4379
imp 4380 89
= 3162 6
imp 4382 89
all 4383
imp 4384 89
imp 4381 4385
spec 175 64 2917
spec 4386 4368 4387
= 25 17
imp 4389 89
all 4390
imp 4391 89
= 4377 69
imp 4393 89
all 4394
imp 4395 89
imp 121 4396
imp 4392 4397
= 113 112
imp 4399 89
all 4400
imp 4401 89
+ 421 1
= 4403 148
imp 4404 89
all 4405
imp 4406 89
imp 108 4407
imp 4402 4408
all 4409
spec 157 1 2917
spec 156 1 4411
spec 4410 5 4412
spec 4398 17 4413
spec 92 1 2917
mp 92 4414 4415
* 5 1135
s 4417
+ 4418 1
= 4419 273
imp 4420 89
all 4421
imp 4422 89
+ 278 4417
= 127 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 266 4431
imp 998 4432
all 4433
all 4434
imp 4435 1019
imp 4436 89
imp 4437 89
imp 247 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 3614 2246
imp 4447 89
imp 4448 89
imp 2778 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
* 5 1256
s 4458
+ 4459 1
= 4460 273
imp 4461 89
all 4462
imp 4463 89
+ 278 4458
= 127 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4464 4470
imp 4471 89
imp 266 4472
imp 1139 4473
all 4474
all 4475
= 737 1145
imp 4477 89
all 4478
imp 4479 89
+ 1150 112
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 4476 4489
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
imp 4500 121
imp 4457 4501
imp 3822 2804
imp 4503 89
imp 4504 89
imp 1284 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
* 5 1219
s 4514
+ 4515 1
= 4516 273
imp 4517 89
all 4518
imp 4519 89
+ 278 4514
= 127 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 266 4528
imp 1607 4529
all 4530
all 4531
= 737 1613
imp 4533 89
all 4534
imp 4535 89
+ 1618 112
= 17 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4536 4542
imp 4543 89
imp 4544 89
imp 4532 4545
imp 4546 89
imp 4547 89
imp 247 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 108
imp 4513 4557
all 4558
= 3873 267
imp 4560 89
all 4561
imp 4562 89
imp 4563 191
= 2355 1256
imp 4565 89
all 4566
imp 4567 89
= 2729 1211
imp 3921 2781
imp 4570 89
imp 4571 89
imp 4569 4572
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
imp 4583 89
all 4584
imp 4585 89
imp 4568 4586
imp 4587 89
imp 4564 4588
imp 4589 89
imp 4590 2804
imp 4591 89
imp 4592 89
imp 1065 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
* 5 1248
s 4602
+ 4603 1
= 4604 273
imp 4605 89
all 4606
imp 4607 89
+ 278 4602
= 127 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
imp 266 4616
imp 1472 4617
all 4618
all 4619
imp 4620 1491
imp 4621 89
imp 4622 89
imp 247 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 108
imp 4601 4632
all 4633
all 4634
spec 2820 584 2917
spec 4635 267 4636
spec 4559 5 4637
spec 4502 17 4638
mp 3263 4639 2917
mp 4446 4640 2917
mp 447 4416 4641
mp 4376 4388 4642
mp 4354 4371 4643
= 7 591
imp 4645 89
all 4646
imp 4647 89
* 762 5
= 4361 4649
imp 4650 89
all 4651
imp 4652 89
imp 707 4653
imp 432 4654
imp 1069 4655
= 737 795
imp 4657 89
all 4658
imp 4659 89
s 421
+ 4661 1
* 795 5
= 4662 4663
imp 4664 89
all 4665
imp 4666 89
imp 108 4667
imp 313 4668
imp 4660 4669
all 4670
spec 2833 1 2917
spec 2832 584 4672
spec 4671 17 4673
spec 4656 17 4674
imp 1208 89
= 7 762
imp 4677 89
all 4678
imp 4679 89
= 1 5
mp 3119 2917 2917
intro 4682
intro 4683
mp 3121 2917 4684
intro 4685
dne 4686
= 2926 5
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 3129 89
all 4693
imp 4694 89
imp 4692 4695
spec 206 267 2917
spec 4696 584 4697
mp 4676 4698 2917
mp 3118 4687 4699
refl 1
law 4701
subst 4681 1 0 4700 4702
subst 4680 0 1 4703 2917
mp 4648 2917 4704
intro 4705
+ 0 5
s 4707
+ 4708 1
= 4709 591
imp 4710 89
all 4711
imp 4712 89
= 7 4708
imp 4714 89
all 4715
imp 4716 89
+ 0 17
s 4718
= 169 4719
imp 4720 89
all 4721
imp 4722 89
+ 4719 1
= 4724 5
imp 4725 89
all 4726
imp 4727 89
imp 4728 186
imp 4723 4729
= 737 5
imp 4731 89
all 4732
imp 4733 89
imp 108 4734
imp 1831 4735
all 4736
s 2
spec 125 193 2917
spec 4737 4738 4739
spec 4730 584 4740
= 193 4738
= 6 1
imp 4743 186
spec 110 193 2917
spec 4744 4738 4745
= 1 4708
= 4708 1
+ 1 51
spec 15 1 2917
spec 14 51 4750
+ 5 51
= 1 4752
= 4752 1
+ 1 0
s 4755
+ 5 0
s 4757
= 4758 193
add0 1
law 4760
refl 4756
law 4762
subst 4759 4755 1 4761 4763
addS 1 0
law 4765
subst 4754 4756 193 4764 4766
refl 4749
law 4768
subst 4753 4749 193 4767 4769
= 4708 193
spec 3 1 2917
refl 4738
law 4773
subst 4771 2 1 4772 4774
subst 4748 193 4749 4770 4775
subst 4748 4749 304 4751 4776
subst 4747 4738 304 4777 4774
subst 4743 4749 304 4751 4770
subst 4743 304 4738 4778 4779
mp 4742 4746 4780
mp 4717 4741 4781
+ 3544 1
= 4783 591
imp 4784 89
all 4785
imp 4786 89
= 4709 3544
imp 4788 89
all 4789
imp 4790 89
+ 591 17
= 4724 4792
imp 4793 89
all 4794
imp 4795 89
+ 4792 1
= 4797 5
imp 4798 89
all 4799
imp 4800 89
imp 4801 4728
imp 4796 4802
s 1333
+ 4804 1
= 4805 17
imp 4806 89
all 4807
imp 4808 89
= 4805 5
imp 4810 89
all 4811
imp 4812 89
imp 108 4813
imp 4809 4814
all 4815
spec 125 4738 2917
spec 4816 2355 4817
spec 4803 584 4818
= 304 584
imp 4820 89
all 4821
imp 4822 89
= 304 591
imp 4824 89
all 4825
imp 4826 89
= 4724 3752
imp 4828 89
all 4829
imp 4830 89
imp 108 4831
imp 4827 4832
= 304 762
imp 4834 89
all 4835
imp 4836 89
= 4724 3993
imp 4838 89
all 4839
imp 4840 89
imp 108 4841
imp 4837 4842
all 4843
= 4724 135
imp 4845 89
all 4846
imp 4847 89
imp 108 4848
imp 565 4849
all 4850
all 4851
spec 2845 0 2917
spec 4852 267 4853
spec 4844 1 4854
spec 4833 1 4855
mp 4823 4856 2917
mp 92 4857 4415
mp 4791 4819 4858
= 3544 1
imp 4860 4801
spec 110 2355 2917
spec 4861 584 4862
mp 3114 2917 2917
intro 4864
intro 4865
mp 3121 2917 4866
intro 4867
dne 4868
mp 1208 4869 2917
mp 2725 4863 4870
mp 4787 4859 4871
mp 4713 4782 4872
mp 4648 2917 4873
intro 4874
mp 4676 4706 4875
intro 4876
dne 4877
mp 4648 4675 4878
imp 4500 317
imp 755 4529
all 4881
all 4882
imp 4883 849
imp 4884 89
imp 4885 89
imp 247 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 317
all 4895
spec 2850 584 2917
mp 4827 4897 2917
spec 4896 267 4898
spec 4880 17 4899
mp 4446 4900 2917
mp 565 4879 4901
spec 92 17 2917
mp 4402 4902 4903
mp 4350 4644 4904
mp 4314 4344 4905
= 4341 112
= 4305 1
imp 4908 4324
spec 110 4341 2917
spec 4909 112 4910
= 1 127
= 127 1
* 17 584
= 1 4305
* 591 1
* 1 591
= 4916 4917
spec 66 584 2917
spec 4918 17 4919
refl 4341
law 4921
subst 4915 4341 4914 4920 4922
= 169 1611
imp 4924 89
all 4925
imp 4926 89
imp 4927 4432
all 4928
all 4929
s 1003
* 4931 5
s 4932
= 2719 4933
imp 4934 89
all 4935
imp 4936 89
* 1 4933
+ 4938 584
= 17 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 4937 4944
imp 4945 89
imp 4946 89
imp 4930 4947
imp 4948 89
imp 4949 89
imp 247 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
= 2719 1145
imp 4959 89
all 4960
imp 4961 89
+ 1150 584
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 89
imp 4476 4971
imp 4972 89
imp 4973 89
imp 247 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2017 4473
all 4983
all 4984
= 737 2023
imp 4986 89
all 4987
imp 4988 89
+ 2028 112
= 17 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4989 4995
imp 4996 89
imp 4997 89
imp 4985 4998
imp 4999 89
imp 5000 89
imp 247 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
* 112 591
= 1 5010
imp 5009 5011
imp 4982 5012
imp 4532 1627
imp 5014 89
imp 5015 89
imp 247 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 1683 4529
all 5025
all 5026
= 737 1689
imp 5028 89
all 5029
imp 5030 89
+ 1694 112
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 5027 5040
imp 5041 89
imp 5042 89
imp 247 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
= 1 2618
imp 5051 5052
imp 5024 5053
all 5054
imp 4620 1526
imp 5056 89
imp 5057 89
imp 247 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 2680 4617
all 5067
all 5068
imp 5069 2699
imp 5070 89
imp 5071 89
imp 247 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
= 1 2852
imp 5080 5081
imp 5066 5082
all 5083
all 5084
spec 2717 584 2917
spec 5085 267 5086
spec 5055 17 5087
spec 5013 112 5088
mp 4446 5089 2917
mp 4958 5090 2917
subst 4913 4914 4341 4923 5091
refl 112
law 5093
subst 4912 112 4341 5092 5094
mp 4907 4911 5095
mp 4310 4906 5096
mp 3151 4304 5097
mp 1560 2917 5098
intro 5099
gen 5100
mp 3124 3144 5101
intro 5102
dne 5103
mp 1865 2917 5104
intro 5105
gen 5106
mp 3029 3113 5107
intro 5108
dne 5109
mp 1831 2917 5110
intro 5111
gen 5112
mp 2883 2919 5113
intro 5114
dne 5115
intro 5116
intro 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
intro 5124
imp 2617 317
all 5126
imp 2848 5127
all 5128
imp 2599 317
all 5130
ind 2848
imp 251 845
all 5133
all 5134
imp 5135 1430
imp 5136 89
imp 5137 89
imp 247 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 1442
spec 2601 5 2917
spec 5147 1 5148
mp 2599 5149 2917
subst 4681 1 51 5150 4702
spec 92 51 2917
subst 317 51 1 5151 5152
intro 5153
gen 5154
mp 5131 5132 5155
* 1 127
= 5 5157
imp 5158 89
imp 2881 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 2710 5164
imp 865 2867
all 5166
all 5167
imp 5168 1457
imp 5169 89
imp 5170 89
imp 247 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 1472 2899
all 5180
all 5181
imp 5182 1491
imp 5183 89
imp 5184 89
imp 247 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
* 1 267
= 5 5194
imp 5195 89
imp 5193 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5179 5201
all 5202
spec 2658 17 2917
spec 5203 5 5204
spec 5165 1 5205
mp 2617 5206 2917
= 1 17
mp 2649 2917 2917
intro 5209
intro 5210
mp 2651 2917 5211
intro 5212
dne 5213
refl 5
law 5215
subst 5208 5 2648 5214 5216
spec 324 1 2917
spec 323 112 5218
imp 2881 317
spec 5220 1 2917
mp 2647 2917 2917
intro 5222
intro 5223
mp 2651 2917 5224
intro 5225
dne 5226
mp 2647 5221 5227
mp 317 5219 5228
mp 432 5229 2917
subst 317 2648 5 5217 5230
mp 313 2917 5231
intro 5232
gen 5233
mp 2654 5207 5234
intro 5235
dne 5236
intro 5237
gen 5238
intro 5239
gen 5240
mp 5129 5156 5241
intro 5242
gen 5243
mp 2851 5125 5244
intro 5245
+ 633 17
+ 5247 1
= 5248 135
imp 5249 89
all 5250
imp 5251 89
= 2836 5247
imp 5253 89
all 5254
imp 5255 89
s 1133
+ 5257 1
+ 635 112
= 5258 5259
imp 5260 89
all 5261
imp 5262 89
+ 5259 1
= 5264 5
imp 5265 89
all 5266
imp 5267 89
= 5258 5
imp 5269 89
all 5270
imp 5271 89
imp 5268 5272
imp 5263 5273
+ 584 127
s 5275
+ 5276 1
= 5277 17
imp 5278 89
all 5279
imp 5280 89
= 5277 5
imp 5282 89
all 5283
imp 5284 89
imp 108 5285
imp 5281 5286
all 5287
+ 371 5
s 135
spec 125 5290 2917
spec 5288 5289 5291
spec 5274 25 5292
= 5290 5289
= 2835 1
imp 5295 5272
spec 110 5290 2917
spec 5296 5289 5297
= 1 5247
s 128
= 634 5300
spec 11 112 2917
spec 5301 5 5302
refl 5289
law 5304
subst 5299 5289 5290 5303 5305
mp 5294 5298 5306
mp 5256 5293 5307
+ 127 5
= 5264 5309
imp 5310 89
all 5311
imp 5312 89
imp 121 5313
imp 1560 5314
+ 861 17
+ 5316 1
= 5317 547
imp 5318 89
all 5319
imp 5320 89
imp 108 5321
imp 2723 5322
all 5323
= 1197 112
imp 5325 89
all 5326
imp 5327 89
+ 1038 17
+ 5329 1
= 5330 135
imp 5331 89
all 5332
imp 5333 89
imp 108 5334
imp 5328 5335
all 5336
all 5337
spec 144 371 2917
spec 5338 17 5339
spec 5324 5 5340
spec 5315 1 5341
mp 1865 5342 2917
mp 108 5343 2917
mp 5252 5308 5344
intro 5345
intro 5346
gen 5347
gen 5348
gen 5349
gen 5350
mp 2846 5246 5351
intro 5352
* 633 17
+ 5354 1
= 5355 148
imp 5356 89
all 5357
imp 5358 89
= 2823 5354
imp 5360 89
all 5361
imp 5362 89
* 267 112
s 5364
+ 5365 1
* 635 112
= 5366 5367
imp 5368 89
all 5369
imp 5370 89
+ 5367 1
= 5372 5
imp 5373 89
all 5374
imp 5375 89
= 5366 5
imp 5377 89
all 5378
imp 5379 89
imp 5376 5380
imp 5371 5381
* 584 127
s 5383
+ 5384 1
= 5385 17
imp 5386 89
all 5387
imp 5388 89
= 5385 5
imp 5390 89
all 5391
imp 5392 89
imp 108 5393
imp 5389 5394
all 5395
s 148
spec 125 5397 2917
spec 5396 2288 5398
spec 5382 70 5399
+ 146 51
+ 5401 1
= 5402 5354
imp 5403 89
all 5404
imp 5405 89
= 2823 5401
imp 5407 89
all 5408
imp 5409 89
+ 5364 51
= 5366 5411
imp 5412 89
all 5413
imp 5414 89
+ 5411 1
= 5416 5
imp 5417 89
all 5418
imp 5419 89
imp 5420 5380
imp 5415 5421
+ 148 51
spec 5396 5423 5398
spec 5422 2288 5424
= 5397 5423
= 2822 1
imp 5427 5380
spec 110 5397 2917
spec 5428 5423 5429
+ 51 2711
= 1 5401
= 5401 1
+ 2711 51
+ 4355 1
+ 1 4355
= 5435 5436
spec 15 2711 2917
spec 5437 51 5438
= 5401 4749
* 127 1
= 5441 5157
spec 66 112 2917
spec 5442 5 5443
refl 5423
law 5445
subst 5440 148 2711 5444 5446
subst 5433 5434 5431 5439 5447
subst 5432 5423 5431 5448 5446
+ 4355 51
= 1 5450
= 5450 1
+ 2711 0
s 5453
+ 4355 0
s 5455
= 5456 193
add0 2711
law 5458
refl 5454
law 5460
subst 5457 5453 2711 5459 5461
addS 2711 0
law 5463
subst 5452 5454 4345 5462 5464
refl 5434
law 5466
subst 5451 5434 4345 5465 5467
= 2822 193
refl 5397
law 5470
subst 5469 148 2711 5444 5471
subst 5427 4345 5434 5468 5472
subst 5427 5434 5431 5439 5473
subst 5427 5431 5423 5449 5474
mp 5426 5430 5475
mp 5410 5425 5476
+ 146 17
+ 5478 1
= 5479 5354
imp 5480 89
all 5481
imp 5482 89
= 5402 5478
imp 5484 89
all 5485
imp 5486 89
+ 5364 112
= 5416 5488
imp 5489 89
all 5490
imp 5491 89
+ 5488 1
= 5493 5
imp 5494 89
all 5495
imp 5496 89
imp 5497 5420
imp 5492 5498
+ 5383 51
+ 5500 1
= 5501 17
imp 5502 89
all 5503
imp 5504 89
= 5501 5
imp 5506 89
all 5507
imp 5508 89
imp 108 5509
imp 5505 5510
all 5511
+ 148 5
spec 125 5423 2917
spec 5512 5513 5514
spec 5499 2288 5515
= 147 146
imp 5517 89
all 5518
imp 5519 89
+ 5364 1
= 5521 5364
imp 5522 89
all 5523
imp 5524 89
+ 5364 5
= 5416 5526
imp 5527 89
all 5528
imp 5529 89
imp 317 5530
imp 5525 5531
+ 5383 1
= 5533 5383
imp 5534 89
all 5535
imp 5536 89
+ 5383 17
+ 5538 1
+ 5383 5
= 5539 5540
imp 5541 89
all 5542
imp 5543 89
imp 108 5544
imp 5537 5545
all 5546
* 591 267
+ 5548 1
= 5549 112
imp 5550 89
all 5551
imp 5552 89
+ 5548 17
+ 5554 1
= 5555 135
imp 5556 89
all 5557
imp 5558 89
imp 108 5559
imp 5553 5560
all 5561
all 5562
spec 144 148 2917
spec 5563 148 5564
spec 5547 51 5565
spec 5532 5 5566
spec 92 148 2917
mp 5520 5567 5568
mp 313 5569 2917
mp 5487 5516 5570
= 5513 2288
= 5478 1
imp 5573 5497
spec 110 5513 2917
spec 5574 2288 5575
+ 5 2711
= 1 5354
= 5354 1
+ 51 112
* 5580 5
+ 51 127
* 5582 17
= 5583 1
+ 233 148
* 51 17
+ 5586 146
= 5587 1
+ 5 148
+ 17 146
= 5590 25
refl 5589
law 5592
subst 5591 148 2711 5444 5593
+ 1 146
= 5587 5595
spec 56 5 2917
refl 5585
law 5598
subst 5596 233 5 5597 5599
subst 5588 5589 5577 5594 5600
* 5582 1
+ 55 5441
= 5602 5603
+ 51 5
* 5605 1
+ 55 59
= 5606 5607
all 5608
spec 80 51 2917
spec 5609 112 5610
spec 5604 5 5611
subst 5584 5585 5577 5601 5612
= 5354 4368
= 633 1
+ 112 51
+ 1 127
= 128 5617
spec 15 112 2917
spec 5618 51 5619
+ 127 51
= 1 5621
= 5621 1
+ 112 0
s 5624
+ 127 0
s 5626
= 5627 193
add0 112
law 5629
refl 5625
law 5631
subst 5628 5624 112 5630 5632
addS 112 0
law 5634
subst 5623 5625 371 5633 5635
refl 5616
law 5637
subst 5622 5616 371 5636 5638
subst 5615 5616 5580 5620 5639
refl 2288
law 5641
subst 5614 371 5580 5640 5642
subst 5579 5581 5577 5613 5643
subst 5578 2288 5577 5644 5642
+ 2711 5
spec 5437 5 5438
= 5478 42
refl 5513
law 5649
subst 5648 148 2711 5444 5650
subst 5573 5646 5577 5647 5651
subst 5573 5577 2288 5645 5652
mp 5572 5576 5653
mp 5483 5571 5654
mp 5406 5477 5655
mp 5363 5400 5656
* 127 5
= 5372 5658
imp 5659 89
all 5660
imp 5661 89
imp 121 5662
imp 1560 5663
* 861 17
+ 5665 1
* 267 5
= 5666 5667
imp 5668 89
all 5669
imp 5670 89
imp 108 5671
imp 2723 5672
all 5673
* 1038 17
+ 5675 1
= 5676 148
imp 5677 89
all 5678
imp 5679 89
imp 108 5680
imp 5328 5681
all 5682
all 5683
spec 157 371 2917
spec 5684 17 5685
spec 5674 5 5686
spec 5664 1 5687
mp 1865 5688 2917
mp 108 5689 2917
mp 5359 5657 5690
intro 5691
intro 5692
intro 5693
gen 5694
gen 5695
gen 5696
gen 5697
mp 2834 5353 5698
intro 5699
= 169 1143
imp 5701 89
all 5702
imp 5703 89
imp 5704 924
all 5705
all 5706
s 1038
* 5708 5
s 5709
= 634 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 127
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 89
imp 5707 5724
imp 5725 89
imp 5726 89
imp 247 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
= 2719 635
imp 5736 89
all 5737
imp 5738 89
imp 5739 191
= 1002 584
imp 5741 89
all 5742
imp 5743 89
+ 1003 112
= 5745 795
= 634 1760
imp 5747 89
all 5748
imp 5749 89
+ 1765 127
= 17 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5750 5756
imp 5757 89
imp 5758 89
imp 1757 5759
imp 5760 89
imp 5761 89
imp 247 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 1718
imp 5771 89
imp 5772 89
imp 2754 5773
imp 5774 89
imp 5775 89
imp 5746 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5744 5790
imp 5791 89
imp 5740 5792
imp 5793 89
imp 5794 2804
imp 5795 89
imp 5796 89
imp 5735 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 2710 108
imp 5805 5806
all 5807
all 5808
imp 2819 5809
all 5810
= 1002 0
imp 5812 89
all 5813
imp 5814 89
imp 5815 191
= 2 267
imp 5817 89
all 5818
imp 5819 89
= 1333 762
imp 1603 2534
imp 5822 89
imp 5823 89
imp 5821 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5820 5838
imp 5839 89
imp 5816 5840
imp 5841 89
imp 5842 2804
imp 5843 89
imp 5844 89
imp 1382 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5146 108
imp 5853 5854
all 5855
all 5856
ind 2819
= 17 1
imp 5859 121
spec 110 5 2917
spec 5860 1 5861
imp 251 2633
all 5863
all 5864
imp 5865 1430
imp 5866 89
imp 5867 89
imp 247 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 1442
spec 2601 17 2917
spec 5877 1 5878
mp 5146 5879 2917
subst 4681 1 51 5880 4702
= 2719 0
imp 5882 89
all 5883
imp 5884 89
imp 5885 191
= 2 584
imp 5887 89
all 5888
imp 5889 89
= 1333 795
imp 2754 2534
imp 5892 89
imp 5893 89
imp 5891 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5890 5908
imp 5909 89
imp 5886 5910
imp 5911 89
imp 5912 2193
imp 5913 89
imp 5914 89
imp 1382 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 1442
spec 2568 17 2917
spec 5924 5 5925
mp 5853 5926 2917
subst 5859 51 1 5881 5927
mp 104 5862 5928
intro 5929
intro 5930
gen 5931
gen 5932
mp 5857 5858 5933
= 4372 127
imp 5935 89
all 5936
imp 5937 89
= 2355 3145
imp 5939 89
all 5940
imp 5941 89
= 1204 3156
imp 5943 89
all 5944
imp 5945 89
= 1204 5
imp 5947 89
all 5948
imp 5949 89
imp 4381 5950
imp 5946 5951
= 2926 17
imp 5953 89
all 5954
imp 5955 89
imp 108 4691
imp 5956 5957
all 5958
spec 125 127 2917
spec 5959 64 5960
spec 5952 112 5961
= 127 64
= 267 1
imp 5964 5950
spec 110 127 2917
spec 5965 64 5966
mp 5963 5967 4299
mp 5942 5962 5968
= 4372 4305
imp 5970 89
all 5971
imp 5972 89
= 4377 4315
imp 5974 89
all 5975
imp 5976 89
imp 4324 4381
imp 5977 5978
+ 4327 1
= 5980 17
imp 5981 89
all 5982
imp 5983 89
= 5980 5
imp 5985 89
all 5986
imp 5987 89
imp 108 5988
imp 5984 5989
all 5990
spec 125 64 2917
spec 5991 4341 5992
spec 5979 112 5993
= 4377 4649
imp 5995 89
all 5996
imp 5997 89
imp 121 5998
imp 3128 5999
= 113 795
imp 6001 89
all 6002
imp 6003 89
= 4403 4663
imp 6005 89
all 6006
imp 6007 89
imp 108 6008
imp 6004 6009
all 6010
spec 156 584 4411
spec 6011 5 6012
spec 6000 17 6013
imp 2930 1205
imp 3550 191
imp 6016 89
imp 6015 6017
imp 6018 89
= 8 762
imp 6020 89
all 6021
imp 6022 89
imp 6019 6023
= 25 795
imp 6025 89
all 6026
imp 6027 89
imp 6028 6020
= 3560 17
imp 6030 89
all 6031
imp 6032 89
imp 6033 191
imp 6034 89
imp 6029 6035
imp 6036 89
= 8 795
imp 6038 89
all 6039
imp 6040 89
imp 6037 6041
all 6042
spec 2605 584 2917
spec 6043 267 6044
spec 6024 1 6045
mp 3122 6046 2917
mp 4695 6014 6047
spec 4559 5 2917
spec 4502 17 6049
mp 3263 6050 2917
mp 4446 6051 2917
mp 447 6048 6052
mp 5973 5994 6053
mp 4310 6054 5096
mp 5938 5969 6055
mp 2359 2917 6056
intro 6057
gen 6058
mp 3124 3144 6059
intro 6060
dne 6061
mp 132 2917 6062
intro 6063
gen 6064
mp 3029 3113 6065
intro 6066
dne 6067
mp 117 2917 6068
intro 6069
gen 6070
mp 2883 2919 6071
intro 6072
dne 6073
intro 6074
intro 6075
gen 6076
gen 6077
intro 6078
gen 6079
mp 5811 5934 6080
gen 6081
mp 2821 5700 6082
intro 6083
* 127 584
s 6085
+ 6086 1
= 6087 2685
imp 6088 89
all 6089
imp 6090 89
+ 2690 6085
= 17 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6091 6097
imp 6098 89
imp 6099 89
imp 2683 6100
imp 6101 89
imp 6102 89
imp 247 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
= 169 1003
imp 6112 89
all 6113
imp 6114 89
imp 6115 2867
all 6116
all 6117
s 861
* 6119 5
s 6120
= 634 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 127
= 17 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
imp 6134 89
imp 6118 6135
imp 6136 89
imp 6137 89
imp 247 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
= 737 6121
imp 6147 89
all 6148
imp 6149 89
+ 6126 112
= 17 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 89
imp 6118 6159
imp 6160 89
imp 6161 89
imp 247 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 104
imp 6146 6171
imp 5704 2899
all 6173
all 6174
imp 6175 5724
imp 6176 89
imp 6177 89
imp 247 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
= 737 5710
imp 6187 89
all 6188
imp 6189 89
+ 5715 112
= 17 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
imp 6175 6199
imp 6200 89
imp 6201 89
imp 247 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 104
imp 6186 6211
all 6212
imp 1472 4432
all 6214
all 6215
imp 6216 1526
imp 6217 89
imp 6218 89
imp 247 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6216 1491
imp 6228 89
imp 6229 89
imp 247 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 104
imp 6227 6239
all 6240
all 6241
spec 2675 112 2917
spec 6242 168 6243
spec 6213 1 6244
spec 6172 2711 6245
mp 2710 6246 2917
s 5010
+ 6248 1
= 6249 6121
imp 6250 89
all 6251
imp 6252 89
+ 6126 5010
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6253 6259
imp 6260 89
imp 6261 89
imp 6118 6262
imp 6263 89
imp 6264 89
imp 247 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 2881 6273
imp 865 2899
all 6275
all 6276
* 112 762
s 6278
+ 6279 1
= 6280 874
imp 6281 89
all 6282
imp 6283 89
+ 879 6278
= 17 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6284 6290
imp 6291 89
imp 6292 89
imp 6277 6293
imp 6294 89
imp 6295 89
imp 247 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 2913 6304
all 6305
spec 902 112 2917
spec 6306 17 6307
spec 6274 5 6308
mp 2670 6309 2917
mp 6111 6247 6310
intro 6311
intro 6312
gen 6313
gen 6314
gen 6315
gen 6316
mp 2718 6084 6317
intro 6318
= 634 2685
imp 6320 89
all 6321
imp 6322 89
+ 2690 127
= 17 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6323 6329
imp 6330 89
imp 6331 89
imp 2683 6332
imp 6333 89
imp 6334 89
imp 247 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 2710 104
imp 6343 6344
all 6345
all 6346
imp 2674 6347
all 6348
imp 5135 1371
imp 6350 89
imp 6351 89
imp 247 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 5146 104
imp 6360 6361
all 6362
all 6363
ind 2674
spec 5877 5 5878
mp 6360 6366 2917
subst 5859 51 1 5881 6367
intro 6368
intro 6369
gen 6370
gen 6371
mp 6364 6365 6372
= 17 5157
imp 6374 89
imp 2881 6375
imp 6376 89
imp 6377 89
all 6378
imp 1034 2899
all 6380
all 6381
= 737 1040
imp 6383 89
all 6384
imp 6385 89
+ 1045 112
= 17 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6386 6392
imp 6393 89
imp 6394 89
imp 6382 6395
imp 6396 89
imp 6397 89
imp 247 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 5196
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6170 6411
imp 6277 1457
imp 6413 89
imp 6414 89
imp 247 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
* 1 584
= 5 6424
imp 6425 89
imp 6238 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6423 6431
all 6432
spec 2658 112 2917
spec 6433 17 6434
spec 6412 5 6435
mp 6343 6436 2917
= 17 5194
imp 6438 89
imp 6406 6439
imp 6440 89
imp 6441 89
all 6442
= 737 1005
imp 6444 89
all 6445
imp 6446 89
+ 1010 112
= 17 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 89
imp 4435 6456
imp 6457 89
imp 6458 89
imp 247 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 6426
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6210 6472
imp 865 4432
all 6474
all 6475
imp 6476 1457
imp 6477 89
imp 6478 89
imp 247 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 1472 4473
all 6488
all 6489
imp 6490 1491
imp 6491 89
imp 6492 89
imp 247 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
= 5 4917
imp 6502 89
imp 6501 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6487 6508
all 6509
spec 2658 127 2917
spec 6510 112 6511
spec 6473 5 6512
mp 6146 6513 2917
= 112 17
= 4914 1
= 1 112
mp 6438 2917 2917
intro 6518
intro 6519
mp 6440 2917 6520
intro 6521
dne 6522
refl 17
law 6524
subst 6517 17 5194 6523 6525
= 4914 6424
imp 6382 1054
imp 6528 89
imp 6529 89
imp 247 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6467 5859
imp 4446 6539
imp 4476 1909
imp 6541 89
imp 6542 89
imp 247 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 4500 104
imp 6551 6552
all 6553
spec 6554 5 2917
spec 6540 1 6555
= 112 268
imp 6557 89
imp 6538 6558
mp 6538 2917 2917
intro 6560
intro 6561
mp 6559 2917 6562
intro 6563
dne 6564
mp 6538 6556 6565
mp 6406 2917 2917
intro 6567
intro 6568
mp 6440 2917 6569
intro 6570
dne 6571
mp 6406 6566 6572
refl 268
law 6574
subst 6527 5 1 6573 6575
subst 6516 5194 17 6526 6576
mp 6557 2917 2917
intro 6578
intro 6579
mp 6559 2917 6580
intro 6581
dne 6582
subst 4913 268 17 6577 6583
mp 6515 2917 6584
intro 6585
gen 6586
mp 6443 6514 6587
intro 6588
dne 6589
mp 37 2917 6590
intro 6591
gen 6592
mp 6379 6437 6593
intro 6594
dne 6595
intro 6596
intro 6597
gen 6598
gen 6599
intro 6600
gen 6601
mp 6349 6373 6602
gen 6603
mp 2676 6319 6604
intro 6605
imp 6379 89
= 112 5194
imp 6608 89
imp 6406 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
* 635 17
s 6615
= 7 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 5
= 112 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
imp 6629 89
all 6630
= 267 259
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 257 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
all 6641
spec 408 5 2917
spec 6642 1 6643
spec 406 112 6644
= 127 6424
imp 6646 89
imp 6467 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
spec 6650 1 2917
= 127 240
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 238 6658
imp 6659 89
= 584 259
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 257 6665
imp 6666 89
= 584 2859
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 2858 6672
imp 6673 89
imp 6667 6674
imp 1069 6675
all 6676
all 6677
= 169 1074
imp 6679 89
all 6680
imp 6681 89
+ 1079 17
= 127 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 89
imp 6678 6691
imp 6692 89
imp 6693 89
imp 6660 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
spec 6404 17 2917
s 5586
= 232 6701
imp 6702 89
all 6703
imp 6704 89
* 1 6701
+ 6706 51
= 112 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6705 6712
imp 6713 89
* 271 127
s 6715
= 2620 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 2618
= 267 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
imp 819 6729
imp 1472 6730
all 6731
all 6732
imp 6733 6630
imp 6734 89
imp 6735 89
imp 6714 6736
imp 6737 89
spec 6697 5 2917
mp 6714 2917 2917
= 737 1003
imp 6741 89
all 6742
imp 6743 89
= 7 456
imp 6745 89
all 6746
imp 6747 89
* 1 456
+ 6749 5
= 584 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6748 6755
imp 6756 89
s 371
* 6758 267
s 6759
= 2854 6760
imp 6761 89
all 6762
imp 6763 89
* 1 6760
+ 6765 2852
= 584 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
imp 6757 6773
imp 6744 6774
* 271 584
s 6776
= 2886 6777
imp 6778 89
all 6779
imp 6780 89
* 1 6777
+ 6782 2884
= 591 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6781 6788
imp 6789 89
imp 600 6790
imp 5704 6791
all 6792
spec 6793 5 2917
spec 6775 1 6794
= 2926 1038
imp 6796 89
all 6797
imp 6798 89
= 737 762
imp 6800 89
all 6801
imp 6802 89
= 3131 5
imp 6804 89
all 6805
imp 6806 89
imp 6807 4734
imp 6803 6808
= 634 17
imp 6810 89
all 6811
imp 6812 89
= 634 5
imp 6814 89
all 6815
imp 6816 89
imp 108 6817
imp 6813 6818
all 6819
spec 125 6 2917
spec 6820 584 6821
spec 6809 861 6822
mp 1472 6823 2917
spec 102 584 2917
mp 6799 6824 6825
mp 2680 6795 6826
mp 819 6827 2917
intro 6828
intro 6829
gen 6830
gen 6831
mp 6733 2917 6832
mp 6629 6833 2917
intro 6834
mp 6735 6740 6835
intro 6836
mp 6738 6739 6837
intro 6838
mp 6699 6700 6839
intro 6840
mp 6406 2917 6841
* 1743 17
s 6843
= 2572 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 2570
= 112 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
= 634 6844
imp 6858 89
all 6859
imp 6860 89
+ 6849 127
= 112 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6861 6867
imp 6868 89
* 6119 112
s 6870
= 1002 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 267
= 127 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
= 7 6871
imp 6885 89
all 6886
imp 6887 89
+ 6876 5
= 127 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 4913
imp 6884 6897
* 5708 127
s 6899
= 169 6900
imp 6901 89
all 6902
imp 6903 89
* 1 6900
+ 6905 17
= 267 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6904 6911
imp 6912 89
= 7 6900
imp 6914 89
all 6915
imp 6916 89
+ 6905 5
= 267 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 104
imp 6913 6926
all 6927
= 169 456
imp 6929 89
all 6930
imp 6931 89
+ 6749 17
= 584 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6757 104
imp 6940 6941
all 6942
all 6943
= 591 534
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 532 6949
imp 6950 89
= 591 689
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 688 6956
imp 6957 89
imp 6958 104
imp 6951 6959
all 6960
all 6961
all 6962
spec 702 17 2917
spec 6963 5 6964
spec 6944 633 6965
spec 6928 112 6966
spec 6898 5194 6967
mp 6869 6968 2917
= 1002 635
imp 6970 89
all 6971
imp 6972 89
= 2719 861
imp 6974 89
all 6975
imp 6976 89
* 861 112
s 6978
= 7 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 5
= 127 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
= 832 6871
imp 6993 89
all 6994
imp 6995 89
+ 6876 830
= 127 6997
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6996 7002
imp 7003 89
imp 6992 7004
imp 6977 7005
imp 2680 6730
all 7007
spec 7008 127 2917
spec 7006 1 7009
spec 92 633 2917
mp 6973 7010 7011
mp 6629 7012 2917
mp 6857 6969 7013
mp 6608 6842 7014
intro 7015
mp 6611 6653 7016
intro 7017
mp 6652 2917 7018
intro 7019
gen 7020
mp 6631 6645 7021
intro 7022
dne 7023
intro 7024
mp 1456 2917 2917
intro 7026
intro 7027
mp 2607 2917 7028
intro 7029
dne 7030
mp 1456 7025 7031
intro 7032
mp 868 2917 2917
intro 7034
intro 7035
mp 2607 2917 7036
intro 7037
dne 7038
mp 868 7033 7039
intro 7040
mp 2608 2917 2917
intro 7042
intro 7043
mp 2610 2917 7044
intro 7045
dne 7046
mp 2608 7041 7047
intro 7048
mp 247 2917 2917
intro 7050
intro 7051
mp 2610 2917 7052
intro 7053
dne 7054
mp 247 7049 7055
intro 7056
mp 2611 7057 2917
mp 6614 2917 7058
intro 7059
gen 7060
mp 2613 2917 7061
intro 7062
dne 7063
mp 6607 2917 7064
intro 7065
gen 7066
mp 2616 2917 7067
intro 7068
dne 7069
intro 7070
gen 7071
gen 7072
gen 7073
mp 2659 6606 7074
intro 7075
imp 117 89
= 13 17
spec 350 5 2917
+ 5 17
= 7080 1
mp 2210 2917 2917
intro 7082
intro 7083
mp 2213 2917 7084
intro 7085
dne 7086
imp 707 89
imp 7088 436
spec 206 17 2917
spec 7089 5 7090
mp 7077 7091 2917
mp 447 7087 7092
spec 14 5 4750
subst 7081 8 17 7093 7094
mp 7078 7079 7095
intro 7096
mp 352 2917 7097
intro 7098
mp 2211 2917 2917
intro 7100
intro 7101
mp 2213 2917 7102
intro 7103
dne 7104
mp 117 7105 2917
subst 4681 1 0 7106 4702
spec 97 17 2917
subst 436 0 1 7107 7108
mp 352 2917 7109
intro 7110
mp 7077 7099 7111
intro 7112
dne 7113
intro 7114
gen 7115
gen 7116
gen 7117
mp 2606 7076 7118
intro 7119
= 5 51
= 17 51
= 634 6701
imp 7123 89
all 7124
imp 7125 89
+ 6706 127
= 112 7127
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 7126 7132
imp 7133 89
= 7 6701
imp 7135 89
all 7136
imp 7137 89
+ 6706 5
= 112 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
= 112 1
imp 7146 7147
imp 7134 7148
* 51 112
s 7150
= 169 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 17
= 127 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
= 7 7151
imp 7165 89
all 7166
imp 7167 89
+ 7156 5
= 127 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 7176 104
imp 7164 7177
all 7178
= 584 534
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 532 7184
imp 7185 89
= 584 689
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 688 7191
imp 7192 89
imp 7193 104
imp 7186 7194
all 7195
all 7196
all 7197
spec 702 5 2917
spec 7198 1 7199
spec 700 0 7200
spec 7179 17 7201
spec 7149 51 7202
mp 1429 7203 2917
mp 247 7204 2917
intro 7205
mp 1429 2917 2917
intro 7207
intro 7208
mp 2589 2917 7209
intro 7210
dne 7211
mp 1429 7206 7212
intro 7213
mp 2588 2917 2917
intro 7215
intro 7216
mp 2589 2917 7217
intro 7218
dne 7219
mp 2588 7214 7220
intro 7221
mp 2590 2917 2917
intro 7223
intro 7224
mp 2592 2917 7225
intro 7226
dne 7227
mp 2590 7222 7228
intro 7229
mp 2592 2917 7052
intro 7231
dne 7232
mp 247 7230 7233
intro 7234
mp 2593 7235 2917
mp 7122 2917 7236
intro 7237
gen 7238
mp 2595 2917 7239
intro 7240
dne 7241
mp 7121 2917 7242
intro 7243
gen 7244
mp 2598 2917 7245
intro 7246
dne 7247
intro 7248
gen 7249
gen 7250
mp 2602 7120 7251
intro 7252
* 51 51
spec 56 51 2917
imp 251 1331
= 2 17
imp 7257 89
all 7258
imp 7259 89
= 1333 267
imp 1030 1391
imp 7262 89
imp 7263 89
imp 7261 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7260 7278
imp 7279 89
imp 7256 7280
imp 7281 89
= 737 0
imp 7283 89
all 7284
imp 7285 89
imp 7286 191
= 2 112
imp 7288 89
all 7289
imp 7290 89
= 1333 584
imp 1170 2534
imp 7293 89
imp 7294 89
imp 7292 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7291 7309
imp 7310 89
imp 7287 7311
imp 7312 89
= 5 55
imp 7313 7314
imp 938 7315
imp 5853 7316
imp 5912 2246
imp 7318 89
imp 7319 89
imp 1382 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 2555 2192
imp 1382 7329
imp 7328 7330
all 7331
= 1197 0
imp 7333 89
all 7334
imp 7335 89
imp 7336 191
= 2 591
imp 7338 89
all 7339
imp 7340 89
= 1333 994
imp 1247 2534
imp 7343 89
imp 7344 89
imp 7342 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7341 7359
imp 7360 89
imp 7337 7361
imp 7362 89
imp 7363 2246
imp 7364 89
imp 7365 89
imp 1382 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 5842 2192
imp 1382 7375
imp 7374 7376
all 7377
all 7378
= 2920 584
imp 7380 89
all 7381
imp 7382 89
imp 7383 191
= 1204 762
imp 7385 89
all 7386
imp 7387 89
= 1209 1135
imp 2968 2223
imp 7390 89
imp 7391 89
imp 7389 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7388 7406
imp 7407 89
imp 7384 7408
imp 7409 89
imp 7410 2246
imp 7411 89
imp 7412 89
imp 1194 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
= 2719 127
imp 7422 89
all 7423
imp 7424 89
imp 7425 191
= 128 584
imp 7427 89
all 7428
imp 7429 89
= 1567 795
imp 2754 2170
imp 7432 89
imp 7433 89
imp 7431 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7430 7448
imp 7449 89
imp 7426 7450
imp 7451 89
imp 7452 2192
imp 2166 7453
imp 7421 7454
all 7455
all 7456
all 7457
spec 2264 5 2917
spec 7458 0 7459
spec 7379 1 7460
spec 7332 51 7461
spec 7317 51 7462
mp 2566 7463 2917
mp 938 7464 2917
spec 1412 5 2917
mp 7282 7465 7466
subst 104 7254 51 7255 7467
intro 7468
gen 7469
gen 7470
mp 2569 7253 7471
intro 7472
imp 1037 6395
imp 7474 89
imp 7475 89
imp 247 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
spec 988 112 2917
= 112 69
imp 2244 89
all 7489
= 2920 17
imp 7491 89
all 7492
imp 7493 89
imp 7494 191
= 1133 1135
imp 2968 1835
imp 7497 89
imp 7498 89
imp 7496 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 3128 7513
imp 7514 89
imp 7495 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
spec 2141 267 2917
spec 7520 127 7521
= 127 421
+ 591 51
= 2920 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 191
+ 7524 1
= 7530 762
imp 7531 89
all 7532
imp 7533 89
+ 2374 112
= 7535 1135
imp 3872 1718
imp 7537 89
imp 7538 89
imp 2968 7539
imp 7540 89
imp 7541 89
imp 7536 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7534 7556
imp 7557 89
imp 7529 7558
imp 7559 89
imp 7560 89
all 7561
= 3030 17
imp 7563 89
all 7564
imp 7565 89
imp 7566 191
= 1133 1256
imp 3076 1835
imp 7569 89
imp 7570 89
imp 7568 7571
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
imp 7582 89
all 7583
imp 7584 89
imp 6028 7585
imp 7586 89
imp 7567 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
spec 2141 584 2917
spec 7592 4268 7593
* 127 112
= 267 7595
= 584 1
* 5665 1
* 1038 112
* 7599 5
= 7600 1
* 1 861
* 17 7602
* 5 1038
* 112 7604
= 7605 1
* 5 127
* 17 7607
* 267 127
= 1 7609
* 267 1
* 17 267
* 112 7612
= 7611 7613
imp 2924 1561
imp 2992 1644
imp 7616 89
imp 7617 89
imp 2968 7618
imp 7619 89
imp 7620 89
imp 2932 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 2930 7635
imp 7636 89
imp 7615 7637
imp 7638 89
imp 3626 89
imp 3614 7640
imp 7641 89
imp 7642 89
imp 2778 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 3822 3373
imp 7652 89
imp 7653 89
imp 1284 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 2719 1613
imp 7663 89
all 7664
imp 7665 89
+ 1618 584
= 17 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 89
imp 1610 7675
imp 7676 89
imp 7677 89
imp 247 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
= 127 326
imp 3252 7687
imp 7686 7688
imp 7662 7689
imp 4063 3532
imp 7691 89
imp 7692 89
imp 2992 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 3614 3626
imp 2778 7702
imp 7701 7703
all 7704
= 4080 1256
imp 7706 89
all 7707
imp 7708 89
imp 7709 191
+ 1256 1
= 7711 1219
imp 7712 89
all 7713
imp 7714 89
+ 1211 112
= 7716 2933
= 634 3896
imp 7718 89
all 7719
imp 7720 89
+ 3901 127
= 17 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7721 7727
imp 7728 89
imp 7729 89
imp 3893 7730
imp 7731 89
imp 7732 89
imp 247 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 1718
imp 7742 89
imp 7743 89
imp 4126 7744
imp 7745 89
imp 7746 89
imp 7717 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7715 7761
imp 7762 89
imp 7710 7763
imp 7764 89
imp 7765 2246
imp 7766 89
imp 7767 89
imp 3228 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 3822 2192
imp 1284 7777
imp 7776 7778
all 7779
all 7780
+ 2941 1
= 7782 584
imp 7783 89
all 7784
imp 7785 89
imp 7786 191
= 1204 1248
imp 7788 89
all 7789
imp 7790 89
= 1209 3041
v n22
= 169 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 924
all 7798
all 7799
s 3886
* 7801 5
s 7802
= 1002 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 267
= 17 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
imp 7816 89
imp 7800 7817
imp 7818 89
imp 7819 89
imp 247 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 2223
imp 7829 89
imp 7830 89
imp 7792 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7791 7845
imp 7846 89
imp 7787 7847
imp 7848 89
imp 7849 2246
imp 7850 89
imp 7851 89
imp 1194 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
= 3873 127
imp 7861 89
all 7862
imp 7863 89
imp 7864 191
= 128 1256
imp 7866 89
all 7867
imp 7868 89
= 1567 1211
imp 3921 2170
imp 7871 89
imp 7872 89
imp 7870 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7869 7887
imp 7888 89
imp 7865 7889
imp 7890 89
imp 7891 2192
imp 2166 7892
imp 7860 7893
all 7894
all 7895
all 7896
spec 2264 591 2917
spec 7897 584 7898
spec 7781 112 7899
spec 7705 17 7900
spec 7690 5 7901
mp 7651 7902 2917
mp 1170 7903 2917
mp 7639 7904 2917
subst 4912 112 69 7905 5094
* 267 421
= 7907 1
* 5 4355
= 1 7613
= 7613 1
* 3145 127
* 3156 1
* 17 326
= 7913 7914
* 148 1
* 112 59
= 7916 7917
all 7918
spec 86 5 2917
spec 7919 17 7920
spec 7915 127 7921
* 69 127
* 421 267
= 7924 5194
= 326 2648
spec 66 17 2917
spec 7926 5 7927
refl 7923
law 7929
subst 7925 69 3145 7928 7930
= 1 7924
* 421 1
* 112 70
= 7933 7934
* 5658 1
* 127 59
= 7936 7937
all 7938
spec 86 17 2917
spec 7939 5 7940
spec 7935 127 7941
subst 7932 7923 7608 7942 7930
subst 7911 7923 7912 7931 7943
subst 7911 7912 7909 7922 7944
refl 7608
law 7946
subst 7910 7608 7909 7945 7947
* 127 3145
* 267 3156
= 7950 1
* 5 146
* 17 5364
= 7953 70
= 7611 5194
spec 66 127 2917
spec 7955 17 7956
refl 7952
law 7958
subst 7954 146 4355 7957 7959
* 7607 17
* 7612 1
* 17 7611
= 7962 7963
spec 7919 127 7920
spec 7964 17 7965
* 5658 17
* 267 17
* 7968 112
= 7969 2648
spec 7955 5 7956
refl 7967
law 7972
subst 7970 5658 7607 7971 7973
= 1 7969
* 7968 1
* 267 70
= 7976 7977
* 584 5
* 7979 1
* 584 59
= 7980 7981
all 7982
spec 86 127 2917
spec 7983 5 7984
spec 7978 17 7985
subst 7975 7967 7949 7986 7973
subst 7951 7967 7961 7974 7987
subst 7951 7961 7952 7966 7988
subst 7951 7952 7909 7960 7989
= 7907 7611
* 127 69
refl 7992
law 7993
subst 7991 69 3145 7928 7994
subst 7908 7949 7909 7990 7995
subst 7908 7909 7608 7948 7996
subst 7614 69 112 7906 7997
refl 7595
law 7999
subst 7610 7595 7608 7998 8000
= 7605 326
= 5275 591
imp 2930 8003
imp 3550 1202
imp 8005 89
imp 8004 8006
imp 8007 89
= 2920 1038
imp 8009 89
all 8010
imp 8011 89
imp 8012 191
= 1197 762
imp 8014 89
all 8015
imp 8016 89
+ 1611 112
= 8018 1135
= 169 3049
imp 8020 89
all 8021
imp 8022 89
imp 8023 924
all 8024
all 8025
s 1220
* 8027 5
s 8028
= 634 8029
imp 8030 89
all 8031
imp 8032 89
* 1 8029
+ 8034 127
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
imp 8042 89
imp 8026 8043
imp 8044 89
imp 8045 89
imp 247 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 1718
imp 8055 89
imp 8056 89
imp 2968 8057
imp 8058 89
imp 8059 89
imp 8019 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8017 8074
imp 8075 89
imp 8013 8076
imp 8077 89
imp 3197 2297
imp 3228 2304
imp 8080 89
imp 8081 89
imp 3076 8082
imp 8083 89
imp 8084 89
imp 3204 8085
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
imp 8096 89
all 8097
imp 8098 89
imp 3202 8099
imp 8100 89
imp 8079 8101
imp 8102 89
= 3030 1003
imp 8104 89
all 8105
imp 8106 89
imp 8107 1561
= 2920 795
imp 8109 89
all 8110
imp 8111 89
+ 1576 112
= 8113 1256
= 169 3442
imp 8115 89
all 8116
imp 8117 89
imp 8118 924
all 8119
all 8120
s 2941
* 8122 5
s 8123
= 634 8124
imp 8125 89
all 8126
imp 8127 89
* 1 8124
+ 8129 127
= 17 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8128 8135
imp 8136 89
imp 8137 89
imp 8121 8138
imp 8139 89
imp 8140 89
imp 247 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 1644
imp 8150 89
imp 8151 89
imp 3076 8152
imp 8153 89
imp 8154 89
imp 8114 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8112 8169
imp 8170 89
imp 8108 8171
imp 8172 89
imp 3202 2927
imp 3758 191
imp 8175 89
imp 8174 8176
imp 8177 89
= 7604 70
imp 8178 8179
imp 8173 8180
imp 8103 8181
= 112 0
imp 3558 8183
* 59 591
= 8185 17
imp 8186 89
imp 1099 8187
imp 8188 89
imp 8189 89
imp 3590 8190
imp 8191 89
imp 8192 89
imp 3469 8193
imp 8194 89
imp 8195 89
imp 3566 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 3564 8210
imp 8211 89
imp 8184 8212
imp 8213 89
= 3421 1143
imp 8215 89
all 8216
imp 8217 89
imp 8218 1561
= 3030 994
imp 8220 89
all 8221
imp 8222 89
+ 1257 112
= 8224 1219
= 169 3651
imp 8226 89
all 8227
imp 8228 89
imp 8229 924
all 8230
all 8231
s 3049
* 8233 5
s 8234
= 634 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 127
= 17 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
imp 8248 89
imp 8232 8249
imp 8250 89
imp 8251 89
imp 247 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 1644
imp 8261 89
imp 8262 89
imp 3469 8263
imp 8264 89
imp 8265 89
imp 8225 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8223 8280
imp 8281 89
imp 8219 8282
imp 8283 89
imp 3564 3199
imp 3999 191
imp 8286 89
imp 8285 8287
imp 8288 89
* 5 1003
= 8290 326
imp 8289 8291
imp 8284 8292
imp 8214 8293
all 8294
imp 3766 2297
imp 3798 2304
imp 8297 89
imp 8298 89
imp 3678 8299
imp 8300 89
imp 8301 89
imp 3774 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 3772 8316
imp 8317 89
imp 8296 8318
imp 8319 89
= 3630 1611
imp 8321 89
all 8322
imp 8323 89
imp 8324 1561
= 3421 1135
imp 8326 89
all 8327
imp 8328 89
+ 1220 112
= 8330 1248
= 169 3894
imp 8332 89
all 8333
imp 8334 89
imp 8335 924
all 8336
all 8337
s 3442
* 8339 5
s 8340
= 634 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 127
= 17 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
imp 8354 89
imp 8338 8355
imp 8356 89
imp 8357 89
imp 247 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 1644
imp 8367 89
imp 8368 89
imp 3678 8369
imp 8370 89
imp 8371 89
imp 8331 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8329 8386
imp 8387 89
imp 8325 8388
imp 8389 89
imp 3772 3561
= 4009 994
imp 8392 89
all 8393
imp 8394 89
imp 8395 191
imp 8396 89
imp 8391 8397
imp 8398 89
* 5 1143
= 8400 70
imp 8399 8401
imp 8390 8402
imp 8320 8403
all 8404
all 8405
imp 7864 2297
imp 3921 2307
imp 8408 89
imp 8409 89
imp 7870 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 7869 8424
imp 8425 89
imp 8407 8426
imp 8427 89
= 3873 633
imp 8429 89
all 8430
imp 8431 89
imp 8432 1561
= 634 1256
imp 8434 89
all 8435
imp 8436 89
= 1678 1211
imp 3921 2332
imp 8439 89
imp 8440 89
imp 8438 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8437 8455
imp 8456 89
imp 8433 8457
imp 8458 89
= 113 1135
imp 7869 8460
= 7711 127
imp 8462 89
all 8463
imp 8464 89
imp 8465 191
imp 8466 89
imp 8461 8467
imp 8468 89
imp 8469 2365
imp 8459 8470
imp 8428 8471
all 8472
all 8473
all 8474
spec 2372 591 2917
spec 8475 584 8476
spec 8406 5 8477
spec 8295 1 8478
spec 8182 127 8479
mp 7639 8480 2917
= 3030 5
imp 8482 89
all 8483
imp 8484 89
imp 8485 1561
= 992 1256
imp 1065 1644
imp 8488 89
imp 8489 89
imp 3076 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 6041 8507
imp 8508 89
imp 8486 8509
imp 8510 89
= 7524 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 2926 8516
spec 15 584 2917
spec 8517 51 8518
= 1 7524
+ 591 0
s 8521
= 8522 193
add0 584
law 8524
refl 4283
law 8526
subst 8523 4282 584 8525 8527
addS 584 0
law 8529
subst 8512 4283 861 8528 8530
refl 2411
law 8532
subst 8520 2411 861 8531 8533
subst 8515 2411 8513 8519 8534
refl 861
law 8536
subst 8514 861 8513 8535 8537
subst 8512 8513 861 8538 8519
subst 8511 2411 861 8539 2917
mp 8078 8481 8540
mp 8008 8541 2917
refl 7603
law 8543
subst 8002 7602 7607 8542 8544
subst 7606 7608 7595 8001 8545
* 1 4914
+ 4368 8547
= 1 7605
+ 1 6424
* 17 8550
+ 5 830
* 112 8552
= 8553 1
* 17 6424
+ 70 8555
* 112 830
+ 148 8557
= 8558 1
+ 4368 8555
+ 2711 8557
+ 2711 1
= 8561 8562
= 8557 1
* 4368 584
* 2711 1
* 5 326
= 8566 8567
spec 86 1 2917
spec 85 17 8569
spec 8568 584 8570
* 70 584
* 148 591
= 8573 4917
spec 7926 1 7927
refl 8572
law 8576
subst 8574 70 4368 8575 8577
= 1 8573
spec 7939 1 7940
spec 7918 584 8580
subst 8579 8572 8555 8581 8577
subst 8564 8572 8565 8578 8582
subst 8564 8565 8547 8571 8583
refl 8560
law 8585
subst 8563 8555 8547 8584 8586
+ 1 8557
= 8558 8588
refl 8556
law 8590
subst 8589 70 4368 8575 8591
subst 8559 8560 8548 8587 8592
* 112 8
+ 148 326
= 8594 8595
* 127 8
+ 5658 5441
= 8597 8598
all 8599
spec 74 17 2917
spec 8600 1 8601
spec 8596 6424 8602
subst 8554 8556 8548 8593 8603
= 7604 1
* 1 8513
+ 51 591
* 5 8607
= 8608 1
+ 52 6424
* 5 51
+ 8611 830
+ 1 830
= 8612 8613
spec 53 1 2917
refl 8610
law 8616
subst 8614 52 1 8615 8617
* 5 304
+ 8611 59
= 8619 8620
spec 74 1 2917
spec 73 51 8622
spec 8621 584 8623
subst 8609 8610 8550 8618 8624
= 7604 59
refl 7602
law 8627
subst 8626 861 8513 8535 8628
subst 8605 8606 8550 8625 8629
subst 8002 7602 8550 8630 8544
subst 7606 8551 8548 8604 8631
subst 8549 7603 8548 8632 8544
+ 17 4914
* 8634 1
+ 112 5010
* 8636 5
= 8637 1
* 4914 1
+ 70 8639
* 5010 5
+ 148 8641
= 8642 1
+ 4368 8639
+ 2711 8641
= 8645 8562
= 8641 1
* 584 1
* 17 8648
* 591 5
* 112 8650
= 8651 326
spec 4918 1 4919
refl 8649
law 8654
subst 8652 8648 6424 8653 8655
* 5010 1
* 112 4916
= 8657 8658
spec 7939 584 7940
spec 8659 1 8660
subst 8647 8649 8555 8656 8661
subst 8647 8555 8547 8584 8662
refl 8644
law 8664
subst 8646 8639 8547 8663 8665
+ 1 8641
= 8642 8667
refl 8640
law 8669
subst 8668 70 4368 8575 8670
subst 8643 8644 8548 8666 8671
* 8636 1
+ 326 8657
= 8673 8674
* 5309 1
+ 5441 59
= 8676 8677
all 8678
spec 80 17 2917
spec 8679 4914 8680
spec 8675 1 8681
subst 8638 8640 8548 8672 8682
= 7600 64
= 7599 1
* 8513 17
* 8607 112
= 8687 1
+ 5586 4341
+ 7150 4305
= 8690 1
+ 17 4341
+ 112 4305
= 8693 113
refl 8692
law 8695
subst 8694 4341 4914 4920 8696
+ 1 4305
= 8690 8698
spec 56 17 2917
refl 8689
law 8701
subst 8699 5586 17 8700 8702
subst 8691 8692 8634 8697 8703
* 8607 1
+ 55 4916
= 8705 8706
spec 5609 584 5610
spec 8707 17 8708
subst 8688 8689 8634 8704 8709
= 7599 2648
refl 5665
law 8712
subst 8711 861 8513 8535 8713
subst 8685 8686 8634 8710 8714
refl 7598
law 8716
subst 8684 5665 8634 8715 8717
subst 7601 8635 8548 8683 8718
subst 7601 8548 7603 8633 8719
subst 7601 7603 7595 8546 8720
= 169 3309
imp 8722 89
all 8723
imp 8724 89
imp 8725 924
all 8726
all 8727
* 1143 267
s 8729
+ 8730 1
s 2422
* 8732 5
s 8733
= 8731 8734
imp 8735 89
all 8736
imp 8737 89
* 1 8734
+ 8739 8729
= 17 8740
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8738 8745
imp 8746 89
imp 8747 89
imp 8728 8748
imp 8749 89
imp 8750 89
imp 247 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
* 1611 584
s 8760
+ 8761 1
= 8762 3273
imp 8763 89
all 8764
imp 8765 89
+ 3278 8760
= 17 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8766 8772
imp 8773 89
imp 8774 89
imp 3270 8775
imp 8776 89
imp 8777 89
imp 247 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
* 7599 1
= 584 8787
imp 3371 8788
imp 8786 8789
imp 3751 8790
= 795 59
imp 8792 89
imp 3981 8793
imp 8794 89
imp 8795 89
imp 3872 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 3530 3531
imp 3420 8805
imp 8804 8806
all 8807
= 4080 2433
imp 8809 89
all 8810
imp 8811 89
imp 8812 191
+ 2433 1
= 8814 1219
imp 8815 89
all 8816
imp 8817 89
+ 3478 112
= 8819 2933
+ 3886 51
= 169 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 924
all 8826
all 8827
s 3679
* 8829 5
s 8830
= 634 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 127
= 17 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
imp 8844 89
imp 8828 8845
imp 8846 89
imp 8847 89
imp 247 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 1718
imp 8857 89
imp 8858 89
imp 4126 8859
imp 8860 89
imp 8861 89
imp 8820 8862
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
imp 8818 8876
imp 8877 89
imp 8813 8878
imp 8879 89
imp 8880 2246
imp 8881 89
imp 8882 89
imp 3347 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 3738 2192
imp 2461 8892
imp 8891 8893
all 8894
all 8895
spec 7897 2411 7898
spec 8896 267 8897
spec 8808 5665 8898
spec 8791 1 8899
mp 3543 8900 2917
imp 583 924
all 8902
all 8903
s 2288
= 8762 8905
imp 8906 89
all 8907
imp 8908 89
* 1 8905
+ 8910 8760
= 17 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8909 8916
imp 8917 89
imp 8918 89
imp 8904 8919
imp 8920 89
imp 8921 89
imp 247 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
subst 8520 2411 8513 8519 8533
subst 8515 8513 2411 8931 8535
imp 1610 4545
imp 8933 89
imp 8934 89
imp 247 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
* 1611 112
s 8944
+ 8945 1
= 8946 1689
imp 8947 89
all 8948
imp 8949 89
+ 1694 8944
= 17 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8950 8956
imp 8957 89
imp 8958 89
imp 1686 8959
imp 8960 89
imp 8961 89
imp 247 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8943 8970
spec 984 584 2917
spec 8971 17 8972
mp 1170 8973 2917
subst 8930 861 2411 8932 8974
mp 8759 8901 8975
mp 7560 8976 2917
subst 7597 7598 7595 8721 8977
mp 7596 2917 8978
intro 8979
gen 8980
mp 7562 7594 8981
intro 8982
dne 8983
mp 7523 2917 8984
intro 8985
gen 8986
mp 7490 7522 8987
intro 8988
dne 8989
mp 7488 2917 8990
intro 8991
gen 8992
mp 7486 7487 8993
intro 8994
dne 8995
intro 8996
intro 8997
intro 8998
gen 8999
gen 9000
gen 9001
gen 9002
gen 9003
mp 2521 7473 9004
intro 9005
imp 1560 89
* 17 371
+ 2364 9008
+ 70 9008
= 9009 9010
* 17 633
+ 9012 1
+ 148 1
= 9013 9014
= 9012 148
imp 9015 9016
* 112 635
+ 9018 1
= 9019 8
= 9018 5
imp 9020 9021
all 9022
spec 40 2364 2917
spec 9023 70 9024
spec 9017 9008 9025
* 112 633
+ 9012 9027
= 9028 1
* 18 371
+ 112 17
* 9031 633
= 9032 1
* 193 112
+ 148 9027
= 9034 9035
= 1 267
= 1 5309
mp 2354 2917 2917
intro 9039
intro 9040
mp 2362 2917 9041
intro 9042
dne 9043
imp 3170 89
= 8 584
imp 9046 89
all 9047
imp 9048 89
imp 9045 9049
spec 1416 127 2917
spec 9050 112 9051
mp 9007 9052 2917
mp 1566 9044 9053
refl 113
law 9055
subst 9038 113 127 9054 9056
refl 127
law 9058
subst 9037 127 113 9057 9059
s 5309
* 9061 112
= 9062 1
+ 17 3156
+ 4368 9064
= 1 9035
= 9035 1
+ 4368 9008
+ 2711 9027
= 9069 8562
= 9027 1
* 17 5580
* 112 5582
= 9073 1
* 17 51
+ 9075 3156
* 112 51
+ 9077 4327
+ 1 4327
= 9078 9079
spec 53 17 2917
refl 9076
law 9082
subst 9080 9075 17 9081 9083
* 112 304
+ 9077 326
= 9085 9086
spec 8600 51 8601
spec 9087 112 9088
subst 9074 9076 9064 9084 9089
= 9027 326
refl 9008
law 9092
subst 9091 371 5580 5640 9093
subst 9071 9072 9064 9090 9094
refl 9068
law 9096
subst 9070 9008 9064 9095 9097
+ 1 9027
= 9035 9099
refl 9010
law 9101
subst 9100 70 4368 8575 9102
subst 9067 9068 9065 9098 9103
subst 9066 9010 9065 9104 9102
+ 1 112
+ 51 9106
* 9107 17
+ 5 127
+ 51 9109
* 9110 112
= 9111 1
+ 4368 3156
+ 17 9113
+ 112 8562
+ 2711 113
= 9115 9116
+ 127 8
+ 5 128
= 9118 9119
all 9120
spec 34 17 2917
spec 9121 4368 9122
spec 9117 3156 9123
* 9106 17
+ 5586 9125
* 9109 112
+ 7150 9127
= 9128 1
+ 17 9125
+ 112 9127
= 9131 113
= 9127 1
+ 4368 421
+ 2711 7595
= 9135 8562
spec 5442 17 5443
refl 9134
law 9138
subst 9136 421 3156 9137 9139
* 9109 1
+ 59 5441
= 9141 9142
spec 80 1 2917
spec 79 112 9144
spec 9143 17 9145
subst 9133 9134 9113 9140 9146
refl 9130
law 9148
subst 9132 9125 9113 9147 9149
+ 1 9127
= 9128 9151
refl 9126
law 9153
subst 9152 5586 17 8700 9154
subst 9129 9130 9114 9150 9155
* 9110 1
+ 55 9141
= 9157 9158
spec 5609 9106 5610
spec 9159 17 9160
subst 9112 9126 9114 9156 9161
subst 9112 9114 9065 9124 9162
= 9062 2648
s 113
= 9061 1
+ 9106 51
+ 9109 51
= 9168 1
+ 1 5580
+ 5 304
+ 51 8
= 9171 9172
spec 34 1 2917
spec 33 51 9174
spec 9173 112 9175
+ 1 5616
+ 5 5621
= 9178 8
refl 9177
law 9180
subst 9179 5616 5580 5620 9181
+ 9109 1
= 9183 9119
spec 23 1 2917
spec 22 112 9185
spec 9184 51 9186
subst 9169 9177 9170 9182 9187
subst 9169 9170 9107 9176 9188
s 9106
= 1 9168
+ 9106 0
s 9192
+ 9109 0
s 9194
= 9195 193
add0 9106
law 9197
refl 9193
law 9199
subst 9196 9192 9106 9198 9200
addS 9106 0
law 9202
subst 9169 9193 9190 9201 9203
refl 9167
law 9205
subst 9191 9167 9190 9204 9206
= 9061 193
spec 5618 1 5619
refl 9165
law 9210
subst 9208 113 9106 9209 9211
subst 9166 9190 9167 9207 9212
subst 9166 9167 9107 9189 9213
* 9165 17
refl 9215
law 9216
subst 9164 9165 9107 9214 9217
subst 9063 9108 9065 9163 9218
subst 9063 9065 9010 9105 9219
subst 9036 113 127 9060 9220
= 1 5367
= 18 0
imp 1748 9223
+ 584 267
* 59 9225
= 9226 17
imp 9227 89
imp 1099 9228
imp 9229 89
imp 9230 89
imp 1714 9231
imp 9232 89
imp 9233 89
imp 1785 9234
imp 9235 89
imp 9236 89
imp 1750 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 639 9251
imp 9252 89
imp 9224 9253
imp 9254 89
imp 2723 8183
imp 2778 8190
imp 9257 89
imp 9258 89
imp 2754 9259
imp 9260 89
imp 9261 89
imp 2730 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 2728 9276
imp 9277 89
imp 9256 9278
imp 9279 89
+ 6119 1
= 9281 635
imp 9282 89
all 9283
imp 9284 89
imp 9285 191
= 1002 861
imp 9287 89
all 9288
imp 9289 89
= 5745 1143
= 169 2941
imp 9292 89
all 9293
imp 9294 89
imp 9295 924
all 9296
all 9297
s 1257
* 9299 5
s 9300
= 1002 9301
imp 9302 89
all 9303
imp 9304 89
* 1 9301
+ 9306 267
= 17 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9305 9312
imp 9313 89
imp 9314 89
imp 9298 9315
imp 9316 89
imp 9317 89
imp 247 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 5773
imp 9327 89
imp 9328 89
imp 9291 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9290 9343
imp 9344 89
imp 9286 9345
imp 9346 89
* 1 633
= 5367 9348
imp 9347 9349
imp 9280 9350
imp 1201 1561
imp 1284 1644
imp 9353 89
imp 9354 89
imp 1247 9355
imp 9356 89
imp 9357 89
imp 1210 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 1208 9372
imp 9373 89
imp 9352 9374
imp 9375 89
+ 5708 1
= 9377 861
imp 9378 89
all 9379
imp 9380 89
imp 9381 191
= 2719 1038
imp 9383 89
all 9384
imp 9385 89
+ 1143 112
= 9387 1611
= 1002 8029
imp 9389 89
all 9390
imp 9391 89
+ 8034 267
= 17 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9392 9398
imp 9399 89
imp 9400 89
imp 8026 9401
imp 9402 89
imp 9403 89
imp 247 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
= 634 9301
imp 9413 89
all 9414
imp 9415 89
+ 9306 127
= 17 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9416 9422
imp 9423 89
imp 9424 89
imp 9298 9425
imp 9426 89
imp 9427 89
imp 247 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 1718
imp 9437 89
imp 9438 89
imp 9412 9439
imp 9440 89
imp 9441 89
imp 9388 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 9386 9456
imp 9457 89
imp 9382 9458
imp 9459 89
* 1 635
= 1073 9461
imp 9460 9462
imp 9376 9463
all 9464
= 2920 112
imp 9466 89
all 9467
imp 9468 89
imp 9469 1561
= 113 762
imp 9471 89
all 9472
imp 9473 89
= 1871 1135
imp 2968 1923
imp 9476 89
imp 9477 89
imp 9475 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9474 9492
imp 9493 89
imp 9470 9494
imp 9495 89
+ 4931 1
= 9497 371
imp 9498 89
all 9499
imp 9500 89
imp 9501 191
= 2012 1576
= 1002 8124
imp 9504 89
all 9505
imp 9506 89
+ 8129 267
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 89
imp 8121 9516
imp 9517 89
imp 9518 89
imp 247 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 2051
imp 9528 89
imp 9529 89
imp 9503 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 6744 9544
imp 9545 89
imp 9502 9546
imp 9547 89
= 1039 2289
imp 9548 9549
imp 9496 9550
all 9551
all 9552
spec 2295 127 2917
spec 9553 112 9554
spec 9465 17 9555
spec 9351 18 9556
mp 2328 9557 2917
= 113 0
imp 9285 9559
+ 591 127
* 59 9561
= 9562 17
imp 9563 89
imp 1099 9564
imp 9565 89
imp 9566 89
imp 5770 9567
imp 9568 89
imp 9569 89
imp 9326 9570
imp 9571 89
imp 9572 89
imp 9291 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9290 9587
imp 9588 89
imp 9560 9589
imp 9590 89
imp 5794 9591
imp 9280 9592
= 1197 861
imp 9594 89
all 9595
imp 9596 89
imp 9597 191
= 2719 591
imp 9599 89
all 9600
imp 9601 89
= 9387 994
imp 1247 9439
imp 9604 89
imp 9605 89
imp 9603 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9602 9620
imp 9621 89
imp 9598 9622
imp 9623 89
imp 9381 216
imp 9436 1792
imp 9626 89
imp 9627 89
imp 9412 9628
imp 9629 89
imp 9630 89
imp 9388 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9386 9645
imp 9646 89
imp 9625 9647
imp 9648 89
imp 9624 9649
imp 9376 9650
all 9651
= 2920 371
imp 9653 89
all 9654
imp 9655 89
imp 9656 191
= 2012 1135
imp 2968 2051
imp 9659 89
imp 9660 89
imp 9658 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 6803 9675
imp 9676 89
imp 9657 9677
imp 9678 89
imp 9501 216
imp 9527 2110
imp 9681 89
imp 9682 89
imp 9503 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 6744 9697
imp 9698 89
imp 9680 9699
imp 9700 89
imp 9679 9701
imp 9496 9702
all 9703
all 9704
spec 2136 127 2917
spec 9705 112 9706
spec 9652 17 9707
spec 9593 5 9708
mp 2328 9709 2917
mp 2353 9710 2917
mp 9255 9558 9711
refl 5354
law 9713
subst 9222 5354 9030 9712 9714
subst 9033 5354 9010 9221 9715
+ 2711 9064
+ 5 9717
= 1 9032
* 7080 5580
+ 17 112
* 9721 5582
= 9722 1
+ 5577 9064
+ 17 4355
+ 9725 1
+ 17 5435
= 9726 9727
+ 112 8
= 159 9729
all 9730
spec 23 5 2917
spec 9731 2711 9732
spec 9728 9064 9733
* 5 5580
+ 9735 9072
* 17 5582
+ 9737 9073
= 9738 1
+ 5577 9072
+ 9725 9073
= 9741 9726
refl 9740
law 9743
subst 9742 9072 9064 9090 9744
+ 1 9073
= 9738 9746
= 9737 1
+ 8611 2711
+ 9075 4355
= 9750 5436
spec 53 5 2917
refl 9749
law 9753
subst 9751 8611 5 9752 9754
* 17 304
+ 9075 70
= 9756 9757
all 8596
spec 74 5 2917
spec 9759 51 9760
spec 9758 112 9761
subst 9748 9749 5577 9755 9762
refl 9736
law 9764
subst 9747 9735 5577 9763 9765
subst 9739 9740 9724 9745 9766
* 9721 1
+ 70 326
= 9768 9769
* 135 1
+ 326 59
= 9771 9772
all 9773
spec 80 5 2917
spec 9774 17 9775
spec 9770 5580 9776
subst 9723 9736 9724 9767 9777
subst 9723 9724 9718 9734 9778
* 7080 371
* 9721 633
= 9781 9768
refl 9780
law 9783
subst 9782 371 5580 5640 9784
= 9032 9348
= 113 9106
spec 15 17 2917
spec 9787 5 9788
refl 9030
law 9790
subst 9786 18 7080 9789 9791
subst 9033 9780 9720 9785 9792
subst 9033 9720 9718 9779 9793
subst 9719 9030 9718 9794 9791
+ 5577 9008
+ 9725 9027
= 9797 9726
refl 9796
law 9799
subst 9798 9008 9064 9095 9800
= 9028 9099
= 9012 1
= 9012 70
refl 2364
law 9805
subst 9804 371 5580 5640 9806
subst 9803 9735 5577 9763 9807
refl 9009
law 9809
subst 9802 2364 5577 9808 9810
subst 9029 9796 9724 9801 9811
subst 9029 9724 9718 9734 9812
subst 9029 9718 9030 9795 9813
subst 9029 9030 9010 9716 9814
mp 9011 9026 9815
mp 2365 2917 9816
intro 9817
= 9012 64
imp 2802 191
imp 2723 9820
imp 3176 191
= 25 591
imp 9823 89
all 9824
imp 9825 89
= 1133 994
imp 1247 1835
imp 9828 89
imp 9829 89
imp 9827 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9826 9844
imp 9845 89
imp 9822 9846
imp 9847 89
imp 9848 191
imp 3176 9849
all 9850
spec 1860 127 2917
spec 9851 112 9852
spec 9821 17 9853
mp 1560 9854 2917
mp 2328 9855 2917
subst 6517 17 0 9856 6525
* 0 5
= 9348 9858
imp 5794 191
imp 5739 9860
spec 9851 371 9852
spec 9861 5 9862
= 128 633
imp 9864 89
all 9865
imp 9866 89
= 2355 5
imp 9868 89
all 9869
imp 9870 89
imp 9871 3170
imp 2723 9872
spec 3183 112 3185
spec 9873 371 9874
mp 1560 9875 2917
spec 102 112 2917
mp 9867 9876 9877
mp 1672 9863 9878
mp 2353 9879 2917
subst 5208 5 0 9880 5216
* 0 633
= 9882 1
= 1 9858
spec 49 1 2917
refl 48
law 9886
subst 9884 48 0 9885 9887
* 0 5580
spec 49 5580 2917
= 9882 48
* 0 371
refl 9892
law 9893
subst 9891 371 5580 5640 9894
subst 9883 9889 0 9890 9895
subst 9883 0 48 9888 9896
subst 9859 0 5 9881 9897
subst 9819 0 17 9857 9898
mp 2365 2917 9899
intro 9900
mp 9007 9818 9901
intro 9902
dne 9903
intro 9904
intro 9905
intro 9906
gen 9907
gen 9908
gen 9909
gen 9910
gen 9911
mp 2373 9006 9912
intro 9913
imp 1865 89
= 1002 5
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
= 8 267
imp 9921 89
all 9922
imp 9923 89
imp 9920 9924
spec 1416 112 2917
spec 9925 17 9926
mp 9915 9927 2917
= 5354 2364
imp 1001 6456
imp 9930 89
imp 9931 89
imp 247 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
spec 988 127 2917
= 5367 9012
* 861 127
= 9945 9018
imp 1099 89
all 9947
spec 988 17 2917
* 1038 267
* 127 861
= 9950 9951
= 69 193
imp 9953 89
all 9954
= 59 0
imp 9956 89
spec 198 59 2917
= 0 59
= 0 1
imp 9960 89
imp 317 9961
spec 189 0 2917
spec 9962 59 9963
= 304 148
imp 9965 89
all 9966
imp 9967 89
imp 317 9968
imp 565 9969
spec 324 5 2917
spec 9970 1 9971
imp 8943 317
spec 1826 584 2917
spec 9973 5 9974
mp 1920 9975 2917
mp 313 9972 9976
imp 7484 317
spec 1826 112 2917
spec 9978 1 9979
mp 1099 9980 2917
mp 317 9977 9981
mp 321 9964 9982
= 1 69
refl 59
law 9985
subst 9984 59 0 2917 9986
mp 9959 9983 9987
intro 9988
mp 9957 9958 9989
* 1003 584
* 267 1038
= 9991 9992
* 9991 193
* 9992 193
= 9994 9995
* 1143 591
* 9997 193
* 584 1003
* 9999 193
= 9998 10000
= 9997 9999
imp 10001 10002
* 1611 762
* 10004 193
= 10005 221
= 10004 5
imp 10006 10007
all 10008
spec 229 9991 2917
spec 10009 9992 10010
spec 10003 1 10011
* 9997 1
* 9999 1
= 10013 10014
* 9997 421
= 10016 1
* 69 584
* 1003 10018
* 9992 69
* 421 591
* 1143 10021
= 10022 1
* 1003 112
* 1143 127
= 10025 1
* 5675 5
* 10027 267
* 10024 17
* 10029 584
= 10030 1
* 5 7612
* 267 591
* 17 10033
* 5 10034
+ 10032 10035
* 9999 421
= 1 10037
= 10037 1
+ 267 10033
* 10040 3145
* 584 762
+ 584 10042
* 10043 3156
= 10044 1
* 267 3145
* 10033 3145
+ 10046 10047
* 584 3156
* 10042 3156
+ 10049 10050
= 10051 1
+ 10032 10047
* 112 584
* 17 10054
+ 10055 10050
+ 10055 1
= 10056 10057
= 10050 1
* 17 591
* 5 10060
* 267 10061
* 17 6278
* 584 10063
= 10064 1
* 267 10060
* 5 10066
* 584 6278
* 17 10068
= 10069 70
= 10068 1
* 7612 591
* 10054 1
* 112 8648
= 10073 10074
spec 7939 267 7940
spec 10075 591 10076
* 7968 591
* 584 112
* 10079 762
* 1 762
= 10080 10081
= 8648 6424
spec 66 267 2917
spec 10083 17 10084
refl 10078
law 10086
subst 10082 7968 7612 10085 10087
= 1 10080
* 10079 1
* 584 326
= 10090 10091
* 8650 1
* 591 59
= 10093 10094
all 10095
spec 86 267 2917
spec 10096 17 10097
spec 10092 591 10098
subst 10089 10078 10066 10099 10087
subst 10071 10078 10072 10088 10100
subst 10071 10072 10034 10077 10101
refl 10067
law 10103
subst 10070 10066 10034 10102 10104
* 268 10060
= 8639 8649
spec 7919 267 7920
spec 10107 10060 10108
* 5667 10060
* 4341 6278
* 1 6278
= 10111 10112
spec 10083 5 10084
refl 10110
law 10115
subst 10113 5667 268 10114 10116
= 1 10111
* 4341 1
* 584 70
= 10119 10120
spec 10096 5 10097
spec 10121 10060 10122
subst 10118 10110 10062 10123 10116
subst 10065 10110 10106 10117 10124
subst 10065 10106 10067 10109 10125
subst 10065 10067 10035 10105 10126
* 591 3145
* 267 10128
* 762 3156
* 584 10130
= 10131 8648
= 10130 1
* 591 17
* 5 10134
* 762 112
* 17 10136
= 10137 70
* 762 1
= 10139 10081
spec 66 591 2917
spec 10140 17 10141
refl 10135
law 10143
subst 10138 10134 10060 10142 10144
* 830 17
* 17 762
* 10147 1
* 17 10139
= 10148 10149
spec 7919 591 7920
spec 10150 17 10151
* 8650 17
* 762 17
* 10154 112
= 10155 2648
spec 10140 5 10141
refl 10153
law 10158
subst 10156 8650 830 10157 10159
= 1 10155
* 10154 1
* 762 70
= 10162 10163
* 4663 1
* 795 59
= 10165 10166
all 10167
spec 86 591 2917
spec 10168 5 10169
spec 10164 17 10170
subst 10161 10153 10128 10171 10159
subst 10133 10153 10146 10160 10172
subst 10133 10146 10135 10152 10173
subst 10133 10135 10061 10145 10174
refl 10129
law 10176
subst 10132 10128 10061 10175 10177
* 10042 1
* 584 10139
= 10179 10180
spec 10096 591 10097
spec 10181 3145 10182
subst 10059 10129 10062 10178 10183
subst 10059 10062 10035 10127 10184
refl 10053
law 10186
subst 10058 10047 10035 10185 10187
+ 1 10050
= 10051 10189
= 10049 1
* 5 7968
* 17 10079
= 10193 70
refl 10192
law 10195
subst 10194 7968 7612 10085 10196
* 268 17
spec 10107 17 10108
* 5667 17
* 4341 112
= 10201 2648
refl 10200
law 10203
subst 10202 5667 268 10114 10204
= 1 10201
spec 10121 17 10122
subst 10206 10200 10046 10207 10204
subst 10191 10200 10198 10205 10208
subst 10191 10198 10192 10199 10209
subst 10191 10192 10032 10197 10210
refl 10048
law 10212
subst 10190 10046 10032 10211 10213
subst 10052 10053 10036 10188 10214
* 10043 1
+ 8648 10179
= 10216 10217
* 3752 1
+ 4916 59
= 10219 10220
all 10221
spec 80 267 2917
spec 10222 10033 10223
spec 10218 3145 10224
subst 10045 10048 10036 10215 10225
* 10040 69
* 10043 421
= 10228 10216
refl 10227
law 10230
subst 10229 69 3145 7928 10231
* 1 421
= 10037 10233
= 9999 1
* 267 8607
+ 51 762
* 584 10237
= 10238 1
* 267 51
+ 10240 10033
* 584 51
+ 10242 10042
+ 1 10042
= 10243 10244
spec 53 267 2917
refl 10241
law 10247
subst 10245 10240 267 10246 10248
* 584 304
+ 10242 8648
= 10250 10251
* 591 8
+ 8650 4916
= 10253 10254
all 10255
spec 74 267 2917
spec 10256 51 10257
spec 10252 591 10258
subst 10239 10241 10040 10249 10259
= 9999 8648
= 1003 1
+ 1 762
= 3131 10263
spec 15 591 2917
spec 10264 51 10265
= 1 2382
= 2382 1
+ 762 0
s 10269
= 10270 193
add0 591
law 10272
refl 8522
law 10274
subst 10271 8521 591 10273 10275
addS 591 0
law 10277
subst 10268 8522 1038 10276 10278
refl 7524
law 10280
subst 10267 7524 1038 10279 10281
subst 10262 7524 8607 10266 10282
refl 9992
law 10284
subst 10261 1038 8607 10283 10285
subst 10235 10236 10040 10260 10286
refl 10020
law 10288
subst 10234 9992 10040 10287 10289
subst 10039 10227 10041 10232 10290
subst 10039 10041 10036 10226 10291
subst 10038 10020 10036 10292 10289
+ 3145 10061
* 10294 267
+ 3156 10063
* 10296 584
= 10297 1
* 3145 267
* 10061 267
+ 10299 10300
* 3156 584
* 10063 584
+ 10302 10303
= 10304 1
+ 10032 10300
+ 10055 10303
= 10307 10057
= 10303 1
* 10060 267
* 5 10310
* 6278 584
* 17 10312
= 10313 70
= 10312 1
* 17 5548
* 762 584
* 112 10317
= 10318 326
spec 10140 267 10141
refl 10316
law 10321
subst 10319 5548 10033 10320 10322
* 6278 1
* 112 10139
= 10324 10325
spec 7939 591 7940
spec 10326 267 10327
subst 10315 10316 10034 10323 10328
refl 10311
law 10330
subst 10314 10310 10034 10329 10331
* 10063 1
* 17 10324
= 10333 10334
spec 7919 10060 7920
spec 10335 267 10336
subst 10309 10311 10035 10332 10337
refl 10306
law 10339
subst 10308 10300 10035 10338 10340
+ 1 10303
= 10304 10342
spec 7915 267 7921
refl 10301
law 10345
subst 10343 10299 10032 10344 10346
subst 10305 10306 10036 10341 10347
* 10296 1
+ 7913 10333
= 10349 10350
+ 4327 5
* 10352 1
* 4327 1
+ 10354 59
= 10353 10355
all 10356
spec 80 3145 2917
spec 10357 10061 10358
spec 10351 267 10359
subst 10298 10301 10036 10348 10360
= 10030 6424
= 10029 1
+ 17 10060
* 10364 5
+ 112 6278
* 10366 17
= 10367 1
* 10060 5
+ 69 10369
* 6278 17
+ 421 10371
= 10372 1
+ 3145 10369
+ 3156 10371
= 10375 4377
= 10371 1
* 17 830
* 112 10147
= 10379 1
* 3145 591
spec 7915 591 7921
* 69 591
* 421 762
= 10384 10081
refl 10383
law 10386
subst 10385 69 3145 7928 10387
= 1 10384
spec 7935 591 7941
subst 10389 10383 10378 10390 10387
subst 10380 10383 10381 10388 10391
subst 10380 10381 10061 10382 10392
* 17 8650
* 112 10154
= 10395 326
refl 10394
law 10397
subst 10396 8650 830 10157 10398
spec 10326 5 10327
subst 10377 10394 10378 10399 10400
subst 10377 10378 10061 10393 10401
refl 10374
law 10403
subst 10376 10369 10061 10402 10404
+ 1 10371
= 10372 10406
refl 10370
law 10408
subst 10407 69 3145 7928 10409
subst 10373 10374 10294 10405 10410
* 10366 1
+ 326 10324
= 10412 10413
spec 8679 10060 8680
spec 10414 5 10415
subst 10368 10370 10294 10411 10416
= 10029 4368
= 10024 1
* 8607 17
* 10237 112
= 10421 1
+ 5586 10134
+ 7150 10136
= 10424 1
+ 17 10134
+ 112 10136
= 10427 113
refl 10426
law 10429
subst 10428 10134 10060 10142 10430
+ 1 10136
= 10424 10432
refl 10423
law 10434
subst 10433 5586 17 8700 10435
subst 10425 10426 10364 10431 10436
* 10237 1
+ 55 10139
= 10438 10439
spec 5609 591 5610
spec 10440 17 10441
subst 10422 10423 10364 10437 10442
= 10024 2648
refl 5675
law 10445
subst 10444 1038 8607 10283 10446
subst 10419 10420 10364 10443 10447
refl 10027
law 10449
subst 10418 5675 10364 10448 10450
subst 10363 10365 10294 10417 10451
refl 10028
law 10453
subst 10362 10027 10294 10452 10454
subst 10031 10295 10036 10361 10455
subst 10031 10036 10020 10293 10456
= 1 10030
* 1611 267
s 10459
+ 10460 1
= 10461 1689
imp 10462 89
all 10463
imp 10464 89
+ 1694 10459
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 89
imp 1686 10474
imp 10475 89
imp 10476 89
imp 247 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
* 1576 584
s 10486
+ 10487 1
= 10488 1760
imp 10489 89
all 10490
imp 10491 89
+ 1765 10486
= 17 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10492 10498
imp 10499 89
imp 10500 89
imp 1757 10501
imp 10502 89
imp 10503 89
imp 247 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
+ 1038 127
= 10513 1003
+ 2021 1
= 10515 1003
imp 10516 89
all 10517
imp 10518 89
= 267 0
imp 10519 10520
= 2920 1143
imp 10522 89
all 10523
imp 10524 89
= 8113 1257
= 1002 8235
imp 10527 89
all 10528
imp 10529 89
+ 8240 267
= 17 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
imp 10538 89
imp 8232 10539
imp 10540 89
imp 10541 89
imp 247 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
* 59 795
= 10551 17
imp 10552 89
imp 1099 10553
imp 10554 89
imp 10555 89
imp 8149 10556
imp 10557 89
imp 10558 89
imp 10550 10559
imp 10560 89
imp 10561 89
imp 10526 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10525 10576
imp 10577 89
imp 10521 10578
imp 10579 89
+ 1687 1
= 10581 1143
imp 10582 89
all 10583
imp 10584 89
= 584 0
imp 10585 10586
= 3030 1611
imp 10588 89
all 10589
imp 10590 89
= 8224 1220
= 1002 8341
imp 10593 89
all 10594
imp 10595 89
+ 8346 267
= 17 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
imp 10604 89
imp 8338 10605
imp 10606 89
imp 10607 89
imp 247 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
* 59 994
= 10617 17
imp 10618 89
imp 1099 10619
imp 10620 89
imp 10621 89
imp 8260 10622
imp 10623 89
imp 10624 89
imp 10616 10625
imp 10626 89
imp 10627 89
imp 10592 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10591 10642
imp 10643 89
imp 10587 10644
imp 10645 89
+ 1003 267
= 10647 1143
* 1257 591
s 10649
+ 10650 1
= 10651 9301
imp 10652 89
all 10653
imp 10654 89
+ 9306 10649
= 17 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10655 10661
imp 10662 89
imp 10663 89
imp 9298 10664
imp 10665 89
imp 10666 89
imp 247 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
* 10024 1
* 10676 584
= 10677 10025
imp 9940 10678
imp 10512 10679
imp 10675 10680
imp 10648 10681
imp 10646 10682
+ 1758 1
= 10684 1611
imp 10685 89
all 10686
imp 10687 89
= 591 0
imp 10688 10689
= 3421 1576
imp 10691 89
all 10692
imp 10693 89
= 8330 2941
= 169 4099
imp 10696 89
all 10697
imp 10698 89
imp 10699 924
all 10700
all 10701
s 3651
* 10703 5
s 10704
= 1002 10705
imp 10706 89
all 10707
imp 10708 89
* 1 10705
+ 10710 267
= 17 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10709 10716
imp 10717 89
imp 10718 89
imp 10702 10719
imp 10720 89
imp 10721 89
imp 247 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
* 59 1135
= 10731 17
imp 10732 89
imp 1099 10733
imp 10734 89
imp 10735 89
imp 8366 10736
imp 10737 89
imp 10738 89
imp 10730 10739
imp 10740 89
imp 10741 89
imp 10695 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10694 10756
imp 10757 89
imp 10690 10758
imp 10759 89
+ 1143 584
= 10761 1611
* 1220 762
s 10763
+ 10764 1
= 10765 8029
imp 10766 89
all 10767
imp 10768 89
+ 8034 10763
= 17 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
imp 8026 10778
imp 10779 89
imp 10780 89
imp 247 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 1142 4489
imp 10790 89
imp 10791 89
imp 247 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
= 8185 10459
imp 10800 10801
imp 9436 10802
imp 10789 10803
imp 10762 10804
imp 10760 10805
all 10806
+ 9299 1
= 10808 1576
imp 10809 89
all 10810
imp 10811 89
= 762 0
imp 10812 10813
= 3630 1257
imp 10815 89
all 10816
imp 10817 89
+ 2941 112
= 10819 3049
= 169 7801
imp 10821 89
all 10822
imp 10823 89
imp 10824 924
all 10825
all 10826
s 3894
* 10828 5
s 10829
= 1002 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 267
= 17 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
imp 10843 89
imp 10827 10844
imp 10845 89
imp 10846 89
imp 247 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
= 634 10705
imp 10856 89
all 10857
imp 10858 89
+ 10710 127
= 17 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 10859 10865
imp 10866 89
imp 10867 89
imp 10702 10868
imp 10869 89
imp 10870 89
imp 247 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
* 59 1256
= 10880 17
imp 10881 89
imp 1099 10882
imp 10883 89
imp 10884 89
imp 10879 10885
imp 10886 89
imp 10887 89
imp 10855 10888
imp 10889 89
imp 10890 89
imp 10820 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10818 10905
imp 10906 89
imp 10814 10907
imp 10908 89
+ 1611 591
= 10910 1576
imp 8943 1286
imp 8054 10912
imp 9527 10913
imp 10911 10914
imp 10909 10915
all 10916
all 10917
+ 8027 1
= 10919 1257
imp 10920 89
all 10921
imp 10922 89
= 795 0
imp 10923 10924
= 3873 1220
imp 10926 89
all 10927
imp 10928 89
+ 3049 112
= 10930 3442
s 4091
= 169 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 924
all 10937
all 10938
s 4099
* 10940 5
s 10941
= 1002 10942
imp 10943 89
all 10944
imp 10945 89
* 1 10942
+ 10947 267
= 17 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10946 10953
imp 10954 89
imp 10955 89
imp 10939 10956
imp 10957 89
imp 10958 89
imp 247 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
= 634 10830
imp 10968 89
all 10969
imp 10970 89
+ 10835 127
= 17 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10971 10977
imp 10978 89
imp 10979 89
imp 10827 10980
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
* 59 1219
= 10992 17
imp 10993 89
imp 1099 10994
imp 10995 89
imp 10996 89
imp 10991 10997
imp 10998 89
imp 10999 89
imp 10967 11000
imp 11001 89
imp 11002 89
imp 10931 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 10929 11017
imp 11018 89
imp 10925 11019
imp 11020 89
imp 1099 10552
imp 8149 11022
imp 10550 11023
imp 10526 11024
imp 11021 11025
all 11026
all 11027
all 11028
+ 8122 1
= 11030 1220
imp 11031 89
all 11032
imp 11033 89
imp 11034 1202
= 4080 2941
imp 11036 89
all 11037
imp 11038 89
+ 3442 112
= 11040 3651
s 7793
= 169 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 924
all 11047
all 11048
s 7801
* 11050 5
s 11051
= 1002 11052
imp 11053 89
all 11054
imp 11055 89
* 1 11052
+ 11057 267
= 17 11058
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 11056 11063
imp 11064 89
imp 11065 89
imp 11049 11066
imp 11067 89
imp 11068 89
imp 247 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
= 634 10942
imp 11078 89
all 11079
imp 11080 89
+ 10947 127
= 17 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11081 11087
imp 11088 89
imp 11089 89
imp 10939 11090
imp 11091 89
imp 11092 89
imp 247 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 1290
imp 11102 89
imp 11103 89
imp 11077 11104
imp 11105 89
imp 11106 89
imp 11041 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 11039 11121
imp 11122 89
imp 11035 11123
imp 11124 89
imp 8260 1543
imp 10616 11126
imp 10592 11127
imp 11125 11128
all 11129
all 11130
all 11131
all 11132
+ 8233 1
= 11134 584
imp 11135 89
all 11136
imp 11137 89
imp 11138 1202
= 1204 3049
imp 11140 89
all 11141
imp 11142 89
= 1209 3894
v n23
s 11145
= 169 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 924
all 11151
all 11152
s 10932
* 11154 5
s 11155
= 1002 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 267
= 17 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
imp 11169 89
imp 11153 11170
imp 11171 89
imp 11172 89
imp 247 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 1293
imp 11182 89
imp 11183 89
imp 11144 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11143 11198
imp 11199 89
imp 11139 11200
imp 11201 89
= 1133 2941
imp 10730 1544
imp 11203 11204
imp 11202 11205
all 11206
all 11207
all 11208
all 11209
all 11210
spec 1553 1003 2917
spec 11211 1038 11212
spec 11133 267 11213
spec 11029 127 11214
spec 10918 10024 11215
spec 10807 5675 11216
spec 10683 5 11217
mp 10580 11218 2917
= 10647 1
s 9561
+ 762 267
s 11222
= 11223 193
refl 11221
law 11225
subst 11224 9561 762 2917 11226
+ 127 591
+ 51 11228
= 1 11223
= 11223 1
+ 11228 51
+ 267 762
+ 11233 51
= 11234 1
+ 127 8607
+ 267 304
+ 51 2355
= 11237 11238
+ 584 8
+ 5 1204
= 11240 11241
all 11242
spec 34 127 2917
spec 11243 51 11244
spec 11239 591 11245
+ 127 7524
+ 267 2382
= 11248 2355
refl 11247
law 11250
subst 11249 7524 8607 10266 11251
+ 11233 1
+ 267 3131
= 11253 11254
= 4783 11240
all 11256
spec 23 127 2917
spec 11257 591 11258
spec 11255 51 11259
subst 11235 11247 11236 11252 11260
subst 11235 11236 11229 11246 11261
s 11228
= 1 11234
+ 11228 0
s 11265
+ 11233 0
s 11267
= 11268 193
add0 11228
law 11270
refl 11266
law 11272
subst 11269 11265 11228 11271 11273
addS 11228 0
law 11275
subst 11235 11266 11263 11274 11276
refl 11232
law 11278
subst 11264 11232 11263 11277 11279
spec 10264 127 10265
subst 11224 9561 11228 11281 11226
subst 11231 11263 11232 11280 11282
subst 11231 11232 11229 11262 11283
subst 11230 11221 11229 11284 11226
+ 8607 127
+ 10237 267
= 11287 1
+ 51 9561
+ 51 11222
= 11290 304
refl 11289
law 11292
subst 11291 9561 11228 11281 11293
+ 10237 1
+ 51 3131
= 11295 11296
+ 5605 1
= 11298 9172
all 11299
spec 23 51 2917
spec 11300 591 11301
spec 11297 127 11302
subst 11288 11289 11229 11294 11303
+ 1 267
= 10647 11305
refl 10513
law 11307
subst 11306 1038 8607 10283 11308
subst 11220 11286 11229 11304 11309
subst 11220 11229 11221 11285 11310
subst 11220 11221 1003 11227 11311
mp 10514 11219 11312
= 2719 1578
imp 11314 89
all 11315
imp 11316 89
+ 1583 584
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11325 89
imp 1575 11326
imp 11327 89
imp 11328 89
imp 247 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
= 737 1259
imp 11338 89
all 11339
imp 11340 89
+ 1264 112
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 1255 11350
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
* 1257 112
s 11362
+ 11363 1
= 11364 9301
imp 11365 89
all 11366
imp 11367 89
+ 9306 11362
= 17 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
imp 11376 89
imp 9298 11377
imp 11378 89
imp 11379 89
imp 247 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11361 11388
spec 984 762 2917
spec 11389 112 11390
mp 11337 11391 2917
mp 10512 11313 11392
= 737 1578
imp 11394 89
all 11395
imp 11396 89
+ 1583 112
= 17 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
imp 11405 89
imp 1575 11406
imp 11407 89
imp 11408 89
imp 247 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
* 1576 112
s 11418
+ 11419 1
= 11420 1760
imp 11421 89
all 11422
imp 11423 89
+ 1765 11418
= 17 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
imp 11432 89
imp 1757 11433
imp 11434 89
imp 11435 89
imp 247 11436
imp 11437 89
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11417 11444
spec 984 591 2917
spec 11445 17 11446
mp 1896 11447 2917
mp 10485 11393 11448
mp 1065 11449 2917
subst 10458 10028 10024 11450 10454
subst 10026 10028 10020 10457 11451
* 1143 1
= 10022 11453
= 9561 762
imp 3197 10586
imp 3228 10622
imp 11457 89
imp 11458 89
imp 3076 11459
imp 11460 89
imp 11461 89
imp 3204 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 3202 11476
imp 11477 89
imp 11456 11478
imp 11479 89
imp 3558 10689
imp 3590 10736
imp 11482 89
imp 11483 89
imp 3469 11484
imp 11485 89
imp 11486 89
imp 3566 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 3564 11501
imp 11502 89
imp 11481 11503
imp 11504 89
= 11222 795
= 1197 1259
imp 11507 89
all 11508
imp 11509 89
+ 1264 591
= 17 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11510 11516
imp 11517 89
imp 11518 89
imp 1255 11519
imp 11520 89
imp 11521 89
imp 247 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
* 326 591
= 11531 127
imp 9940 11532
imp 11337 11533
imp 11530 11534
imp 11506 11535
imp 11505 11536
imp 3766 10813
imp 3798 10885
imp 11539 89
imp 11540 89
imp 3678 11541
imp 11542 89
imp 11543 89
imp 3774 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 3772 11558
imp 11559 89
imp 11538 11560
imp 11561 89
+ 795 584
= 11563 994
= 2920 1222
imp 11565 89
all 11566
imp 11567 89
+ 1227 762
= 17 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11568 11574
imp 11575 89
imp 11576 89
imp 1218 11577
imp 11578 89
imp 11579 89
imp 247 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
= 1285 267
imp 10800 11589
imp 1284 11590
imp 11588 11591
imp 11564 11592
imp 11562 11593
all 11594
imp 4007 10924
imp 4039 10997
imp 11597 89
imp 11598 89
imp 3921 11599
imp 11600 89
imp 11601 89
imp 4015 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 4013 11616
imp 11617 89
imp 11596 11618
imp 11619 89
+ 994 591
= 11621 1135
imp 8943 10552
imp 2992 11623
imp 2968 11624
imp 11622 11625
imp 11620 11626
all 11627
all 11628
= 994 0
imp 7709 11630
* 59 1248
= 11632 17
imp 11633 89
imp 1099 11634
imp 11635 89
imp 11636 89
imp 7741 11637
imp 11638 89
imp 11639 89
imp 4126 11640
imp 11641 89
imp 11642 89
imp 7717 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 7715 11657
imp 11658 89
imp 11631 11659
imp 11660 89
imp 1099 10618
imp 3228 11662
imp 3076 11663
imp 3204 11664
imp 11661 11665
all 11666
all 11667
all 11668
= 7782 1219
imp 11670 89
all 11671
imp 11672 89
imp 11673 1202
+ 1219 1
= 11675 1248
imp 11676 89
all 11677
imp 11678 89
+ 2933 112
= 11680 3041
= 634 4101
imp 11682 89
all 11683
imp 11684 89
+ 4106 127
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 11693 89
imp 4098 11694
imp 11695 89
imp 11696 89
imp 247 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 1290
imp 11706 89
imp 11707 89
imp 7828 11708
imp 11709 89
imp 11710 89
imp 11681 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11679 11725
imp 11726 89
imp 11674 11727
imp 11728 89
imp 3590 1543
imp 3469 11730
imp 3566 11731
imp 11729 11732
all 11733
all 11734
all 11735
all 11736
+ 3049 1
= 11738 584
imp 11739 89
all 11740
imp 11741 89
imp 11742 1202
= 1204 1211
imp 11744 89
all 11745
imp 11746 89
= 1209 3434
= 169 11145
imp 11749 89
all 11750
imp 11751 89
imp 11752 924
all 11753
all 11754
* 10932 5
s 11756
= 1002 11757
imp 11758 89
all 11759
imp 11760 89
* 1 11757
+ 11762 267
= 17 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11761 11768
imp 11769 89
imp 11770 89
imp 11755 11771
imp 11772 89
imp 11773 89
imp 247 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11782 1293
imp 11783 89
imp 11784 89
imp 11748 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11747 11799
imp 11800 89
imp 11743 11801
imp 11802 89
= 1133 1248
imp 3678 1544
imp 11804 11805
imp 11803 11806
all 11807
all 11808
all 11809
all 11810
all 11811
spec 1553 762 2917
spec 11812 591 11813
spec 11737 584 11814
spec 11669 127 11815
spec 11629 112 11816
spec 11595 17 11817
spec 11537 5 11818
mp 11480 11819 2917
mp 11455 11820 2917
mp 11337 11821 2917
mp 1896 11822 2917
mp 1065 11823 2917
refl 10019
law 11825
subst 11454 10018 112 11824 11826
subst 10023 10024 10020 11452 11827
* 5 4914
* 17 10042
* 5 11830
+ 11829 11831
= 1 10022
* 10237 11829
+ 51 795
* 17 5010
* 11835 11836
= 11837 1
* 51 11829
* 762 11829
+ 11839 11840
* 51 11836
* 795 11836
+ 11842 11843
= 11844 1
+ 11829 11840
+ 11836 11843
+ 11836 1
= 11847 11848
= 11843 1
* 762 4914
* 5 11851
* 795 5010
* 17 11853
= 11854 70
= 11853 1
* 17 10317
* 795 591
* 112 11858
= 11859 326
* 795 1
* 1 795
= 11861 11862
spec 66 762 2917
spec 11863 584 11864
refl 11857
law 11866
subst 11860 10317 10042 11865 11867
* 10147 584
* 112 795
* 11870 1
* 112 11861
= 11871 11872
spec 7939 762 7940
spec 11873 584 11874
* 10154 584
* 795 112
* 11877 591
= 11878 4917
spec 11863 17 11864
refl 11876
law 11881
subst 11879 10154 10147 11880 11882
= 1 11878
* 11877 1
* 795 326
= 11885 11886
* 994 5
* 11888 1
* 994 59
= 11889 11890
all 11891
spec 86 762 2917
spec 11892 17 11893
spec 11887 584 11894
subst 11884 11876 11851 11895 11882
subst 11856 11876 11869 11883 11896
subst 11856 11869 11857 11875 11897
subst 11856 11857 11830 11868 11898
refl 11852
law 11900
subst 11855 11851 11830 11899 11901
* 2618 4914
* 17 795
* 11904 1
* 17 11861
= 11905 11906
spec 7919 762 7920
spec 11907 4914 11908
* 4649 4914
* 795 17
* 11911 5010
* 1 5010
= 11912 11913
spec 11863 5 11864
refl 11910
law 11916
subst 11914 4649 2618 11915 11917
= 1 11912
* 11911 1
* 795 70
= 11920 11921
spec 11892 5 11893
spec 11922 4914 11923
subst 11919 11910 11840 11924 11917
subst 11850 11910 11903 11918 11925
subst 11850 11903 11852 11909 11926
subst 11850 11852 11831 11902 11927
refl 11846
law 11929
subst 11849 11840 11831 11928 11930
+ 1 11843
= 11844 11932
spec 56 11829 2917
refl 11841
law 11935
subst 11933 11839 11829 11934 11936
subst 11845 11846 11832 11931 11937
* 11835 1
+ 55 11861
= 11939 11940
spec 5609 762 5610
spec 11941 11829 11942
subst 11838 11841 11832 11938 11943
* 10237 10018
* 11835 10021
= 11946 11939
= 10021 1
* 3145 584
spec 7915 584 7921
= 10021 4917
refl 10018
law 11952
subst 11951 69 3145 7928 11953
subst 11948 11949 11829 11950 11954
refl 11945
law 11956
subst 11947 10018 11829 11955 11957
* 1 10021
= 10022 11959
= 1143 1
+ 1 795
= 3560 11962
spec 15 762 2917
spec 11963 51 11964
= 1 2422
= 2422 1
+ 795 0
s 11968
= 11969 193
add0 762
law 11971
refl 10270
law 11973
subst 11970 10269 762 11972 11974
addS 762 0
law 11976
subst 11967 10270 1003 11975 11977
refl 2382
law 11979
subst 11966 2382 1003 11978 11980
subst 11961 2382 10237 11965 11981
subst 11960 1003 10237 11982 11826
subst 10023 11945 11834 11958 11983
subst 10023 11834 11832 11944 11984
subst 11833 10019 11832 11985 11826
* 10043 3145
* 591 795
+ 591 11988
* 11989 3156
= 11990 1
* 584 3145
* 10042 3145
+ 11992 11993
* 591 3156
* 11988 3156
+ 11995 11996
= 11997 1
+ 11829 11993
+ 11836 11996
= 12000 11848
= 11996 1
* 5 10147
* 584 12003
* 17 11870
* 591 12005
= 12006 1
* 584 10147
* 5 12008
* 591 11870
* 17 12010
= 12011 70
= 12010 1
* 4914 762
spec 8659 762 8660
* 4341 762
* 4305 795
= 12017 11862
refl 12016
law 12019
subst 12018 4341 4914 4920 12020
= 1 12017
* 4305 1
* 591 326
= 12023 12024
* 4649 1
* 762 59
= 12026 12027
all 12028
spec 86 584 2917
spec 12029 17 12030
spec 12025 762 12031
subst 12022 12016 12008 12032 12020
subst 12013 12016 12014 12021 12033
subst 12013 12014 11830 12015 12034
refl 12009
law 12036
subst 12012 12008 11830 12035 12037
* 2570 10147
* 10060 1
* 17 4916
= 12040 12041
spec 7919 584 7920
spec 12042 10147 12043
* 7979 10147
* 10134 11870
* 1 11870
= 12046 12047
spec 4918 5 4919
refl 12045
law 12050
subst 12048 7979 2570 12049 12051
= 1 12046
* 10134 1
* 591 70
= 12054 12055
spec 12029 5 12030
spec 12056 10147 12057
subst 12053 12045 12004 12058 12051
subst 12007 12045 12039 12052 12059
subst 12007 12039 12009 12044 12060
subst 12007 12009 11831 12038 12061
* 762 3145
* 584 12063
* 795 3156
* 591 12065
= 12066 4916
= 12065 1
* 5 10154
* 17 11877
= 12070 70
refl 12069
law 12072
subst 12071 10154 10147 11880 12073
* 2618 17
spec 11907 17 11908
* 4649 17
* 11911 112
= 12078 2648
refl 12077
law 12080
subst 12079 4649 2618 11915 12081
= 1 12078
spec 11922 17 11923
subst 12083 12077 12063 12084 12081
subst 12068 12077 12075 12082 12085
subst 12068 12075 12069 12076 12086
subst 12068 12069 12003 12074 12087
refl 12064
law 12089
subst 12067 12063 12003 12088 12090
* 11988 1
* 591 11861
= 12092 12093
spec 12029 762 12030
spec 12094 3145 12095
subst 12002 12064 12004 12091 12096
subst 12002 12004 11831 12062 12097
refl 11999
law 12099
subst 12001 11993 11831 12098 12100
+ 1 11996
= 11997 12102
= 11995 1
* 5 4341
* 17 4305
= 12106 70
refl 12105
law 12108
subst 12107 4341 4914 4920 12109
* 2570 17
spec 12042 17 12043
* 7979 17
* 10134 112
= 12114 2648
refl 12113
law 12116
subst 12115 7979 2570 12049 12117
= 1 12114
spec 12056 17 12057
subst 12119 12113 11992 12120 12117
subst 12104 12113 12111 12118 12121
subst 12104 12111 12105 12112 12122
subst 12104 12105 11829 12110 12123
refl 11994
law 12125
subst 12103 11992 11829 12124 12126
subst 11998 11999 11832 12101 12127
* 11989 1
+ 4916 12092
= 12129 12130
* 3993 1
+ 10139 59
= 12132 12133
all 12134
spec 80 584 2917
spec 12135 10042 12136
spec 12131 3145 12137
subst 11991 11994 11832 12128 12138
* 10043 69
* 11989 421
= 12141 12129
refl 12140
law 12143
subst 12142 69 3145 7928 12144
= 10016 10233
= 9997 1
* 10237 584
* 11835 591
= 12149 1
* 51 584
+ 12151 10317
* 51 591
+ 12153 11858
= 12154 1
+ 584 10317
+ 591 11858
= 12157 2926
refl 12156
law 12159
subst 12158 10317 10042 11865 12160
+ 1 11858
= 12154 12162
spec 56 584 2917
refl 12152
law 12165
subst 12163 12151 584 12164 12166
subst 12155 12156 10043 12161 12167
spec 11941 584 11942
subst 12150 12152 10043 12168 12169
= 9997 4917
refl 9991
law 12172
subst 12171 1003 10237 11982 12173
subst 12147 12148 10043 12170 12174
* 9991 69
refl 12176
law 12177
subst 12146 9991 10043 12175 12178
subst 10017 12140 11987 12145 12179
subst 10017 11987 11832 12139 12180
subst 10017 11832 10019 11986 12181
subst 10017 10019 10020 11828 12182
subst 10015 69 193 2917 12183
mp 9996 10012 12184
mp 9993 2917 12185
intro 12186
gen 12187
mp 9955 9990 12188
intro 12189
dne 12190
mp 9952 2917 12191
intro 12192
gen 12193
mp 9948 9949 12194
intro 12195
dne 12196
mp 9946 2917 12197
intro 12198
gen 12199
mp 9942 9943 12200
intro 12201
dne 12202
mp 9944 2917 12203
intro 12204
gen 12205
mp 9942 9943 12206
intro 12207
dne 12208
mp 9929 2917 12209
intro 12210
gen 12211
mp 1869 9928 12212
intro 12213
dne 12214
mp 2290 2917 12215
intro 12216
= 643 2364
imp 2191 191
imp 1560 12219
= 2719 17
imp 12221 89
all 12222
imp 12223 89
imp 12224 191
= 25 584
imp 12226 89
all 12227
imp 12228 89
= 1133 795
imp 2754 1835
imp 12231 89
imp 12232 89
imp 12230 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12229 12247
imp 12248 89
imp 12225 12249
imp 12250 89
imp 12251 191
imp 12224 12252
all 12253
spec 1860 112 2917
spec 12254 17 12255
spec 12220 5 12256
mp 1865 12257 2917
mp 1944 12258 2917
subst 5208 5 0 12259 5216
* 633 0
* 1 371
= 12261 12262
imp 1748 191
imp 1785 1721
imp 12265 89
imp 12266 89
imp 1750 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 639 12281
imp 12282 89
imp 12264 12283
imp 12284 89
imp 12285 191
imp 1748 12286
= 9281 17
imp 12288 89
all 12289
imp 12290 89
imp 12291 191
= 25 861
imp 12293 89
all 12294
imp 12295 89
= 1133 1143
imp 9326 1835
imp 12298 89
imp 12299 89
imp 12297 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12296 12314
imp 12315 89
imp 12292 12316
imp 12317 89
imp 12318 191
imp 12291 12319
all 12320
spec 1860 371 2917
spec 12321 168 12322
spec 12287 1 12323
= 1744 6
imp 12325 89
all 12326
imp 12327 89
imp 9919 12328
spec 175 371 2917
spec 12329 17 12330
mp 1865 12331 2917
mp 2077 12324 12332
mp 2287 12333 2917
subst 4681 1 0 12334 4702
= 12261 1
* 0 168
= 1 9892
= 9892 1
+ 51 17
* 0 12340
spec 49 12340 2917
= 9892 48
= 371 1
+ 17 51
spec 9787 51 9788
= 1 5616
= 5616 1
+ 17 0
s 12349
= 5625 193
add0 17
law 12352
refl 12350
law 12354
subst 12351 12349 17 12353 12355
addS 17 0
law 12357
subst 12348 12350 168 12356 12358
refl 12345
law 12360
subst 12347 12345 168 12359 12361
subst 12344 12345 12340 12346 12362
refl 12337
law 12364
subst 12343 168 12340 12363 12365
subst 12339 12341 0 12342 12366
subst 12338 12337 0 12367 12365
* 5580 0
mul0 5580
law 12370
* 1 0
= 12261 12372
* 371 0
refl 12374
law 12375
subst 12373 371 5580 5640 12376
subst 12336 12369 0 12371 12377
subst 12336 0 12337 12368 12378
subst 12263 0 1 12335 12379
subst 12218 0 5 12260 12380
mp 2290 2917 12381
intro 12382
mp 9915 12217 12383
intro 12384
dne 12385
intro 12386
intro 12387
gen 12388
gen 12389
gen 12390
gen 12391
mp 2296 9914 12392
intro 12393
= 64 7595
= 2719 1005
imp 12396 89
all 12397
imp 12398 89
+ 1010 584
= 17 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12399 12405
imp 12406 89
imp 12407 89
imp 1001 12408
imp 12409 89
imp 12410 89
imp 247 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 10800 5859
imp 1170 12420
imp 8943 104
imp 1638 12422
all 12423
spec 1541 267 2917
spec 12424 5 12425
spec 12421 112 12426
mp 1194 12427 2917
mp 12419 12428 2917
subst 5208 5 112 12429 5216
= 5441 7595
imp 1201 2297
imp 1284 2304
imp 12433 89
imp 12434 89
imp 1247 12435
imp 12436 89
imp 12437 89
imp 1210 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 1208 12452
imp 12453 89
imp 12432 12454
imp 12455 89
imp 3016 104
imp 7639 12457
imp 3197 1561
imp 3228 1644
imp 12460 89
imp 12461 89
imp 3076 12462
imp 12463 89
imp 12464 89
imp 3204 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 3202 12479
imp 12480 89
imp 12459 12481
imp 12482 89
imp 3252 104
imp 12483 12484
all 12485
imp 4229 1561
imp 3469 1923
imp 12488 89
imp 12489 89
imp 4235 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 4234 12504
imp 12505 89
imp 12487 12506
imp 12507 89
imp 4256 104
imp 12508 12509
all 12510
all 12511
spec 1974 584 2917
spec 12512 267 12513
spec 12486 1 12514
spec 12458 17 12515
mp 2244 12516 2917
mp 12456 12517 2917
subst 4681 1 17 12518 4702
refl 421
law 12520
subst 12431 17 1 12519 12521
subst 12395 112 5 12430 12522
subst 5964 59 421 12523 2917
intro 12524
mp 2245 2917 2917
intro 12526
intro 12527
mp 2247 2917 12528
intro 12529
dne 12530
mp 2245 12525 12531
intro 12532
mp 2244 2917 2917
intro 12534
intro 12535
mp 2247 2917 12536
intro 12537
dne 12538
mp 2244 12533 12539
intro 12540
mp 2248 2917 2917
intro 12542
intro 12543
mp 2250 2917 12544
intro 12545
dne 12546
mp 2248 12541 12547
intro 12548
mp 1194 2917 2917
intro 12550
intro 12551
mp 2250 2917 12552
intro 12553
dne 12554
mp 1194 12549 12555
intro 12556
mp 2251 12557 2917
mp 7523 2917 12558
intro 12559
gen 12560
mp 2253 2917 12561
intro 12562
dne 12563
mp 7488 2917 12564
intro 12565
gen 12566
mp 2256 2917 12567
intro 12568
dne 12569
intro 12570
intro 12571
intro 12572
gen 12573
gen 12574
gen 12575
gen 12576
gen 12577
mp 2265 12394 12578
intro 12579
imp 360 352
spec 206 5 2917
spec 12581 1 12582
mp 200 12583 2917
imp 1870 444
imp 132 191
imp 12586 89
imp 12585 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
spec 12590 1 2917
intro 2917
mp 2210 2917 12594
mp 117 2917 2917
intro 12596
dne 12597
intro 12598
mp 2211 12595 12599
intro 12600
mp 2214 12593 12601
intro 12602
mp 12592 2917 12603
intro 12604
gen 12605
mp 203 12584 12606
intro 12607
dne 12608
mp 2217 2917 12609
intro 12610
= 4755 5
imp 204 12612
imp 108 990
imp 12614 89
imp 12613 12615
imp 12616 89
spec 2215 0 2917
= 4757 1
spec 214 1 2917
spec 213 5 12620
mp 204 12621 2917
mp 108 12622 2917
subst 12619 1 5 12623 4761
intro 12624
mp 12613 2917 12625
refl 0
law 12627
intro 12628
mp 12614 12626 12629
intro 12630
mp 12617 12618 12631
intro 12632
mp 2217 2917 12633
intro 12634
mp 200 12611 12635
intro 12636
dne 12637
gen 12638
gen 12639
mp 2219 12580 12640
intro 12641
spec 988 1 2917
imp 2802 2193
imp 12644 89
imp 12645 89
imp 1065 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 1969 89
all 12658
= 1002 17
imp 12660 89
all 12661
imp 12662 89
imp 12663 191
= 25 267
imp 12665 89
all 12666
imp 12667 89
= 1133 762
imp 1603 1835
imp 12670 89
imp 12671 89
imp 12669 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12668 12686
imp 12687 89
imp 12664 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
spec 2141 17 2917
spec 12693 5 12694
imp 2513 89
all 12696
imp 12697 89
= 421 59
imp 12699 89
imp 2802 12700
imp 12701 89
imp 12702 89
imp 1065 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
spec 12696 59 2917
= 1002 1074
imp 12713 89
all 12714
imp 12715 89
+ 1079 267
= 17 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12716 12722
imp 12723 89
imp 12724 89
imp 1072 12725
imp 12726 89
imp 12727 89
imp 247 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
= 69 70
imp 12737 89
imp 2191 12738
imp 12739 89
imp 12740 89
imp 12736 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
spec 12709 5 2917
= 59 59
imp 12748 89
imp 1969 12749
imp 12750 89
imp 12751 89
imp 1537 12752
imp 12753 89
spec 12744 1 2917
mp 1537 2917 2917
mp 1969 2917 2917
mp 12748 12757 9986
intro 12758
mp 12751 12756 12759
intro 12760
mp 12754 12755 12761
intro 12762
mp 12746 12747 12763
intro 12764
mp 12711 12712 12765
intro 12766
mp 12698 2917 12767
intro 12768
gen 12769
mp 12659 12695 12770
intro 12771
dne 12772
mp 12657 2917 12773
intro 12774
gen 12775
mp 987 12643 12776
intro 12777
dne 12778
gen 12779
gen 12780
mp 2209 12642 12781
intro 12782
+ 6758 1
= 12784 17
imp 12785 89
all 12786
imp 12787 89
imp 12788 191
= 25 371
imp 12790 89
all 12791
imp 12792 89
= 1133 861
= 1002 2023
imp 12795 89
all 12796
imp 12797 89
+ 2028 267
= 17 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 89
imp 2020 12807
imp 12808 89
imp 12809 89
imp 247 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 1835
imp 12819 89
imp 12820 89
imp 12794 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12793 12835
imp 12836 89
imp 12789 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
all 12842
imp 2141 12843
all 12844
imp 313 191
= 25 0
imp 12847 89
all 12848
imp 12849 89
= 1133 0
= 1002 234
imp 12852 89
all 12853
imp 12854 89
+ 239 267
= 17 12856
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 12855 12861
imp 12862 89
imp 12863 89
imp 927 12864
imp 12865 89
imp 12866 89
imp 247 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 1835
imp 12876 89
imp 12877 89
imp 12851 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12850 12892
imp 12893 89
imp 12846 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
all 12899
ind 2141
imp 317 990
imp 216 89
all 12903
imp 12904 89
= 992 0
imp 12875 1108
imp 12907 89
imp 12908 89
imp 12906 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12905 12923
imp 12924 89
imp 12902 12925
imp 12926 89
spec 12897 0 2917
imp 317 12927
spec 1131 0 2917
spec 12929 1 12930
imp 9961 317
imp 97 12932
spec 210 0 2917
spec 12933 1 12934
spec 97 1 2917
mp 97 12935 12936
subst 191 0 1 2917 12628
mp 191 2917 12938
intro 12939
mp 9961 12937 12940
mp 317 12931 12941
mp 12927 12928 12942
intro 12943
mp 12899 2917 12944
intro 12945
imp 317 1331
imp 12875 1980
imp 12948 89
imp 12949 89
imp 12906 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12905 12964
imp 12965 89
imp 12947 12966
imp 12967 89
spec 12897 51 2917
subst 4681 1 0 2917 4702
spec 1412 0 2917
subst 12968 0 1 12970 12971
mp 12968 12969 12972
intro 12973
mp 12899 2917 12974
intro 12975
mp 192 12946 12976
intro 12977
dne 12978
gen 12979
mp 12900 12901 12980
spec 198 1 2917
mp 192 12982 2917
= 2073 112
imp 12984 89
all 12985
imp 12986 89
imp 12987 191
= 113 633
imp 12989 89
all 12990
imp 12991 89
= 1871 1038
imp 2107 1948
imp 12994 89
imp 12995 89
imp 12993 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 12992 13010
imp 13011 89
imp 12988 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 6813 191
= 25 127
imp 13019 89
all 13020
imp 13021 89
= 1133 591
imp 1896 1835
imp 13024 89
imp 13025 89
imp 13023 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 13022 13040
imp 13041 89
imp 13018 13042
imp 13043 89
imp 13044 89
all 13045
spec 12693 1 2917
= 1744 127
imp 13048 89
all 13049
imp 13050 89
imp 13051 191
= 128 635
imp 13053 89
all 13054
imp 13055 89
= 1567 1003
imp 1785 2170
imp 13058 89
imp 13059 89
imp 13057 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13056 13074
imp 13075 89
imp 13052 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
= 1002 371
imp 13082 89
all 13083
imp 13084 89
imp 13085 191
= 737 267
imp 13087 89
all 13088
imp 13089 89
= 2012 762
imp 1603 2051
imp 13092 89
imp 13093 89
imp 13091 13094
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
imp 13105 89
all 13106
imp 13107 89
imp 13090 13108
imp 13109 89
imp 13086 13110
imp 13111 89
imp 13112 89
all 13113
imp 12251 89
all 13115
imp 13116 89
spec 13117 6 2917
= 9281 267
imp 13119 89
all 13120
imp 13121 89
imp 13122 191
= 2355 861
imp 13124 89
all 13125
imp 13126 89
= 2729 1143
imp 9326 2781
imp 13129 89
imp 13130 89
imp 13128 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13127 13145
imp 13146 89
imp 13123 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13051 216
imp 1638 1792
imp 13154 89
imp 13155 89
imp 1785 13156
imp 13157 89
imp 13158 89
imp 13057 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13056 13173
imp 13174 89
imp 13153 13175
imp 13176 89
spec 13150 8 2917
= 9281 5
imp 13179 89
all 13180
imp 13181 89
imp 13182 9223
= 8 861
imp 13184 89
all 13185
imp 13186 89
= 992 1143
imp 1065 9231
imp 13189 89
imp 13190 89
imp 9326 13191
imp 13192 89
imp 13193 89
imp 13188 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13187 13208
imp 13209 89
imp 13183 13210
imp 13211 89
subst 4912 112 168 2917 5094
= 1002 112
imp 13214 89
all 13215
imp 13216 89
imp 13217 1561
= 113 267
imp 13219 89
all 13220
imp 13221 89
= 1871 762
imp 1603 1923
imp 13224 89
imp 13225 89
imp 13223 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13222 13240
imp 13241 89
imp 13218 13242
imp 13243 89
imp 7425 2297
imp 2754 2307
imp 13246 89
imp 13247 89
imp 7431 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 7430 13262
imp 13263 89
imp 13245 13264
imp 13265 89
= 2719 633
imp 13267 89
all 13268
imp 13269 89
imp 13270 191
= 634 584
imp 13272 89
all 13273
imp 13274 89
= 1678 795
imp 2754 1721
imp 13277 89
imp 13278 89
imp 13276 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13275 13293
imp 13294 89
imp 13271 13295
imp 13296 89
= 9281 633
imp 13298 89
all 13299
imp 13300 89
imp 13301 12847
= 634 861
imp 13303 89
all 13304
imp 13305 89
= 1678 1143
* 59 5275
= 13308 17
imp 13309 89
imp 1099 13310
imp 13311 89
imp 13312 89
imp 1714 13313
imp 13314 89
imp 13315 89
imp 9326 13316
imp 13317 89
imp 13318 89
imp 13307 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13306 13333
imp 13334 89
imp 13302 13335
imp 13336 89
imp 13297 13337
imp 13266 13338
= 1197 267
imp 13340 89
all 13341
imp 13342 89
imp 13343 1561
= 2355 591
imp 13345 89
all 13346
imp 13347 89
= 2729 994
imp 2778 1644
imp 13350 89
imp 13351 89
imp 1247 13352
imp 13353 89
imp 13354 89
imp 13349 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13348 13369
imp 13370 89
imp 13344 13371
imp 13372 89
= 1197 635
imp 13374 89
all 13375
imp 13376 89
imp 13377 191
= 1002 591
imp 13379 89
all 13380
imp 13381 89
= 5745 994
imp 1247 5773
imp 13384 89
imp 13385 89
imp 13383 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13382 13400
imp 13401 89
imp 13378 13402
imp 13403 89
= 9377 635
imp 13405 89
all 13406
imp 13407 89
imp 13408 216
= 1002 1038
imp 13410 89
all 13411
imp 13412 89
= 5745 1611
imp 5770 1792
imp 13415 89
imp 13416 89
imp 9412 13417
imp 13418 89
imp 13419 89
imp 13414 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13413 13434
imp 13435 89
imp 13409 13436
imp 13437 89
imp 13404 13438
imp 13373 13439
all 13440
spec 9705 17 9706
spec 13441 5 13442
spec 13339 1 13443
mp 13244 13444 2917
mp 13112 13445 2917
subst 13212 168 112 13213 13446
mp 13177 13178 13447
intro 13448
mp 13152 2917 13449
intro 13450
gen 13451
mp 13114 13118 13452
intro 13453
dne 13454
mp 13081 2917 13455
intro 13456
gen 13457
mp 13046 13047 13458
intro 13459
dne 13460
mp 13017 2917 13461
intro 13462
gen 13463
mp 196 12983 13464
intro 13465
dne 13466
mp 12842 2917 13467
intro 13468
+ 271 1
= 13470 5
imp 13471 89
all 13472
imp 13473 89
imp 13474 1331
= 8 168
imp 13476 89
all 13477
imp 13478 89
= 992 635
imp 4927 924
all 13481
all 13482
= 1002 4933
imp 13484 89
all 13485
imp 13486 89
+ 4938 267
= 17 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 13487 13493
imp 13494 89
imp 13495 89
imp 13483 13496
imp 13497 89
imp 13498 89
imp 247 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 1980
imp 13508 89
imp 13509 89
imp 13480 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13479 13524
imp 13525 89
imp 13475 13526
imp 13527 89
spec 12840 51 2917
= 12784 5
imp 13530 89
all 13531
imp 13532 89
imp 13533 1331
= 8 371
imp 13535 89
all 13536
imp 13537 89
= 992 861
imp 12818 1980
imp 13540 89
imp 13541 89
imp 13539 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13538 13556
imp 13557 89
imp 13534 13558
imp 13559 89
spec 1412 6 2917
subst 13560 0 1 12970 13561
mp 13528 13529 13562
intro 13563
mp 12842 2917 13564
intro 13565
mp 192 13469 13566
intro 13567
dne 13568
gen 13569
intro 13570
gen 13571
mp 12845 12981 13572
mp 2142 12783 13573
intro 13574
imp 6515 89
= 17 112
imp 13577 89
imp 7147 89
imp 13579 6817
imp 707 13580
spec 210 17 2917
spec 13581 112 13582
mp 1870 13583 9928
subst 6517 17 112 2917 6525
mp 6515 2917 13585
intro 13586
mp 13578 13584 13587
+ 633 5
= 13589 267
imp 13590 9593
+ 635 17
= 13592 584
imp 13593 9651
all 13594
= 5316 591
= 9497 1038
imp 13597 89
all 13598
imp 13599 89
imp 13600 216
= 1197 1003
imp 13602 89
all 13603
imp 13604 89
= 8018 1576
imp 8054 1792
imp 13607 89
imp 13608 89
imp 9527 13609
imp 13610 89
imp 13611 89
imp 13606 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13605 13626
imp 13627 89
imp 13601 13628
imp 13629 89
imp 8078 13630
imp 7639 13631
imp 13596 13632
all 13633
all 13634
= 1555 762
imp 3034 1561
imp 3076 1647
imp 13638 89
imp 13639 89
imp 3040 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 3039 13654
imp 13655 89
imp 13637 13656
imp 13657 89
= 3030 633
imp 13659 89
all 13660
imp 13661 89
imp 13662 191
= 634 795
imp 13664 89
all 13665
imp 13666 89
= 1678 1256
imp 3076 1721
imp 13669 89
imp 13670 89
imp 13668 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13667 13685
imp 13686 89
imp 13663 13687
imp 13688 89
= 10515 633
imp 13690 89
all 13691
imp 13692 89
imp 13693 216
= 634 1143
imp 13695 89
all 13696
imp 13697 89
= 1678 1257
imp 10550 1795
imp 13700 89
imp 13701 89
imp 13699 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13698 13716
imp 13717 89
imp 13694 13718
imp 13719 89
imp 13689 13720
imp 13658 13721
imp 13636 13722
all 13723
all 13724
all 13725
spec 1823 127 2917
spec 13726 112 13727
spec 13635 1 13728
spec 13595 17 13729
spec 13591 5 13730
mp 2008 13731 2917
mp 2328 13732 2917
mp 2353 13733 2917
mp 9255 2917 13734
intro 13735
gen 13736
mp 2010 13588 13737
intro 13738
dne 13739
mp 2131 2917 13740
intro 13741
= 1 18
= 13 51
= 737 112
imp 13745 89
all 13746
imp 13747 89
imp 13748 1331
= 1871 584
imp 1920 1388
imp 13751 89
imp 13752 89
imp 1170 13753
imp 13754 89
imp 13755 89
imp 13750 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 4402 13770
imp 13771 89
imp 13749 13772
imp 13773 89
imp 13748 1561
imp 1170 1923
imp 13776 89
imp 13777 89
imp 13750 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 4402 13792
imp 13793 89
imp 13775 13794
imp 13795 89
= 634 127
imp 13797 89
all 13798
imp 13799 89
imp 13800 2297
= 128 127
imp 13802 89
all 13803
imp 13804 89
= 1567 591
imp 1896 2307
imp 13807 89
imp 13808 89
imp 13806 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13805 13823
imp 13824 89
imp 13801 13825
imp 13826 89
imp 13800 191
imp 1896 2170
imp 13829 89
imp 13830 89
imp 13806 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13805 13845
imp 13846 89
imp 13828 13847
imp 13848 89
imp 13849 5859
imp 13827 13850
= 1002 267
imp 13852 89
all 13853
imp 13854 89
imp 13855 1561
= 2355 267
imp 13857 89
all 13858
imp 13859 89
= 2729 762
imp 1603 13352
imp 13862 89
imp 13863 89
imp 13861 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13860 13878
imp 13879 89
imp 13856 13880
imp 13881 89
imp 13855 191
imp 1603 2781
imp 13884 89
imp 13885 89
imp 13861 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13860 13900
imp 13901 89
imp 13883 13902
imp 13903 89
imp 13904 104
imp 13882 13905
all 13906
= 2719 112
imp 13908 89
all 13909
imp 13910 89
imp 13911 1561
= 113 584
imp 13913 89
all 13914
imp 13915 89
= 1871 795
imp 2754 1923
imp 13918 89
imp 13919 89
imp 13917 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13916 13934
imp 13935 89
imp 13912 13936
imp 13937 89
imp 13911 191
imp 2754 1948
imp 13940 89
imp 13941 89
imp 13917 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13916 13956
imp 13957 89
imp 13939 13958
imp 13959 89
imp 13960 104
imp 13938 13961
all 13962
all 13963
spec 1974 17 2917
spec 13964 17 13965
spec 13907 5 13966
spec 13851 51 13967
= 7 127
imp 13969 89
all 13970
imp 13971 89
imp 13972 2297
= 1567 127
imp 1358 2307
imp 13975 89
imp 13976 89
imp 13974 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 707 13991
imp 13992 89
imp 13973 13993
imp 13994 89
subst 13995 112 17 2917 2917
mp 13796 13968 13996
spec 2001 17 2917
mp 13774 13997 13998
subst 5208 5 51 13999 5216
= 304 51
imp 1742 191
imp 1672 14002
spec 12254 168 12255
spec 14003 1 14004
= 7 633
imp 14006 89
all 14007
imp 14008 89
subst 4912 112 17 2917 5094
spec 92 168 2917
subst 14009 17 112 14010 14011
mp 2006 14005 14012
mp 2072 14013 2917
subst 4681 1 0 14014 4702
add0 51
law 14016
subst 14001 0 1 14015 14017
subst 13744 51 5 14000 14018
refl 8
law 14020
subst 13743 8 51 14019 14021
imp 14009 1331
= 1678 127
imp 1714 1388
imp 14025 89
imp 14026 89
imp 1358 14027
imp 14028 89
imp 14029 89
imp 14024 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
all 14042
imp 14043 89
imp 6817 14044
imp 14045 89
imp 14023 14046
imp 14047 89
= 371 193
refl 168
law 14050
subst 14049 17 112 14010 14051
spec 2001 168 2917
subst 14048 168 371 14052 14053
subst 12285 51 8 14022 14054
mp 2131 2917 14055
intro 14056
mp 13576 13742 14057
intro 14058
dne 14059
mp 2131 2917 14060
intro 14061
= 13 0
= 2 0
= 113 371
imp 14065 89
all 14066
imp 14067 89
imp 707 9919
imp 1560 14069
imp 108 3170
imp 12224 14071
all 14072
spec 125 371 2917
spec 14073 17 14074
spec 14070 168 14075
mp 1865 14076 2917
spec 102 17 2917
mp 14068 14077 14078
mp 2006 14005 14079
mp 2072 14080 2917
subst 4681 1 0 14081 4702
add0 0
law 14083
subst 14064 0 1 14082 14084
subst 14063 0 5 12260 14085
subst 13743 8 0 14086 14021
= 1744 5
imp 14088 89
all 14089
imp 14090 89
imp 14091 990
= 8 635
imp 14093 89
all 14094
imp 14095 89
= 992 1003
imp 1785 1108
imp 14098 89
imp 14099 89
imp 14097 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14096 14114
imp 14115 89
imp 14092 14116
imp 14117 89
imp 14091 14118
spec 1131 371 2917
spec 14119 168 14120
mp 2077 14121 12332
subst 12285 0 8 14087 14122
mp 2131 2917 14123
intro 14124
mp 9915 14062 14125
intro 14126
dne 14127
intro 14128
intro 14129
gen 14130
gen 14131
gen 14132
gen 14133
mp 2137 13575 14134
intro 14135
= 169 17
imp 14137 89
all 14138
imp 14139 89
imp 14140 1331
= 1133 267
imp 1194 1388
imp 14143 89
imp 14144 89
imp 1030 14145
imp 14146 89
imp 14147 89
imp 14142 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 4392 14162
imp 14163 89
imp 14141 14164
imp 14165 89
* 52 51
= 14167 1
= 4757 5
= 12349 17
= 1383 5
imp 14171 13774
imp 1441 14172
imp 1537 14173
imp 1537 14174
imp 14170 14175
= 5624 112
imp 13800 1331
imp 1638 1388
imp 14179 89
imp 14180 89
imp 1896 14181
imp 14182 89
imp 14183 89
imp 13806 14184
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
imp 13805 14198
imp 14199 89
imp 14178 14200
imp 14201 89
imp 1384 14202
imp 1441 14203
imp 2166 14204
imp 12736 14205
imp 14177 14206
all 14207
= 5626 127
imp 13855 1331
imp 2778 1388
imp 14211 89
imp 14212 89
imp 1603 14213
imp 14214 89
imp 14215 89
imp 13861 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 13860 14230
imp 14231 89
imp 14210 14232
imp 14233 89
imp 1384 14234
imp 1441 14235
imp 1065 14236
imp 1358 14237
imp 14209 14238
all 14239
all 14240
= 2719 584
imp 14242 89
all 14243
imp 14244 89
imp 14245 1331
= 1204 584
imp 14247 89
all 14248
imp 14249 89
= 1209 795
imp 1284 1388
imp 14252 89
imp 14253 89
imp 2754 14254
imp 14255 89
imp 14256 89
imp 14251 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14250 14271
imp 14272 89
imp 14246 14273
imp 14274 89
imp 1384 14275
imp 1099 14276
imp 1194 14277
imp 1030 14278
imp 14142 14279
all 14280
all 14281
all 14282
= 1197 591
imp 14284 89
all 14285
imp 14286 89
imp 14287 1202
= 2926 591
imp 14289 89
all 14290
imp 14291 89
= 2931 994
imp 2992 1290
imp 14294 89
imp 14295 89
imp 1247 14296
imp 14297 89
imp 14298 89
imp 14293 14299
imp 14300 89
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14292 14313
imp 14314 89
imp 14288 14315
imp 14316 89
imp 1196 14317
imp 1099 14318
imp 1920 14319
imp 1170 14320
imp 13750 14321
all 14322
all 14323
all 14324
all 14325
imp 7383 1202
imp 2968 1293
imp 14328 89
imp 14329 89
imp 7389 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 7388 14344
imp 14345 89
imp 14327 14346
imp 14347 89
imp 1196 14348
imp 1099 14349
imp 1194 14350
imp 1896 14351
imp 13023 14352
all 14353
all 14354
all 14355
all 14356
all 14357
spec 1325 5 2917
spec 14358 5 14359
spec 14326 51 14360
spec 14283 0 14361
spec 14241 1 14362
spec 14208 1 14363
spec 14176 51 14364
add0 5
law 14366
mp 14169 14365 14367
mp 952 14368 2917
mp 952 14369 2917
mp 938 14370 2917
* 8611 51
= 14372 1
= 14372 52
refl 14167
law 14375
subst 14374 52 1 8615 14376
subst 14373 52 1 8615 14377
mp 14168 14371 14378
mp 14166 2917 14379
intro 14380
gen 14381
mp 987 12643 14382
intro 14383
dne 14384
gen 14385
mp 2002 14136 14386
intro 14387
= 127 112
= 267 127
= 584 267
* 584 193
* 267 193
= 14392 14393
* 591 193
= 14395 14392
= 591 584
imp 14396 14397
* 762 193
= 14399 221
= 762 5
imp 14400 14401
all 14402
spec 229 584 2917
spec 14403 267 14404
spec 14398 1 14405
= 4916 8648
* 591 421
= 14408 1
* 267 69
* 69 267
* 421 584
= 14412 1
* 584 421
= 1 14414
= 14414 1
= 14414 8648
refl 14410
law 14418
subst 14417 69 3145 7928 14419
subst 14416 10046 10032 10211 14420
subst 14415 14410 10032 14421 14419
= 14412 6424
refl 14411
law 14424
subst 14423 69 3145 7928 14425
subst 14413 10299 10032 10344 14426
subst 14413 10032 14410 14422 14427
= 1 14412
imp 3197 10520
imp 3228 10556
imp 14431 89
imp 14432 89
imp 3076 14433
imp 14434 89
imp 14435 89
imp 3204 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 3202 14450
imp 14451 89
imp 14430 14452
imp 14453 89
imp 3558 10586
imp 3590 10622
imp 14456 89
imp 14457 89
imp 3469 14458
imp 14459 89
imp 14460 89
imp 3566 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 3564 14475
imp 14476 89
imp 14455 14477
imp 14478 89
* 326 584
= 14480 127
imp 9940 14481
imp 11337 14482
imp 11530 14483
imp 11506 14484
imp 14479 14485
imp 3766 10689
imp 3798 10736
imp 14488 89
imp 14489 89
imp 3678 14490
imp 14491 89
imp 14492 89
imp 3774 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 3772 14507
imp 14508 89
imp 14487 14509
imp 14510 89
= 8185 267
imp 10800 14512
imp 1284 14513
imp 11588 14514
imp 11564 14515
imp 14511 14516
all 14517
imp 4007 10813
imp 4039 10885
imp 14520 89
imp 14521 89
imp 3921 14522
imp 14523 89
imp 14524 89
imp 4015 14525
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
imp 4013 14539
imp 14540 89
imp 14519 14541
imp 14542 89
imp 2992 10912
imp 2968 14544
imp 11622 14545
imp 14543 14546
all 14547
all 14548
imp 7709 10924
imp 7741 10997
imp 14551 89
imp 14552 89
imp 4126 14553
imp 14554 89
imp 14555 89
imp 7717 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 7715 14570
imp 14571 89
imp 14550 14572
imp 14573 89
imp 3228 11022
imp 3076 14575
imp 3204 14576
imp 14574 14577
all 14578
all 14579
all 14580
spec 11737 267 11814
spec 14581 127 14582
spec 14549 112 14583
spec 14518 17 14584
spec 14486 5 14585
mp 14454 14586 2917
mp 11455 14587 2917
mp 11337 14588 2917
mp 1896 14589 2917
mp 1065 14590 2917
subst 14429 14411 112 14591 14425
subst 4913 14411 14410 14428 14592
subst 11948 112 14410 14593 11824
= 1 10021
subst 14595 10018 11829 11955 11953
= 14408 4916
* 584 69
refl 14598
law 14599
subst 14597 69 3145 7928 14600
subst 14409 11992 11829 12124 14601
subst 14409 11829 10018 14596 14602
subst 14409 10018 14410 14594 14603
subst 14407 69 193 2917 14604
mp 14394 14406 14605
mp 14391 2917 14606
intro 14607
gen 14608
mp 9955 9990 14609
intro 14610
dne 14611
mp 14390 2917 14612
intro 14613
gen 14614
mp 9948 9949 14615
intro 14616
dne 14617
mp 14389 2917 14618
intro 14619
gen 14620
mp 9942 9943 14621
intro 14622
dne 14623
mp 6515 2917 14624
intro 14625
gen 14626
mp 9942 9943 14627
intro 14628
dne 14629
mp 37 2917 14630
intro 14631
gen 14632
mp 1869 9928 14633
intro 14634
dne 14635
mp 104 2917 14636
intro 14637
spec 12220 1 12256
mp 1865 14639 2917
mp 1969 14640 2917
subst 4681 1 0 14641 4702
subst 5859 0 1 14642 12259
mp 104 2917 14643
intro 14644
mp 9915 14638 14645
intro 14646
dne 14647
intro 14648
intro 14649
gen 14650
gen 14651
gen 14652
gen 14653
mp 1975 14388 14654
intro 14655
mp 1832 2917 2917
intro 14657
intro 14658
mp 1855 2917 14659
intro 14660
dne 14661
mp 1831 14662 2917
intro 14663
intro 14664
gen 14665
gen 14666
gen 14667
mp 1861 14656 14668
intro 14669
imp 1468 317
all 14671
imp 1826 14672
all 14673
imp 1441 317
all 14675
ind 1826
spec 1443 1 2917
mp 1441 14678 2917
subst 4681 1 51 14679 4702
spec 308 0 2917
subst 317 51 1 14680 14681
intro 14682
gen 14683
mp 14676 14677 14684
imp 2680 924
all 14686
all 14687
imp 14688 2699
imp 14689 89
imp 14690 89
imp 247 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
= 5 376
imp 14700 89
imp 1099 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 14699 14706
spec 1512 5 2917
spec 14707 1 14708
mp 1468 14709 2917
subst 5208 5 1503 2917 5216
= 304 371
imp 14712 89
all 14713
imp 14714 89
= 304 633
imp 14716 89
all 14717
imp 14718 89
= 304 640
imp 14720 89
all 14721
imp 14722 89
imp 317 14723
imp 14719 14724
spec 324 168 2917
spec 14725 1 14726
spec 308 17 2917
mp 14715 14727 14728
imp 1099 317
spec 14730 1 2917
mp 1502 14731 2917
mp 317 14729 14732
subst 317 1503 5 14711 14733
intro 14734
mp 1504 2917 2917
intro 14736
intro 14737
mp 1506 2917 14738
intro 14739
dne 14740
mp 1504 14735 14741
intro 14742
mp 1502 2917 2917
intro 14744
intro 14745
mp 1506 2917 14746
intro 14747
dne 14748
mp 1502 14743 14749
intro 14750
mp 1507 14751 2917
mp 313 2917 14752
intro 14753
gen 14754
mp 1509 14710 14755
intro 14756
dne 14757
intro 14758
gen 14759
intro 14760
gen 14761
mp 14674 14685 14762
mp 1827 14670 14763
intro 14764
imp 9285 9223
imp 5770 9231
imp 14767 89
imp 14768 89
imp 9326 14769
imp 14770 89
imp 14771 89
imp 9291 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 9290 14786
imp 14787 89
imp 14766 14788
imp 14789 89
= 9031 0
imp 9381 14791
+ 591 584
* 59 14793
= 14794 17
imp 14795 89
imp 1099 14796
imp 14797 89
imp 14798 89
imp 9436 14799
imp 14800 89
imp 14801 89
imp 9412 14802
imp 14803 89
imp 14804 89
imp 9388 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 9386 14819
imp 14820 89
imp 14792 14821
imp 14822 89
imp 13600 12906
+ 762 591
* 59 14825
= 14826 17
imp 14827 89
imp 1099 14828
imp 14829 89
imp 14830 89
imp 8054 14831
imp 14832 89
imp 14833 89
imp 9527 14834
imp 14835 89
imp 14836 89
imp 13606 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
imp 13605 14851
imp 14852 89
imp 14824 14853
imp 14854 89
* 635 1
* 1073 14856
* 14857 992
= 14858 5675
s 10024
+ 14860 1
= 14861 4933
imp 14862 89
all 14863
imp 14864 89
+ 4938 10024
= 17 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 14865 14871
imp 14872 89
imp 14873 89
imp 13483 14874
imp 14875 89
imp 14876 89
imp 247 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
s 10025
+ 14886 1
= 14887 2023
imp 14888 89
all 14889
imp 14890 89
+ 2028 10025
= 17 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14891 14897
imp 14898 89
imp 14899 89
imp 2020 14900
imp 14901 89
imp 14902 89
imp 247 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
+ 861 635
= 14912 1038
+ 1038 861
= 14914 1003
imp 2020 4998
imp 14916 89
imp 14917 89
imp 247 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
* 5675 1
* 14927 1786
= 14928 10024
= 1786 0
imp 10519 14930
+ 795 762
* 59 14932
= 14933 17
imp 14934 89
imp 1099 14935
imp 14936 89
imp 14937 89
imp 8149 14938
imp 14939 89
imp 14940 89
imp 10550 14941
imp 14942 89
imp 14943 89
imp 10526 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 10525 14958
imp 14959 89
imp 14931 14960
imp 14961 89
imp 14929 14962
imp 14926 14963
imp 10485 14964
imp 10512 14965
imp 14915 14966
+ 1003 1038
= 14968 1143
imp 1686 5040
imp 14970 89
imp 14971 89
imp 247 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
= 9226 10025
= 9225 0
imp 10585 14982
+ 994 795
* 59 14984
= 14985 17
imp 14986 89
imp 1099 14987
imp 14988 89
imp 14989 89
imp 8260 14990
imp 14991 89
imp 14992 89
imp 10616 14993
imp 14994 89
imp 14995 89
imp 10592 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 10591 15010
imp 15011 89
imp 14983 15012
imp 15013 89
imp 14981 15014
imp 14980 15015
imp 5770 15016
imp 10675 15017
imp 14969 15018
all 15019
+ 1143 1003
= 15021 1611
= 737 1760
imp 15023 89
all 15024
imp 15025 89
+ 1765 112
= 17 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15026 15032
imp 15033 89
imp 15034 89
imp 1757 15035
imp 15036 89
imp 15037 89
imp 247 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
= 14793 0
imp 10688 15047
+ 1135 994
* 59 15049
= 15050 17
imp 15051 89
imp 1099 15052
imp 15053 89
imp 15054 89
imp 8366 15055
imp 15056 89
imp 15057 89
imp 10730 15058
imp 15059 89
imp 15060 89
imp 10695 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 10694 15075
imp 15076 89
imp 15048 15077
imp 15078 89
imp 14795 15079
imp 15046 15080
imp 9436 15081
imp 9412 15082
imp 15022 15083
all 15084
all 15085
= 14825 0
imp 10812 15087
+ 1256 1135
* 59 15089
= 15090 17
imp 15091 89
imp 1099 15092
imp 15093 89
imp 15094 89
imp 10879 15095
imp 15096 89
imp 15097 89
imp 10855 15098
imp 15099 89
imp 15100 89
imp 10820 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 10818 15115
imp 15116 89
imp 15088 15117
imp 15118 89
imp 14827 15119
imp 1099 15120
imp 8054 15121
imp 9527 15122
imp 13606 15123
all 15124
all 15125
all 15126
imp 10923 1202
imp 10991 1290
imp 15129 89
imp 15130 89
imp 10967 15131
imp 15132 89
imp 15133 89
imp 10931 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 10929 15148
imp 15149 89
imp 15128 15150
imp 15151 89
imp 1196 15152
imp 1099 15153
imp 8149 15154
imp 10550 15155
imp 10526 15156
all 15157
all 15158
all 15159
all 15160
= 1133 1220
= 11030 584
imp 15163 89
all 15164
imp 15165 89
imp 15166 1202
= 1204 2941
imp 15168 89
all 15169
imp 15170 89
= 1209 3651
imp 11077 1293
imp 15173 89
imp 15174 89
imp 15172 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15171 15189
imp 15190 89
imp 15167 15191
imp 15192 89
imp 1196 15193
imp 1099 15194
imp 1194 15195
imp 10616 15196
imp 15162 15197
all 15198
all 15199
all 15200
all 15201
all 15202
spec 1325 1038 2917
spec 15203 861 15204
spec 15161 992 15205
spec 15127 635 15206
spec 15086 5675 15207
spec 15020 1073 15208
spec 14967 14856 15209
= 14914 1
+ 861 267
s 15212
+ 1038 584
s 15214
= 15215 193
refl 15213
law 15217
subst 15216 15212 591 2917 15218
+ 267 584
+ 51 15220
+ 51 15221
= 1 15215
= 15215 1
+ 15221 51
+ 584 591
+ 51 15226
+ 15227 51
= 15228 1
+ 15220 51
+ 51 15230
+ 15226 51
+ 51 15232
= 15233 304
= 15232 1
+ 267 8513
+ 584 304
+ 51 1204
= 15237 15238
+ 591 8
+ 5 2926
= 15240 15241
all 15242
spec 34 267 2917
spec 15243 51 15244
spec 15239 584 15245
+ 267 2411
+ 584 7524
= 15248 1204
refl 15247
law 15250
subst 15249 2411 8513 8519 15251
+ 15226 1
+ 584 2926
= 15253 15254
+ 3752 1
= 15256 15240
all 15257
spec 23 267 2917
spec 15258 584 15259
spec 15255 51 15260
subst 15235 15247 15236 15252 15261
subst 15235 15236 15221 15246 15262
refl 15231
law 15264
subst 15234 15230 15221 15263 15265
+ 15227 1
+ 51 15253
= 15267 15268
spec 11300 15220 11301
spec 15269 51 15270
subst 15229 15231 15222 15266 15271
s 15221
= 1 15228
+ 15221 0
s 15275
+ 15227 0
s 15277
= 15278 193
add0 15221
law 15280
refl 15276
law 15282
subst 15279 15275 15221 15281 15283
addS 15221 0
law 15285
subst 15229 15276 15273 15284 15286
refl 15225
law 15288
subst 15274 15225 15273 15287 15289
= 15214 1
+ 8513 267
+ 8607 584
= 15293 1
+ 51 9225
+ 51 14793
= 15296 304
spec 8517 267 8518
refl 15295
law 15299
subst 15297 9225 15220 15298 15300
+ 8607 1
+ 51 2926
= 15302 15303
spec 11300 584 11301
spec 15304 267 15305
subst 15294 15295 15221 15301 15306
= 15214 4272
refl 15212
law 15309
subst 15308 861 8513 8535 15310
subst 15291 15292 15221 15307 15311
subst 15216 15212 15221 15312 15218
subst 15224 15273 15225 15290 15313
subst 15224 15225 15222 15272 15314
subst 15223 15213 15222 15315 15218
+ 8513 4270
+ 8607 8513
= 15318 1
+ 584 4270
+ 51 15320
+ 591 8513
+ 51 15322
= 15323 304
= 15322 1
+ 591 304
= 15326 15303
+ 762 8
+ 5 3131
= 15328 15329
all 15330
spec 34 584 2917
spec 15331 51 15332
spec 15327 267 15333
subst 15325 15295 15221 15301 15334
refl 15321
law 15336
subst 15324 15320 15221 15335 15337
spec 15304 4270 15305
subst 15319 15321 15222 15338 15339
+ 8513 635
+ 8607 861
= 15342 15302
refl 15341
law 15344
subst 15343 635 4270 4294 15345
+ 1 861
= 14914 15347
refl 14912
law 15349
subst 15348 861 8513 8535 15350
subst 15211 15341 15317 15346 15351
subst 15211 15317 15222 15340 15352
subst 15211 15222 15213 15316 15353
subst 15211 15213 1038 15219 15354
mp 14913 15210 15355
mp 10485 15356 11448
spec 8971 5 8972
mp 1920 15358 2917
mp 14911 15357 15359
* 1143 112
s 15361
+ 15362 1
= 15363 2023
imp 15364 89
all 15365
imp 15366 89
+ 2028 15361
= 17 15368
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 15367 15373
imp 15374 89
imp 15375 89
imp 2020 15376
imp 15377 89
imp 15378 89
imp 247 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 10800 15387
spec 984 267 2917
spec 15388 1 15389
mp 9940 15390 2917
mp 14885 15360 15391
* 5675 1073
* 15393 1786
= 15394 1
* 5 14856
* 15396 127
* 861 15397
* 1073 1
* 15399 112
* 635 15400
+ 15398 15401
* 17 1073
* 15403 267
* 1038 15404
* 10027 127
* 861 15406
+ 15405 15407
= 15408 1
+ 5665 6615
+ 7599 6978
= 15411 9034
= 1 762
= 1 15214
subst 15414 15212 591 2917 15310
refl 591
law 15416
subst 15413 591 15212 15415 15417
= 15411 1
+ 7612 4914
+ 17 15420
+ 17 15421
* 15213 17
* 15215 112
= 1 15424
= 15424 1
* 15222 17
+ 51 15227
* 15428 112
= 15429 1
* 15221 17
+ 5586 15431
* 15227 112
+ 7150 15433
= 15434 1
+ 17 15431
+ 112 15433
= 15437 113
= 15433 1
* 15220 17
+ 5586 15440
* 15226 112
+ 7150 15442
= 15443 1
+ 17 15440
+ 112 15442
= 15446 113
= 15442 1
+ 7968 4341
+ 10079 4305
= 15450 1
+ 7612 4341
+ 10054 4305
+ 10054 1
= 15453 15454
refl 15452
law 15456
subst 15455 4341 4914 4920 15457
= 15450 8698
refl 15449
law 15460
subst 15459 7968 7612 10085 15461
subst 15451 15452 15420 15458 15462
* 15226 1
+ 8648 4916
= 15464 15465
spec 10222 584 10223
spec 15466 17 15467
subst 15448 15449 15420 15463 15468
refl 15445
law 15470
subst 15447 15440 15420 15469 15471
+ 1 15442
= 15443 15473
refl 15441
law 15475
subst 15474 5586 17 8700 15476
subst 15444 15445 15421 15472 15477
* 15227 1
+ 55 15464
= 15479 15480
spec 5609 15220 5610
spec 15481 17 15482
subst 15439 15441 15421 15478 15483
refl 15436
law 15485
subst 15438 15431 15421 15484 15486
+ 1 15433
= 15434 15488
refl 15432
law 15490
subst 15489 5586 17 8700 15491
subst 15435 15436 15422 15487 15492
* 15428 1
+ 55 15479
= 15494 15495
spec 5609 15221 5610
spec 15496 17 15497
subst 15430 15432 15422 15493 15498
= 15424 2648
refl 15423
law 15501
subst 15500 15213 15222 15315 15502
subst 15426 15427 15422 15499 15503
subst 15425 15423 15422 15504 15502
+ 17 7612
+ 8634 15506
+ 112 10054
+ 8636 15508
= 15509 1
+ 4914 15506
+ 17 15511
+ 5010 15508
+ 112 15513
= 15514 113
= 15513 1
+ 4914 7612
+ 17 15517
+ 5010 10054
+ 112 15519
= 15520 113
+ 5010 1
+ 1 5010
= 15522 15523
spec 15 4914 2917
spec 15524 7612 15525
refl 15518
law 15527
subst 15521 15517 15420 15526 15528
+ 5010 113
+ 112 15522
= 15530 15531
* 127 762
+ 15533 8
+ 15533 1
+ 5 15535
= 15534 15536
all 15537
spec 34 4914 2917
spec 15538 17 15539
spec 15532 7612 15540
subst 15516 15518 15421 15529 15541
refl 15512
law 15543
subst 15515 15511 15421 15542 15544
+ 8636 1
= 15546 15531
+ 5309 1
= 15548 9118
all 15549
spec 23 17 2917
spec 15550 4914 15551
spec 15547 15506 15552
subst 15510 15512 15422 15545 15553
+ 8634 6615
+ 8636 6978
= 15556 15546
= 6978 1
* 4270 17
* 8513 112
= 15560 1
+ 5586 7968
+ 7150 10079
= 15563 1
+ 17 7968
+ 112 10079
= 15566 113
refl 15565
law 15568
subst 15567 7968 7612 10085 15569
+ 1 10079
= 15563 15571
refl 15562
law 15573
subst 15572 5586 17 8700 15574
subst 15564 15565 15506 15570 15575
* 8513 1
+ 55 8648
= 15577 15578
spec 5609 267 5610
spec 15579 17 15580
subst 15561 15562 15506 15576 15581
= 6978 2648
refl 6615
law 15584
subst 15583 635 4270 4294 15585
subst 15558 15559 15506 15582 15586
refl 15555
law 15588
subst 15557 6615 15506 15587 15589
+ 1 6978
= 15411 15591
refl 15410
law 15593
subst 15592 5665 8634 8715 15594
subst 15419 15555 15507 15590 15595
subst 15419 15507 15422 15554 15596
subst 15419 15422 15423 15505 15597
subst 15412 15212 591 15418 15598
* 1038 1
+ 15600 15407
= 15601 15411
= 1 15404
+ 584 635
= 15604 591
imp 2924 1202
imp 2968 14296
imp 15607 89
imp 15608 89
imp 2932 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 2930 15623
imp 15624 89
imp 15606 15625
imp 15626 89
+ 591 861
= 15628 762
* 70 267
= 15630 112
imp 14926 15631
imp 1896 15632
imp 11337 15633
imp 15629 15634
imp 14454 15635
+ 762 1038
= 15637 795
= 2299 127
imp 14980 15639
imp 2778 15640
imp 11530 15641
imp 15638 15642
imp 14479 15643
all 15644
+ 795 1003
= 15646 994
imp 15046 8186
imp 1284 15648
imp 1247 15649
imp 15647 15650
imp 14511 15651
all 15652
all 15653
imp 1099 1286
imp 2992 15655
imp 2968 15656
imp 2932 15657
imp 14543 15658
all 15659
all 15660
all 15661
imp 7709 1202
imp 7741 1290
imp 15664 89
imp 15665 89
imp 4126 15666
imp 15667 89
imp 15668 89
imp 7717 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 7715 15683
imp 15684 89
imp 15663 15685
imp 15686 89
imp 3228 1543
imp 3076 15688
imp 3204 15689
imp 15687 15690
all 15691
all 15692
all 15693
all 15694
imp 7786 1202
imp 7828 1293
imp 15697 89
imp 15698 89
imp 7792 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 7791 15713
imp 15714 89
imp 15696 15715
imp 15716 89
= 1133 1219
imp 3469 1544
imp 15718 15719
imp 15717 15720
all 15721
all 15722
all 15723
all 15724
all 15725
spec 1553 591 2917
spec 15726 584 15727
spec 15695 127 15728
spec 15662 635 15729
spec 15654 17 15730
spec 15645 5 15731
spec 15636 14856 15732
mp 15627 15733 2917
= 15628 1
subst 15414 15212 15221 15312 15310
= 15628 2926
refl 15604
law 15738
subst 15737 635 4270 4294 15739
subst 15735 15320 15221 15335 15740
subst 15735 15221 15212 15736 15741
subst 15735 15212 591 2917 15742
mp 15605 15734 15743
mp 1896 15744 2917
mp 1920 15745 2917
mp 14885 15746 15391
refl 15397
law 15748
subst 15603 15397 17 15747 15749
* 861 1
+ 7599 15751
= 15752 15411
= 1 15406
= 15212 591
imp 8012 8183
imp 8054 8190
imp 15757 89
imp 15758 89
imp 2968 15759
imp 15760 89
imp 15761 89
imp 8019 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 8017 15776
imp 15777 89
imp 15756 15778
imp 15779 89
imp 8107 1202
imp 8149 1290
imp 15782 89
imp 15783 89
imp 3076 15784
imp 15785 89
imp 15786 89
imp 8114 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 8112 15801
imp 15802 89
imp 15781 15803
imp 15804 89
= 15214 762
* 14927 127
= 15807 112
imp 10800 15808
imp 10485 15809
imp 11337 15810
imp 15806 15811
imp 15805 15812
imp 8218 10520
imp 8260 10556
imp 15815 89
imp 15816 89
imp 3469 15817
imp 15818 89
imp 15819 89
imp 8225 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 8223 15834
imp 15835 89
imp 15814 15836
imp 15837 89
+ 1003 591
= 15839 795
= 1639 127
imp 8943 15841
imp 5770 15842
imp 11530 15843
imp 15840 15844
imp 15838 15845
all 15846
imp 8324 10586
imp 8366 10622
imp 15849 89
imp 15850 89
imp 3678 15851
imp 15852 89
imp 15853 89
imp 8331 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 8329 15868
imp 15869 89
imp 15848 15870
imp 15871 89
+ 1143 762
= 15873 994
imp 11417 2300
imp 9436 15875
imp 1247 15876
imp 15874 15877
imp 15872 15878
all 15879
all 15880
= 3873 1576
imp 15882 89
all 15883
imp 15884 89
imp 15885 10689
= 3630 1256
imp 15887 89
all 15888
imp 15889 89
= 10819 1211
imp 10879 10736
imp 15892 89
imp 15893 89
imp 3921 15894
imp 15895 89
imp 15896 89
imp 15891 15897
imp 15898 89
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 15890 15911
imp 15912 89
imp 15886 15913
imp 15914 89
imp 1099 8186
imp 8054 15916
imp 2968 15917
imp 8019 15918
imp 15915 15919
all 15920
all 15921
all 15922
= 4080 1257
imp 15924 89
all 15925
imp 15926 89
imp 15927 1202
= 3873 1219
imp 15929 89
all 15930
imp 15931 89
= 10930 2933
imp 4126 15131
imp 15934 89
imp 15935 89
imp 15933 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15932 15950
imp 15951 89
imp 15928 15952
imp 15953 89
imp 8149 1543
imp 3076 15955
imp 8114 15956
imp 15954 15957
all 15958
all 15959
all 15960
all 15961
spec 15726 861 15727
spec 15962 112 15963
spec 15923 267 15964
spec 15881 17 15965
spec 15847 1073 15966
spec 15813 1 15967
mp 15780 15968 2917
mp 15755 15969 2917
mp 1896 15970 2917
mp 14911 15971 15359
mp 9940 15972 2917
refl 15400
law 15974
subst 15754 15400 17 15973 15975
subst 15753 17 15400 15976 15594
subst 15602 17 15397 15750 15977
subst 15409 15410 5675 15599 15978
* 1 2711
* 5 869
* 1 15981
* 267 584
* 112 15983
* 5 15984
* 1 15985
* 5 10054
* 1 15987
* 1 7607
* 127 267
* 5 15990
* 1 15991
* 127 15983
* 5 15993
* 1 15994
* 5 6085
* 1 15996
+ 15995 15997
+ 15992 15998
+ 15989 15999
+ 15988 16000
+ 15986 16001
+ 15982 16002
+ 15980 16003
= 1 15408
+ 15986 15988
+ 15982 16006
+ 15980 16007
+ 16000 16008
* 17 15983
* 5 16010
* 584 591
* 267 16012
* 17 16013
* 5 16014
+ 16015 10035
+ 16011 16016
+ 10032 16017
* 17 6085
* 5 16019
* 127 16012
* 17 16021
* 5 16022
* 127 591
* 17 16024
* 5 16025
+ 16023 16026
+ 16020 16027
+ 7909 16028
+ 16018 16029
= 16030 1
+ 15988 15999
+ 15986 16032
+ 15982 16033
+ 15980 16034
+ 15989 16035
+ 16026 16017
+ 16023 16037
+ 16020 16038
+ 7909 16039
+ 10032 16040
= 16041 1
+ 15989 16034
+ 15980 16043
+ 10032 16039
+ 7909 16045
+ 7909 1
= 16046 16047
= 16045 1
+ 15989 16033
+ 15982 16050
+ 10032 16038
+ 16020 16052
+ 16020 1
= 16053 16054
= 16052 1
+ 15989 16032
+ 15986 16057
+ 10032 16037
+ 16023 16059
+ 16023 1
= 16060 16061
+ 16026 1
+ 10032 16063
+ 10032 1
+ 16026 16065
= 16064 16066
+ 10055 8
+ 5 10057
= 16068 16069
all 16070
spec 34 15989 2917
spec 16071 15988 16072
spec 16067 15999 16073
refl 16058
law 16075
subst 16062 16057 16001 16074 16076
+ 10032 16061
+ 16023 16065
= 16078 16079
spec 16071 15986 16072
spec 16080 16032 16081
subst 16056 16058 16002 16077 16082
refl 16051
law 16084
subst 16055 16050 16002 16083 16085
+ 10032 16054
+ 16020 16065
= 16087 16088
spec 16071 15982 16072
spec 16089 16033 16090
subst 16049 16051 16003 16086 16091
refl 16044
law 16093
subst 16048 16043 16003 16092 16094
+ 10032 16047
+ 7909 16065
= 16096 16097
spec 16071 15980 16072
spec 16098 16034 16099
subst 16042 16044 16004 16095 16100
+ 15999 16008
+ 15989 16102
+ 16017 16029
+ 10032 16104
= 16105 16065
= 16104 1
+ 15988 15998
+ 15986 16108
+ 15982 16109
+ 15980 16110
+ 15992 16111
+ 16026 16016
+ 16023 16113
+ 16020 16114
+ 7909 16115
+ 16011 16116
= 16117 1
+ 15992 16110
+ 15980 16119
+ 16011 16115
+ 7909 16121
= 16122 16047
= 16121 1
+ 15992 16109
+ 15982 16125
+ 16011 16114
+ 16020 16127
= 16128 16054
= 16127 1
+ 15992 16108
+ 15986 16131
+ 16011 16113
+ 16023 16133
= 16134 16061
+ 16011 16063
+ 16011 1
+ 16026 16137
= 16136 16138
* 112 16012
* 17 16140
+ 16141 8
+ 16141 1
+ 5 16143
= 16142 16144
all 16145
spec 34 15992 2917
spec 16146 15988 16147
spec 16139 15998 16148
refl 16132
law 16150
subst 16135 16131 16032 16149 16151
+ 16011 16061
+ 16023 16137
= 16153 16154
spec 16146 15986 16147
spec 16155 16108 16156
subst 16130 16132 16033 16152 16157
refl 16126
law 16159
subst 16129 16125 16033 16158 16160
+ 16011 16054
+ 16020 16137
= 16162 16163
spec 16146 15982 16147
spec 16164 16109 16165
subst 16124 16126 16034 16161 16166
refl 16120
law 16168
subst 16123 16119 16034 16167 16169
+ 16011 16047
+ 7909 16137
= 16171 16172
spec 16146 15980 16147
spec 16173 16110 16174
subst 16118 16120 16035 16170 16175
+ 15998 16008
+ 15992 16177
+ 16016 16029
+ 16011 16179
= 16180 16137
= 16179 1
+ 15988 15997
+ 15986 16183
+ 15982 16184
+ 15980 16185
+ 15995 16186
+ 16026 10035
+ 16023 16188
+ 16020 16189
+ 7909 16190
+ 16015 16191
= 16192 1
+ 15995 16185
+ 15980 16194
+ 16015 16190
+ 7909 16196
= 16197 16047
= 16196 1
+ 15995 16184
+ 15982 16200
+ 16015 16189
+ 16020 16202
= 16203 16054
= 16202 1
+ 15995 16183
+ 15986 16206
+ 16015 16188
+ 16023 16208
= 16209 16061
+ 16015 16063
+ 16015 1
+ 16026 16212
= 16211 16213
* 591 762
* 584 16215
* 112 16216
* 17 16217
+ 16218 8
+ 16218 1
+ 5 16220
= 16219 16221
all 16222
spec 34 15995 2917
spec 16223 15988 16224
spec 16214 15997 16225
refl 16207
law 16227
subst 16210 16206 16108 16226 16228
+ 16015 16061
+ 16023 16212
= 16230 16231
spec 16223 15986 16224
spec 16232 16183 16233
subst 16205 16207 16109 16229 16234
refl 16201
law 16236
subst 16204 16200 16109 16235 16237
+ 16015 16054
+ 16020 16212
= 16239 16240
spec 16223 15982 16224
spec 16241 16184 16242
subst 16199 16201 16110 16238 16243
refl 16195
law 16245
subst 16198 16194 16110 16244 16246
+ 16015 16047
+ 7909 16212
= 16248 16249
spec 16223 15980 16224
spec 16250 16185 16251
subst 16193 16195 16111 16247 16252
+ 15997 16008
+ 15995 16254
+ 10035 16029
+ 16015 16256
= 16257 16212
= 16256 1
+ 15997 16007
+ 15980 16260
+ 10035 16028
+ 7909 16262
= 16263 16047
= 16262 1
+ 15997 16006
+ 15982 16266
+ 10035 16027
+ 16020 16268
= 16269 16054
= 16268 1
+ 15997 15988
+ 15986 16272
+ 10035 16026
+ 16023 16274
= 16275 16061
+ 10035 1
+ 1 10035
= 16277 16278
spec 15 15997 2917
spec 16279 15988 16280
refl 16273
law 16282
subst 16276 16272 16183 16281 16283
+ 10035 16061
+ 16023 16277
= 16285 16286
* 112 10042
* 17 16288
+ 16289 8
+ 16289 1
+ 5 16291
= 16290 16292
all 16293
spec 34 15997 2917
spec 16294 15986 16295
spec 16287 15988 16296
subst 16271 16273 16184 16284 16297
refl 16267
law 16299
subst 16270 16266 16184 16298 16300
+ 10035 16054
+ 16020 16277
= 16302 16303
spec 16294 15982 16295
spec 16304 16006 16305
subst 16265 16267 16185 16301 16306
refl 16261
law 16308
subst 16264 16260 16185 16307 16309
+ 10035 16047
+ 7909 16277
= 16311 16312
spec 16294 15980 16295
spec 16313 16007 16314
subst 16259 16261 16186 16310 16315
refl 16255
law 16317
subst 16258 16254 16186 16316 16318
+ 16016 1
+ 16015 16277
= 16320 16321
+ 16218 5
+ 16323 1
= 16324 16219
all 16325
spec 23 15995 2917
spec 16326 15997 16327
spec 16322 16008 16328
subst 16182 16255 16187 16319 16329
subst 16182 16187 16111 16253 16330
refl 16178
law 16332
subst 16181 16177 16111 16331 16333
+ 16017 1
+ 16011 16320
= 16335 16336
+ 16141 5
+ 16338 1
= 16339 16142
all 16340
spec 23 15992 2917
spec 16341 15998 16342
spec 16337 16008 16343
subst 16107 16178 16112 16334 16344
subst 16107 16112 16035 16176 16345
refl 16103
law 16347
subst 16106 16102 16035 16346 16348
+ 16018 1
+ 10032 16335
= 16350 16351
+ 10055 5
+ 16353 1
= 16354 16068
all 16355
spec 23 15989 2917
spec 16356 15999 16357
spec 16352 16008 16358
subst 16031 16103 16036 16349 16359
subst 16031 16036 16004 16101 16360
+ 16000 15401
+ 16018 15407
= 16363 16350
= 15407 1
+ 15980 15988
* 4270 16366
+ 7909 16026
* 8513 16368
= 16369 1
+ 15982 15986
+ 16366 16371
+ 16020 16023
+ 16368 16373
= 16374 1
+ 15988 16371
+ 15980 16376
+ 16026 16373
+ 7909 16378
= 16379 16047
= 16378 1
+ 15988 15986
+ 15982 16382
+ 16026 16023
+ 16020 16384
= 16385 16054
+ 1 16026
= 16063 16387
spec 15 15988 2917
spec 16388 15986 16389
refl 16383
law 16391
subst 16386 16382 16006 16390 16392
+ 16026 16054
+ 16020 16063
= 16394 16395
* 267 762
* 112 16397
* 17 16398
+ 16399 8
+ 16399 1
+ 5 16401
= 16400 16402
all 16403
spec 34 15988 2917
spec 16404 15982 16405
spec 16396 15986 16406
subst 16381 16383 16007 16393 16407
refl 16377
law 16409
subst 16380 16376 16007 16408 16410
+ 16368 1
+ 7909 16063
= 16412 16413
* 17 869
+ 16415 5
+ 16416 1
+ 16415 8
= 16417 16418
all 16419
spec 23 15980 2917
spec 16420 15988 16421
spec 16414 16371 16422
subst 16375 16377 16008 16411 16423
* 51 16366
* 267 16366
+ 16425 16426
* 51 16368
* 584 16368
+ 16428 16429
= 16430 1
+ 16366 16426
+ 16368 16429
= 16433 16412
= 16429 1
* 267 15980
* 267 15988
+ 16436 16437
* 584 7909
* 584 16026
+ 16439 16440
= 16441 1
+ 15982 16437
+ 16020 16440
= 16444 16054
= 16440 1
* 267 15987
* 1 16447
* 584 16025
* 5 16449
= 16450 59
= 16449 1
* 267 10054
* 5 16453
* 584 16024
* 17 16455
= 16456 70
= 16455 1
* 869 584
* 6085 1
* 127 8648
= 16460 16461
* 5667 1
* 267 59
= 16463 16464
all 16465
spec 86 112 2917
spec 16466 267 16467
spec 16462 584 16468
* 5364 584
* 5383 591
= 16471 4917
spec 10083 112 10084
refl 16470
law 16474
subst 16472 5364 869 16473 16475
= 1 16471
* 5383 1
* 584 5441
= 16478 16479
spec 10096 112 10097
spec 16480 584 16481
subst 16477 16470 16453 16482 16475
subst 16458 16470 16459 16476 16483
subst 16458 16459 15984 16469 16484
refl 16454
law 16486
subst 16457 16453 15984 16485 16487
* 268 10054
spec 10107 10054 10108
* 5667 10054
* 4341 16024
* 1 16024
= 16492 16493
refl 16491
law 16495
subst 16494 5667 268 10114 16496
= 1 16492
spec 10121 10054 10122
subst 16498 16491 16447 16499 16496
subst 16452 16491 16489 16497 16500
subst 16452 16489 16454 16490 16501
subst 16452 16454 15985 16488 16502
refl 16448
law 16504
subst 16451 16447 15985 16503 16505
* 5194 15987
* 2570 1
* 5 8648
= 16508 16509
spec 85 267 8569
spec 16510 15987 16511
* 7611 15987
* 7979 16025
* 1 16025
= 16514 16515
spec 10083 1 10084
refl 16513
law 16518
subst 16516 7611 5194 16517 16519
= 1 16514
spec 10096 1 10097
spec 7982 15987 16522
subst 16521 16513 16437 16523 16519
subst 16446 16513 16507 16520 16524
subst 16446 16507 16448 16512 16525
subst 16446 16448 15986 16506 16526
refl 16443
law 16528
subst 16445 16437 15986 16527 16529
+ 1 16440
= 16441 16531
= 16439 1
* 267 2711
* 1 16534
* 584 4355
* 5 16536
= 16537 59
= 16536 1
* 5 5364
* 17 5383
= 16541 70
refl 16540
law 16543
subst 16542 5364 869 16473 16544
* 268 112
spec 10107 112 10108
* 5667 112
* 4341 127
= 16549 5157
refl 16548
law 16551
subst 16550 5667 268 10114 16552
= 1 16549
spec 10121 112 10122
subst 16554 16548 16534 16555 16552
subst 16539 16548 16546 16553 16556
subst 16539 16546 16540 16547 16557
subst 16539 16540 15981 16545 16558
refl 16535
law 16560
subst 16538 16534 15981 16559 16561
* 5194 2711
spec 16510 2711 16511
* 7611 2711
* 7979 4355
* 1 4355
= 16566 16567
refl 16565
law 16569
subst 16568 7611 5194 16517 16570
= 1 16566
spec 7982 2711 16522
subst 16572 16565 16436 16573 16570
subst 16533 16565 16563 16571 16574
subst 16533 16563 16535 16564 16575
subst 16533 16535 15982 16562 16576
refl 16438
law 16578
subst 16532 16436 15982 16577 16579
subst 16442 16443 16371 16530 16580
* 584 16047
+ 16439 8648
= 16582 16583
spec 10256 15980 10257
spec 16584 15988 16585
subst 16435 16438 16371 16581 16586
refl 16432
law 16588
subst 16434 16426 16371 16587 16589
+ 1 16429
= 16430 16591
= 16428 1
* 51 15980
* 51 15988
+ 16594 16595
* 51 7909
* 51 16026
+ 16597 16598
= 16599 1
+ 15980 16595
+ 7909 16598
= 16602 16047
spec 56 15988 2917
refl 16601
law 16605
subst 16603 16595 15988 16604 16606
+ 1 16598
= 16599 16608
spec 56 15980 2917
refl 16596
law 16611
subst 16609 16594 15980 16610 16612
subst 16600 16601 16366 16607 16613
* 51 16047
+ 16597 55
= 16615 16616
* 51 8
+ 233 55
= 16618 16619
all 16620
spec 74 51 2917
spec 16621 15980 16622
spec 16617 15988 16623
subst 16593 16596 16366 16614 16624
refl 16427
law 16626
subst 16592 16425 16366 16625 16627
subst 16431 16432 16372 16590 16628
spec 15579 16366 15580
subst 16370 16427 16372 16629 16630
subst 16370 16372 16008 16424 16631
* 4270 15400
* 8513 15406
= 16634 15577
= 15406 1
* 1 2570
+ 64 16637
* 16638 112
* 10294 127
= 16640 1
* 64 112
* 16637 112
+ 16642 16643
* 10061 127
+ 7912 16645
= 16646 1
+ 15980 16643
+ 7909 16645
= 16649 16047
= 16645 1
* 2570 112
* 1 16652
* 10060 127
* 5 16654
= 16655 59
= 16654 1
* 5 10079
* 591 127
* 17 16659
= 16660 70
spec 4918 112 4919
refl 16658
law 16663
subst 16661 10079 10054 16662 16664
spec 12042 112 12043
subst 16657 16658 15987 16665 16666
refl 16653
law 16668
subst 16656 16652 15987 16667 16669
* 10061 1
* 5 12040
= 16671 16672
spec 85 2570 8569
spec 16673 112 16674
subst 16651 16653 15988 16670 16675
refl 16648
law 16677
subst 16650 16643 15988 16676 16678
+ 1 16645
= 16646 16680
* 3145 1
* 5 70
= 16682 16683
spec 85 5 8569
spec 16684 112 16685
refl 16644
law 16687
subst 16681 16642 15980 16686 16688
subst 16647 16648 16366 16679 16689
* 10294 1
+ 16682 16671
= 16691 16692
+ 3156 5
* 16694 1
+ 7913 59
= 16695 16696
all 16697
spec 80 64 2917
spec 16698 16637 16699
spec 16693 112 16700
subst 16641 16644 16366 16690 16701
= 15406 5157
= 10027 1
+ 5 2570
* 16705 1
= 10365 1
+ 59 16508
= 10370 1
+ 64 16508
= 10374 4372
= 10369 1
* 5 6424
= 10378 1
* 64 584
spec 16684 584 16685
= 10383 4917
= 70 4368
spec 66 5 2917
spec 16718 1 16719
refl 2299
law 16721
subst 16717 59 64 16720 16722
= 1 10383
spec 7919 1 7920
spec 84 584 16725
subst 16724 2299 16713 16726 16722
subst 16714 2299 16715 16723 16727
subst 16714 16715 16637 16716 16728
= 10394 70
refl 16509
law 16731
subst 16730 8648 6424 8653 16732
spec 12042 1 12043
subst 16712 16509 16713 16733 16734
subst 16712 16713 16637 16729 16735
refl 16710
law 16737
subst 16711 16508 16637 16736 16738
+ 1 10369
= 10370 16740
refl 16708
law 16742
subst 16741 59 64 16720 16743
subst 16709 16710 16638 16739 16744
* 10364 1
+ 70 12040
= 16746 16747
spec 9774 2570 9775
spec 16748 1 16749
subst 16707 16708 16638 16745 16750
= 10027 64
= 5675 1
* 8513 5
= 10420 1
+ 233 7979
= 10423 1
+ 5 7979
= 10426 25
refl 16758
law 16760
subst 16759 7979 2570 12049 16761
+ 1 10134
= 10423 16763
refl 16756
law 16765
subst 16764 233 5 5597 16766
subst 16757 16758 16705 16762 16767
spec 8707 5 8708
subst 16755 16756 16705 16768 16769
= 5675 4368
refl 1073
law 16772
subst 16771 861 8513 8535 16773
subst 16753 16754 16705 16770 16774
refl 15399
law 16776
subst 16752 1073 16705 16775 16777
subst 16704 16706 16638 16751 16778
subst 16703 15399 16638 16779 15975
subst 16636 16639 16366 16702 16780
refl 16633
law 16782
subst 16635 15400 16366 16781 16783
* 1 15406
= 15407 16785
refl 15401
law 16787
subst 16786 635 4270 4294 16788
subst 16365 16633 16367 16784 16789
subst 16365 16367 16008 16632 16790
refl 16362
law 16792
subst 16364 15401 16008 16791 16793
+ 1 15407
= 15408 16795
= 15405 1
+ 15989 15992
* 8513 16798
+ 10032 16011
* 8607 16800
= 16801 1
+ 16798 15998
+ 16800 1
+ 10032 16137
= 16804 16805
spec 16356 15992 16357
spec 16806 15998 16807
* 51 16798
* 584 16798
+ 16809 16810
* 51 16800
* 591 16800
+ 16812 16813
= 16814 1
+ 16798 16810
+ 16800 16813
= 16817 16804
= 16813 1
+ 15997 15995
spec 16279 15995 16280
* 584 15989
* 584 15992
+ 16822 16823
* 591 10032
* 591 16011
+ 16825 16826
= 16827 1
+ 15997 16823
+ 10035 16826
= 16830 16277
= 16826 1
* 584 15991
* 1 16833
* 591 16010
* 5 16835
= 16836 59
= 16835 1
* 584 15990
* 5 16839
* 591 15983
* 17 16841
= 16842 70
= 16841 1
* 584 267
* 127 16845
* 591 584
* 267 16847
= 16848 7611
spec 4918 267 4919
refl 16846
law 16851
subst 16849 16845 15983 16850 16852
* 6085 267
* 10033 1
* 267 4916
= 16855 16856
spec 7983 584 7984
spec 16857 267 16858
* 5383 267
* 5548 584
= 16861 6424
spec 4918 127 4919
refl 16860
law 16864
subst 16862 5383 6085 16863 16865
= 1 16861
* 5548 1
* 591 7611
= 16868 16869
spec 12029 127 12030
spec 16870 267 16871
subst 16867 16860 16839 16872 16865
subst 16844 16860 16854 16866 16873
subst 16844 16854 16846 16859 16874
subst 16844 16846 15993 16853 16875
refl 16840
law 16877
subst 16843 16839 15993 16876 16878
* 2570 15990
spec 12042 15990 12043
* 7979 15990
* 10134 15983
* 1 15983
= 16883 16884
refl 16882
law 16886
subst 16885 7979 2570 12049 16887
= 1 16883
spec 12056 15990 12057
subst 16889 16882 16833 16890 16887
subst 16838 16882 16880 16888 16891
subst 16838 16880 16840 16881 16892
subst 16838 16840 15994 16879 16893
refl 16834
law 16895
subst 16837 16833 15994 16894 16896
* 6424 15991
* 830 1
* 5 4916
= 16899 16900
spec 85 584 8569
spec 16901 15991 16902
* 8648 15991
* 8650 16010
* 1 16010
= 16905 16906
refl 16904
law 16908
subst 16907 8648 6424 8653 16909
= 1 16905
spec 12029 1 12030
spec 10095 15991 16912
subst 16911 16904 16823 16913 16909
subst 16832 16904 16898 16910 16914
subst 16832 16898 16834 16903 16915
subst 16832 16834 15995 16897 16916
refl 16829
law 16918
subst 16831 16823 15995 16917 16919
+ 1 16826
= 16827 16921
= 16825 1
* 584 7607
* 1 16924
* 591 7612
* 5 16926
= 16927 59
= 16926 1
* 5 5383
= 10316 70
refl 16930
law 16932
subst 16931 5383 6085 16863 16933
* 2570 127
spec 12042 127 12043
* 7979 127
* 10134 267
= 16938 5194
refl 16937
law 16940
subst 16939 7979 2570 12049 16941
= 1 16938
spec 12056 127 12057
subst 16943 16937 16924 16944 16941
subst 16929 16937 16935 16942 16945
subst 16929 16935 16930 16936 16946
subst 16929 16930 15996 16934 16947
refl 16925
law 16949
subst 16928 16924 15996 16948 16950
* 6424 7607
spec 16901 7607 16902
* 8648 7607
* 8650 7612
* 1 7612
= 16955 16956
refl 16954
law 16958
subst 16957 8648 6424 8653 16959
= 1 16955
spec 10095 7607 16912
subst 16961 16954 16822 16962 16959
subst 16923 16954 16952 16960 16963
subst 16923 16952 16925 16953 16964
subst 16923 16925 15997 16951 16965
refl 16824
law 16967
subst 16922 16822 15997 16966 16968
subst 16828 16829 16820 16920 16969
* 591 16065
+ 16825 4916
= 16971 16972
* 762 8
+ 4649 10139
= 16974 16975
all 16976
spec 74 584 2917
spec 16977 15989 16978
spec 16973 15992 16979
subst 16819 16824 16820 16970 16980
subst 16819 16820 15998 16821 16981
refl 16816
law 16983
subst 16818 16810 15998 16982 16984
+ 1 16813
= 16814 16986
= 16812 1
* 51 15989
* 51 15992
+ 16989 16990
* 51 10032
* 51 16011
+ 16992 16993
= 16994 1
+ 15989 16990
+ 10032 16993
= 16997 16065
spec 56 15992 2917
refl 16996
law 17000
subst 16998 16990 15992 16999 17001
+ 1 16993
= 16994 17003
spec 56 15989 2917
refl 16991
law 17006
subst 17004 16989 15989 17005 17007
subst 16995 16996 16798 17002 17008
* 51 16065
+ 16992 55
= 17010 17011
spec 16621 15989 16622
spec 17012 15992 17013
subst 16988 16991 16798 17009 17014
refl 16811
law 17016
subst 16987 16809 16798 17015 17017
subst 16815 16816 16803 16985 17018
spec 8707 16798 8708
subst 16802 16811 16803 17019 17020
subst 16802 16803 16000 16808 17021
* 8513 15397
* 8607 15404
= 17024 8705
= 15404 1
* 1 268
+ 64 17027
* 17028 127
+ 3145 11829
* 17030 267
= 17031 1
* 64 127
* 17027 127
+ 17033 17034
* 11829 267
+ 10299 17036
= 17037 1
+ 15989 17034
+ 10032 17036
= 17040 16065
= 17036 1
* 268 127
* 1 17043
* 4914 267
* 5 17045
= 17046 59
= 17045 1
* 5 7609
* 17 16845
= 17050 70
spec 10083 127 10084
refl 17049
law 17053
subst 17051 7609 15990 17052 17054
spec 10107 127 10108
subst 17048 17049 15991 17055 17056
refl 17044
law 17058
subst 17047 17043 15991 17057 17059
* 11829 1
* 5 8639
= 17061 17062
spec 85 268 8569
spec 17063 127 17064
subst 17042 17044 15992 17060 17065
refl 17039
law 17067
subst 17041 17034 15992 17066 17068
+ 1 17036
= 17037 17070
spec 16684 127 16685
refl 17035
law 17073
subst 17071 17033 15989 17072 17074
subst 17038 17039 16798 17069 17075
* 17030 1
+ 16682 17061
= 17077 17078
spec 16698 17027 16699
spec 17079 127 17080
subst 17032 17035 16798 17076 17081
= 15404 5194
= 15403 1
+ 1 5194
* 5 17085
* 17 16705
= 17087 1
* 5 5194
+ 59 17089
* 17 2570
+ 69 17091
= 17092 1
+ 64 17089
+ 3145 17091
= 17095 4372
= 17091 1
* 64 267
spec 16684 267 16685
= 10018 6424
refl 1639
law 17101
subst 17100 59 64 16720 17102
= 1 10018
spec 84 267 16725
subst 17104 1639 17089 17105 17102
subst 17097 1639 17098 17103 17106
subst 17097 17098 17027 17099 17107
refl 17094
law 17109
subst 17096 17089 17027 17108 17110
+ 1 17091
= 17092 17112
refl 17090
law 17114
subst 17113 59 64 16720 17115
subst 17093 17094 17028 17111 17116
spec 9759 1 9760
spec 72 5194 17118
subst 17088 17090 17028 17117 17119
= 15403 70
= 1073 1
* 4270 1
= 16754 1
+ 55 7611
= 16756 1
+ 1 7611
= 16758 8
refl 17127
law 17129
subst 17128 7611 5194 16517 17130
+ 1 7979
= 16756 17132
spec 56 1 2917
refl 17125
law 17135
subst 17133 55 1 17134 17136
subst 17126 17127 17085 17131 17137
spec 15579 1 15580
subst 17124 17125 17085 17138 17139
= 1073 64
refl 14856
law 17142
subst 17141 635 4270 4294 17143
subst 17122 17123 17085 17140 17144
refl 15396
law 17146
subst 17121 14856 17085 17145 17147
subst 17084 17086 17028 17120 17148
subst 17083 15396 17028 17149 15749
subst 17026 17029 16798 17082 17150
refl 17023
law 17152
subst 17025 15397 16798 17151 17153
* 1 15404
= 15405 17155
refl 15398
law 17157
subst 17156 861 8513 8535 17158
subst 16797 17023 16799 17154 17159
subst 16797 16799 16000 17022 17160
refl 15402
law 17162
subst 16796 15398 16000 17161 17163
subst 15409 16362 16009 16794 17164
subst 15409 16009 16004 16361 17165
subst 16005 15402 16004 17166 17163
* 5 15983
* 1 17168
+ 17169 16637
+ 17027 17170
+ 64 17171
+ 112 127
* 17172 17173
* 17 16012
* 5 17175
+ 17176 10061
+ 11829 17177
+ 3145 17178
+ 127 267
* 17179 17180
= 17181 1
+ 15980 15989
+ 17183 16034
+ 7909 10032
+ 17185 16039
= 17186 1
+ 17185 1
= 17188 16097
spec 16420 15989 16421
spec 17189 16034 17190
subst 17187 16044 16004 16095 17191
* 64 17173
* 17171 17173
+ 17193 17194
* 3145 17180
* 17178 17180
+ 17196 17197
= 17198 1
+ 17183 17194
+ 17185 17197
= 17201 17188
= 17197 1
+ 15982 15992
+ 17204 16109
+ 16020 16011
+ 17206 16114
= 17207 1
+ 17206 1
= 17209 16163
* 112 10033
* 17 17211
+ 17212 5
+ 17213 1
+ 17212 8
= 17214 17215
all 17216
spec 23 15982 2917
spec 17217 15992 17218
spec 17210 16109 17219
subst 17208 16126 16034 16161 17220
* 17027 17173
* 17170 17173
+ 17222 17223
* 11829 17180
* 17177 17180
+ 17225 17226
= 17227 1
+ 17204 17223
+ 17206 17226
= 17230 17209
= 17226 1
+ 15986 15995
+ 17233 16183
+ 16023 16015
+ 17235 16188
= 17236 1
+ 17235 1
= 17238 16231
* 267 16215
* 112 17240
* 17 17241
+ 17242 5
+ 17243 1
+ 17242 8
= 17244 17245
all 17246
spec 23 15986 2917
spec 17247 15995 17248
spec 17239 16183 17249
subst 17237 16207 16109 16229 17250
* 17169 17173
* 16637 17173
+ 17252 17253
* 17176 17180
* 10061 17180
+ 17255 17256
= 17257 1
+ 17233 17253
+ 17235 17256
= 17260 17238
= 17256 1
* 16637 127
+ 16643 17263
+ 16645 10300
= 17265 1
+ 15988 17263
+ 16026 10300
= 17268 16063
= 10300 1
* 1 16935
= 10311 59
= 10310 1
subst 17273 16930 15996 16934 16936
refl 17271
law 17275
subst 17272 16935 15996 17274 17276
spec 16673 127 16674
subst 17270 17271 15997 17277 17278
refl 17267
law 17280
subst 17269 17263 15997 17279 17281
+ 1 10300
= 17265 17283
refl 17264
law 17285
subst 17284 16643 15988 16676 17286
subst 17266 17267 16183 17282 17287
* 10061 128
+ 16645 16671
= 17289 17290
* 10063 8
* 10063 5
+ 17293 10333
= 17292 17294
all 17295
spec 74 16637 2917
spec 17296 112 17297
spec 17291 127 17298
subst 17262 17264 16183 17288 17299
refl 17259
law 17301
subst 17261 17253 16183 17300 17302
+ 1 17256
= 17257 17304
= 17255 1
* 17169 112
* 17169 127
+ 17307 17308
* 17176 127
* 17176 267
+ 17310 17311
= 17312 1
+ 15986 17308
+ 16023 17311
= 17315 16061
= 17311 1
* 17168 127
* 1 17318
* 17175 267
* 5 17320
= 17321 59
= 17320 1
* 15983 127
* 5 17324
* 16012 267
* 17 17326
= 17327 70
= 17326 1
* 267 6085
* 584 10033
= 17331 1
* 15990 584
* 15983 1
* 267 8648
= 17334 17335
spec 7983 267 7984
spec 17336 584 17337
* 7609 584
* 16845 591
= 17340 4917
refl 17339
law 17342
subst 17341 7609 15990 17052 17343
= 1 17340
* 16845 1
* 584 7611
= 17346 17347
spec 10096 127 10097
spec 17348 584 17349
subst 17345 17339 17330 17350 17343
subst 17332 17339 17333 17344 17351
subst 17332 17333 15993 17338 17352
* 267 5383
* 584 5548
= 17355 8648
refl 17354
law 17357
subst 17356 5383 6085 16863 17358
* 16012 1
* 584 4916
= 17360 17361
spec 10096 584 10097
spec 17362 127 17363
subst 17329 17354 17330 17359 17364
subst 17329 17330 15993 17353 17365
refl 17325
law 17367
subst 17328 17324 15993 17366 17368
* 17175 1
* 17 17360
= 17370 17371
spec 7919 15983 7920
spec 17372 127 17373
subst 17323 17325 15994 17369 17374
refl 17319
law 17376
subst 17322 17318 15994 17375 17377
* 17176 1
* 5 17370
= 17379 17380
spec 85 17168 8569
spec 17381 127 17382
subst 17317 17319 15995 17378 17383
refl 17314
law 17385
subst 17316 17308 15995 17384 17386
+ 1 17311
= 17312 17388
= 17310 1
* 17168 112
* 1 17391
* 17175 127
* 5 17393
= 17394 59
= 17393 1
* 15983 112
* 5 17397
* 16012 127
* 17 17399
= 17400 70
= 17399 1
* 267 10079
* 584 16659
= 17404 8648
refl 17403
law 17406
subst 17405 10079 10054 16662 17407
spec 17362 112 17363
subst 17402 17403 16453 17408 17409
subst 17402 16453 15984 16485 17410
refl 17398
law 17412
subst 17401 17397 15984 17411 17413
spec 17372 112 17373
subst 17396 17398 15985 17414 17415
refl 17392
law 17417
subst 17395 17391 15985 17416 17418
spec 17381 112 17382
subst 17390 17392 15986 17419 17420
refl 17309
law 17422
subst 17389 17307 15986 17421 17423
subst 17313 17314 17233 17387 17424
* 17176 128
+ 17310 17379
= 17426 17427
* 112 16215
* 17 17429
* 17430 8
* 17430 5
* 17430 1
+ 17432 17433
= 17431 17434
all 17435
spec 74 17169 2917
spec 17436 112 17437
spec 17428 127 17438
subst 17306 17309 17233 17425 17439
refl 17254
law 17441
subst 17305 17252 17233 17440 17442
subst 17258 17259 17234 17303 17443
* 17177 1
+ 17379 16671
= 17445 17446
+ 17430 5
* 17448 1
+ 17433 59
= 17449 17450
all 17451
spec 80 17169 2917
spec 17452 16637 17453
spec 17447 17173 17454
subst 17232 17254 17234 17444 17455
subst 17232 17234 16109 17251 17456
refl 17229
law 17458
subst 17231 17223 16109 17457 17459
+ 1 17226
= 17227 17461
= 17225 1
* 17027 112
+ 17464 17034
* 11829 127
+ 17466 17036
= 17467 1
+ 15982 17034
+ 16020 17036
= 17470 16054
refl 17469
law 17472
subst 17471 17034 15992 17066 17473
= 17467 17070
= 17466 1
* 1 16546
* 4914 127
* 5 17478
= 17479 59
= 17478 1
subst 17481 16540 15981 16545 16547
refl 17477
law 17483
subst 17480 16546 15981 17482 17484
spec 17063 112 17064
subst 17476 17477 15982 17485 17486
refl 17465
law 17488
subst 17475 17464 15982 17487 17489
subst 17468 17469 17204 17474 17490
* 11829 128
+ 17466 17061
= 17492 17493
* 11836 8
* 11836 5
* 11836 1
+ 17496 17497
= 17495 17498
all 17499
spec 74 17027 2917
spec 17500 112 17501
spec 17494 127 17502
subst 17463 17465 17204 17491 17503
refl 17224
law 17505
subst 17462 17222 17204 17504 17506
subst 17228 17229 17205 17460 17507
* 17178 1
+ 17061 17445
= 17509 17510
+ 11836 5
* 17512 1
+ 17497 59
= 17513 17514
all 17515
spec 80 17027 2917
spec 17516 17170 17517
spec 17511 17173 17518
subst 17203 17224 17205 17508 17519
subst 17203 17205 16034 17221 17520
refl 17200
law 17522
subst 17202 17194 16034 17521 17523
+ 1 17197
= 17198 17525
= 17196 1
+ 16642 17033
+ 7912 10299
= 17529 1
+ 15980 17033
+ 7909 10299
= 17532 16047
refl 17531
law 17534
subst 17533 17033 15989 17072 17535
+ 1 10299
= 17529 17537
refl 17528
law 17539
subst 17538 16642 15980 16686 17540
subst 17530 17531 17183 17536 17541
* 3145 128
+ 7912 16682
= 17543 17544
* 3156 8
* 3156 5
+ 17547 7913
= 17546 17548
all 17549
spec 74 64 2917
spec 17550 112 17551
spec 17545 127 17552
subst 17527 17528 17183 17542 17553
refl 17195
law 17555
subst 17526 17193 17183 17554 17556
subst 17199 17200 17184 17524 17557
* 17179 1
+ 16682 17509
= 17559 17560
spec 16698 17171 16699
spec 17561 17173 17562
subst 17182 17195 17184 17558 17563
subst 17182 17184 16004 17192 17564
* 17172 992
* 17179 1786
= 17567 17559
= 2355 11305
spec 15 127 2917
spec 17569 112 17570
refl 17566
law 17572
subst 17568 992 17173 17571 17573
* 1 1786
= 15394 17575
= 15393 1
* 16705 17085
* 10364 16705
= 17579 1
+ 17028 17170
+ 17030 1
+ 11829 1
+ 3145 17583
= 17582 17584
+ 16694 1
+ 3156 8
= 17586 17587
all 17588
spec 23 64 2917
spec 17589 17027 17590
spec 17585 17170 17591
* 2570 17085
+ 17086 17593
* 10060 16705
+ 17087 17595
= 17596 1
+ 17028 17593
+ 17030 17595
= 17599 17582
= 17595 1
+ 16637 17169
+ 10061 1
+ 1 10061
= 17603 17604
spec 15 16637 2917
spec 17605 17169 17606
* 2570 5194
+ 16508 17608
* 10060 2570
+ 10369 17610
= 17611 1
+ 16637 17608
+ 10061 17610
= 17614 17603
= 17610 1
* 5 16884
* 5 16012
* 17 17618
= 17619 1
* 64 15983
spec 16684 15983 16685
* 59 15983
* 69 16012
* 1 16012
= 17624 17625
refl 17623
law 17627
subst 17626 59 64 16720 17628
= 1 17624
spec 84 15983 16725
subst 17630 17623 17617 17631 17628
subst 17620 17623 17621 17629 17632
subst 17620 17621 17169 17622 17633
* 584 5194
* 5 17635
* 591 2570
* 17 17637
= 17638 70
= 17637 1
* 1 16845
* 5 16847
= 17642 59
refl 17641
law 17644
subst 17643 16845 15983 16850 17645
* 6424 267
spec 16901 267 16902
* 8648 267
* 8650 584
= 17650 6424
refl 17649
law 17652
subst 17651 8648 6424 8653 17653
= 1 17650
spec 10095 267 16912
subst 17655 17649 17635 17656 17653
subst 17640 17649 17647 17654 17657
subst 17640 17647 17641 17648 17658
subst 17640 17641 16884 17646 17659
refl 17636
law 17661
subst 17639 17635 16884 17660 17662
spec 12042 5194 12043
subst 17616 17636 17617 17663 17664
subst 17616 17617 17169 17634 17665
refl 17613
law 17667
subst 17615 17608 17169 17666 17668
+ 1 17610
= 17611 17670
refl 17609
law 17672
subst 17671 16508 16637 16736 17673
subst 17612 17613 17602 17669 17674
* 10060 8
+ 10369 12040
= 17676 17677
* 6278 8
* 6278 5
+ 17680 10324
= 17679 17681
all 17682
spec 74 2570 2917
spec 17683 1 17684
spec 17678 5194 17685
subst 17601 17609 17602 17675 17686
subst 17601 17602 17170 17607 17687
refl 17598
law 17689
subst 17600 17593 17170 17688 17690
+ 1 17595
= 17596 17692
refl 17594
law 17694
subst 17693 17086 17028 17120 17695
subst 17597 17598 17581 17691 17696
spec 16748 17085 16749
subst 17580 17594 17581 17697 17698
subst 17580 17581 17172 17592 17699
* 16705 14856
* 10364 1073
= 17702 16746
refl 17701
law 17704
subst 17703 14856 17085 17145 17705
* 1 1073
= 15393 17707
refl 14857
law 17709
subst 17708 1073 16705 16775 17710
subst 17577 17701 17578 17706 17711
subst 17577 17578 17172 17700 17712
refl 14858
law 17714
subst 17576 14857 17172 17713 17715
subst 15395 17566 17174 17574 17716
subst 15395 17174 16004 17565 17717
subst 15395 16004 15402 17167 17718
subst 15395 15402 5675 15979 17719
mp 14859 15392 17720
mp 14855 2917 17721
intro 17722
gen 17723
mp 9942 9943 17724
intro 17725
dne 17726
mp 14823 2917 17727
intro 17728
gen 17729
mp 9942 9943 17730
intro 17731
dne 17732
mp 14790 2917 17733
intro 17734
gen 17735
mp 9942 9943 17736
intro 17737
dne 17738
intro 17739
intro 17740
intro 17741
gen 17742
gen 17743
gen 17744
gen 17745
gen 17746
mp 1824 14765 17747
intro 17748
mp 1311 2917 2917
intro 17750
intro 17751
mp 1313 2917 17752
intro 17753
dne 17754
spec 1206 112 2917
mp 1134 17756 2917
intro 17757
mp 1208 17755 17758
= 14411 112
= 14412 127
* 7595 591
= 17762 267
* 7609 762
= 17764 584
* 16845 795
= 17766 1
= 1 591
= 3030 1222
imp 17769 89
all 17770
imp 17771 89
+ 1227 795
= 17 17773
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
imp 17772 17778
imp 17779 89
imp 17780 89
imp 1218 17781
imp 17782 89
imp 17783 89
imp 247 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
= 3421 2943
imp 17793 89
all 17794
imp 17795 89
+ 2948 994
= 17 17797
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
imp 17796 17802
imp 17803 89
imp 17804 89
imp 2940 17805
imp 17806 89
imp 17807 89
imp 247 17808
imp 17809 89
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
= 737 2943
imp 17817 89
all 17818
imp 17819 89
+ 2948 112
= 17 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17820 17826
imp 17827 89
imp 17828 89
imp 2940 17829
imp 17830 89
imp 17831 89
imp 247 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
= 591 1
imp 17840 17841
imp 17816 17842
= 737 3051
imp 17844 89
all 17845
imp 17846 89
+ 3056 112
= 17 17848
imp 17849 89
all 17850
imp 17851 89
imp 17852 89
imp 17847 17853
imp 17854 89
imp 17855 89
imp 3048 17856
imp 17857 89
imp 17858 89
imp 247 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 17867 104
imp 3590 17868
all 17869
spec 1541 994 2917
spec 17870 584 17871
spec 17843 17 17872
mp 17792 17873 2917
mp 1247 17874 2917
refl 584
law 17876
subst 17768 584 17 17875 17877
* 5194 795
= 17879 112
= 1 584
= 2920 1259
imp 17882 89
all 17883
imp 17884 89
+ 1264 762
= 17 17886
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
imp 17885 17891
imp 17892 89
imp 17893 89
imp 1255 17894
imp 17895 89
imp 17896 89
imp 247 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
= 737 1222
imp 17906 89
all 17907
imp 17908 89
+ 1227 112
= 17 17910
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 17909 17915
imp 17916 89
imp 17917 89
imp 1218 17918
imp 17919 89
imp 17920 89
imp 247 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 7597
imp 17792 17930
imp 17840 104
imp 3228 17932
all 17933
spec 1541 795 2917
spec 17934 267 17935
spec 17931 5 17936
mp 17905 17937 2917
mp 1284 17938 2917
refl 267
law 17940
subst 17881 267 5 17939 17941
* 70 795
= 17943 112
= 1197 1613
imp 17945 89
all 17946
imp 17947 89
+ 1618 591
= 17 17949
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
imp 17948 17954
imp 17955 89
imp 17956 89
imp 1610 17957
imp 17958 89
imp 17959 89
imp 247 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 17965 89
all 17966
imp 17967 89
= 2920 1578
imp 17969 89
all 17970
imp 17971 89
+ 1583 762
= 17 17973
imp 17974 89
all 17975
imp 17976 89
imp 17977 89
imp 17972 17978
imp 17979 89
imp 17980 89
imp 1575 17981
imp 17982 89
imp 17983 89
imp 247 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 11417 5964
imp 17992 17993
imp 11361 104
imp 1284 17995
all 17996
spec 1541 591 2917
spec 17997 127 17998
spec 17994 1 17999
mp 17968 18000 2917
= 634 8905
imp 18002 89
all 18003
imp 18004 89
+ 8910 127
= 17 18006
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 18005 18011
imp 18012 89
imp 18013 89
imp 8904 18014
imp 18015 89
imp 18016 89
imp 247 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
+ 795 591
= 1209 18026
= 5617 10263
= 127 762
imp 18028 18029
= 11305 13
= 267 5
imp 18031 18032
all 18033
spec 46 112 2917
spec 18034 591 18035
spec 18030 795 18036
+ 994 127
= 18038 1
+ 994 762
= 1 18040
refl 18026
law 18042
subst 18041 18026 994 2917 18043
subst 18039 994 18026 18044 2917
mp 18027 18037 18045
subst 18025 112 591 18046 2917
mp 8943 18001 18047
subst 9037 127 1 18048 9059
subst 17944 1 127 18049 2917
subst 17880 5 267 17942 18050
subst 17767 17 584 17878 18051
intro 18052
mp 1286 2917 2917
intro 18054
intro 18055
mp 1288 2917 18056
intro 18057
dne 18058
mp 1286 18053 18059
intro 18060
mp 1099 2917 2917
intro 18062
intro 18063
mp 1288 2917 18064
intro 18065
dne 18066
mp 1099 18061 18067
intro 18068
mp 1289 2917 2917
intro 18070
intro 18071
mp 1291 2917 18072
intro 18073
dne 18074
mp 1289 18069 18075
intro 18076
mp 1284 2917 2917
intro 18078
intro 18079
mp 1291 2917 18080
intro 18081
dne 18082
mp 1284 18077 18083
intro 18084
mp 1292 2917 2917
intro 18086
intro 18087
mp 1294 2917 18088
intro 18089
dne 18090
mp 1292 18085 18091
intro 18092
mp 1247 2917 2917
intro 18094
intro 18095
mp 1294 2917 18096
intro 18097
dne 18098
mp 1247 18093 18099
intro 18100
mp 1295 2917 2917
intro 18102
intro 18103
mp 1297 2917 18104
intro 18105
dne 18106
mp 1295 18101 18107
intro 18108
mp 1210 2917 2917
intro 18110
intro 18111
mp 1297 2917 18112
intro 18113
dne 18114
mp 1210 18109 18115
intro 18116
mp 1298 18117 2917
mp 17765 2917 18118
intro 18119
gen 18120
mp 1300 2917 18121
intro 18122
dne 18123
mp 17763 2917 18124
intro 18125
gen 18126
mp 1303 2917 18127
intro 18128
dne 18129
mp 17761 2917 18130
intro 18131
gen 18132
mp 1306 2917 18133
intro 18134
dne 18135
mp 17760 2917 18136
intro 18137
gen 18138
mp 1309 17759 18139
intro 18140
dne 18141
intro 18142
intro 18143
intro 18144
intro 18145
intro 18146
gen 18147
gen 18148
gen 18149
gen 18150
gen 18151
gen 18152
gen 18153
mp 1554 17749 18154
intro 18155
imp 14688 6332
imp 18157 89
imp 18158 89
imp 247 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 14699 104
imp 18167 18168
all 18169
all 18170
imp 1541 18171
all 18172
imp 1441 104
imp 1382 18174
all 18175
all 18176
ind 1541
spec 1443 5 2917
mp 1382 18179 2917
subst 5859 51 1 14680 18180
intro 18181
intro 18182
gen 18183
gen 18184
mp 18177 18178 18185
= 17 376
imp 18187 89
imp 1099 18188
imp 18189 89
imp 18190 89
all 18191
imp 6115 924
all 18193
all 18194
imp 18195 6159
imp 18196 89
imp 18197 89
imp 247 18198
imp 18199 89
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
all 18204
imp 18205 89
= 5 643
imp 18207 89
imp 7484 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 18206 18213
spec 1512 17 2917
spec 18214 5 18215
mp 18167 18216 2917
= 17 643
imp 18218 89
imp 7484 18219
imp 18220 89
imp 18221 89
all 18222
imp 18195 6135
imp 18224 89
imp 18225 89
imp 247 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
imp 5707 6199
imp 18235 89
imp 18236 89
imp 247 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
= 5 14856
imp 18246 89
imp 9940 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18245 18252
spec 1512 112 2917
spec 18253 5 18254
mp 18234 18255 2917
= 6615 1
mp 18218 2917 2917
intro 18258
intro 18259
mp 18220 2917 18260
intro 18261
dne 18262
subst 6517 17 643 18263 6525
= 6615 14856
imp 9940 5859
imp 1030 18266
imp 10800 104
imp 1920 18268
all 18269
spec 18270 5 2917
spec 18267 1 18271
= 112 640
imp 18273 89
imp 1065 18274
mp 1065 2917 2917
intro 18276
intro 18277
mp 18275 2917 18278
intro 18279
dne 18280
mp 1065 18272 18281
mp 7484 2917 2917
intro 18283
intro 18284
mp 18220 2917 18285
intro 18286
dne 18287
mp 7484 18282 18288
refl 640
law 18290
subst 18265 5 1 18289 18291
subst 18257 643 17 18264 18292
mp 18273 2917 2917
intro 18294
intro 18295
mp 18275 2917 18296
intro 18297
dne 18298
subst 4913 640 17 18293 18299
mp 6515 2917 18300
intro 18301
gen 18302
mp 18223 18256 18303
intro 18304
dne 18305
mp 37 2917 18306
intro 18307
gen 18308
mp 18192 18217 18309
intro 18310
dne 18311
intro 18312
intro 18313
gen 18314
gen 18315
intro 18316
gen 18317
mp 18173 18186 18318
mp 1542 18156 18319
intro 18320
imp 18192 89
= 112 643
imp 18323 89
imp 7484 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
= 127 14856
imp 18330 89
imp 9940 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
spec 18334 1 2917
= 584 916
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 915 18342
imp 18343 89
imp 6667 18344
imp 1069 18345
all 18346
all 18347
imp 18348 6691
imp 18349 89
imp 18350 89
imp 6660 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
spec 7482 17 2917
= 911 6716
imp 18358 89
all 18359
imp 18360 89
+ 6721 909
= 267 18362
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
imp 18361 18367
imp 18368 89
imp 819 18369
imp 1472 18370
all 18371
all 18372
imp 18373 6630
imp 18374 89
imp 18375 89
imp 6714 18376
imp 18377 89
spec 18354 5 2917
+ 8905 1
= 18380 6760
imp 18381 89
all 18382
imp 18383 89
+ 6765 2288
= 584 18385
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 18384 18390
imp 18391 89
imp 6757 18392
imp 6744 18393
= 911 6777
imp 18395 89
all 18396
imp 18397 89
+ 6782 909
= 591 18399
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
imp 18398 18404
imp 18405 89
imp 600 18406
imp 5704 18407
all 18408
spec 18409 5 2917
spec 18394 1 18410
mp 2680 18411 6826
mp 819 18412 2917
intro 18413
intro 18414
gen 18415
gen 18416
mp 18373 2917 18417
mp 6629 18418 2917
intro 18419
mp 18375 6740 18420
intro 18421
mp 18378 18379 18422
intro 18423
mp 18356 18357 18424
intro 18425
mp 7484 2917 18426
+ 1477 1
= 18428 6844
imp 18429 89
all 18430
imp 18431 89
+ 6849 1476
= 112 18433
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
imp 18432 18438
imp 18439 89
spec 6898 643 6967
mp 6869 18441 2917
+ 1074 1
= 18443 6871
imp 18444 89
all 18445
imp 18446 89
+ 6876 1073
= 127 18448
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 18447 18453
imp 18454 89
imp 6992 18455
imp 6977 18456
imp 2680 18370
all 18458
spec 18459 127 2917
spec 18457 1 18460
mp 6973 18461 7011
mp 6629 18462 2917
mp 18440 18442 18463
mp 18323 18427 18464
intro 18465
mp 18326 18337 18466
intro 18467
mp 18336 2917 18468
intro 18469
gen 18470
mp 6631 6645 18471
intro 18472
dne 18473
intro 18474
mp 1458 2917 7028
intro 18476
dne 18477
mp 1456 18475 18478
intro 18479
mp 955 2917 2917
intro 18481
intro 18482
mp 1458 2917 18483
intro 18484
dne 18485
mp 955 18480 18486
intro 18487
mp 1459 2917 2917
intro 18489
intro 18490
mp 1461 2917 18491
intro 18492
dne 18493
mp 1459 18488 18494
intro 18495
mp 1461 2917 7052
intro 18497
dne 18498
mp 247 18496 18499
intro 18500
mp 1462 18501 2917
mp 18329 2917 18502
intro 18503
gen 18504
mp 1464 2917 18505
intro 18506
dne 18507
mp 18322 2917 18508
intro 18509
gen 18510
mp 1467 2917 18511
intro 18512
dne 18513
intro 18514
gen 18515
gen 18516
mp 1513 18321 18517
intro 18518
mp 1431 2917 7209
intro 18520
dne 18521
mp 1429 7206 18522
intro 18523
mp 927 2917 2917
intro 18525
intro 18526
mp 1431 2917 18527
intro 18528
dne 18529
mp 927 18524 18530
intro 18531
mp 1432 2917 2917
intro 18533
intro 18534
mp 1434 2917 18535
intro 18536
dne 18537
mp 1432 18532 18538
intro 18539
mp 1434 2917 7052
intro 18541
dne 18542
mp 247 18540 18543
intro 18544
mp 1435 18545 2917
mp 7122 2917 18546
intro 18547
gen 18548
mp 1437 2917 18549
intro 18550
dne 18551
mp 7121 2917 18552
intro 18553
gen 18554
mp 1440 2917 18555
intro 18556
dne 18557
intro 18558
gen 18559
mp 1444 18519 18560
intro 18561
imp 204 89
spec 631 1 2917
spec 630 5 18564
mp 18563 18565 2917
mp 186 2917 18566
intro 18567
dne 18568
intro 18569
gen 18570
gen 18571
mp 1417 18562 18572
intro 18573
* 55 51
= 18575 1
= 4707 5
= 4718 17
= 18575 5
imp 7286 1331
imp 1170 1391
imp 18581 89
imp 18582 89
imp 7292 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
imp 7291 18597
imp 18598 89
imp 18580 18599
imp 18600 89
imp 18579 18601
imp 1502 18602
imp 938 18603
imp 1537 18604
imp 18578 18605
= 1333 112
imp 2525 1331
imp 1896 1391
imp 18609 89
imp 18610 89
imp 2531 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 89
all 18623
imp 18624 89
imp 2530 18625
imp 18626 89
imp 18608 18627
imp 18628 89
imp 1384 18629
imp 1099 18630
imp 1382 18631
imp 12736 18632
imp 18607 18633
all 18634
+ 0 127
= 18636 127
imp 5815 1331
imp 1603 1391
imp 18639 89
imp 18640 89
imp 5821 18641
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
imp 5820 18655
imp 18656 89
imp 18638 18657
imp 18658 89
imp 1384 18659
imp 7484 18660
imp 1382 18661
imp 1358 18662
imp 18637 18663
all 18664
all 18665
imp 5885 1331
imp 2754 1391
imp 18668 89
imp 18669 89
imp 5891 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 5890 18684
imp 18685 89
imp 18667 18686
imp 18687 89
imp 1384 18688
imp 1099 18689
imp 1382 18690
imp 1030 18691
imp 7261 18692
all 18693
all 18694
all 18695
imp 7336 1202
imp 1382 1290
imp 18698 89
imp 18699 89
imp 1247 18700
imp 18701 89
imp 18702 89
imp 7342 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
imp 7341 18717
imp 18718 89
imp 18697 18719
imp 18720 89
imp 1196 18721
imp 1099 18722
imp 1382 18723
imp 1170 18724
imp 7292 18725
all 18726
all 18727
all 18728
all 18729
spec 14358 0 14359
spec 18730 51 18731
spec 18696 5 18732
spec 18666 1 18733
spec 18635 51 18734
spec 18606 1 18735
spec 3 5 2917
mp 18577 18736 18737
mp 952 18738 2917
mp 938 18739 2917
mp 952 18740 2917
* 233 51
= 18742 1
= 18742 52
refl 18575
law 18745
subst 18744 55 1 17134 18746
subst 18743 52 1 8615 18747
mp 18576 18741 18748
mp 7282 2917 18749
intro 18750
gen 18751
mp 987 12643 18752
intro 18753
dne 18754
gen 18755
mp 1413 18574 18756
intro 18757
spec 181 584 2917
= 2920 5
imp 18760 89
all 18761
imp 18762 89
imp 4691 18763
imp 2924 18764
imp 108 8485
imp 7566 18766
all 18767
spec 125 861 2917
spec 18768 267 18769
spec 18765 584 18770
mp 1201 18771 2917
mp 1208 18772 17758
mp 14287 18759 18773
intro 18774
dne 18775
intro 18776
mp 1203 2917 18777
+ 762 584
= 18779 795
imp 10800 8187
imp 18781 89
imp 18782 89
imp 2778 18783
imp 18784 89
imp 18785 89
imp 2754 18786
imp 18787 89
imp 18788 89
imp 18780 18789
imp 18790 89
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
spec 1308 112 2917
+ 591 267
= 18802 762
= 1197 1578
imp 18804 89
all 18805
imp 18806 89
+ 1583 591
= 17 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18807 18813
imp 18814 89
imp 18815 89
imp 1575 18816
imp 18817 89
imp 18818 89
imp 247 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 15639 89
imp 9940 18828
imp 18829 89
imp 18830 89
imp 1638 18831
imp 18832 89
imp 18833 89
imp 18827 18834
imp 18835 89
imp 18836 89
imp 18803 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
spec 18798 17 2917
imp 15631 89
imp 7484 18847
imp 18848 89
imp 18849 89
imp 1170 18850
imp 18851 89
imp 18852 89
imp 7686 18853
imp 18854 89
imp 18855 89
imp 8003 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
spec 18843 5 2917
spec 18859 1 2917
mp 1134 2917 2917
mp 1170 2917 2917
mp 1196 18062 2917
intro 18866
mp 1717 12550 18867
intro 18868
mp 1834 18865 18869
intro 18870
mp 1837 18864 18871
intro 18872
mp 1840 18863 18873
intro 18874
mp 18861 18862 18875
intro 18876
mp 18845 18846 18877
intro 18878
mp 18800 18801 18879
intro 18880
intro 18881
mp 1311 18778 18882
intro 18883
intro 18884
intro 18885
intro 18886
intro 18887
intro 18888
gen 18889
gen 18890
gen 18891
gen 18892
gen 18893
gen 18894
gen 18895
mp 1326 18758 18896
intro 18897
mp 991 2917 12629
spec 181 5 2917
spec 6820 1 6821
spec 4736 5 18901
mp 186 18902 2917
mp 204 18903 2917
mp 14140 18900 18904
intro 18905
dne 18906
intro 18907
mp 1126 18899 18908
intro 18909
intro 18910
gen 18911
gen 18912
mp 1132 18898 18913
intro 18914
imp 1468 89
all 18916
imp 18917 89
imp 988 18918
all 18919
imp 1441 89
all 18921
imp 18922 89
ind 988
spec 18921 51 2917
mp 938 18925 2917
intro 18926
mp 18923 18924 18927
imp 14699 89
all 18929
imp 18930 89
spec 18929 58 2917
s 5367
+ 18933 1
= 18934 2685
imp 18935 89
all 18936
imp 18937 89
+ 2690 5367
= 17 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
imp 18946 89
imp 14688 18947
imp 18948 89
imp 18949 89
imp 247 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 1502 18958
spec 984 5 2917
spec 18959 1 18960
mp 952 18961 2917
mp 982 18932 18962
intro 18963
mp 18931 2917 18964
intro 18965
gen 18966
mp 987 2917 18967
intro 18968
dne 18969
intro 18970
gen 18971
mp 18920 18928 18972
mp 989 18915 18973
intro 18974
* 635 127
s 18976
+ 18977 1
= 18978 2685
imp 18979 89
all 18980
imp 18981 89
+ 2690 18976
= 17 18983
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
imp 18982 18988
imp 18989 89
imp 18990 89
imp 14688 18991
imp 18992 89
imp 18993 89
imp 247 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
* 861 267
s 19003
+ 19004 1
= 19005 6121
imp 19006 89
all 19007
imp 19008 89
+ 6126 19003
= 17 19010
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
imp 19009 19015
imp 19016 89
imp 19017 89
imp 18195 19018
imp 19019 89
imp 19020 89
imp 247 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
= 7 453
imp 19030 89
all 19031
imp 19032 89
* 1 453
+ 19034 5
= 584 19035
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 19033 19040
imp 19041 89
imp 19042 266
imp 6115 19043
all 19044
all 19045
imp 19046 89
imp 19017 19047
imp 19048 89
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 600 266
imp 5704 19055
all 19056
all 19057
imp 19058 89
imp 6198 19059
imp 19060 89
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
* 371 17
= 795 764
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
imp 761 19073
imp 19074 89
imp 19075 266
imp 755 19076
all 19077
all 19078
imp 19079 89
imp 751 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
all 19088
all 19089
spec 787 5 2917
spec 19090 1 19091
spec 785 371 19092
spec 19067 19068 19093
* 1038 584
s 19095
+ 19096 1
= 19097 5710
imp 19098 89
all 19099
imp 19100 89
+ 5715 19095
= 17 19102
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
imp 19101 19107
imp 19108 89
imp 19109 89
imp 5707 19110
imp 19111 89
imp 19112 89
imp 247 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
* 1003 591
s 19122
+ 19123 1
= 19124 4933
imp 19125 89
all 19126
imp 19127 89
+ 4938 19122
= 17 19129
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 19128 19134
imp 19135 89
imp 19136 89
imp 13483 19137
imp 19138 89
imp 19139 89
imp 247 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
= 112 240
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 238 19153
imp 19154 89
= 267 916
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 915 19160
imp 19161 89
imp 6638 19162
imp 5704 19163
all 19164
all 19165
= 112 19102
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19101 19171
imp 19172 89
imp 19173 89
imp 19166 19174
imp 19175 89
imp 19176 89
imp 19155 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
spec 19146 5 2917
spec 19180 1 2917
= 232 7151
imp 19185 89
all 19186
imp 19187 89
+ 7156 51
= 127 19189
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 19188 19194
imp 19195 89
= 304 861
imp 19197 89
all 19198
imp 19199 89
= 304 1038
imp 19201 89
all 19202
imp 19203 89
* 51 127
s 19205
= 7 19206
imp 19207 89
all 19208
imp 19209 89
* 1 19206
+ 19211 5
= 267 19212
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19210 19217
imp 19218 89
imp 19219 7146
imp 19204 19220
spec 19045 0 2917
spec 19221 51 19222
spec 308 267 2917
mp 19200 19223 19224
mp 19196 19225 2917
mp 247 2917 19226
= 5 591
imp 19228 89
* 271 267
s 19230
= 911 19231
imp 19232 89
all 19233
imp 19234 89
* 1 19231
+ 19236 909
= 584 19237
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
imp 19235 19242
imp 19243 89
= 13470 1003
imp 19245 89
all 19246
imp 19247 89
= 12784 1143
imp 19249 89
all 19250
imp 19251 89
* 6758 584
s 19253
= 7 19254
imp 19255 89
all 19256
imp 19257 89
* 1 19254
+ 19259 5
= 591 19260
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 19258 19265
imp 19266 89
* 6758 127
s 19268
= 7 19269
imp 19270 89
all 19271
imp 19272 89
* 1 19269
+ 19274 5
= 267 19275
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
imp 19273 19280
imp 19281 89
imp 19267 19282
imp 19252 19283
imp 771 19042
imp 4927 19285
all 19286
spec 19287 6 2917
spec 19284 58 19288
= 12784 6
imp 19290 89
all 19291
imp 19292 89
imp 4734 19293
spec 175 6 2917
spec 19294 591 19295
mp 1069 19296 2917
mp 19248 19289 19297
* 371 584
s 19299
= 7 19300
imp 19301 89
all 19302
imp 19303 89
* 1 19300
+ 19305 5
= 591 19306
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
imp 19304 19311
imp 19312 89
= 18380 19254
imp 19314 89
all 19315
imp 19316 89
+ 19259 2288
= 591 19318
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
imp 19317 19323
imp 19324 89
imp 19313 19325
imp 4660 19326
* 271 591
s 19328
= 911 19329
imp 19330 89
all 19331
imp 19332 89
* 1 19329
+ 19334 909
= 762 19335
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 19333 19340
imp 19341 89
imp 771 19342
imp 998 19343
all 19344
spec 19345 5 2917
spec 19327 1 19346
mp 1069 19347 2917
all 19287
imp 2017 805
all 19350
all 19351
= 737 1143
imp 19353 89
all 19354
imp 19355 89
imp 696 19313
imp 19356 19357
imp 19352 19358
* 168 795
s 19360
= 7 19361
imp 19362 89
all 19363
imp 19364 89
* 1 19361
+ 19366 5
= 994 19367
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19365 19372
imp 19373 89
imp 19374 771
imp 1683 19375
all 19376
all 19377
imp 19042 771
imp 4927 19379
imp 19378 19380
all 19381
* 168 994
s 19383
= 7 19384
imp 19385 89
all 19386
imp 19387 89
* 1 19384
+ 19389 5
= 1135 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19388 19395
imp 19396 89
imp 19397 804
imp 583 19398
all 19399
all 19400
imp 600 804
imp 812 19402
imp 19401 19403
all 19404
all 19405
* 168 1135
s 19407
= 7 19408
imp 19409 89
all 19410
imp 19411 89
* 1 19408
+ 19413 5
= 1256 19414
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
imp 19412 19419
imp 19420 89
= 994 593
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
imp 590 19426
imp 19427 89
imp 19421 19428
imp 583 19429
all 19430
all 19431
= 762 715
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 713 19437
imp 19438 89
imp 19439 19374
imp 812 19440
imp 19432 19441
all 19442
all 19443
all 19444
* 168 1256
s 19446
= 7 19447
imp 19448 89
all 19449
imp 19450 89
* 1 19447
+ 19452 5
= 1219 19453
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 19451 19458
imp 19459 89
imp 19460 600
imp 583 19461
all 19462
all 19463
imp 819 19397
imp 812 19465
imp 19464 19466
all 19467
all 19468
all 19469
all 19470
= 1248 797
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
imp 794 19476
imp 19477 89
imp 19478 600
imp 583 19479
all 19480
all 19481
= 1256 593
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 590 19487
imp 19488 89
imp 819 19489
imp 812 19490
imp 19482 19491
all 19492
all 19493
all 19494
all 19495
all 19496
spec 828 267 2917
spec 19497 127 19498
spec 19471 112 19499
spec 19445 17 19500
spec 19406 1038 19501
spec 19382 5 19502
spec 19359 1 19503
mp 19349 19504 2917
mp 6115 19505 2917
mp 266 19506 2917
mp 19042 19348 19507
mp 19244 19298 19508
intro 19509
imp 5859 89
imp 19511 4734
imp 121 19512
spec 210 5 2917
spec 19513 591 19514
= 737 6
imp 19516 89
all 19517
imp 19518 89
imp 19519 121
spec 340 5 2917
spec 19520 591 19521
mp 6115 19522 2917
mp 3128 19515 19523
mp 19229 19524 2917
mp 1069 19510 19525
mp 923 2917 19526
intro 19527
* 6 17
s 19529
+ 19530 1
s 6
* 19532 127
s 19533
= 19531 19534
imp 19535 89
all 19536
imp 19537 89
* 1 19534
+ 19539 19529
= 267 19540
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
imp 19538 19545
imp 19546 89
subst 5208 5 591 2917 5216
+ 1145 1
* 2021 127
s 19550
= 19549 19551
imp 19552 89
all 19553
imp 19554 89
* 1 19551
+ 19556 1144
= 267 19557
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19555 19562
imp 19563 89
= 7 14860
imp 19565 89
all 19566
imp 19567 89
* 1 14860
+ 19569 5
= 127 19570
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 19568 19575
imp 19576 89
= 1197 14860
imp 19578 89
all 19579
imp 19580 89
+ 19569 591
= 127 19582
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 19581 19587
imp 19588 89
= 2920 14886
imp 19590 89
all 19591
imp 19592 89
* 1 14886
+ 19594 762
= 267 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 19593 19600
imp 19601 89
= 7 14886
imp 19603 89
all 19604
imp 19605 89
+ 19594 5
= 267 19607
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 19606 19612
imp 19613 89
imp 19614 17841
imp 19602 19615
= 169 10460
imp 19617 89
all 19618
imp 19619 89
* 1 10460
+ 19621 17
= 584 19622
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
imp 19620 19627
imp 19628 89
= 7 10460
imp 19630 89
all 19631
imp 19632 89
+ 19621 5
= 584 19634
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
imp 19633 19639
imp 19640 89
imp 19641 104
imp 19629 19642
all 19643
= 169 19300
imp 19645 89
all 19646
imp 19647 89
+ 19305 17
= 591 19649
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
imp 19648 19654
imp 19655 89
imp 19313 104
imp 19656 19657
all 19658
all 19659
= 762 534
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 532 19665
imp 19666 89
= 762 689
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 688 19672
imp 19673 89
imp 19674 104
imp 19667 19675
all 19676
all 19677
all 19678
spec 702 112 2917
spec 19679 17 19680
spec 19660 591 19681
spec 19644 584 19682
spec 19616 1 19683
* 1003 267
s 19685
= 1197 19686
imp 19687 89
all 19688
imp 19689 89
* 1 19686
+ 19691 591
= 584 19692
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 19690 19697
imp 19698 89
= 2920 1003
imp 19700 89
all 19701
imp 19702 89
= 3030 1143
imp 19704 89
all 19705
imp 19706 89
* 1143 584
s 19708
= 7 19709
imp 19710 89
all 19711
imp 19712 89
* 1 19709
+ 19714 5
= 591 19715
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 19713 19720
imp 19721 89
imp 19722 19614
imp 19707 19723
spec 19287 591 2917
spec 19724 584 19725
spec 92 1038 2917
mp 19703 19726 19727
mp 19699 19728 2917
mp 19589 19684 19729
= 169 497
imp 19731 89
all 19732
imp 19733 89
* 1 497
+ 19735 17
= 267 19736
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 19734 19741
imp 19742 89
subst 19743 5 591 2917 2917
mp 19577 19730 19744
subst 19564 584 1 19745 2917
subst 19547 591 5 19548 19746
mp 923 2917 19747
intro 19748
mp 19229 19528 19749
intro 19750
dne 19751
intro 19752
intro 19753
gen 19754
gen 19755
mp 18195 2917 19756
mp 19017 19757 2917
intro 19758
mp 19020 19227 19759
intro 19760
mp 19023 19184 19761
intro 19762
mp 19182 19183 19763
intro 19764
intro 19765
mp 19046 2917 2917
intro 19767
intro 19768
mp 19048 2917 19769
intro 19770
dne 19771
mp 19046 19766 19772
intro 19773
mp 19017 2917 2917
intro 19775
intro 19776
mp 19048 2917 19777
intro 19778
dne 19779
mp 19017 19774 19780
intro 19781
mp 19049 19782 2917
mp 19148 2917 19783
intro 19784
gen 19785
mp 19051 2917 19786
intro 19787
dne 19788
mp 19121 2917 19789
intro 19790
gen 19791
mp 19054 19094 19792
intro 19793
dne 19794
intro 19795
mp 751 2917 2917
intro 19797
intro 19798
mp 942 2917 19799
intro 19800
dne 19801
mp 751 19796 19802
intro 19803
mp 941 2917 2917
intro 19805
intro 19806
mp 942 2917 19807
intro 19808
dne 19809
mp 941 19804 19810
intro 19811
mp 943 2917 2917
intro 19813
intro 19814
mp 945 2917 19815
intro 19816
dne 19817
mp 943 19812 19818
intro 19819
mp 945 2917 7052
intro 19821
dne 19822
mp 247 19820 19823
intro 19824
mp 946 19825 2917
mp 19029 2917 19826
intro 19827
gen 19828
mp 948 2917 19829
intro 19830
dne 19831
mp 19002 2917 19832
intro 19833
gen 19834
mp 951 2917 19835
intro 19836
dne 19837
intro 19838
gen 19839
gen 19840
mp 985 18975 19841
intro 19842
= 51 240
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
imp 238 19848
imp 19849 89
= 51 259
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
imp 257 19855
imp 19856 89
= 51 916
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
imp 915 19862
imp 19863 89
imp 19857 19864
imp 251 19865
all 19866
all 19867
imp 19850 89
imp 19868 19869
imp 19870 89
imp 19871 89
imp 19850 19872
imp 19873 89
imp 19874 89
all 19875
imp 19876 89
spec 936 51 2917
s 7254
= 232 19879
imp 19880 89
all 19881
imp 19882 89
* 1 19879
+ 19884 51
= 51 19885
imp 19886 89
all 19887
imp 19888 89
imp 19889 89
imp 19883 19890
imp 19891 89
* 168 51
s 19893
= 7 19894
imp 19895 89
all 19896
imp 19897 89
* 1 19894
+ 19899 5
= 51 19900
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
imp 19898 19905
imp 19906 89
* 271 51
s 19908
= 911 19909
imp 19910 89
all 19911
imp 19912 89
* 1 19909
+ 19914 909
= 51 19915
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 19913 19920
imp 19921 89
imp 19907 19922
imp 251 19923
all 19924
all 19925
imp 19892 89
imp 19926 19927
imp 19928 89
imp 19929 89
imp 19892 19930
imp 19931 89
spec 19875 51 2917
+ 231 0
= 19934 19879
spec 19881 0 2917
= 19934 1
+ 51 51
= 1 19879
= 19879 1
= 1 19938
= 19938 1
+ 51 0
s 19943
= 19944 193
refl 19944
law 19946
subst 19945 19943 51 14017 19947
addS 51 0
law 19949
subst 19942 19944 231 19948 19950
refl 19938
law 19952
subst 19941 19938 231 19951 19953
= 19879 193
refl 19879
law 19956
subst 19955 7254 51 7255 19957
subst 19940 231 19938 19954 19958
subst 19939 19879 19938 19959 19957
+ 19938 0
add0 19938
law 19962
= 19934 4755
refl 19934
law 19965
subst 19964 231 19938 19954 19966
subst 19937 19961 19938 19963 19967
subst 19937 19938 19879 19960 19968
mp 19935 19936 19969
intro 19970
mp 19883 2917 19971
* 0 19879
+ 19973 51
= 51 19974
spec 19887 0 2917
= 1 19974
= 19974 1
+ 0 51
spec 3 51 2917
= 19974 4749
= 19973 1
* 0 19938
spec 49 19938 2917
= 19973 48
refl 19973
law 19986
subst 19985 19879 19938 19959 19987
subst 19982 19983 0 19984 19988
refl 19974
law 19990
subst 19981 19973 0 19989 19991
subst 19978 19979 51 19980 19992
subst 19977 19974 51 19993 19991
mp 19975 19976 19994
intro 19995
mp 19889 19972 19996
intro 19997
mp 19892 2917 19998
imp 97 4734
imp 7286 20000
spec 6820 0 6821
spec 20001 5 20002
mp 251 20003 2917
spec 97 5 2917
mp 7260 20004 20005
mp 14140 18900 20006
intro 20007
dne 20008
intro 20009
intro 20010
gen 20011
gen 20012
mp 19926 2917 20013
mp 19892 20014 19998
intro 20015
mp 19929 19999 20016
intro 20017
mp 19932 19933 20018
intro 20019
mp 19877 19878 20020
intro 20021
mp 938 19843 20022
intro 20023
imp 2617 89
all 20025
imp 20026 89
imp 906 20027
all 20028
imp 2599 89
all 20030
imp 20031 89
ind 906
spec 20030 51 2917
spec 302 1 2917
mp 302 20034 20035
intro 20036
mp 20032 20033 20037
imp 2710 89
all 20039
imp 20040 89
spec 20039 4368 2917
s 10054
+ 20043 1
= 20044 2685
imp 20045 89
all 20046
imp 20047 89
+ 2690 10054
= 17 20049
imp 20050 89
all 20051
imp 20052 89
imp 20053 89
imp 20048 20054
imp 20055 89
imp 20056 89
imp 2683 20057
imp 20058 89
imp 20059 89
imp 247 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 2647 20068
imp 755 2867
all 20070
all 20071
imp 20072 849
imp 20073 89
imp 20074 89
imp 247 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
= 6249 874
imp 20084 89
all 20085
imp 20086 89
+ 879 5010
= 17 20088
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 20087 20093
imp 20094 89
imp 20095 89
imp 5168 20096
imp 20097 89
imp 20098 89
imp 247 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 20083 20107
all 20108
spec 902 17 2917
spec 20109 5 20110
spec 20069 1 20111
mp 860 20112 2917
mp 899 20042 20113
intro 20114
mp 20041 2917 20115
intro 20116
gen 20117
mp 905 2917 20118
intro 20119
dne 20120
intro 20121
gen 20122
mp 20029 20038 20123
gen 20124
mp 908 20024 20125
intro 20126
s 10033
+ 20128 1
= 20129 6121
imp 20130 89
all 20131
imp 20132 89
+ 6126 10033
= 17 20134
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
imp 20133 20139
imp 20140 89
imp 20141 89
imp 6118 20142
imp 20143 89
imp 20144 89
imp 247 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20141 19047
imp 20154 89
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
all 20159
spec 19067 4355 19093
s 10042
+ 20162 1
= 20163 5710
imp 20164 89
all 20165
imp 20166 89
+ 5715 10042
= 17 20168
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
imp 20167 20173
imp 20174 89
imp 20175 89
imp 6175 20176
imp 20177 89
imp 20178 89
imp 247 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
s 11988
+ 20188 1
= 20189 4933
imp 20190 89
all 20191
imp 20192 89
+ 4938 11988
= 17 20194
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
imp 20193 20199
imp 20200 89
imp 20201 89
imp 4930 20202
imp 20203 89
imp 20204 89
imp 247 20205
imp 20206 89
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
all 20211
imp 20212 89
= 267 2891
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
imp 2890 20218
imp 20219 89
imp 6638 20220
imp 5704 20221
all 20222
all 20223
= 112 20168
imp 20225 89
all 20226
imp 20227 89
imp 20228 89
imp 20167 20229
imp 20230 89
imp 20231 89
imp 20224 20232
imp 20233 89
imp 20234 89
imp 19155 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
spec 20211 5 2917
spec 20238 1 2917
= 2854 19231
imp 20243 89
all 20244
imp 20245 89
+ 19236 2852
= 584 20247
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
imp 20246 20252
imp 20253 89
spec 19284 10081 19288
mp 19248 20255 19297
= 2886 19254
imp 20257 89
all 20258
imp 20259 89
+ 19259 2884
= 591 20261
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
imp 20260 20266
imp 20267 89
imp 19313 20268
imp 4660 20269
= 4419 19329
imp 20271 89
all 20272
imp 20273 89
+ 19334 4417
= 762 20275
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
imp 20274 20280
imp 20281 89
imp 771 20282
imp 998 20283
all 20284
spec 20285 5 2917
spec 20270 1 20286
mp 1069 20287 2917
mp 19042 20288 19507
mp 20254 20256 20289
intro 20290
mp 1069 20291 19525
mp 2866 2917 20292
intro 20293
* 17 994
s 20295
+ 20296 1
= 20297 19534
imp 20298 89
all 20299
imp 20300 89
+ 19539 20295
= 267 20302
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
imp 20301 20307
imp 20308 89
= 2886 19551
imp 20310 89
all 20311
imp 20312 89
+ 19556 2884
= 267 20314
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
imp 20313 20319
imp 20320 89
subst 20321 584 1 19745 2917
subst 20309 591 5 19548 20322
mp 2866 2917 20323
intro 20324
mp 19229 20294 20325
intro 20326
dne 20327
intro 20328
intro 20329
gen 20330
gen 20331
mp 6118 2917 20332
mp 20141 20333 2917
intro 20334
mp 20144 19227 20335
intro 20336
mp 20147 20242 20337
intro 20338
mp 20240 20241 20339
intro 20340
intro 20341
mp 20154 2917 19769
intro 20343
dne 20344
mp 19046 20342 20345
intro 20346
mp 20141 2917 2917
intro 20348
intro 20349
mp 20154 2917 20350
intro 20351
dne 20352
mp 20141 20347 20353
intro 20354
mp 20155 20355 2917
mp 20213 2917 20356
intro 20357
gen 20358
mp 20157 2917 20359
intro 20360
dne 20361
mp 20187 2917 20362
intro 20363
gen 20364
mp 20160 20161 20365
intro 20366
dne 20367
intro 20368
mp 850 2917 19799
intro 20370
dne 20371
mp 751 20369 20372
intro 20373
mp 848 2917 2917
intro 20375
intro 20376
mp 850 2917 20377
intro 20378
dne 20379
mp 848 20374 20380
intro 20381
mp 851 2917 2917
intro 20383
intro 20384
mp 853 2917 20385
intro 20386
dne 20387
mp 851 20382 20388
intro 20389
mp 853 2917 7052
intro 20391
dne 20392
mp 247 20390 20393
intro 20394
mp 854 20395 2917
mp 20153 2917 20396
intro 20397
gen 20398
mp 856 2917 20399
intro 20400
dne 20401
mp 6111 2917 20402
intro 20403
gen 20404
mp 859 2917 20405
intro 20406
dne 20407
intro 20408
gen 20409
gen 20410
gen 20411
mp 903 20127 20412
intro 20413
* 371 591
s 20415
= 7 20416
imp 20417 89
all 20418
imp 20419 89
* 1 20416
+ 20421 5
= 762 20422
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
imp 20420 20427
imp 20428 89
imp 20429 89
all 20430
imp 804 89
all 20432
imp 20433 89
= 994 259
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 257 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
all 20444
spec 408 584 2917
spec 20445 267 20446
spec 20434 5 20447
= 169 20416
imp 20449 89
all 20450
imp 20451 89
+ 20421 17
= 762 20453
imp 20454 89
all 20455
imp 20456 89
imp 20457 89
imp 20452 20458
imp 20459 89
* 633 762
s 20461
= 7 20462
imp 20463 89
all 20464
imp 20465 89
* 1 20462
+ 20467 5
= 795 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 89
imp 20466 20473
imp 20474 89
* 633 584
s 20476
= 169 20477
imp 20478 89
all 20479
imp 20480 89
* 1 20477
+ 20482 17
= 591 20483
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
imp 20481 20488
imp 20489 89
= 7 20477
imp 20491 89
all 20492
imp 20493 89
+ 20482 5
= 591 20495
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
imp 20494 20500
imp 20501 89
imp 20502 104
imp 20490 20503
* 635 591
s 20505
= 169 20506
imp 20507 89
all 20508
imp 20509 89
* 1 20506
+ 20511 17
= 762 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20510 20517
imp 20518 89
= 7 20506
imp 20520 89
all 20521
imp 20522 89
+ 20511 5
= 762 20524
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
imp 20523 20529
imp 20530 89
imp 20531 104
imp 20519 20532
all 20533
* 371 762
s 20535
= 169 20536
imp 20537 89
all 20538
imp 20539 89
* 1 20536
+ 20541 17
= 795 20542
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
imp 20540 20547
imp 20548 89
= 7 20536
imp 20550 89
all 20551
imp 20552 89
+ 20541 5
= 795 20554
imp 20555 89
all 20556
imp 20557 89
imp 20558 89
imp 20553 20559
imp 20560 89
imp 20561 104
imp 20549 20562
all 20563
all 20564
= 994 534
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 532 20570
imp 20571 89
= 994 689
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
imp 688 20577
imp 20578 89
imp 20579 104
imp 20572 20580
all 20581
all 20582
all 20583
spec 702 267 2917
spec 20584 127 20585
spec 20565 17 20586
spec 20534 1 20587
spec 20504 5 20588
imp 20475 20502
imp 1677 20590
imp 755 19375
all 20592
spec 20593 17 2917
spec 20591 1 20594
mp 2011 20595 2917
mp 20429 20596 2917
mp 6757 20589 20597
mp 6940 20598 2917
subst 20475 1 5 20599 2917
mp 20460 2917 20600
intro 20601
gen 20602
mp 20431 20448 20603
intro 20604
dne 20605
intro 20606
intro 20607
intro 20608
gen 20609
gen 20610
gen 20611
gen 20612
gen 20613
gen 20614
gen 20615
mp 829 20414 20616
intro 20617
imp 436 356
imp 317 20619
all 20620
+ 267 17
+ 20622 1
= 20623 5
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
imp 20621 20628
imp 20629 89
imp 20630 89
imp 317 20631
imp 20632 89
imp 20633 89
all 20634
+ 1871 1
= 20636 5
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
imp 359 20641
imp 20642 89
imp 20643 89
imp 317 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
spec 369 113 2917
spec 20649 5 20650
imp 804 266
imp 1472 20652
all 20653
all 20654
imp 20655 89
imp 1525 20656
imp 20657 89
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
all 20662
imp 20663 89
imp 771 722
imp 755 20665
all 20666
all 20667
imp 20668 89
all 20669
imp 9924 356
imp 317 20671
all 20672
imp 804 722
imp 1472 20674
all 20675
all 20676
imp 20677 89
all 20678
imp 20679 89
imp 5950 20680
imp 20673 20681
imp 317 20682
imp 19374 722
imp 583 20684
all 20685
all 20686
imp 20687 89
all 20688
imp 20689 89
imp 4691 20690
imp 359 20691
imp 317 20692
all 20693
= 1135 593
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 590 20699
imp 20700 89
imp 20701 722
imp 583 20702
all 20703
all 20704
imp 20705 89
all 20706
imp 20707 89
imp 6807 20708
imp 359 20709
imp 317 20710
all 20711
all 20712
spec 735 127 2917
spec 20713 112 20714
spec 20694 17 20715
spec 20683 1 20716
mp 317 20717 2917
mp 20621 20718 2917
= 2355 20622
imp 20720 89
all 20721
imp 20722 89
= 1204 1871
imp 20724 89
all 20725
imp 20726 89
imp 20640 5950
imp 20727 20728
spec 5959 5309 5960
spec 20729 1 20730
= 5309 5309
spec 20721 5 2917
refl 5309
law 20734
mp 20732 20733 20735
intro 20736
mp 20723 20731 20737
mp 20627 20738 2917
mp 9871 20719 20739
imp 19374 266
imp 1069 20741
all 20742
all 20743
imp 20744 89
imp 12724 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
= 634 18933
imp 20754 89
all 20755
imp 20756 89
* 1 18933
+ 20758 127
= 5 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
imp 20757 20764
imp 20765 89
= 127 19035
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 19033 20771
imp 20772 89
= 112 19035
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 19033 20778
imp 20779 89
imp 20773 20780
imp 1472 20781
all 20782
all 20783
imp 20784 89
imp 20766 20785
imp 20786 89
imp 20787 89
all 20788
imp 9924 488
imp 317 20790
all 20791
imp 9049 569
imp 317 20793
all 20794
s 9945
= 169 20796
imp 20797 89
all 20798
imp 20799 89
* 1 20796
+ 20801 17
= 5 20802
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20800 20807
imp 20808 89
= 267 593
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
imp 590 20814
imp 20815 89
imp 20816 607
imp 1069 20817
all 20818
all 20819
imp 20820 89
imp 20809 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 352 20826
imp 20795 20827
imp 565 20828
imp 352 440
imp 317 20830
all 20831
= 5 6933
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
imp 6932 20837
imp 20838 89
= 584 764
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 761 20844
imp 20845 89
= 112 764
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
imp 761 20851
imp 20852 89
imp 20846 20853
imp 583 20854
all 20855
all 20856
imp 20857 89
imp 20839 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 436 20863
imp 20832 20864
imp 432 20865
all 20866
spec 623 1 2917
spec 622 5 20868
spec 20867 112 20869
spec 20829 17 20870
mp 313 20871 2917
mp 20792 20872 2917
= 20636 17
imp 20874 89
all 20875
imp 20876 89
= 113 1871
imp 20878 89
all 20879
imp 20880 89
= 128 9561
imp 20882 89
all 20883
imp 20884 89
+ 9561 1
= 20886 5
imp 20887 89
all 20888
imp 20889 89
imp 20890 707
imp 20885 20891
= 2355 17
imp 20893 89
all 20894
imp 20895 89
imp 108 9871
imp 20896 20897
all 20898
spec 125 17 2917
spec 20899 20622 20900
spec 20892 5 20901
+ 17 267
= 20903 20622
spec 20879 267 2917
spec 9787 267 9788
mp 20904 20905 20906
intro 20907
mp 20881 20902 20908
mp 20877 20909 2917
mp 117 20873 20910
= 2719 1040
imp 20912 89
all 20913
imp 20914 89
+ 1045 584
= 17 20916
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
imp 20915 20921
imp 20922 89
imp 19397 266
imp 1034 20924
all 20925
all 20926
imp 20927 89
imp 20923 20928
imp 20929 89
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
spec 20934 1 2917
imp 804 20780
imp 1472 20938
all 20939
all 20940
imp 20941 89
imp 20766 20942
imp 20943 89
spec 20748 17 2917
mp 20766 2917 2917
= 267 19306
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 19304 20951
imp 20952 89
= 127 19306
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
imp 19304 20958
imp 20959 89
imp 20953 20960
imp 6803 20961
= 267 764
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
imp 761 20967
imp 20968 89
imp 20846 20969
imp 1034 20970
all 20971
spec 20972 5 2917
spec 20962 1 20973
mp 1472 20974 2917
* 371 795
s 20976
= 7 20977
imp 20978 89
all 20979
imp 20980 89
* 1 20977
+ 20982 5
= 994 20983
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
imp 20981 20988
imp 20989 89
imp 20990 20953
imp 6803 20991
imp 19397 20846
imp 1034 20993
all 20994
spec 20995 5 2917
spec 20992 1 20996
mp 1472 20997 2917
mp 804 20998 2917
mp 20773 20975 20999
intro 21000
intro 21001
gen 21002
gen 21003
mp 20941 20946 21004
intro 21005
mp 20944 20945 21006
intro 21007
mp 20750 20937 21008
intro 21009
intro 21010
mp 20784 2917 2917
intro 21012
intro 21013
mp 20786 2917 21014
intro 21015
dne 21016
mp 20784 21011 21017
intro 21018
intro 20946
intro 21020
mp 20786 2917 21021
intro 21022
dne 21023
mp 20766 21019 21024
intro 21025
mp 20787 21026 2917
mp 20936 2917 21027
intro 21028
gen 21029
mp 20789 20911 21030
intro 21031
dne 21032
mp 20753 2917 21033
intro 21034
gen 21035
mp 20670 20740 21036
intro 21037
dne 21038
intro 21039
mp 20627 2917 2917
intro 21041
intro 21042
mp 20629 2917 21043
intro 21044
dne 21045
mp 20627 21040 21046
intro 21047
mp 20621 2917 2917
intro 21049
intro 21050
mp 20629 2917 21051
intro 21052
dne 21053
mp 20621 21048 21054
intro 21055
mp 20630 2917 2917
intro 21057
intro 21058
mp 20632 2917 21059
intro 21060
dne 21061
mp 20630 21056 21062
intro 21063
mp 317 2917 2917
intro 21065
intro 21066
mp 20632 2917 21067
intro 21068
dne 21069
mp 317 21064 21070
intro 21071
mp 20633 21072 2917
mp 20664 2917 21073
intro 21074
gen 21075
mp 20635 20651 21076
intro 21077
dne 21078
gen 21079
gen 21080
gen 21081
gen 21082
mp 788 20618 21083
intro 21084
= 169 127
imp 21086 89
all 21087
imp 21088 89
imp 771 20780
imp 21089 21090
all 21091
all 21092
imp 21093 89
all 21094
imp 21095 89
imp 352 21096
all 21097
spec 21097 5 2917
spec 92 5 2917
mp 4392 21099 21100
intro 21101
= 169 633
imp 21103 89
all 21104
imp 21105 89
imp 21106 21090
all 21107
all 21108
imp 21109 89
all 21110
imp 21111 89
imp 495 21112
imp 21097 21113
all 21114
imp 251 723
all 21116
all 21117
imp 21118 89
all 21119
imp 21120 89
imp 7260 21121
ind 21097
= 0 259
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 257 21128
imp 21129 89
imp 19042 21130
imp 251 21131
all 21132
all 21133
spec 21119 0 2917
mp 21134 21135 20013
intro 21136
intro 21137
mp 21122 21123 21138
mp 352 2917 2917
= 169 635
imp 21141 89
all 21142
imp 21143 89
imp 804 607
imp 21144 21145
all 21146
all 21147
imp 21148 89
all 21149
imp 21150 89
imp 19313 89
all 21152
imp 771 89
all 21154
imp 21155 89
= 795 259
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 257 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
all 21166
spec 408 267 2917
spec 21167 127 21168
spec 21156 5 21169
imp 19374 20853
imp 865 21171
all 21172
all 21173
imp 21174 89
all 21175
imp 21176 89
* 633 267
s 21178
= 169 21179
imp 21180 89
all 21181
imp 21182 89
* 1 21179
+ 21184 17
= 5 21185
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 21183 21190
imp 21191 89
imp 20969 20853
imp 755 21193
all 21194
all 21195
imp 21196 89
imp 21192 21197
imp 21198 89
imp 21199 89
all 21200
= 304 267
imp 21202 89
all 21203
imp 21204 89
= 59 584
imp 21206 89
all 21207
imp 21208 89
imp 9924 21209
imp 317 21210
all 21211
* 635 584
s 21213
= 169 21214
imp 21215 89
all 21216
imp 21217 89
* 1 21214
+ 21219 17
= 5 21220
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
imp 21218 21225
imp 21226 89
= 584 797
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
imp 794 21232
imp 21233 89
= 112 797
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 794 21239
imp 21240 89
imp 21234 21241
imp 1472 21242
all 21243
all 21244
imp 21245 89
imp 21227 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
imp 9924 21251
imp 21212 21252
imp 21205 21253
= 59 591
imp 21255 89
all 21256
imp 21257 89
imp 352 21258
imp 317 21259
all 21260
= 5 20453
imp 21262 89
all 21263
imp 21264 89
imp 21265 89
imp 20452 21266
imp 21267 89
= 591 19367
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
imp 19365 21273
imp 21274 89
= 112 19367
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
imp 19365 21280
imp 21281 89
imp 21275 21282
imp 583 21283
all 21284
all 21285
imp 21286 89
imp 21268 21287
imp 21288 89
imp 21289 89
all 21290
imp 21291 89
imp 9049 21292
imp 21261 21293
imp 4823 21294
all 21295
= 762 593
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 590 21301
imp 21302 89
imp 21303 607
imp 583 21304
all 21305
all 21306
imp 21307 89
imp 579 21308
imp 21309 89
imp 21310 89
all 21311
imp 21312 89
imp 352 21313
imp 572 21314
imp 565 21315
all 21316
all 21317
spec 623 5 2917
spec 21318 112 21319
spec 21296 17 21320
spec 21254 1 21321
mp 432 21322 2917
imp 4695 21209
imp 317 21324
spec 21325 1 2917
mp 317 21326 2917
imp 9871 108
imp 12668 21328
spec 125 1 2917
spec 124 112 21330
spec 21329 267 21331
mp 436 21332 2917
mp 7430 21333 2917
mp 9049 21327 21334
intro 21335
intro 21336
gen 21337
mp 443 21323 21338
= 2926 127
imp 21340 89
all 21341
imp 21342 89
imp 6807 108
imp 3128 21344
spec 124 584 21330
spec 21345 112 21346
* 633 591
s 21348
= 7 21349
imp 21350 89
all 21351
imp 21352 89
* 1 21349
+ 21354 5
= 762 21355
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
imp 21353 21360
imp 21361 89
imp 21362 6023
imp 804 6041
all 21364
= 8 994
imp 21366 89
all 21367
imp 21368 89
imp 20441 21369
all 21370
all 21371
spec 628 584 2917
spec 21372 267 21373
spec 21365 17 21374
spec 21363 1 21375
mp 19313 21376 2917
mp 4695 21347 21377
mp 21343 21378 2917
mp 436 21339 21379
imp 19397 21241
imp 2680 21381
all 21382
all 21383
imp 21384 89
all 21385
imp 21386 89
spec 21385 1 2917
= 5 267
imp 21389 89
= 737 591
imp 21391 89
all 21392
imp 21393 89
= 584 20554
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
imp 20553 21399
imp 21400 89
= 127 20554
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 20553 21406
imp 21407 89
imp 21401 21408
imp 21394 21409
= 267 19367
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 19365 21415
imp 21416 89
imp 21275 21417
imp 1069 21418
all 21419
spec 21420 5 2917
spec 21410 1 21421
mp 755 21422 2917
* 371 994
s 21424
= 7 21425
imp 21426 89
all 21427
imp 21428 89
* 1 21425
+ 21430 5
= 1135 21431
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
imp 21429 21436
imp 21437 89
imp 21438 21401
imp 21394 21439
imp 19421 21275
imp 1069 21441
all 21442
spec 21443 5 2917
spec 21440 1 21444
mp 755 21445 2917
mp 19374 21446 2917
mp 20969 21423 21447
intro 21448
spec 19513 267 19514
spec 19520 267 19521
mp 865 21451 2917
mp 12229 21450 21452
mp 21390 21453 2917
mp 755 21449 21454
mp 20853 2917 21455
intro 21456
* 6 762
s 21458
= 169 21459
imp 21460 89
all 21461
imp 21462 89
* 1 21459
+ 21464 17
= 127 21465
imp 21466 89
all 21467
imp 21468 89
imp 21469 89
imp 21463 21470
imp 21471 89
subst 5208 5 267 2917 5216
* 861 795
s 21474
= 7 21475
imp 21476 89
all 21477
imp 21478 89
* 1 21475
+ 21480 5
= 994 21481
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
imp 21479 21486
imp 21487 89
* 1038 762
s 21489
= 7 21490
imp 21491 89
all 21492
imp 21493 89
* 1 21490
+ 21495 5
= 127 21496
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
imp 21494 21501
imp 21502 89
= 634 21475
imp 21504 89
all 21505
imp 21506 89
+ 21480 127
= 994 21508
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 21507 21513
imp 21514 89
* 1038 994
s 21516
= 1002 21517
imp 21518 89
all 21519
imp 21520 89
* 1 21517
+ 21522 267
= 1135 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21521 21528
imp 21529 89
= 7 21517
imp 21531 89
all 21532
imp 21533 89
+ 21522 5
= 1135 21535
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21534 21540
imp 21541 89
imp 21542 4913
imp 21530 21543
* 1003 1135
s 21545
= 169 21546
imp 21547 89
all 21548
imp 21549 89
* 1 21546
+ 21551 17
= 1256 21552
imp 21553 89
all 21554
imp 21555 89
imp 21556 89
imp 21550 21557
imp 21558 89
= 7 21546
imp 21560 89
all 21561
imp 21562 89
+ 21551 5
= 1256 21564
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
imp 21563 21569
imp 21570 89
imp 21571 104
imp 21559 21572
all 21573
* 371 1256
s 21575
= 169 21576
imp 21577 89
all 21578
imp 21579 89
* 1 21576
+ 21581 17
= 1219 21582
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 21580 21587
imp 21588 89
= 7 21576
imp 21590 89
all 21591
imp 21592 89
+ 21581 5
= 1219 21594
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
imp 21593 21599
imp 21600 89
imp 21601 104
imp 21589 21602
all 21603
all 21604
= 1248 534
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
imp 532 21610
imp 21611 89
= 1248 689
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
imp 688 21617
imp 21618 89
imp 21619 104
imp 21612 21620
all 21621
all 21622
all 21623
spec 702 795 2917
spec 21624 762 21625
spec 21605 267 21626
spec 21574 112 21627
spec 21544 1 21628
mp 21515 21629 2917
mp 21488 21630 2917
subst 21503 112 1 21631 2917
intro 21632
* 6 994
s 21634
= 169 21635
imp 21636 89
all 21637
imp 21638 89
* 1 21635
+ 21640 17
= 1135 21641
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 21639 21646
imp 21647 89
subst 17881 267 5 21473 17941
subst 21648 5 267 21649 2917
mp 21488 21633 21650
subst 21472 267 5 21473 21651
mp 20853 2917 21652
intro 21653
mp 21390 21457 21654
intro 21655
dne 21656
intro 21657
intro 21658
gen 21659
gen 21660
mp 21174 21388 21661
intro 21662
intro 21663
mp 21196 2917 2917
intro 21665
intro 21666
mp 21198 2917 21667
intro 21668
dne 21669
mp 21196 21664 21670
intro 21671
mp 21192 2917 2917
intro 21673
intro 21674
mp 21198 2917 21675
intro 21676
dne 21677
mp 21192 21672 21678
intro 21679
mp 21199 21680 2917
mp 21387 2917 21681
intro 21682
gen 21683
mp 21201 21380 21684
intro 21685
dne 21686
mp 21177 2917 21687
intro 21688
gen 21689
mp 21153 21170 21690
intro 21691
dne 21692
mp 21151 2917 21693
intro 21694
gen 21695
mp 21095 21140 21696
intro 21697
dne 21698
intro 21699
= 25 168
imp 21701 89
all 21702
imp 21703 89
imp 186 108
imp 21704 21705
spec 124 193 21330
spec 21706 17 21707
spec 102 1 2917
mp 102 21708 21709
mp 495 21710 2917
mp 352 21700 21711
intro 21712
intro 21713
gen 21714
mp 21115 21139 21715
mp 21098 21102 21716
intro 21717
intro 21718
intro 21719
gen 21720
gen 21721
gen 21722
gen 21723
mp 736 21085 21724
intro 21725
+ 542 5
= 21727 267
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 688 21732
imp 21733 89
+ 542 17
= 21735 267
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
imp 532 21740
imp 21741 89
= 737 21179
imp 21743 89
all 21744
imp 21745 89
* 21179 1
+ 21747 112
= 21748 584
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 21746 21753
imp 21754 89
= 7 21179
imp 21756 89
all 21757
imp 21758 89
+ 21747 5
= 21760 584
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
imp 21759 21765
imp 21766 89
imp 21767 5859
imp 21755 21768
* 21214 1
+ 21770 17
= 21771 591
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 21218 21776
imp 21777 89
= 7 21214
imp 21779 89
all 21780
imp 21781 89
+ 21770 5
= 21783 591
imp 21784 89
all 21785
imp 21786 89
imp 21787 89
imp 21782 21788
imp 21789 89
imp 21790 104
imp 21778 21791
all 21792
= 659 762
imp 21794 89
all 21795
imp 21796 89
imp 21797 89
imp 658 21798
imp 21799 89
= 377 762
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
imp 375 21805
imp 21806 89
imp 21807 104
imp 21800 21808
all 21809
all 21810
spec 678 127 2917
spec 21811 252 21812
spec 21793 5 21813
spec 21769 1 21814
+ 21184 5
= 584 21816
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
imp 21759 21821
imp 21822 89
imp 21823 21767
* 586 1
+ 21825 5
= 21826 591
imp 21827 89
all 21828
imp 21829 89
imp 21830 89
imp 590 21831
imp 21832 89
imp 600 21833
all 21834
= 762 259
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
imp 257 21840
imp 21841 89
= 391 762
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
imp 257 21847
imp 21848 89
imp 21842 21849
all 21850
all 21851
spec 683 127 2917
spec 21852 112 21853
spec 21835 17 21854
spec 21824 5 21855
mp 541 21856 2917
mp 21742 21815 21857
spec 21824 1 21855
mp 696 21859 2917
mp 21734 21858 21860
intro 21861
intro 21862
gen 21863
gen 21864
gen 21865
gen 21866
gen 21867
mp 703 21726 21868
intro 21869
mp 257 2917 2917
intro 21871
intro 21872
mp 265 2917 21873
intro 21874
dne 21875
mp 257 2917 21876
mp 263 2917 2917
intro 21878
intro 21879
mp 265 2917 21880
intro 21881
dne 21882
spec 21737 1 2917
* 500 5
+ 21885 17
= 21886 1
subst 9037 127 259 2917 9059
= 21886 42
= 542 533
spec 66 253 2917
spec 21890 1 21891
refl 391
law 21893
subst 21889 390 258 21892 21894
subst 21887 259 127 21888 21895
mp 392 21884 21896
intro 21897
mp 21739 2917 21898
intro 21899
gen 21900
mp 262 21883 21901
intro 21902
dne 21903
mp 395 21877 21904
intro 21905
intro 21906
gen 21907
gen 21908
gen 21909
gen 21910
mp 684 21870 21911
intro 21912
imp 645 89
all 21914
+ 640 17
= 641 21916
= 5617 9106
imp 21918 14389
spec 18034 17 18035
spec 21919 640 21920
+ 6615 127
= 21922 1
+ 14856 112
+ 6615 112
= 21924 21925
imp 352 5859
imp 121 21927
spec 214 5 2917
spec 21928 1 21929
= 737 635
imp 21931 89
all 21932
imp 21933 89
+ 1476 112
= 21935 584
+ 14856 127
= 21937 584
imp 21938 204
imp 21936 21939
imp 13306 21940
+ 1073 127
= 21942 591
+ 15751 267
= 21944 591
imp 21945 204
imp 21943 21946
imp 13413 21947
all 21948
= 2719 1003
imp 21950 89
all 21951
imp 21952 89
+ 1039 267
= 21954 762
+ 15600 17
= 21956 762
imp 21957 204
imp 21955 21958
imp 21953 21959
all 21960
all 21961
+ 1004 112
= 21963 795
* 1003 1
+ 21965 17
= 21966 795
imp 21967 204
imp 21964 21968
imp 13698 21969
all 21970
all 21971
all 21972
= 641 994
= 644 994
imp 21975 204
imp 21974 21976
imp 639 21977
all 21978
all 21979
all 21980
all 21981
spec 653 267 2917
spec 21982 127 21983
spec 21973 17 21984
spec 21962 112 21985
spec 21949 1 21986
spec 21941 5 21987
mp 21934 21988 2917
mp 645 21989 2917
mp 642 21990 2917
mp 108 21930 21991
= 21922 584
= 21924 584
imp 21994 352
imp 21993 21995
imp 9290 21996
+ 1073 267
= 21998 591
+ 15751 127
= 22000 591
imp 22001 204
imp 21999 22002
imp 9386 22003
all 22004
+ 1039 584
= 22006 762
imp 22007 21958
imp 13605 22008
all 22009
all 22010
spec 21973 112 21984
spec 22011 17 22012
spec 22005 5 22013
spec 21997 1 22014
mp 639 22015 2917
mp 642 22016 2917
mp 645 22017 2917
mp 204 21992 22018
subst 5208 5 1 22019 5216
subst 4681 1 5 22020 4702
refl 21916
law 22022
subst 21926 5 1 22021 22023
= 1 21935
refl 644
law 22026
subst 22025 644 267 2917 22027
subst 7597 644 21916 22024 22028
subst 21923 267 21916 22029 2917
mp 21917 21921 22030
mp 6515 2917 22031
intro 22032
gen 22033
mp 21915 2917 22034
intro 22035
dne 22036
mp 37 2917 22037
intro 22038
gen 22039
mp 662 2917 22040
intro 22041
dne 22042
intro 22043
mp 670 2917 2917
intro 22045
intro 22046
mp 672 2917 22047
intro 22048
dne 22049
mp 670 22044 22050
intro 22051
mp 375 2917 2917
intro 22053
intro 22054
mp 672 2917 22055
intro 22056
dne 22057
mp 375 22052 22058
intro 22059
mp 673 22060 2917
intro 22061
mp 663 2917 2917
intro 22063
intro 22064
mp 665 2917 22065
intro 22066
dne 22067
mp 663 22062 22068
intro 22069
mp 658 2917 2917
intro 22071
intro 22072
mp 665 2917 22073
intro 22074
dne 22075
mp 658 22070 22076
intro 22077
mp 666 22078 2917
intro 22079
intro 22080
gen 22081
gen 22082
gen 22083
gen 22084
mp 679 21913 22085
intro 22086
s 21922
+ 22088 1
= 22089 21922
imp 22090 89
all 22091
imp 22092 89
spec 181 641 2917
+ 21935 1
= 22095 21922
imp 22096 89
all 22097
imp 22098 89
= 22089 21935
imp 22100 89
all 22101
imp 22102 89
+ 6978 267
s 22104
+ 22105 1
+ 5665 127
= 22106 22107
imp 22108 89
all 22109
imp 22110 89
+ 22107 1
= 22112 5
imp 22113 89
all 22114
imp 22115 89
= 22106 5
imp 22117 89
all 22118
imp 22119 89
imp 22116 22120
imp 22111 22121
* 1038 127
+ 22123 584
s 22124
+ 22125 1
= 22126 17
imp 22127 89
all 22128
imp 22129 89
= 22126 5
imp 22131 89
all 22132
imp 22133 89
imp 108 22134
imp 22130 22135
all 22136
s 641
spec 125 22138 2917
spec 22137 644 22139
spec 22122 641 22140
+ 6615 635
+ 22142 1
= 22143 21935
imp 22144 89
all 22145
imp 22146 89
= 22089 22142
imp 22148 89
all 22149
imp 22150 89
+ 6978 861
= 22106 22152
imp 22153 89
all 22154
imp 22155 89
+ 22152 1
= 22157 5
imp 22158 89
all 22159
imp 22160 89
imp 22161 22120
imp 22156 22162
+ 640 633
spec 22137 22164 22139
spec 22163 644 22165
+ 6615 633
+ 22167 1
= 22168 22142
imp 22169 89
all 22170
imp 22171 89
= 22089 22167
imp 22173 89
all 22174
imp 22175 89
+ 6978 635
= 22106 22177
imp 22178 89
all 22179
imp 22180 89
+ 22177 1
= 22182 5
imp 22183 89
all 22184
imp 22185 89
imp 22186 22120
imp 22181 22187
+ 640 371
spec 22137 22189 22139
spec 22188 22164 22190
= 22138 22189
= 22088 1
imp 22193 22120
spec 110 22138 2917
spec 22194 22189 22195
= 1 22167
addS 640 112
law 22198
refl 22189
law 22200
subst 22197 22189 22138 22199 22201
mp 22192 22196 22202
mp 22176 22191 22203
+ 6615 1
= 22205 6615
imp 22206 89
all 22207
imp 22208 89
+ 6978 1
= 22210 6978
imp 22211 89
all 22212
imp 22213 89
+ 6978 5
= 22182 22215
imp 22216 89
all 22217
imp 22218 89
imp 9919 22219
imp 22214 22220
+ 22123 1
= 22222 22123
imp 22223 89
all 22224
imp 22225 89
+ 22123 17
+ 22227 1
+ 22123 5
= 22228 22229
imp 22230 89
all 22231
imp 22232 89
imp 108 22233
imp 22226 22234
all 22235
+ 19685 1
= 22237 112
imp 22238 89
all 22239
imp 22240 89
+ 19685 17
+ 22242 1
= 22243 135
imp 22244 89
all 22245
imp 22246 89
imp 108 22247
imp 22241 22248
all 22249
all 22250
spec 144 640 2917
spec 22251 640 22252
spec 22236 371 22253
spec 22221 633 22254
spec 92 640 2917
mp 22209 22255 22256
mp 639 22257 2917
mp 22172 22204 22258
mp 22151 22166 22259
+ 1476 1
= 22261 21935
imp 22262 89
all 22263
imp 22264 89
= 22143 1476
imp 22266 89
all 22267
imp 22268 89
= 22157 5665
imp 22270 89
all 22271
imp 22272 89
= 5666 5
imp 22274 89
all 22275
imp 22276 89
imp 22277 22161
imp 22273 22278
+ 22123 1038
+ 22280 1
= 22281 17
imp 22282 89
all 22283
imp 22284 89
= 22281 5
imp 22286 89
all 22287
imp 22288 89
imp 108 22289
imp 22285 22290
all 22291
spec 125 22164 2917
spec 22292 643 22293
spec 22279 644 22294
* 635 168
+ 22296 1
= 22297 1476
imp 22298 89
all 22299
imp 22300 89
= 22143 22296
imp 22302 89
all 22303
imp 22304 89
* 861 371
= 22157 22306
imp 22307 89
all 22308
imp 22309 89
+ 22306 1
= 22311 5
imp 22312 89
all 22313
imp 22314 89
imp 22315 22161
imp 22310 22316
* 633 6
spec 22292 22318 22293
spec 22317 643 22319
= 22164 22318
= 22142 1
imp 22322 22161
spec 110 22164 2917
spec 22323 22318 22324
= 1 22296
mulS 633 5
law 22327
refl 22318
law 22329
subst 22326 22318 22164 22328 22330
mp 22321 22325 22331
mp 22305 22320 22332
= 22311 1073
imp 22334 89
all 22335
imp 22336 89
imp 4734 22337
imp 6977 22338
= 1197 1038
imp 22340 89
all 22341
imp 22342 89
= 5676 1039
imp 22344 89
all 22345
imp 22346 89
imp 108 22347
imp 22343 22348
all 22349
* 1003 17
+ 22351 1
= 22352 148
imp 22353 89
all 22354
imp 22355 89
imp 108 22356
imp 9469 22357
all 22358
all 22359
spec 157 633 2917
spec 22360 633 22361
spec 22350 6 22362
spec 22339 1 22363
mp 6973 22364 7011
mp 186 22365 2917
mp 22301 22333 22366
mp 22269 22295 22367
= 644 644
spec 22263 17 2917
mp 22369 22370 22027
intro 22371
mp 22265 22368 22372
mp 22147 22260 22373
mp 22103 22141 22374
= 644 641
= 21935 1
imp 22377 22116
spec 110 644 2917
spec 22378 641 22379
= 1 21922
refl 641
law 22382
subst 22381 641 267 2917 22383
subst 22377 267 641 22384 2917
mp 22376 22380 22385
mp 22099 22375 22386
mp 22093 22094 22387
intro 22388
mp 186 22389 18566
intro 22390
dne 22391
intro 22392
intro 22393
intro 22394
gen 22395
gen 22396
gen 22397
gen 22398
gen 22399
gen 22400
mp 654 22087 22401
intro 22402
imp 4681 89
spec 210 1 2917
spec 209 5 22405
mp 204 22406 12584
subst 4681 1 5 2917 4702
mp 104 5862 22408
mp 108 2917 22409
intro 22410
mp 22404 22407 22411
intro 22412
gen 22413
gen 22414
mp 632 22403 22415
intro 22416
+ 5 258
= 22418 127
spec 12666 258 2917
* 5 500
+ 17 22421
= 22422 1
= 25 42
spec 15 5 2917
spec 22424 258 22425
subst 22423 259 127 21888 22426
mp 22419 22420 22427
intro 22428
mp 12668 2917 22429
intro 22430
gen 22431
mp 262 21883 22432
intro 22433
dne 22434
intro 22435
gen 22436
gen 22437
gen 22438
gen 22439
mp 629 22417 22440
intro 22441
* 6 267
s 22443
* 22444 1
* 21179 17
s 22446
= 22445 22447
imp 22448 89
all 22449
imp 22450 89
imp 13972 22451
all 22452
imp 22453 89
all 22454
imp 204 440
imp 317 22456
all 22457
* 6 584
s 22459
* 22460 1
* 19300 17
s 22462
= 22461 22463
imp 22464 89
all 22465
imp 22466 89
imp 495 22467
all 22468
imp 22469 89
all 22470
imp 22471 89
imp 22458 22472
imp 432 22473
spec 514 17 2917
spec 22474 5 22475
mp 565 22476 2917
mp 572 22477 2917
+ 21184 112
= 5 22479
imp 22480 89
all 22481
imp 22482 89
imp 22483 89
imp 21746 22484
imp 22485 89
imp 771 20853
imp 755 22487
all 22488
all 22489
imp 22490 89
imp 22486 22491
imp 22492 89
imp 22493 89
all 22494
imp 22495 89
s 21885
* 499 267
+ 22498 17
* 22497 22499
+ 267 22500
= 22501 534
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 532 22506
imp 22507 89
* 21214 112
s 22509
* 21213 591
+ 22511 127
* 22510 22512
+ 591 22513
= 22514 593
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
imp 590 22519
imp 22520 89
imp 600 22521
imp 583 22522
all 22523
all 22524
imp 22525 89
imp 22508 22526
imp 22527 89
s 390
* 252 127
+ 22530 5
* 22529 22531
+ 127 22532
spec 22494 22533 2917
= 25 499
imp 22535 89
all 22536
imp 22537 89
imp 121 19519
spec 175 5 2917
spec 22539 252 22540
= 128 499
imp 22542 89
all 22543
imp 22544 89
imp 9871 121
imp 13222 22546
= 128 17
imp 22548 89
all 22549
imp 22550 89
imp 108 707
imp 22551 22552
all 22553
spec 125 5 2917
spec 22554 112 22555
spec 22547 252 22556
mp 13022 22557 2917
+ 19205 1
= 22559 499
imp 22560 89
all 22561
imp 22562 89
= 128 19205
imp 22564 89
all 22565
imp 22566 89
* 51 267
= 2355 22568
imp 22569 89
all 22570
imp 22571 89
+ 22568 1
= 22573 5
imp 22574 89
all 22575
imp 22576 89
imp 22577 9871
imp 22572 22578
= 1204 17
imp 22580 89
all 22581
imp 22582 89
imp 108 5950
imp 22583 22584
all 22585
spec 125 112 2917
spec 22586 7150 22587
spec 22579 252 22588
= 112 7150
imp 4913 9871
spec 110 112 2917
spec 22591 7150 22592
= 1 19205
spec 56 112 2917
refl 7150
law 22596
subst 22594 7150 112 22595 22597
mp 22590 22593 22598
mp 22567 22589 22599
= 22573 640
imp 22601 89
all 22602
imp 22603 89
imp 9871 22604
imp 14719 22605
= 304 635
imp 22607 89
all 22608
imp 22609 89
+ 5586 1
= 22611 1476
imp 22612 89
all 22613
imp 22614 89
imp 108 22615
imp 22610 22616
all 22617
= 22611 148
imp 22619 89
all 22620
imp 22621 89
imp 108 22622
imp 565 22623
all 22624
all 22625
spec 157 51 2917
spec 22626 168 22627
spec 22618 112 22628
spec 22606 112 22629
mp 14715 22630 14728
spec 92 112 2917
mp 13805 22631 22632
mp 22563 22600 22633
mp 22545 22558 22634
mp 22538 22541 22635
mp 532 2917 22636
* 1 22531
+ 22638 127
* 22639 253
+ 22640 5
= 22533 22641
spec 22503 22639 2917
s 542
* 22644 22499
+ 267 22645
* 1 22499
+ 22647 267
* 22648 500
+ 22649 17
= 22646 22650
s 21747
* 21178 584
+ 22653 5
* 22652 22654
+ 584 22655
* 1 22654
+ 22657 584
* 22658 21179
+ 22659 5
= 22656 22660
all 22661
s 21770
* 21213 17
+ 22664 5
* 22663 22665
+ 17 22666
* 1 22665
+ 22668 17
* 22669 21214
+ 22670 5
= 22667 22671
all 22672
all 22673
spec 527 252 2917
spec 22674 127 22675
spec 22662 5 22676
spec 22651 1 22677
mp 22642 22643 22678
intro 22679
mp 22505 22637 22680
intro 22681
mp 22508 2917 22682
= 21825 22513
imp 22684 89
all 22685
imp 22686 89
* 20416 1
= 22688 5
imp 22689 89
all 22690
imp 22691 89
= 3993 20453
imp 22693 89
all 22694
imp 22695 89
imp 22696 89
imp 20452 22697
imp 22698 89
imp 22692 22699
imp 20460 22700
+ 22653 112
* 22447 22702
= 169 20462
imp 22704 89
all 22705
imp 22706 89
+ 20467 17
= 795 22708
imp 22709 89
all 22710
imp 22711 89
imp 22712 89
imp 22707 22713
imp 22714 89
* 20462 1
= 22716 5
imp 22717 89
all 22718
imp 22719 89
+ 795 5
= 22721 22708
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
imp 22707 22726
imp 22727 89
imp 22720 22728
imp 22715 22729
all 22730
= 169 20977
imp 22732 89
all 22733
imp 22734 89
+ 20982 17
= 994 22736
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
imp 22735 22741
imp 22742 89
* 20977 1
= 22744 5
imp 22745 89
all 22746
imp 22747 89
+ 994 5
= 22749 22736
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
imp 22735 22754
imp 22755 89
imp 22748 22756
imp 22743 22757
all 22758
all 22759
= 1135 534
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
imp 532 22765
imp 22766 89
+ 1135 5
= 22768 534
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
imp 532 22773
imp 22774 89
imp 546 22775
imp 22767 22776
all 22777
all 22778
all 22779
spec 560 584 2917
spec 22780 267 22781
spec 22760 5 22782
spec 22731 1 22783
spec 22701 22703 22784
mp 600 22785 2917
= 21825 22510
imp 22787 89
all 22788
imp 22789 89
* 861 591
s 22791
* 22792 127
s 22793
= 22688 22794
imp 22795 89
all 22796
imp 22797 89
* 22794 5
= 22688 22799
imp 22800 89
all 22801
imp 22802 89
imp 22798 22803
= 22716 17
imp 22805 89
all 22806
imp 22807 89
= 22716 69
imp 22809 89
all 22810
imp 22811 89
imp 22808 22812
all 22813
spec 337 22444 2917
spec 22814 22447 22815
spec 22804 22702 22816
= 7 584
imp 22818 89
all 22819
imp 22820 89
* 6 591
s 22822
* 22823 1
= 22824 22794
imp 22825 89
all 22826
imp 22827 89
imp 22821 22828
spec 22829 5 2917
mp 583 22830 2917
mp 22790 22817 22831
mp 22687 22786 22832
intro 22833
intro 22834
gen 22835
gen 22836
mp 22525 22683 22837
intro 22838
mp 22528 22534 22839
intro 22840
mp 22496 2917 22841
intro 22842
gen 22843
mp 22455 22478 22844
intro 22845
dne 22846
intro 22847
intro 22848
intro 22849
gen 22850
gen 22851
gen 22852
gen 22853
mp 624 22442 22854
intro 22855
mp 532 2917 2917
intro 22857
intro 22858
mp 540 2917 22859
intro 22860
dne 22861
mp 532 2917 22862
mp 538 2917 2917
intro 22864
intro 22865
mp 540 2917 22866
intro 22867
dne 22868
+ 584 17
= 22870 22479
imp 22871 89
all 22872
imp 22873 89
= 21747 17
imp 22875 89
all 22876
+ 21219 127
= 1567 22878
imp 22879 89
all 22880
imp 22881 89
* 8 21179
+ 22883 112
= 22870 22884
spec 22880 8 2917
* 18 21214
+ 22887 127
= 9106 22888
* 5 21179
+ 22890 112
subst 17768 584 22891 2917 17877
* 17 21214
+ 22893 127
+ 22894 1
= 22895 22888
* 21214 5
= 1 22897
refl 21747
law 22899
subst 22898 21747 17 2917 22900
subst 6517 17 21747 22901 6525
+ 22894 22897
= 22903 1
* 1 15990
+ 268 112
+ 15991 22906
+ 5 22907
+ 5194 22908
+ 22905 22909
+ 1 22910
= 1 22888
= 22888 1
+ 15991 268
+ 5 22914
+ 5194 22915
+ 22905 22916
+ 1 22917
+ 22918 112
+ 16010 4914
+ 17 22920
+ 2570 22921
+ 17168 22922
+ 5 22923
+ 22924 127
= 22925 1
+ 22917 112
+ 1 22927
+ 22923 127
+ 5 22929
= 22930 8
= 22929 1
+ 22916 112
+ 22905 22933
+ 22922 127
+ 17168 22935
+ 17168 1
= 22936 22937
= 22935 1
+ 22915 112
+ 5194 22940
+ 22921 127
+ 2570 22942
+ 2570 1
= 22943 22944
= 22942 1
+ 22914 112
+ 5 22947
+ 22920 127
+ 17 22949
= 22950 25
+ 22920 1
+ 4914 1
+ 16010 22953
= 22952 22954
+ 16140 5
+ 22956 1
+ 16140 8
= 22957 22958
all 22959
spec 23 15991 2917
spec 22960 268 22961
spec 22955 112 22962
refl 22948
law 22964
subst 22951 22947 22907 22963 22965
+ 22921 1
+ 17 22952
= 22967 22968
spec 9731 22914 9732
spec 22969 112 22970
subst 22946 22948 22908 22966 22971
refl 22941
law 22973
subst 22945 22940 22908 22972 22974
+ 22922 1
+ 2570 22967
= 22976 22977
+ 10060 5
+ 22979 1
+ 10060 8
= 22980 22981
all 22982
spec 23 5194 2917
spec 22983 22915 22984
spec 22978 112 22985
subst 22939 22941 22909 22975 22986
refl 22934
law 22988
subst 22938 22933 22909 22987 22989
+ 22923 1
+ 17168 22976
= 22991 22992
+ 17175 5
+ 22994 1
+ 17175 8
= 22995 22996
all 22997
spec 23 22905 2917
spec 22998 22916 22999
spec 22993 112 23000
subst 22932 22934 22910 22990 23001
refl 22928
law 23003
subst 22931 22927 22910 23002 23004
+ 22924 1
+ 5 22991
= 23006 23007
spec 22 22917 9185
spec 23008 112 23009
subst 22926 22928 22911 23005 23010
= 22888 5617
= 22887 1
+ 15990 267
+ 51 23014
* 13 23015
+ 15983 584
+ 51 23017
* 7080 23018
= 23019 1
+ 22905 5194
+ 1 23021
+ 23022 22915
+ 17168 2570
+ 5 23024
+ 23025 22921
= 23026 1
+ 23021 22915
+ 1 23028
+ 23024 22921
+ 5 23030
= 23031 8
+ 23024 1
+ 17168 22944
= 23033 23034
spec 22998 5194 22999
spec 23035 22915 23036
refl 23029
law 23038
subst 23032 23028 22917 23037 23039
+ 23025 1
+ 5 23033
= 23041 23042
spec 22 23021 9185
spec 23043 22915 23044
subst 23027 23029 22918 23040 23045
* 1 23015
* 5 23015
+ 23047 23048
* 5 23018
* 17 23018
+ 23050 23051
= 23052 1
+ 23022 23048
+ 23025 23051
= 23055 23041
= 23051 1
* 5 23014
+ 8611 23058
* 17 23017
+ 9075 23060
= 23061 1
+ 5 23058
+ 17 23060
= 23064 25
+ 15983 1
* 17 23066
+ 16010 70
= 23067 23068
spec 9759 15990 9760
spec 23069 267 23070
refl 23063
law 23072
subst 23065 23058 22914 23071 23073
+ 1 23060
= 23061 23075
refl 23059
law 23077
subst 23076 8611 5 9752 23078
subst 23062 23063 22915 23074 23079
spec 9758 23014 9761
subst 23057 23059 22915 23080 23081
refl 23054
law 23083
subst 23056 23048 22915 23082 23084
+ 1 23051
= 23052 23086
= 23050 1
* 1 23014
+ 52 23089
* 5 23017
+ 8611 23091
= 23092 1
+ 1 23089
+ 5 23091
= 23095 8
* 5 23066
+ 17168 59
= 23097 23098
spec 73 15990 8622
spec 23099 267 23100
refl 23094
law 23102
subst 23096 23089 23021 23101 23103
+ 1 23091
= 23092 23105
refl 23090
law 23107
subst 23106 52 1 8615 23108
subst 23093 23094 23022 23104 23109
spec 8621 23014 8623
subst 23088 23090 23022 23110 23111
refl 23049
law 23113
subst 23087 23047 23022 23112 23114
subst 23053 23054 23023 23085 23115
* 7080 1
+ 59 70
= 23117 23118
spec 79 5 9144
spec 23119 23015 23120
subst 23020 23049 23023 23116 23121
subst 23020 23023 22918 23046 23122
* 13 21179
* 7080 21214
= 23125 23117
= 21214 1
+ 23014 51
+ 23017 51
= 23129 1
+ 15990 4270
+ 15983 304
+ 51 23066
= 23132 23133
+ 16012 8
+ 16012 1
+ 5 23136
= 23135 23137
all 23138
spec 34 15990 2917
spec 23139 51 23140
spec 23134 267 23141
+ 15990 4268
+ 15983 2411
= 23144 23066
refl 23143
law 23146
subst 23145 4268 4270 4275 23147
+ 23017 1
+ 15983 1204
= 23149 23150
+ 16012 5
+ 23152 1
= 23153 23135
all 23154
spec 23 15990 2917
spec 23155 267 23156
spec 23151 51 23157
subst 23130 23143 23131 23148 23158
subst 23130 23131 23015 23142 23159
s 23014
= 1 23129
+ 23014 0
s 23163
+ 23017 0
s 23165
= 23166 193
add0 23014
law 23168
refl 23164
law 23170
subst 23167 23163 23014 23169 23171
addS 23014 0
law 23173
subst 23130 23164 23161 23172 23174
refl 23128
law 23176
subst 23162 23128 23161 23175 23177
= 21214 193
= 21213 1
* 5582 267
* 4270 584
= 23182 1
+ 267 15990
spec 4273 15990 4274
+ 22568 15990
+ 12151 15983
+ 1 15983
= 23187 23188
spec 56 267 2917
refl 23186
law 23191
subst 23189 22568 267 23190 23192
= 17123 17125
spec 5609 127 5610
spec 23194 267 23195
subst 23183 23186 23184 23193 23196
subst 23183 23184 23014 23185 23197
= 21213 6424
spec 17569 51 17570
= 1 4268
= 4268 1
= 4281 193
add0 127
law 23204
refl 5627
law 23206
subst 23203 5626 127 23205 23207
addS 127 0
law 23209
subst 23202 5627 633 23208 23210
refl 5621
law 23212
subst 23201 5621 633 23211 23213
subst 3189 5621 5582 23200 23214
refl 21178
law 23216
subst 23199 633 5582 23215 23217
subst 23180 23181 23014 23198 23218
refl 21179
law 23220
subst 23179 21178 23014 23219 23221
subst 23127 23161 23128 23178 23222
subst 23127 23128 23015 23160 23223
refl 23124
law 23225
subst 23126 21179 23015 23224 23226
= 22887 21219
spec 22424 1 22425
refl 22883
law 23230
subst 23228 8 13 23229 23231
subst 23013 23124 23016 23227 23232
subst 23013 23016 22918 23123 23233
refl 22884
law 23235
subst 23012 22883 22918 23234 23236
subst 22913 22919 22911 23011 23237
subst 22912 22884 22911 23238 23236
+ 22908 23022
+ 4914 127
+ 16010 23241
+ 17 23242
+ 23243 23025
= 23244 1
+ 5194 22907
+ 22905 23246
+ 1 23247
+ 5 23248
+ 2570 23242
+ 17168 23250
+ 5 23251
+ 17 23252
= 23253 1
+ 5 23247
+ 1 23255
+ 17 23251
+ 5 23257
= 23258 8
= 23257 1
+ 5 23246
+ 22905 23261
+ 17 23250
+ 17168 23263
= 23264 22937
+ 17 22944
+ 2570 25
= 23266 23267
+ 5 113
= 9729 23269
all 23270
spec 34 5 2917
spec 23271 5194 23272
spec 23268 22907 23273
refl 23262
law 23275
subst 23265 23261 22909 23274 23276
+ 17 22937
+ 17168 25
= 23278 23279
spec 23271 22905 23272
spec 23280 23246 23281
subst 23260 23262 22910 23277 23282
refl 23256
law 23284
subst 23259 23255 22910 23283 23285
spec 23271 1 23272
spec 32 23247 23287
subst 23254 23256 22911 23286 23288
+ 22907 23022
+ 5 23290
+ 23242 23025
+ 17 23292
= 23293 25
= 23292 1
+ 5194 22906
+ 22905 23296
+ 1 23297
+ 15991 23298
+ 2570 23241
+ 17168 23300
+ 5 23301
+ 16010 23302
= 23303 1
+ 15991 23297
+ 1 23305
+ 16010 23301
+ 5 23307
= 23308 8
= 23307 1
+ 15991 23296
+ 22905 23311
+ 16010 23300
+ 17168 23313
= 23314 22937
+ 16010 22944
+ 16010 1
+ 2570 23317
= 23316 23318
+ 16140 1
+ 5 23320
= 22958 23321
all 23322
spec 34 15991 2917
spec 23323 5194 23324
spec 23319 22906 23325
refl 23312
law 23327
subst 23315 23311 23246 23326 23328
+ 16010 22937
+ 17168 23317
= 23330 23331
spec 23323 22905 23324
spec 23332 23296 23333
subst 23310 23312 23247 23329 23334
refl 23306
law 23336
subst 23309 23305 23247 23335 23337
+ 16010 8
+ 5 23317
= 23339 23340
spec 23323 1 23324
spec 23341 23297 23342
subst 23304 23306 23248 23338 23343
+ 22906 23022
+ 15991 23345
+ 23241 23025
+ 16010 23347
= 23348 23317
= 23347 1
+ 5194 112
+ 22905 23351
+ 1 23352
+ 268 23353
+ 2570 127
+ 17168 23355
+ 5 23356
+ 4914 23357
= 23358 1
+ 268 23352
+ 1 23360
+ 4914 23356
+ 5 23362
= 23363 8
= 23362 1
+ 268 23351
+ 22905 23366
+ 4914 23355
+ 17168 23368
= 23369 22937
+ 4914 22944
+ 2570 22953
= 23371 23372
+ 5010 8
+ 5 15522
= 23374 23375
all 23376
spec 34 268 2917
spec 23377 5194 23378
spec 23373 112 23379
refl 23367
law 23381
subst 23370 23366 23296 23380 23382
+ 4914 22937
+ 17168 22953
= 23384 23385
spec 23377 22905 23378
spec 23386 23351 23387
subst 23365 23367 23297 23383 23388
refl 23361
law 23390
subst 23364 23360 23297 23389 23391
+ 4914 8
+ 5 22953
= 23393 23394
spec 23377 1 23378
spec 23395 23352 23396
subst 23359 23361 23298 23392 23397
+ 112 23022
+ 268 23399
+ 127 23025
+ 4914 23401
= 23402 22953
= 23401 1
+ 112 23021
+ 1 23405
+ 127 23024
+ 5 23407
= 23408 8
= 23407 1
+ 112 5194
+ 22905 23411
+ 127 2570
+ 17168 23413
= 23414 22937
spec 5618 5194 5619
refl 23412
law 23417
subst 23415 23411 23351 23416 23418
+ 127 22937
+ 17168 128
= 23420 23421
+ 267 8
+ 5 2355
= 23423 23424
all 23425
spec 34 112 2917
spec 23426 22905 23427
spec 23422 5194 23428
subst 23410 23412 23352 23419 23429
refl 23406
law 23431
subst 23409 23405 23352 23430 23432
spec 23426 1 23427
spec 9120 23021 23434
subst 23404 23406 23353 23433 23435
refl 23400
law 23437
subst 23403 23399 23353 23436 23438
+ 23241 1
+ 4914 128
= 23440 23441
+ 5010 5
+ 23443 1
= 23444 23374
all 23445
spec 23 268 2917
spec 23446 112 23447
spec 23442 23022 23448
subst 23350 23400 23354 23439 23449
subst 23350 23354 23298 23398 23450
refl 23346
law 23452
subst 23349 23345 23298 23451 23453
+ 23242 1
+ 16010 23440
= 23455 23456
spec 22960 22906 22961
spec 23457 23022 23458
subst 23295 23346 23299 23454 23459
subst 23295 23299 23248 23344 23460
refl 23291
law 23462
subst 23294 23290 23248 23461 23463
+ 23243 1
+ 17 23455
= 23465 23466
spec 9731 22907 9732
spec 23467 23022 23468
subst 23245 23291 23249 23464 23469
subst 23245 23249 22911 23289 23470
+ 22908 21747
+ 23243 22897
= 23473 23465
= 22897 1
* 23015 1
* 23018 5
= 23477 1
* 23014 1
+ 55 23479
* 23017 5
+ 233 23481
= 23482 1
+ 1 23479
+ 5 23481
= 23485 8
= 23481 1
* 15990 1
+ 23488 7611
* 15983 5
+ 23490 7979
= 23491 1
+ 22905 7611
+ 17168 7979
= 23494 22937
refl 23493
law 23496
subst 23495 7611 5194 16517 23497
= 23491 17132
= 23490 1
* 127 5194
* 267 2570
= 23502 1
* 5157 267
* 268 1
* 5 7611
= 23505 23506
spec 85 127 8569
spec 23507 267 23508
* 5441 267
* 5667 584
= 23511 6424
spec 7955 1 7956
refl 23510
law 23514
subst 23512 5441 5157 23513 23515
= 1 23511
spec 7983 1 7984
spec 16465 267 23518
subst 23517 23510 23501 23519 23515
subst 23503 23510 23504 23516 23520
subst 23503 23504 22905 23509 23521
* 127 7611
* 267 7979
= 23524 7611
refl 23523
law 23526
subst 23525 7611 5194 16517 23527
spec 17336 1 17337
subst 23500 23523 23501 23528 23529
subst 23500 23501 22905 23522 23530
refl 23489
law 23532
subst 23499 23488 22905 23531 23533
subst 23492 23493 23021 23498 23534
* 23017 1
+ 17334 8648
= 23536 23537
* 23152 1
+ 17360 59
= 23539 23540
all 23541
spec 80 15990 2917
spec 23542 267 23543
spec 23538 1 23544
subst 23487 23489 23021 23535 23545
refl 23484
law 23547
subst 23486 23479 23021 23546 23548
+ 1 23481
= 23482 23550
refl 23480
law 23552
subst 23551 55 1 17134 23553
subst 23483 23484 23022 23549 23554
* 23018 1
+ 55 23536
= 23556 23557
spec 5609 23014 5610
spec 23558 1 23559
subst 23478 23480 23022 23555 23560
= 22897 64
subst 23562 21179 23015 23224 22900
subst 23475 23476 23022 23561 23563
refl 23472
law 23565
subst 23474 21747 23022 23564 23566
+ 1 22897
= 22903 23568
= 22894 1
= 22894 5617
= 22893 1
= 22893 70
refl 22890
law 23574
subst 23573 21179 23015 23224 23575
subst 23572 23048 22915 23082 23576
refl 22891
law 23578
subst 23571 22890 22915 23577 23579
subst 23570 22940 22908 22972 23580
+ 22891 21747
refl 23582
law 23583
subst 23569 22891 22908 23581 23584
subst 22904 23472 23240 23567 23585
subst 22904 23240 22911 23471 23586
subst 22904 22911 22884 23239 23587
subst 22896 21747 17 22902 23588
subst 22889 22891 584 22892 23589
mp 22885 22886 23590
intro 23591
mp 22882 2917 23592
intro 23593
gen 23594
mp 22877 2917 23595
intro 23596
dne 23597
mp 22874 2917 23598
intro 23599
gen 23600
mp 537 22869 23601
intro 23602
dne 23603
mp 551 22863 23604
intro 23605
intro 23606
intro 23607
gen 23608
gen 23609
gen 23610
gen 23611
gen 23612
mp 561 22856 23613
intro 23614
+ 7595 17
* 738 23616
+ 112 23617
= 23618 1
* 1 3156
* 112 112
* 17 23621
* 1 23622
+ 5 9064
+ 23623 23624
+ 23620 23625
+ 15980 23626
+ 64 23627
* 5 23616
+ 23629 112
* 23630 633
+ 23631 17
= 1 23632
= 23632 1
+ 23623 9064
+ 23620 23635
+ 15980 23636
+ 64 23637
+ 23638 5
* 5 4327
* 127 127
* 112 23641
* 5 23642
+ 112 4327
+ 23643 23644
+ 23640 23645
+ 7909 23646
+ 3145 23647
+ 23648 17
= 23649 1
+ 23637 5
+ 64 23651
+ 23647 17
+ 3145 23653
= 23654 4372
= 23653 1
+ 23636 5
+ 15980 23657
+ 23646 17
+ 7909 23659
= 23660 16047
= 23659 1
+ 23635 5
+ 23620 23663
+ 23645 17
+ 23640 23665
+ 23640 1
= 23666 23667
= 23665 1
+ 9064 5
+ 23623 23670
+ 23644 17
+ 23643 23672
+ 23643 1
= 23673 23674
= 23672 1
+ 5 3156
+ 17 23677
+ 112 25
+ 17 113
= 23679 23680
spec 9121 5 9122
spec 23681 3156 23682
+ 17 16694
+ 4327 17
+ 112 23685
= 23686 113
= 5980 9079
spec 15 3156 2917
spec 23688 5 23689
refl 23684
law 23691
subst 23687 16694 23677 23690 23692
+ 23644 1
+ 112 5980
= 23694 23695
spec 15550 3156 15551
spec 23696 5 23697
subst 23676 23684 23678 23693 23698
subst 23676 23678 23624 23683 23699
refl 23671
law 23701
subst 23675 23670 23624 23700 23702
+ 23645 1
+ 23643 23694
= 23704 23705
* 267 267
* 127 23707
* 17 23708
+ 23709 5
+ 23710 1
+ 23709 8
= 23711 23712
all 23713
spec 23 23623 2917
spec 23714 9064 23715
spec 23706 5 23716
subst 23669 23671 23625 23703 23717
refl 23664
law 23719
subst 23668 23663 23625 23718 23720
+ 23646 1
+ 23640 23704
= 23722 23723
* 17 15990
+ 23725 5
+ 23726 1
+ 23725 8
= 23727 23728
all 23729
spec 23 23620 2917
spec 23730 23635 23731
spec 23724 5 23732
subst 23662 23664 23626 23721 23733
refl 23658
law 23735
subst 23661 23657 23626 23734 23736
+ 23647 1
+ 7909 23722
= 23738 23739
spec 16420 23636 16421
spec 23740 5 23741
subst 23656 23658 23627 23737 23742
refl 23652
law 23744
subst 23655 23651 23627 23743 23745
+ 23648 1
+ 3145 23738
= 23747 23748
spec 17589 23637 17590
spec 23749 5 23750
subst 23650 23652 23628 23746 23751
= 23632 42
= 23631 1
+ 23620 17
+ 64 23755
* 23756 5580
+ 23640 112
+ 3145 23758
* 23759 5582
= 23760 1
+ 64 15980
+ 23762 23636
+ 3145 7909
+ 23764 1
+ 3145 16047
= 23765 23766
spec 17589 15980 17590
spec 23767 23636 23768
* 64 5580
* 23755 5580
+ 23770 23771
* 3145 5582
* 23758 5582
+ 23773 23774
= 23775 1
+ 23762 23771
+ 23764 23774
= 23778 23765
= 23774 1
+ 23620 23623
+ 23781 9064
+ 23640 23643
+ 23783 1
+ 23640 23674
= 23784 23785
spec 23730 23623 23731
spec 23786 9064 23787
* 23620 5580
+ 23789 9072
* 23640 5582
+ 23791 9073
= 23792 1
+ 23781 9072
+ 23783 9073
= 23795 23784
refl 23794
law 23797
subst 23796 9072 9064 9090 23798
= 23792 9746
= 23791 1
* 23620 51
* 23620 112
+ 23802 23803
* 23640 51
* 23640 127
+ 23805 23806
= 23807 1
+ 23620 23803
+ 23640 23806
= 23810 23667
= 23806 1
* 3156 112
* 1 23813
* 4327 127
* 5 23815
= 23816 59
* 112 5441
= 10354 23818
spec 7939 112 7940
spec 23819 112 23820
refl 23814
law 23822
subst 23817 23813 23622 23821 23823
* 23640 1
* 5 10354
= 23825 23826
spec 85 3156 8569
spec 23827 112 23828
subst 23812 23814 23623 23824 23829
refl 23809
law 23831
subst 23811 23803 23623 23830 23832
+ 1 23806
= 23807 23834
spec 53 23620 2917
refl 23804
law 23837
subst 23835 23802 23620 23836 23838
subst 23808 23809 23781 23833 23839
* 23640 304
+ 23805 23825
= 23841 23842
* 23725 8
* 23725 5
* 23725 1
+ 23845 23846
= 23844 23847
all 23848
spec 74 23620 2917
spec 23849 51 23850
spec 23843 112 23851
subst 23801 23804 23781 23840 23852
refl 23790
law 23854
subst 23800 23789 23781 23853 23855
subst 23793 23794 23782 23799 23856
* 23758 1
+ 23825 326
= 23858 23859
* 23726 1
+ 23846 59
= 23861 23862
all 23863
spec 80 23620 2917
spec 23864 17 23865
spec 23860 5580 23866
subst 23780 23790 23782 23857 23867
subst 23780 23782 23636 23788 23868
refl 23777
law 23870
subst 23779 23771 23636 23869 23871
+ 1 23774
= 23775 23873
= 23773 1
* 64 51
+ 23876 16642
* 3145 51
+ 23878 7912
= 23879 1
+ 64 16642
+ 3145 7912
= 23882 4372
refl 23881
law 23884
subst 23883 16642 15980 16686 23885
+ 1 7912
= 23879 23887
spec 53 64 2917
refl 23877
law 23890
subst 23888 23876 64 23889 23891
subst 23880 23881 23762 23886 23892
* 3145 304
+ 23878 16682
= 23894 23895
spec 17550 51 17551
spec 23896 112 23897
subst 23875 23877 23762 23893 23898
refl 23772
law 23900
subst 23874 23770 23762 23899 23901
subst 23776 23777 23763 23872 23902
* 23759 1
+ 16682 23858
= 23904 23905
spec 16698 23755 16699
spec 23906 5580 23907
subst 23761 23772 23763 23903 23908
subst 23761 23763 23638 23769 23909
* 23756 371
* 23759 633
= 23912 23904
refl 23911
law 23914
subst 23913 371 5580 5640 23915
= 23631 9348
= 23630 1
+ 64 23620
+ 23919 17
+ 3145 23640
+ 23921 1
+ 3145 23667
= 23922 23923
spec 17589 23620 17590
spec 23924 17 23925
= 23630 9106
= 23629 1
* 1 23677
* 5 25
+ 3145 59
= 23930 23931
spec 73 5 8622
spec 23932 3156 23933
= 23629 59
= 23616 1
= 23616 42
refl 517
law 23938
subst 23937 421 3156 9137 23939
subst 23936 16694 23677 23690 23940
refl 520
law 23942
subst 23935 517 23677 23941 23943
subst 23928 23929 23919 23934 23944
refl 521
law 23946
subst 23927 520 23919 23945 23947
subst 23918 23920 23756 23926 23948
refl 522
law 23950
subst 23917 521 23756 23949 23951
subst 23754 23911 23757 23916 23952
subst 23754 23757 23638 23910 23953
refl 523
law 23955
subst 23753 522 23638 23954 23956
subst 23634 23639 23628 23752 23957
subst 23633 523 23628 23958 23956
+ 23623 23677
+ 23620 23960
+ 15980 23961
+ 64 23962
+ 17 23963
+ 17 4327
+ 23643 23965
+ 23640 23966
+ 7909 23967
+ 3145 23968
+ 112 23969
= 23970 1
+ 17 23962
+ 64 23972
+ 112 23968
+ 3145 23974
= 23975 4372
= 23974 1
+ 17 23961
+ 15980 23978
+ 112 23967
+ 7909 23980
= 23981 16047
= 23980 1
+ 17 23960
+ 23620 23984
+ 112 23966
+ 23640 23986
= 23987 23667
= 23986 1
+ 23623 23678
+ 112 23965
+ 23643 23991
= 23992 23674
refl 23990
law 23994
subst 23993 23678 23624 23683 23995
+ 112 23674
+ 23643 113
= 23997 23998
spec 9121 23623 9122
spec 23999 23677 24000
subst 23989 23990 23625 23996 24001
refl 23985
law 24003
subst 23988 23984 23625 24002 24004
+ 112 23667
+ 23640 113
= 24006 24007
spec 9121 23620 9122
spec 24008 23960 24009
subst 23983 23985 23626 24005 24010
refl 23979
law 24012
subst 23982 23978 23626 24011 24013
+ 112 16047
+ 7909 113
= 24015 24016
spec 9121 15980 9122
spec 24017 23961 24018
subst 23977 23979 23627 24014 24019
refl 23973
law 24021
subst 23976 23972 23627 24020 24022
+ 112 4372
+ 3145 113
= 24024 24025
spec 9121 64 9122
spec 24026 23962 24027
subst 23971 23973 23628 24023 24028
= 23618 113
= 23617 1
+ 1 2648
+ 51 24032
* 24033 23677
+ 5 7607
+ 51 24035
* 24036 23965
= 24037 1
+ 15980 23781
+ 64 24039
+ 23677 24040
+ 7909 23783
+ 3145 24042
+ 23965 24043
= 24044 1
+ 23623 3156
+ 23620 24046
+ 15980 24047
+ 64 24048
+ 5 24049
+ 23643 4327
+ 23640 24051
+ 7909 24052
+ 3145 24053
+ 17 24054
= 24055 1
+ 5 24048
+ 64 24057
+ 17 24053
+ 3145 24059
= 24060 4372
= 24059 1
+ 5 24047
+ 15980 24063
+ 17 24052
+ 7909 24065
= 24066 16047
= 24065 1
+ 5 24046
+ 23620 24069
+ 17 24051
+ 23640 24071
= 24072 23667
+ 17 23674
+ 23643 25
= 24074 24075
spec 23271 23623 23272
spec 24076 3156 24077
refl 24070
law 24079
subst 24073 24069 23960 24078 24080
+ 17 23667
+ 23640 25
= 24082 24083
spec 23271 23620 23272
spec 24084 24046 24085
subst 24068 24070 23961 24081 24086
refl 24064
law 24088
subst 24067 24063 23961 24087 24089
+ 17 16047
+ 7909 25
= 24091 24092
spec 23271 15980 23272
spec 24093 24047 24094
subst 24062 24064 23962 24090 24095
refl 24058
law 24097
subst 24061 24057 23962 24096 24098
+ 17 4372
+ 3145 25
= 24100 24101
spec 23271 64 23272
spec 24102 24048 24103
subst 24056 24058 23963 24099 24104
+ 3156 24040
+ 5 24106
+ 4327 24043
+ 17 24108
= 24109 25
= 24108 1
+ 3156 24039
+ 64 24112
+ 4327 24042
+ 3145 24114
= 24115 4372
= 24114 1
+ 3156 23781
+ 15980 24118
+ 4327 23783
+ 7909 24120
= 24121 16047
= 24120 1
+ 3156 23623
+ 23620 24124
+ 4327 23643
+ 23640 24126
= 24127 23667
spec 23688 23623 23689
refl 24125
law 24130
subst 24128 24124 24046 24129 24131
+ 4327 23667
+ 23640 5980
= 24133 24134
+ 15990 8
+ 15990 1
+ 5 24137
= 24136 24138
all 24139
spec 34 3156 2917
spec 24140 23620 24141
spec 24135 23623 24142
subst 24123 24125 24047 24132 24143
refl 24119
law 24145
subst 24122 24118 24047 24144 24146
+ 4327 16047
+ 7909 5980
= 24148 24149
spec 24140 15980 24141
spec 24150 23781 24151
subst 24117 24119 24048 24147 24152
refl 24113
law 24154
subst 24116 24112 24048 24153 24155
+ 4327 4372
+ 3145 5980
= 24157 24158
spec 24140 64 24141
spec 24159 24039 24160
subst 24111 24113 24049 24156 24161
refl 24107
law 24163
subst 24110 24106 24049 24162 24164
+ 23965 1
+ 17 5980
= 24166 24167
spec 9731 3156 9732
spec 24168 24040 24169
subst 24045 24107 24050 24165 24170
subst 24045 24050 23963 24105 24171
* 51 23677
* 24032 23677
+ 24173 24174
* 51 23965
* 24035 23965
+ 24176 24177
= 24178 1
+ 23677 24174
+ 23965 24177
= 24181 24166
= 24177 1
+ 15980 23623
+ 23919 24184
+ 7909 23643
+ 23921 24186
= 24187 1
+ 23620 24184
+ 64 24189
+ 23640 24186
+ 3145 24191
= 24192 4372
+ 23640 16047
+ 7909 23667
= 24194 24195
+ 23725 1
+ 5 24197
= 23728 24198
all 24199
spec 34 23620 2917
spec 24200 15980 24201
spec 24196 23623 24202
refl 24190
law 24204
subst 24193 24189 24039 24203 24205
spec 23924 24184 23925
subst 24188 24190 24040 24206 24207
* 2648 23677
+ 23929 24209
* 5 23965
* 7607 23965
+ 24211 24212
= 24213 1
+ 23919 24209
+ 23921 24212
= 24216 23922
= 24212 1
* 2648 5
* 2648 3156
+ 24219 24220
* 7607 4327
+ 7961 24222
= 24223 1
+ 15980 24220
+ 7909 24222
= 24226 16047
= 24222 1
* 112 3156
* 1 24229
* 127 4327
* 5 24231
= 24232 59
= 24231 1
* 421 112
* 7595 127
= 24236 5157
refl 24235
law 24238
subst 24237 421 3156 9137 24239
= 1 24236
* 7595 1
* 127 326
= 24242 24243
spec 16466 17 16467
spec 24244 112 24245
subst 24241 24235 24229 24246 24239
subst 24234 24235 23813 24240 24247
subst 24234 23813 23622 23821 24248
refl 24230
law 24250
subst 24233 24229 23622 24249 24251
* 7607 1
* 5 5441
= 24253 24254
spec 85 112 8569
spec 24255 3156 24256
subst 24228 24230 23623 24252 24257
refl 24225
law 24259
subst 24227 24220 23623 24258 24260
+ 1 24222
= 24223 24262
= 7961 1
* 1 148
= 7952 59
refl 24265
law 24267
subst 24266 148 2711 5444 24268
spec 24255 5 24256
subst 24264 24265 15980 24269 24270
refl 24221
law 24272
subst 24263 24219 15980 24271 24273
subst 24224 24225 24184 24261 24274
* 7607 25
+ 7961 24253
= 24276 24277
* 7612 8
* 7612 5
+ 24280 7962
= 24279 24281
all 24282
spec 74 2648 2917
spec 24283 5 24284
spec 24278 3156 24285
subst 24218 24221 24184 24275 24286
refl 24215
law 24288
subst 24217 24209 24184 24287 24289
+ 1 24212
= 24213 24291
refl 24210
law 24293
subst 24292 23929 23919 23934 24294
subst 24214 24215 24185 24290 24295
* 24035 1
+ 59 24253
= 24297 24298
spec 79 2648 9144
spec 24299 23677 24300
subst 24183 24210 24185 24296 24301
subst 24183 24185 24040 24208 24302
refl 24180
law 24304
subst 24182 24174 24040 24303 24305
+ 1 24177
= 24178 24307
= 24176 1
* 51 3156
+ 233 24310
* 51 4327
+ 5586 24312
= 24313 1
+ 5 24310
+ 17 24312
= 24316 25
spec 56 3156 2917
refl 24315
law 24319
subst 24317 24310 3156 24318 24320
+ 1 24312
= 24313 24322
refl 24311
law 24324
subst 24323 233 5 5597 24325
subst 24314 24315 23677 24321 24326
* 51 25
+ 5586 55
= 24328 24329
spec 16621 5 16622
spec 24330 3156 24331
subst 24309 24311 23677 24327 24332
refl 24175
law 24334
subst 24308 24173 23677 24333 24335
subst 24179 24180 24041 24306 24336
* 24036 1
+ 55 24297
= 24338 24339
spec 5609 24032 5610
spec 24340 23677 24341
subst 24038 24175 24041 24337 24342
subst 24038 24041 23963 24172 24343
* 24033 517
* 24036 23616
= 24346 24338
refl 24345
law 24348
subst 24347 517 23677 23941 24349
* 1 23616
= 23617 24351
= 738 1
+ 24032 51
+ 24035 51
= 24355 1
+ 51 2648
+ 1 24357
spec 9173 2648 9175
+ 2648 51
+ 1 24360
+ 7607 51
+ 5 24362
= 24363 8
+ 7607 1
+ 1 7607
= 24365 24366
spec 15 2648 2917
spec 24367 51 24368
refl 24361
law 24370
subst 24364 24360 24357 24369 24371
+ 24035 1
+ 5 24365
= 24373 24374
spec 22 2648 9185
spec 24375 51 24376
subst 24356 24361 24358 24372 24377
subst 24356 24358 24033 24359 24378
s 24032
= 1 24355
+ 24032 0
s 24382
+ 24035 0
s 24384
= 24385 193
add0 24032
law 24387
refl 24383
law 24389
subst 24386 24382 24032 24388 24390
addS 24032 0
law 24392
subst 24356 24383 24380 24391 24393
refl 24354
law 24395
subst 24381 24354 24380 24394 24396
= 738 193
= 640 1
* 5580 1
* 5582 5
= 24401 1
+ 55 326
+ 233 5658
= 24404 1
+ 1 326
+ 5 5658
= 24407 8
spec 5442 1 5443
refl 24406
law 24410
subst 24408 326 2648 24409 24411
+ 1 5658
= 24404 24413
refl 24403
law 24415
subst 24414 55 1 17134 24416
subst 24405 24406 24032 24412 24417
spec 5604 1 5611
subst 24402 24403 24032 24418 24419
= 640 64
refl 376
law 24422
subst 24421 371 5580 5640 24423
subst 24399 24400 24032 24420 24424
refl 516
law 24426
subst 24398 376 24032 24425 24427
subst 24353 24380 24354 24397 24428
subst 24353 24354 24033 24379 24429
refl 518
law 24431
subst 24352 516 24033 24430 24432
subst 24031 24345 24034 24350 24433
subst 24031 24034 23963 24344 24434
refl 519
law 24436
subst 24030 518 23963 24435 24437
subst 23619 23964 23628 24029 24438
subst 23619 23628 523 23959 24439
gen 24440
gen 24441
gen 24442
gen 24443
mp 528 23615 24444
intro 24445
imp 495 22451
all 24447
imp 24448 89
all 24449
imp 24450 89
imp 204 24451
all 24452
spec 24452 1 2917
mp 92 24454 4415
intro 24455
imp 375 22451
all 24457
imp 24458 89
all 24459
imp 24460 89
imp 451 24461
imp 24452 24462
all 24463
imp 1330 506
all 24465
imp 24466 89
all 24467
imp 24468 89
imp 97 24469
ind 24452
* 6 112
s 24472
* 24473 1
* 253 0
s 24475
= 24474 24476
imp 24477 89
all 24478
imp 24479 89
imp 1330 24480
all 24481
spec 24467 0 2917
spec 181 1 2917
imp 97 186
imp 251 24485
spec 4737 0 4739
spec 24486 1 24487
mp 1330 24488 2917
mp 97 24489 12936
mp 180 24484 24490
intro 24491
dne 24492
intro 24493
gen 24494
mp 24482 24483 24495
intro 24496
intro 24497
mp 24470 24471 24498
spec 21706 5 21707
mp 102 24500 21709
mp 451 24501 2917
mp 204 2917 24502
* 21214 17
s 24504
= 22461 24505
imp 24506 89
all 24507
imp 24508 89
imp 14009 24509
all 24510
imp 24511 89
all 24512
imp 24513 89
* 456 5
= 24515 22652
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
all 24520
* 586 5
= 24522 22663
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
all 24527
imp 24528 89
imp 13972 24529
imp 13805 24530
imp 21212 24531
imp 21205 24532
imp 9049 21258
imp 317 24534
all 24535
* 757 5
s 22688
= 24537 24538
imp 24539 89
all 24540
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
imp 451 24545
imp 12668 24546
imp 24536 24547
imp 4823 24548
all 24549
= 59 762
imp 24551 89
all 24552
imp 24553 89
imp 436 24554
imp 317 24555
all 24556
* 790 5
* 20536 1
s 24559
= 24558 24560
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
all 24565
imp 24566 89
imp 451 24567
imp 447 24568
imp 24557 24569
imp 4827 24570
all 24571
all 24572
spec 472 112 2917
spec 24573 17 24574
spec 24550 17 24575
spec 24533 5 24576
mp 432 24577 2917
mp 443 24578 2917
mp 4402 24579 4903
mp 812 24580 2917
= 7 635
imp 24582 89
all 24583
imp 24584 89
* 22792 17
s 24586
= 22824 24587
imp 24588 89
all 24589
imp 24590 89
imp 24585 24591
all 24592
imp 24593 89
all 24594
imp 24595 89
= 7 861
imp 24597 89
all 24598
imp 24599 89
* 21459 1
* 21490 17
s 24602
= 24601 24603
imp 24604 89
all 24605
imp 24606 89
imp 24600 24607
all 24608
imp 24609 89
all 24610
imp 24611 89
* 127 24587
+ 24613 17
* 22792 24614
s 24615
= 22824 24616
imp 24617 89
all 24618
imp 24619 89
imp 24585 24620
all 24621
* 17 22652
+ 24623 1
spec 24610 24624 2917
* 790 1
= 24626 5
imp 24627 89
all 24628
imp 24629 89
s 22897
* 22510 24631
* 112 24631
+ 24633 5
* 21214 24634
s 24635
= 1 24616
* 22792 1
s 24638
* 127 24639
+ 24640 1
* 22792 24641
s 24642
* 22794 24639
= 24643 24644
* 21490 1
s 24646
* 5 24647
+ 24648 1
* 21490 24649
s 24650
* 21490 5
s 24652
* 24653 24647
= 24651 24654
all 24655
spec 483 21214 2917
spec 24656 112 24657
spec 24645 5 24658
refl 24636
law 24660
subst 24637 24636 24632 24659 24661
imp 4912 89
* 22794 24587
= 22824 24664
imp 24665 89
all 24666
imp 24667 89
* 21490 267
s 24669
= 24626 24670
imp 24671 89
all 24672
imp 24673 89
* 24670 5
= 24626 24675
imp 24676 89
all 24677
imp 24678 89
imp 24674 24679
= 22744 17
imp 24681 89
all 24682
imp 24683 89
= 22744 69
imp 24685 89
all 24686
imp 24687 89
imp 24684 24688
all 24689
* 193 584
s 24691
spec 337 24692 2917
spec 24690 22510 24693
spec 24680 24631 24694
= 7 267
imp 24696 89
all 24697
imp 24698 89
= 24601 24670
imp 24700 89
all 24701
imp 24702 89
imp 22821 24703
spec 24704 1 2917
spec 209 127 22405
spec 340 1 2917
spec 339 127 24707
mp 24585 24708 2917
mp 9924 24706 24709
mp 24663 24710 2917
mp 24699 24705 24711
mp 22828 24695 24712
mp 24668 2917 24713
intro 24714
* 21490 112
s 24716
* 24670 24717
= 24601 24718
imp 24719 89
all 24720
imp 24721 89
subst 4681 1 127 2917 4702
* 861 762
s 24724
* 24725 1
= 24726 5
imp 24727 89
all 24728
imp 24729 89
* 24631 22510
= 1 24664
* 22794 1
* 1 22794
= 24733 24734
spec 66 22510 2917
spec 24735 24631 24736
refl 24632
law 24738
subst 24732 24632 24731 24737 24739
* 20506 1
= 24741 24587
imp 24742 89
all 24743
imp 24744 89
= 24726 24717
imp 24746 89
all 24747
imp 24748 89
* 24717 5
= 24726 24750
imp 24751 89
all 24752
imp 24753 89
imp 24749 24754
* 1038 795
s 24756
* 24757 1
= 24758 17
imp 24759 89
all 24760
imp 24761 89
= 24758 69
imp 24763 89
all 24764
imp 24765 89
imp 24762 24766
all 24767
spec 337 20477 2917
spec 24768 24631 24769
spec 24755 22510 24770
* 20477 17
= 24772 24631
spec 24743 17 2917
mp 24773 24774 2917
intro 24775
mp 24745 24771 24776
subst 24730 24731 24632 24740 24777
subst 24722 127 1 24723 24778
mp 24668 2917 24779
intro 24780
mp 24663 24715 24781
intro 24782
dne 24783
subst 24630 24632 24636 24662 24784
intro 24785
gen 24786
mp 24622 24625 24787
intro 24788
mp 24612 2917 24789
intro 24790
gen 24791
mp 24518 2917 24792
intro 24793
dne 24794
mp 24596 2917 24795
intro 24796
gen 24797
mp 24521 24581 24798
intro 24799
dne 24800
mp 24514 2917 24801
intro 24802
gen 24803
mp 24450 24503 24804
intro 24805
dne 24806
intro 24807
intro 24808
gen 24809
mp 24464 24499 24810
mp 24453 24456 24811
intro 24812
intro 24813
gen 24814
gen 24815
mp 515 24446 24816
intro 24817
* 17 5397
+ 24819 5
* 112 24820
s 24821
= 24822 1
* 17 17
* 5 24824
* 1 24825
+ 4368 3145
+ 24826 24827
+ 51 24828
* 4661 5397
= 1 24830
= 24830 1
+ 51 3145
+ 51 4368
* 24833 24834
+ 51 3156
* 24836 5431
= 24837 1
+ 24826 3145
+ 24834 24839
* 5 23622
+ 24841 3156
+ 5431 24842
= 24843 1
+ 4368 24839
+ 51 24845
+ 2711 24842
+ 51 24847
= 24848 304
+ 24841 1
+ 2711 24850
+ 24841 8562
= 24851 24852
+ 4355 8
+ 5 5435
= 24854 24855
all 24856
spec 34 4368 2917
spec 24857 24826 24858
spec 24853 3145 24859
refl 24846
law 24861
subst 24849 24845 24828 24860 24862
+ 5431 1
+ 51 8562
= 24864 24865
spec 11300 4368 11301
spec 24866 24839 24867
subst 24844 24846 24829 24863 24868
* 51 24834
* 3145 24834
+ 24870 24871
* 51 5431
* 3156 5431
+ 24873 24874
= 24875 1
+ 24834 24871
+ 5431 24874
= 24878 24864
= 24874 1
+ 3145 24826
+ 1 3156
= 4377 24882
spec 15 3145 2917
spec 24883 24826 24884
* 3145 4368
+ 23878 24886
* 3156 51
* 3156 2711
+ 24888 24889
= 24890 1
+ 3145 24886
+ 3156 24889
= 24893 4377
= 24889 1
* 1 24824
* 5 24896
* 5 23621
* 17 24898
= 24899 1
* 64 24824
spec 16684 24824 16685
* 59 24824
* 69 23621
* 1 23621
= 24904 24905
refl 24903
law 24907
subst 24906 59 64 16720 24908
= 1 24904
spec 84 24824 16725
subst 24910 24903 24897 24911 24908
subst 24900 24903 24901 24909 24912
subst 24900 24901 24826 24902 24913
* 17 4368
* 5 24915
* 112 2711
* 17 24917
= 24918 70
= 24917 1
* 4368 17
spec 8568 17 8570
* 70 17
* 148 112
= 24924 2648
refl 24923
law 24926
subst 24925 70 4368 8575 24927
= 1 24924
spec 7918 17 8580
subst 24929 24923 24915 24930 24927
subst 24920 24923 24921 24928 24931
subst 24920 24921 24896 24922 24932
refl 24916
law 24934
subst 24919 24915 24896 24933 24935
spec 7915 4368 7921
subst 24895 24916 24897 24936 24937
subst 24895 24897 24826 24914 24938
refl 24892
law 24940
subst 24894 24886 24826 24939 24941
+ 1 24889
= 24890 24943
spec 53 3145 2917
refl 24887
law 24946
subst 24944 23878 3145 24945 24947
subst 24891 24892 24881 24942 24948
* 3156 304
+ 24888 7913
= 24950 24951
* 4327 8
* 4327 5
+ 24954 10354
= 24953 24955
all 24956
spec 74 3145 2917
spec 24957 51 24958
spec 24952 4368 24959
subst 24880 24887 24881 24949 24960
subst 24880 24881 24839 24885 24961
refl 24877
law 24963
subst 24879 24871 24839 24962 24964
+ 1 24874
= 24875 24966
= 24873 1
* 51 4368
+ 7254 24969
* 51 2711
+ 7254 24971
= 24972 1
+ 51 24969
+ 51 24971
= 24975 304
spec 56 4368 2917
refl 24974
law 24978
subst 24976 24969 4368 24977 24979
+ 1 24971
= 24972 24981
refl 24970
law 24983
subst 24982 7254 51 7255 24984
subst 24973 24974 24834 24980 24985
* 51 304
+ 7254 55
= 24987 24988
spec 16621 51 16622
spec 24989 4368 24990
subst 24968 24970 24834 24986 24991
refl 24872
law 24993
subst 24967 24870 24834 24992 24994
subst 24876 24877 24840 24965 24995
* 24836 1
+ 55 7913
= 24997 24998
spec 5609 3145 5610
spec 24999 24834 25000
subst 24838 24872 24840 24996 25001
subst 24838 24840 24829 24869 25002
* 24833 474
* 24836 5397
= 25005 24997
= 5397 1
+ 4368 51
+ 1 2711
= 8562 25009
spec 15 4368 2917
spec 25010 51 25011
= 1 5434
= 5434 1
+ 4368 0
s 25015
= 5454 193
add0 4368
law 25018
refl 25016
law 25020
subst 25017 25015 4368 25019 25021
addS 4368 0
law 25023
subst 25014 25016 4369 25022 25024
refl 25008
law 25026
subst 25013 25008 4369 25025 25027
= 5397 193
refl 474
law 25030
subst 25029 70 4368 8575 25031
subst 25007 4369 25008 25028 25032
subst 25007 25008 24834 25012 25033
refl 25004
law 25035
subst 25006 474 24834 25034 25036
* 1 5397
= 24830 25038
= 4661 1
+ 3145 51
spec 24883 51 24884
+ 3156 51
= 1 25043
= 25043 1
+ 3145 0
s 25046
+ 3156 0
s 25048
= 25049 193
add0 3145
law 25051
refl 25047
law 25053
subst 25050 25046 3145 25052 25054
addS 3145 0
law 25056
subst 25045 25047 3146 25055 25057
refl 25041
law 25059
subst 25044 25041 3146 25058 25060
= 4661 193
refl 479
law 25063
subst 25062 69 3145 7928 25064
subst 25040 3146 25041 25061 25065
subst 25040 25041 24833 25042 25066
refl 480
law 25068
subst 25039 479 24833 25067 25069
subst 24832 25004 24835 25037 25070
subst 24832 24835 24829 25003 25071
subst 24831 480 24829 25072 25069
+ 24828 51
+ 2711 3156
+ 24841 25075
+ 25076 51
= 25077 1
+ 51 24827
+ 24826 25079
+ 24841 304
+ 51 24850
= 25081 25082
* 17 23642
+ 25084 8
+ 25084 1
+ 5 25086
= 25085 25087
all 25088
spec 34 24826 2917
spec 25089 51 25090
spec 25083 24827 25091
+ 24827 51
+ 24826 25093
+ 25075 51
+ 24841 25095
= 25096 24850
= 25095 1
+ 4368 24833
+ 2711 304
= 25100 24865
spec 24857 51 24858
spec 25101 3145 25102
+ 4368 25041
+ 2711 25043
= 25105 8562
refl 25104
law 25107
subst 25106 25041 24833 25042 25108
+ 25075 1
+ 2711 4377
= 25110 25111
+ 4355 5
+ 25113 1
= 25114 24854
all 25115
spec 23 4368 2917
spec 25116 3145 25117
spec 25112 51 25118
subst 25098 25104 25099 25109 25119
subst 25098 25099 25079 25103 25120
refl 25094
law 25122
subst 25097 25093 25079 25121 25123
+ 25076 1
+ 24841 25110
= 25125 25126
+ 25084 5
+ 25128 1
= 25129 25085
all 25130
spec 23 24826 2917
spec 25131 24827 25132
spec 25127 51 25133
subst 25078 25094 25080 25124 25134
subst 25078 25080 24829 25092 25135
s 24828
= 1 25077
+ 24828 0
s 25139
+ 25076 0
s 25141
= 25142 193
add0 24828
law 25144
refl 25140
law 25146
subst 25143 25139 24828 25145 25147
addS 24828 0
law 25149
subst 25078 25140 25137 25148 25150
refl 25074
law 25152
subst 25138 25074 25137 25151 25153
= 24822 193
= 24821 1
* 1 3145
+ 25157 5
+ 1 25158
* 17 25159
* 5 3156
+ 25161 17
+ 5 25162
* 112 25163
= 25164 1
* 17 25158
+ 70 25166
* 112 25162
+ 148 25168
= 25169 1
+ 4368 25166
+ 2711 25168
= 25172 8562
= 25168 1
* 17 25157
+ 25175 69
* 112 25161
+ 25177 421
= 25178 1
+ 24826 69
+ 24841 421
= 25181 24850
refl 25180
law 25183
subst 25182 69 3145 7928 25184
+ 1 421
= 25178 25186
= 25177 1
* 17 3145
* 1 25189
* 5 24229
= 25191 59
= 24229 1
* 3145 17
spec 7915 17 7921
* 69 17
= 24235 2648
refl 25196
law 25198
subst 25197 69 3145 7928 25199
= 1 24235
spec 7935 17 7941
subst 25201 25196 25189 25202 25199
subst 25193 25196 25194 25200 25203
subst 25193 25194 24825 25195 25204
refl 25190
law 25206
subst 25192 25189 24825 25205 25207
* 4368 3145
spec 8568 3145 8570
* 70 3145
* 148 3156
= 25212 23620
refl 25211
law 25214
subst 25213 70 4368 8575 25215
= 1 25212
spec 7918 3145 8580
subst 25217 25211 25175 25218 25215
subst 25188 25211 25209 25216 25219
subst 25188 25209 25190 25210 25220
subst 25188 25190 24826 25208 25221
refl 25176
law 25223
subst 25187 25175 24826 25222 25224
subst 25179 25180 24839 25185 25225
+ 25161 1
* 112 25227
+ 25177 326
= 25228 25229
spec 8600 25157 8601
spec 25230 5 25231
subst 25174 25176 24839 25226 25232
refl 25171
law 25234
subst 25173 25166 24839 25233 25235
+ 1 25168
= 25169 25237
refl 25167
law 25239
subst 25238 70 4368 8575 25240
subst 25170 25171 24845 25236 25241
spec 8596 25158 8602
subst 25165 25167 24845 25242 25243
subst 25165 24845 24828 24860 25244
= 24821 326
= 24820 1
+ 25158 1
+ 25162 5
= 25249 1
+ 25157 13
+ 25161 8
+ 5 25227
= 25252 25253
* 17 4327
+ 25255 8
+ 25255 1
+ 5 25257
= 25256 25258
all 25259
spec 34 25157 2917
spec 25260 1 25261
spec 25254 5 25262
+ 25157 8
+ 25161 18
= 25265 25227
refl 25264
law 25267
subst 25266 8 13 23229 25268
+ 25162 1
+ 25161 25
= 25270 25271
+ 25255 5
+ 25273 1
= 25274 25256
all 25275
spec 23 25157 2917
spec 25276 5 25277
spec 25272 1 25278
subst 25250 25264 25251 25269 25279
subst 25250 25251 25159 25263 25280
= 24820 13
= 24819 1
* 5 24834
* 17 5431
= 25285 1
+ 5 25157
spec 22424 25157 22425
* 5 4368
+ 8611 25289
* 17 2711
+ 9075 25291
= 25292 1
+ 5 25289
+ 17 25291
= 25295 25
= 25291 1
* 64 17
spec 16684 17 16685
* 59 17
* 69 112
= 25301 2648
refl 25300
law 25303
subst 25302 59 64 16720 25304
= 1 25301
spec 84 17 16725
subst 25306 25300 25289 25307 25304
subst 25297 25300 25298 25305 25308
subst 25297 25298 25157 25299 25309
refl 25294
law 25311
subst 25296 25289 25157 25310 25312
+ 1 25291
= 25292 25314
refl 25290
law 25316
subst 25315 8611 5 9752 25317
subst 25293 25294 25287 25313 25318
spec 9758 4368 9761
subst 25286 25290 25287 25319 25320
subst 25286 25287 25158 25288 25321
= 24819 70
refl 475
law 25324
subst 25323 474 24834 25034 25325
subst 25283 25284 25158 25322 25326
refl 476
law 25328
subst 25282 475 25158 25327 25329
subst 25247 25248 25159 25281 25330
refl 477
law 25332
subst 25246 476 25159 25331 25333
subst 25156 25160 24828 25245 25334
refl 478
law 25336
subst 25155 477 24828 25335 25337
subst 24823 25137 25074 25154 25338
subst 24823 25074 24829 25136 25339
subst 24823 24829 480 25073 25340
gen 25341
gen 25342
gen 25343
mp 484 24818 25344
intro 25345
* 19300 5
* 20477 1
s 25348
= 25347 25349
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
= 58 267
imp 25357 89
all 25358
spec 21211 193 2917
spec 308 1 2917
mp 308 25360 25361
imp 707 186
imp 21089 25363
spec 4737 17 4739
spec 25364 112 25365
+ 193 5
= 25367 17
spec 493 5 2917
+ 6 17
= 25370 1
+ 51 13
+ 168 5
= 1 25373
= 25373 1
+ 12340 5
= 25376 1
+ 51 18
= 25378 304
refl 9172
law 25380
subst 25379 8 13 23229 25381
+ 12340 1
+ 51 25
= 25383 25384
spec 11300 5 11301
spec 25385 1 25386
subst 25377 9172 25372 25382 25387
= 25373 13
= 168 1
spec 22424 51 22425
= 1 12345
= 12345 1
= 12350 193
refl 4758
law 25395
subst 25394 4757 5 14367 25396
addS 5 0
law 25398
subst 25393 4758 6 25397 25399
refl 4752
law 25401
subst 25392 4752 6 25400 25402
subst 25390 4752 5605 25391 25403
refl 7
law 25405
subst 25389 6 5605 25404 25406
subst 25375 11298 25372 25388 25407
subst 25374 7 25372 25408 25406
+ 304 5
spec 11300 1 11301
spec 11299 5 25411
= 25370 42
refl 25367
law 25414
subst 25413 193 304 4779 25415
subst 25371 25410 25372 25412 25416
subst 25371 25372 7 25409 25417
subst 25371 7 17 2917 25418
mp 25368 25369 25419
intro 25420
mp 495 25366 25421
mp 1870 25422 2917
mp 13972 25362 25423
* 21349 5
s 24741
= 25425 25426
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
all 25431
imp 25432 89
* 19300 1
* 19299 19299
* 19299 25435
s 25436
= 25434 25437
imp 25438 89
all 25439
= 304 19299
imp 25441 89
all 25442
imp 25443 89
spec 419 452 2917
spec 14725 267 14726
mp 14715 25446 14728
mp 4823 25447 2917
mp 25444 25445 25448
* 635 762
s 25450
* 25451 5
s 24726
= 25452 25453
imp 25454 89
all 25455
imp 25456 89
imp 25457 89
all 25458
imp 25459 89
* 633 21348
* 5354 25461
+ 25462 5
* 21349 25463
= 25464 25426
imp 25465 89
all 25466
imp 25467 89
* 371 19299
* 2288 25469
+ 25470 1
spec 25458 25471 2917
* 19300 25471
* 20477 25470
s 25474
= 25473 25475
spec 25466 25470 2917
= 25464 1
* 19300 25470
+ 25479 25434
* 21349 25462
+ 25481 25425
= 25482 1
+ 25479 25437
* 21348 21348
* 21348 25485
s 25486
+ 25481 25487
= 25488 1
* 585 25470
s 25490
+ 25479 25491
* 20415 25462
s 25493
+ 25481 25494
= 25495 1
+ 19300 585
* 25497 25470
s 25498
+ 21349 20415
* 25500 25462
s 25501
* 1 25462
s 25503
= 25502 25504
= 1 20506
= 20506 1
+ 371 168
* 25508 584
s 25509
+ 633 371
* 25511 591
s 25512
= 25513 1
+ 19299 585
s 25515
= 1 25500
+ 21349 1
+ 21348 1
s 25519
= 25518 25520
spec 11 19299 2917
spec 25521 585 25522
refl 25497
law 25524
subst 25517 25497 25516 25523 25525
= 25513 193
* 25511 1
+ 643 376
= 25528 25529
+ 635 5
* 25531 1
+ 14856 59
= 25532 25533
all 25534
spec 80 371 2917
spec 25535 168 25536
spec 25530 584 25537
refl 25510
law 25539
subst 25527 25509 25515 25538 25540
subst 25514 25516 25497 25526 25541
s 4917
= 20506 25543
s 1555
= 1 25511
addS 371 17
law 25547
refl 25508
law 25549
subst 25546 25508 25545 25548 25550
+ 633 112
= 1 25552
refl 1555
law 25554
subst 25553 1555 127 2917 25555
subst 3193 127 1555 25556 4301
subst 3189 25545 25508 25551 25557
refl 20477
law 25559
subst 25544 633 25508 25558 25560
subst 25507 25510 25497 25542 25561
subst 25506 20477 25497 25562 25560
refl 25499
law 25564
subst 25505 25497 20477 25563 25565
+ 25479 25490
s 25567
+ 25481 25493
s 25569
= 25570 193
= 1 25501
* 25500 1
* 21349 1
* 20415 1
+ 25574 25575
= 25573 25576
+ 25451 5
* 25578 1
* 25451 1
+ 25580 59
= 25579 25581
all 25582
spec 80 19300 2917
spec 25583 585 25584
spec 25577 25470 25585
refl 25498
law 25587
subst 25572 25498 25567 25586 25588
refl 25568
law 25590
subst 25571 25567 25498 25589 25591
addS 25479 25490
law 25593
subst 25496 25568 25499 25592 25594
subst 25496 25499 25475 25566 25595
+ 25481 193
= 25488 25597
= 1 25493
= 25493 1
* 168 2288
* 584 25469
* 25601 25602
* 591 25461
* 1 25604
= 25605 25486
* 371 5354
= 1 25607
= 25607 1
* 371 909
* 633 19068
= 25611 643
refl 25610
law 25613
subst 25612 909 584 2917 25614
+ 25161 2711
+ 3145 25616
+ 5 25617
= 1 25611
= 25611 1
+ 5 3145
* 5580 25621
* 5582 9064
= 25623 1
+ 25621 25616
+ 9064 1
+ 17 4377
= 25626 25627
spec 9731 3145 9732
spec 25628 25616 25629
* 51 25621
* 112 25621
+ 25631 25632
* 51 9064
* 127 9064
+ 25634 25635
= 25636 1
+ 25621 25632
+ 9064 25635
= 25639 25626
= 25635 1
+ 2711 25161
spec 5437 25161 5438
* 112 3145
+ 148 25644
* 127 3156
+ 146 25646
= 25647 1
+ 2711 25644
+ 4355 25646
= 25650 5435
= 25646 1
* 5 421
* 17 7595
= 25654 70
refl 25653
law 25656
subst 25655 421 3156 9137 25657
* 2711 17
* 4355 1
* 17 5441
= 25660 25661
spec 7919 112 7920
spec 25662 17 25663
* 148 17
* 146 112
= 25666 2648
refl 25665
law 25668
subst 25667 148 2711 5444 25669
= 1 25666
* 146 1
* 127 70
= 25672 25673
spec 16466 5 16467
spec 25674 17 25675
subst 25671 25665 25644 25676 25669
subst 25652 25665 25659 25670 25677
subst 25652 25659 25653 25664 25678
subst 25652 25653 25161 25658 25679
refl 25649
law 25681
subst 25651 25644 25161 25680 25682
+ 1 25646
= 25647 25684
refl 25645
law 25686
subst 25685 148 2711 5444 25687
subst 25648 25649 25642 25683 25688
* 127 25
+ 146 5441
= 25690 25691
* 267 8
+ 5667 7611
= 25693 25694
all 25695
spec 74 112 2917
spec 25696 5 25697
spec 25692 3145 25698
subst 25641 25645 25642 25689 25699
subst 25641 25642 25616 25643 25700
refl 25638
law 25702
subst 25640 25632 25616 25701 25703
+ 1 25635
= 25636 25705
= 25634 1
* 51 3145
+ 233 25708
+ 5586 24310
= 25710 1
+ 5 25708
+ 17 24310
= 25713 25
spec 56 3145 2917
refl 25712
law 25716
subst 25714 25708 3145 25715 25717
+ 1 24310
= 25710 25719
refl 25709
law 25721
subst 25720 233 5 5597 25722
subst 25711 25712 25621 25718 25723
spec 24330 3145 24331
subst 25707 25709 25621 25724 25725
refl 25633
law 25727
subst 25706 25631 25621 25726 25728
subst 25637 25638 25625 25704 25729
spec 5604 25621 5611
subst 25624 25633 25625 25730 25731
subst 25624 25625 25618 25630 25732
* 5580 909
* 5582 19068
= 25735 5602
= 19068 1
* 12340 5
* 5580 17
= 25739 1
+ 233 69
+ 5586 421
= 25742 1
+ 5 69
+ 17 421
= 25745 25
refl 25744
law 25747
subst 25746 69 3145 7928 25748
= 25742 25186
refl 25741
law 25751
subst 25750 233 5 5597 25752
subst 25743 25744 25621 25749 25753
= 24400 24403
spec 5609 17 5610
spec 25755 5 25756
subst 25740 25741 25621 25754 25757
= 19068 4368
refl 909
law 25760
subst 25759 168 12340 12363 25761
subst 25737 25738 25621 25758 25762
refl 25734
law 25764
subst 25736 909 25621 25763 25765
* 1 19068
= 25611 25767
subst 25768 371 5580 5640 25614
subst 25620 25734 25622 25766 25769
subst 25620 25622 25618 25733 25770
subst 25619 25610 25618 25771 25614
* 12340 5577
* 5580 9725
= 25774 1
+ 3145 25161
+ 5577 25776
+ 3156 25255
+ 9725 25778
= 25779 1
+ 2711 25776
+ 5 25781
+ 4355 25778
+ 17 25783
= 25784 25
= 25783 1
+ 3145 25642
+ 4355 25255
+ 3156 25788
= 25789 4377
refl 25787
law 25791
subst 25790 25642 25616 25643 25792
+ 4355 4377
+ 3156 5435
= 25794 25795
+ 869 8
+ 869 1
+ 5 25798
= 25797 25799
all 25800
spec 34 2711 2917
spec 25801 3145 25802
spec 25796 25161 25803
subst 25786 25787 25617 25793 25804
refl 25782
law 25806
subst 25785 25781 25617 25805 25807
spec 9728 25776 9733
subst 25780 25782 25618 25808 25809
* 51 5577
* 17 5577
+ 25811 25812
* 51 9725
* 112 9725
+ 25814 25815
= 25816 1
+ 5577 25812
+ 9725 25815
= 25819 9726
= 25815 1
+ 69 25291
* 112 4355
+ 421 25823
= 25824 1
+ 3145 25291
+ 3156 25823
= 25827 4377
= 25823 1
* 3145 112
spec 7915 112 7921
* 421 127
= 25832 5157
refl 25301
law 25834
subst 25833 69 3145 7928 25835
= 1 25832
spec 7935 112 7941
subst 25837 25301 25291 25838 25835
subst 25829 25301 25830 25836 25839
subst 25829 25830 25161 25831 25840
refl 25826
law 25842
subst 25828 25291 25161 25841 25843
+ 1 25823
= 25824 25845
refl 25822
law 25847
subst 25846 69 3145 7928 25848
subst 25825 25826 25776 25844 25849
* 112 25
+ 421 326
= 25851 25852
spec 8600 5 8601
spec 25853 2711 25854
subst 25821 25822 25776 25850 25855
refl 25818
law 25857
subst 25820 25812 25776 25856 25858
+ 1 25815
= 25816 25860
= 25814 1
+ 233 24971
* 51 4355
+ 5586 25864
= 25865 1
+ 5 24971
+ 17 25864
= 25868 25
spec 56 2711 2917
refl 25867
law 25871
subst 25869 24971 2711 25870 25872
+ 1 25864
= 25865 25874
refl 25863
law 25876
subst 25875 233 5 5597 25877
subst 25866 25867 5577 25873 25878
spec 24330 2711 24331
subst 25862 25863 5577 25879 25880
refl 25813
law 25882
subst 25861 25811 5577 25881 25883
subst 25817 25818 25777 25859 25884
spec 25755 5577 25756
subst 25775 25813 25777 25885 25886
subst 25775 25777 25618 25810 25887
* 12340 2288
* 5580 5354
= 25890 24400
refl 25889
law 25892
subst 25891 2288 5577 5644 25893
* 1 5354
= 25607 25895
refl 25601
law 25897
subst 25896 168 12340 12363 25898
subst 25609 25889 25773 25894 25899
subst 25609 25773 25618 25888 25900
subst 25609 25618 25610 25772 25901
subst 25609 25610 19299 25615 25902
subst 25608 25601 19299 25903 25898
* 21348 1
= 25905 25486
= 1 25604
= 25604 1
* 584 371
* 25909 19299
* 591 633
* 25911 21348
* 1 21348
= 25912 25913
spec 4918 371 4919
refl 25910
law 25916
subst 25914 25909 19299 25915 25917
= 1 25912
* 25911 1
* 591 643
= 25920 25921
spec 12029 371 12030
spec 25922 19299 25923
subst 25919 25910 25602 25924 25917
subst 25908 25910 25435 25918 25925
refl 25602
law 25927
subst 25907 25602 25435 25926 25928
refl 25436
law 25930
subst 25906 25435 25602 25929 25931
subst 25606 19299 25601 25904 25932
* 5354 1
* 20415 25934
* 25607 4916
= 25935 25936
* 20461 59
* 640 10139
= 25938 25939
all 25940
* 6615 59
* 1476 70
= 25942 25943
all 25944
all 25945
spec 427 168 2917
spec 25946 584 25947
spec 25941 2288 25948
spec 25937 25469 25949
subst 25600 25603 25436 25933 25950
refl 25490
law 25952
subst 25599 25490 25436 25951 25953
refl 25484
law 25955
subst 25598 25436 25490 25954 25956
subst 25489 25492 25475 25596 25957
+ 25481 1
= 25482 25959
refl 25480
law 25961
subst 25960 25434 25437 2917 25962
subst 25483 25484 25475 25958 25963
+ 25462 1
* 21349 25965
+ 25481 25574
= 25966 25967
* 25451 8
+ 25452 25580
= 25969 25970
all 25971
spec 74 19300 2917
spec 25972 25470 25973
spec 25968 1 25974
subst 25478 25480 25475 25964 25975
mp 25476 25477 25976
intro 25977
mp 25468 25472 25978
intro 25979
mp 25460 2917 25980
intro 25981
gen 25982
mp 25440 25449 25983
intro 25984
dne 25985
mp 25433 2917 25986
intro 25987
gen 25988
mp 25359 25424 25989
intro 25990
dne 25991
mp 25356 2917 25992
intro 25993
gen 25994
mp 450 2917 25995
intro 25996
dne 25997
intro 25998
intro 25999
intro 26000
intro 26001
gen 26002
gen 26003
gen 26004
gen 26005
mp 473 25346 26006
intro 26007
* 7595 69
= 26009 1
* 112 83
* 112 69
* 127 26012
= 26013 1
* 112 16683
* 146 148
= 1 26016
spec 25674 70 25675
refl 423
law 26019
subst 26017 423 26015 26018 26020
= 26013 5441
= 26012 1
* 17 148
= 1 26024
= 26024 1
= 26024 70
refl 16683
law 26028
subst 26027 70 4368 8575 26029
subst 26026 25289 25157 25310 26030
subst 26025 16683 25157 26031 26029
* 17 64
= 25644 1
* 1 69
= 25653 59
refl 26035
law 26037
subst 26036 69 3145 7928 26038
* 4368 5
spec 8568 5 8570
* 70 5
= 25665 4368
refl 26042
law 26044
subst 26043 70 4368 8575 26045
= 1 25665
spec 7918 5 8580
subst 26047 26042 26033 26048 26045
subst 26034 26042 26040 26046 26049
subst 26034 26040 26035 26041 26050
subst 26034 26035 25157 26039 26051
= 26012 326
refl 83
law 26054
subst 26053 59 64 16720 26055
subst 26023 26033 25157 26052 26056
subst 26023 25157 16683 26032 26057
refl 26011
law 26059
subst 26022 83 16683 26058 26060
subst 26014 26015 423 26021 26061
spec 24244 59 24245
subst 26010 26011 423 26062 26063
gen 26064
gen 26065
gen 26066
gen 26067
mp 428 26008 26068
intro 26069
spec 410 1 2917
mp 317 26071 2917
* 17 24824
s 26073
= 1503 26074
imp 26075 89
all 26076
imp 26077 89
s 59
* 6 26079
= 26080 414
spec 26076 26079 2917
* 193 3184
* 1 1
* 1 26084
s 26085
= 26083 26086
subst 5208 5 193 2917 5216
* 6 5
s 26089
* 19532 26090
= 26091 1
+ 26084 26085
+ 26084 26093
+ 26084 26094
+ 1 26095
+ 1 26096
+ 1 26097
+ 51 26098
+ 51 26099
* 193 193
* 193 26101
s 26102
* 6 6
* 6 26104
s 26105
= 1 26106
= 26106 1
+ 26099 51
+ 412 413
+ 412 26110
+ 412 26111
+ 5 26112
+ 5 26113
+ 5 26114
+ 51 26115
+ 26116 51
= 26117 1
+ 26098 51
+ 51 26119
+ 26115 51
+ 51 26121
= 26122 304
= 26121 1
+ 51 26097
+ 1 26125
spec 9173 26097 9175
+ 26097 51
+ 1 26128
+ 26114 51
+ 5 26130
= 26131 8
= 26130 1
+ 51 26096
+ 1 26134
spec 9173 26096 9175
+ 26096 51
+ 1 26137
+ 26113 51
+ 5 26139
= 26140 8
= 26139 1
+ 51 26095
+ 1 26143
spec 9173 26095 9175
+ 26095 51
+ 1 26146
+ 26112 51
+ 5 26148
= 26149 8
= 26148 1
+ 51 26094
+ 26084 26152
+ 412 304
+ 412 1
+ 51 26155
= 26154 26156
+ 24824 8
+ 24824 1
+ 5 26159
= 26158 26160
all 26161
spec 34 26084 2917
spec 26162 51 26163
spec 26157 26094 26164
+ 26094 51
+ 26084 26166
+ 26111 51
+ 412 26168
= 26169 26155
= 26168 1
+ 51 26093
+ 26084 26172
spec 26157 26093 26164
+ 26093 51
+ 26084 26175
+ 26110 51
+ 412 26177
= 26178 26155
= 26177 1
+ 51 26085
+ 26084 26181
spec 26157 26085 26164
+ 26085 51
+ 26084 26184
+ 413 51
+ 412 26186
= 26187 26155
+ 413 1
+ 1 413
= 26189 26190
spec 15 26085 2917
spec 26191 51 26192
refl 26185
law 26194
subst 26188 26184 26181 26193 26195
+ 26110 1
+ 412 26189
= 26197 26198
+ 24824 5
+ 26200 1
= 26201 26158
all 26202
spec 23 26084 2917
spec 26203 26085 26204
spec 26199 51 26205
subst 26180 26185 26182 26196 26206
subst 26180 26182 26172 26183 26207
refl 26176
law 26209
subst 26179 26175 26172 26208 26210
+ 26111 1
+ 412 26197
= 26212 26213
spec 26203 26093 26204
spec 26214 51 26215
subst 26171 26176 26173 26211 26216
subst 26171 26173 26152 26174 26217
refl 26167
law 26219
subst 26170 26166 26152 26218 26220
+ 26112 1
+ 412 26212
= 26222 26223
spec 26203 26094 26204
spec 26224 51 26225
subst 26151 26167 26153 26221 26226
subst 26151 26153 26143 26165 26227
refl 26147
law 26229
subst 26150 26146 26143 26228 26230
+ 26113 1
+ 5 26222
= 26232 26233
spec 22 26095 9185
spec 26234 51 26235
subst 26142 26147 26144 26231 26236
subst 26142 26144 26134 26145 26237
refl 26138
law 26239
subst 26141 26137 26134 26238 26240
+ 26114 1
+ 5 26232
= 26242 26243
spec 22 26096 9185
spec 26244 51 26245
subst 26133 26138 26135 26241 26246
subst 26133 26135 26125 26136 26247
refl 26129
law 26249
subst 26132 26128 26125 26248 26250
+ 26115 1
+ 5 26242
= 26252 26253
spec 22 26097 9185
spec 26254 51 26255
subst 26124 26129 26126 26251 26256
subst 26124 26126 26099 26127 26257
refl 26120
law 26259
subst 26123 26119 26099 26258 26260
+ 26116 1
+ 51 26252
= 26262 26263
spec 11300 26098 11301
spec 26264 51 26265
subst 26118 26120 26100 26261 26266
s 26099
= 1 26117
+ 26099 0
s 26270
+ 26116 0
s 26272
= 26273 193
add0 26099
law 26275
refl 26271
law 26277
subst 26274 26270 26099 26276 26278
addS 26099 0
law 26280
subst 26118 26271 26268 26279 26281
refl 26109
law 26283
subst 26269 26109 26268 26282 26284
= 26106 193
= 26105 1
+ 1 26084
+ 1 26288
+ 51 26289
* 304 26290
+ 5 412
+ 5 26292
+ 51 26293
* 5605 26294
= 26295 1
+ 1 26094
+ 26290 26297
+ 5 26111
+ 26294 26299
= 26300 1
+ 26289 26297
+ 51 26302
+ 26293 26299
+ 51 26304
= 26305 304
= 26304 1
+ 26288 26297
+ 1 26308
+ 26292 26299
+ 5 26310
= 26311 8
= 26310 1
+ 26084 26297
+ 1 26314
+ 412 26299
+ 5 26316
= 26317 8
+ 412 8
+ 5 26155
= 26319 26320
spec 26162 1 26163
spec 26321 26094 26322
refl 26315
law 26324
subst 26318 26314 26096 26323 26325
+ 26292 1
= 26327 26320
spec 22 26084 9185
spec 26328 26297 26329
subst 26313 26315 26097 26326 26330
refl 26309
law 26332
subst 26312 26308 26097 26331 26333
+ 26293 1
+ 5 26327
= 26335 26336
spec 22 26288 9185
spec 26337 26297 26338
subst 26307 26309 26098 26334 26339
refl 26303
law 26341
subst 26306 26302 26098 26340 26342
+ 26294 1
+ 51 26335
= 26344 26345
spec 11300 26289 11301
spec 26346 26297 26347
subst 26301 26303 26099 26343 26348
* 51 26290
* 1 26290
+ 26350 26351
* 51 26294
* 5 26294
+ 26353 26354
= 26355 1
+ 26290 26351
+ 26294 26354
= 26358 26344
= 26354 1
* 1 26289
+ 52 26361
* 5 26293
+ 8611 26363
= 26364 1
+ 1 26361
+ 5 26363
= 26367 8
= 26363 1
* 1 26288
+ 26084 26370
* 5 26292
+ 412 26372
= 26373 26155
* 5 8
+ 412 59
= 26375 26376
spec 73 1 8622
spec 26377 26084 26378
refl 26371
law 26380
subst 26374 26370 26093 26379 26381
spec 26377 26288 26378
subst 26369 26371 26094 26382 26383
refl 26366
law 26385
subst 26368 26361 26094 26384 26386
+ 1 26363
= 26364 26388
refl 26362
law 26390
subst 26389 52 1 8615 26391
subst 26365 26366 26297 26387 26392
spec 8621 26289 8623
subst 26360 26362 26297 26393 26394
refl 26357
law 26396
subst 26359 26351 26297 26395 26397
+ 1 26354
= 26355 26399
= 26353 1
* 51 26289
+ 7254 26402
* 51 26293
+ 7254 26404
= 26405 1
+ 51 26402
+ 51 26404
= 26408 304
= 26404 1
* 51 26288
+ 55 26411
* 51 26292
+ 233 26413
= 26414 1
+ 1 26411
+ 5 26413
= 26417 8
= 26413 1
* 51 26084
+ 55 26420
* 51 412
+ 233 26422
= 26423 1
+ 1 26420
+ 5 26422
= 26426 8
spec 56 26084 2917
refl 26425
law 26429
subst 26427 26420 26084 26428 26430
+ 1 26422
= 26423 26432
refl 26421
law 26434
subst 26433 55 1 17134 26435
subst 26424 26425 26288 26431 26436
spec 16621 1 16622
spec 16620 26084 26438
subst 26419 26421 26288 26437 26439
refl 26416
law 26441
subst 26418 26411 26288 26440 26442
+ 1 26413
= 26414 26444
refl 26412
law 26446
subst 26445 55 1 17134 26447
subst 26415 26416 26289 26443 26448
spec 16620 26288 26438
subst 26410 26412 26289 26449 26450
refl 26407
law 26452
subst 26409 26402 26289 26451 26453
+ 1 26404
= 26405 26455
refl 26403
law 26457
subst 26456 7254 51 7255 26458
subst 26406 26407 26290 26454 26459
spec 24989 26289 24990
subst 26401 26403 26290 26460 26461
refl 26352
law 26463
subst 26400 26350 26290 26462 26464
subst 26356 26357 26298 26398 26465
spec 5609 1 5610
spec 5608 26290 26467
subst 26296 26352 26298 26466 26468
subst 26296 26298 26099 26349 26469
* 304 26101
* 5605 26104
= 26472 5606
= 26104 1
* 304 304
* 5605 5605
= 26476 1
+ 304 26288
spec 11299 26288 25411
* 1 304
+ 24987 26480
* 51 5605
* 5 5605
+ 26482 26483
= 26484 1
+ 304 26480
+ 5605 26483
= 26487 11298
= 26483 1
+ 52 26084
+ 8611 412
+ 1 412
= 26491 26492
refl 26490
law 26494
subst 26493 52 1 8615 26495
spec 8621 1 8623
subst 26489 26490 26288 26496 26497
refl 26486
law 26499
subst 26488 26480 26288 26498 26500
+ 1 26483
= 26484 26502
= 26482 1
+ 7254 233
= 26505 1
+ 51 55
+ 51 233
= 26508 304
refl 26507
law 26510
subst 26509 55 1 17134 26511
+ 1 233
= 26505 26513
refl 24988
law 26515
subst 26514 7254 51 7255 26516
subst 26506 26507 304 26512 26517
spec 24989 1 24990
subst 26504 24988 304 26518 26519
refl 26481
law 26521
subst 26503 24987 304 26520 26522
subst 26485 26486 26478 26501 26523
spec 5608 304 26467
subst 26477 26481 26478 26524 26525
subst 26477 26478 26290 26479 26526
* 304 193
* 5605 6
= 26529 5606
refl 26528
law 26531
subst 26530 193 304 4779 26532
* 1 6
= 26104 26534
refl 26101
law 26536
subst 26535 193 304 4779 26537
subst 26474 26528 26475 26533 26538
subst 26474 26475 26290 26527 26539
refl 26471
law 26541
subst 26473 26101 26290 26540 26542
* 1 26104
= 26105 26544
refl 26102
law 26546
subst 26545 193 304 4779 26547
subst 26287 26471 26291 26543 26548
subst 26287 26291 26099 26470 26549
refl 26103
law 26551
subst 26286 26102 26099 26550 26552
subst 26108 26268 26109 26285 26553
subst 26108 26109 26100 26267 26554
subst 26107 26103 26100 26555 26552
+ 51 304
+ 51 26288
* 26557 26558
+ 51 5605
+ 51 26292
* 26560 26561
= 26562 1
+ 1 26297
+ 51 26564
+ 26558 26565
+ 5 26299
+ 51 26567
+ 26561 26568
= 26569 1
+ 26288 26565
+ 51 26571
+ 26292 26568
+ 51 26573
= 26574 304
= 26573 1
+ 26084 26565
+ 1 26577
+ 412 26568
+ 5 26579
= 26580 8
= 26579 1
+ 26084 26564
+ 51 26583
+ 412 26567
+ 51 26585
= 26586 304
= 26585 1
spec 26321 26297 26322
subst 26588 26315 26097 26326 26589
refl 26584
law 26591
subst 26587 26583 26097 26590 26592
spec 26157 26564 26164
subst 26582 26584 26125 26593 26594
refl 26578
law 26596
subst 26581 26577 26125 26595 26597
spec 26328 26565 26329
subst 26576 26578 26126 26598 26599
subst 26576 26126 26099 26127 26600
refl 26572
law 26602
subst 26575 26571 26099 26601 26603
+ 26561 1
+ 51 26327
= 26605 26606
spec 11300 26288 11301
spec 26607 26565 26608
subst 26570 26572 26100 26604 26609
* 51 26558
* 304 26558
+ 26611 26612
* 51 26561
* 5605 26561
+ 26614 26615
= 26616 1
+ 26558 26612
+ 26561 26615
= 26619 26605
= 26615 1
+ 1 26093
+ 26558 26622
+ 5 26110
+ 26561 26624
= 26625 1
+ 26288 26622
+ 51 26627
+ 26292 26624
+ 51 26629
= 26630 304
= 26629 1
+ 26084 26622
+ 1 26633
+ 412 26624
+ 5 26635
= 26636 8
spec 26321 26093 26322
refl 26634
law 26639
subst 26637 26633 26297 26638 26640
spec 26328 26622 26329
subst 26632 26634 26564 26641 26642
refl 26628
law 26644
subst 26631 26627 26564 26643 26645
spec 26607 26622 26608
subst 26626 26628 26565 26646 26647
* 1 26558
+ 26611 26649
* 5 26561
+ 26614 26651
= 26652 1
+ 26558 26649
+ 26561 26651
= 26655 26605
= 26651 1
+ 52 26370
+ 8611 26372
= 26659 1
+ 1 26370
+ 5 26372
= 26662 8
refl 26661
law 26664
subst 26663 26370 26093 26379 26665
+ 1 26372
= 26659 26667
refl 26658
law 26669
subst 26668 52 1 8615 26670
subst 26660 26661 26622 26666 26671
spec 8621 26288 8623
subst 26657 26658 26622 26672 26673
refl 26654
law 26675
subst 26656 26649 26622 26674 26676
+ 1 26651
= 26652 26678
= 26614 1
+ 7254 26411
+ 7254 26413
= 26682 1
+ 51 26411
+ 51 26413
= 26685 304
refl 26684
law 26687
subst 26686 26411 26288 26440 26688
= 26682 26444
refl 26681
law 26691
subst 26690 7254 51 7255 26692
subst 26683 26684 26558 26689 26693
spec 24989 26288 24990
subst 26680 26681 26558 26694 26695
refl 26650
law 26697
subst 26679 26611 26558 26696 26698
subst 26653 26654 26623 26677 26699
spec 5608 26558 26467
subst 26621 26650 26623 26700 26701
subst 26621 26623 26565 26648 26702
refl 26618
law 26704
subst 26620 26612 26565 26703 26705
+ 1 26615
= 26616 26707
refl 26613
law 26709
subst 26708 26611 26558 26696 26710
subst 26617 26618 26566 26706 26711
* 26560 1
+ 55 5606
= 26713 26714
spec 5609 304 5610
spec 26715 26558 26716
subst 26563 26613 26566 26712 26717
subst 26563 26566 26100 26610 26718
* 193 1
s 26720
* 26557 26721
* 26560 26090
= 26723 26713
= 26090 1
+ 26288 51
+ 26292 51
= 26727 1
+ 51 26084
+ 1 26729
spec 9173 26084 9175
+ 26084 51
+ 1 26732
+ 412 51
+ 5 26734
= 26735 8
= 26155 26492
spec 15 26084 2917
spec 26737 51 26738
refl 26733
law 26740
subst 26736 26732 26729 26739 26741
spec 26328 51 26329
subst 26728 26733 26730 26742 26743
subst 26728 26730 26558 26731 26744
s 26288
= 1 26727
+ 26288 0
s 26748
+ 26292 0
s 26750
= 26751 193
add0 26288
law 26753
refl 26749
law 26755
subst 26752 26748 26288 26754 26756
addS 26288 0
law 26758
subst 26728 26749 26746 26757 26759
refl 26726
law 26761
subst 26747 26726 26746 26760 26762
= 26090 193
= 26089 1
* 304 1
* 5605 5
= 26767 1
+ 55 26084
+ 233 412
= 26770 26492
refl 26769
law 26772
subst 26771 55 1 17134 26773
spec 5608 1 26467
subst 26768 26769 26288 26774 26775
= 26089 64
refl 26720
law 26778
subst 26777 193 304 4779 26779
subst 26765 26766 26288 26776 26780
refl 26721
law 26782
subst 26764 26720 26288 26781 26783
subst 26725 26746 26726 26763 26784
subst 26725 26726 26558 26745 26785
refl 26722
law 26787
subst 26724 26721 26558 26786 26788
* 1 26090
= 26091 26790
s 193
= 19532 1
+ 304 51
+ 5605 51
= 26795 1
+ 51 4749
+ 51 4752
= 26798 304
refl 26797
law 26800
subst 26799 4749 304 4751 26801
spec 11299 51 25411
subst 26796 26797 26557 26802 26803
s 304
= 1 26795
+ 304 0
s 26807
+ 5605 0
s 26809
= 26810 193
add0 304
law 26812
refl 26808
law 26814
subst 26811 26807 304 26813 26815
addS 304 0
law 26817
subst 26796 26808 26805 26816 26818
refl 26794
law 26820
subst 26806 26794 26805 26819 26821
= 19532 193
refl 26792
law 26824
subst 26823 193 304 4779 26825
subst 26793 26805 26794 26822 26826
subst 26793 26794 26557 26804 26827
* 26792 26721
refl 26829
law 26830
subst 26791 26792 26557 26828 26831
subst 26092 26722 26559 26789 26832
subst 26092 26559 26100 26719 26833
subst 26092 26100 26103 26556 26834
subst 26087 193 5 26088 26835
mp 26081 26082 26836
intro 26837
mp 26078 2917 26838
intro 26839
gen 26840
mp 196 26072 26841
intro 26842
dne 26843
intro 26844
gen 26845
mp 420 26070 26846
intro 26847
spec 9962 1 9963
mp 317 26849 2917
mp 9960 26850 12970
intro 26851
mp 192 12982 26852
intro 26853
gen 26854
mp 411 26848 26855
intro 26856
imp 398 89
all 26858
= 21727 17
imp 26860 89
all 26861
imp 26862 89
imp 26863 89
imp 688 26864
imp 26865 89
imp 26866 89
all 26867
imp 26868 89
* 193 5
spec 388 26870 2917
spec 26869 17 26871
imp 696 89
all 26873
imp 26874 89
spec 26873 1 2917
imp 21734 696
* 453 1
+ 26878 5
= 26879 584
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
imp 19033 26884
imp 26885 89
imp 26886 19042
all 26887
= 391 591
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 257 26893
imp 26894 89
= 591 259
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 257 26900
imp 26901 89
imp 26895 26902
all 26903
all 26904
spec 402 112 2917
spec 26905 17 26906
spec 26888 5 26907
spec 26877 1 26908
mp 398 26909 2917
mp 266 26876 26910
intro 26911
mp 26875 2917 26912
intro 26913
gen 26914
mp 26859 26872 26915
intro 26916
dne 26917
gen 26918
gen 26919
gen 26920
mp 409 26857 26921
intro 26922
mp 397 2917 21873
intro 26924
dne 26925
mp 257 2917 26926
mp 395 2917 2917
intro 26928
intro 26929
mp 397 2917 26930
intro 26931
dne 26932
spec 536 1 2917
= 1 21886
subst 26935 391 127 2917 21894
subst 5964 391 259 21895 26936
mp 260 26934 26937
intro 26938
mp 538 2917 26939
intro 26940
gen 26941
mp 394 26933 26942
intro 26943
dne 26944
mp 263 26927 26945
intro 26946
intro 26947
gen 26948
gen 26949
gen 26950
gen 26951
mp 403 26923 26952
intro 26953
= 377 168
imp 26955 89
all 26956
imp 26957 89
imp 26958 89
imp 375 26959
imp 26960 89
imp 26961 89
all 26962
imp 26963 89
imp 387 26964
all 26965
= 7 168
imp 26967 89
all 26968
imp 26969 89
+ 1503 5
= 26971 0
imp 26972 89
all 26973
imp 26974 89
imp 26975 89
imp 26970 26976
imp 26977 89
imp 26978 89
all 26979
imp 26980 89
ind 387
+ 58 0
= 26983 0
imp 26984 89
all 26985
imp 26986 89
imp 26987 89
imp 308 26988
imp 26989 89
spec 26979 0 2917
mp 308 2917 25361
* 193 0
+ 26993 0
= 26994 0
spec 26985 0 2917
* 6 0
+ 26997 0
= 26998 1
mul0 193
law 27000
add0 26993
law 27002
subst 26999 26993 0 27001 27003
mp 26995 26996 27004
intro 27005
mp 26987 26992 27006
intro 27007
mp 26990 26991 27008
intro 27009
mp 26981 26982 27010
+ 643 5
= 27012 371
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 14009 27017
imp 27018 89
imp 27019 89
all 27020
imp 27021 89
mp 381 2917 2917
intro 27023
intro 27024
mp 383 2917 27025
intro 27026
dne 27027
+ 14856 5
= 27029 633
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
imp 24585 27034
imp 27035 89
imp 27036 89
all 27037
imp 27038 89
= 6 371
imp 27040 89
= 13470 633
imp 27042 89
all 27043
imp 27044 89
+ 643 168
= 27046 371
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
imp 27045 27051
imp 27052 89
spec 27037 6 2917
imp 25390 89
imp 27055 13533
imp 4734 27056
spec 210 6 2917
spec 27057 371 27058
mp 21106 27059 2917
mp 27041 27060 2917
mp 27045 2917 27061
+ 376 6
= 27063 168
spec 27048 1 2917
+ 640 168
= 27066 1
s 377
s 21916
= 27069 193
refl 27068
law 27071
subst 27070 377 17 2917 27072
addS 376 5
law 27074
subst 27067 27068 168 27073 27075
mp 27064 27065 27076
intro 27077
mp 27050 27062 27078
intro 27079
mp 27053 27054 27080
intro 27081
mp 27039 2917 27082
intro 27083
+ 643 0
= 27085 371
imp 27086 89
all 27087
imp 27088 89
imp 27089 89
imp 14719 27090
imp 27091 89
spec 27037 0 2917
spec 308 112 2917
mp 14719 2917 27094
* 371 193
+ 27096 0
= 27097 168
spec 27087 193 2917
+ 22318 0
= 27100 1
+ 376 371
= 22164 1
+ 64 1
+ 64 168
= 27104 27105
= 1 633
= 1 168
refl 6
law 27109
subst 27108 6 371 2917 27110
refl 371
law 27112
subst 27107 371 6 27111 27113
+ 58 6
refl 27115
law 27116
subst 27106 6 371 27114 27117
subst 27103 27063 168 27076 27118
mulS 371 1
law 27120
add0 27096
law 27122
subst 27101 27096 27102 27121 27123
subst 27101 27102 168 27119 27124
mp 27098 27099 27125
intro 27126
mp 27089 27095 27127
intro 27128
mp 27092 27093 27129
intro 27130
mp 27039 2917 27131
intro 27132
mp 27041 27084 27133
intro 27134
dne 27135
mp 27039 2917 27136
intro 27137
gen 27138
mp 380 27028 27139
intro 27140
dne 27141
intro 27142
mp 383 2917 22055
intro 27144
dne 27145
mp 375 27143 27146
mp 27022 2917 27147
intro 27148
gen 27149
mp 386 2917 27150
intro 27151
dne 27152
intro 27153
gen 27154
mp 26966 27011 27155
gen 27156
mp 389 26954 27157
intro 27158
imp 13538 356
imp 317 27160
all 27161
imp 27162 360
imp 27163 89
imp 27164 89
imp 317 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
imp 368 27170
all 27171
imp 12905 356
imp 317 27173
all 27174
imp 27175 200
imp 27176 89
imp 27177 89
imp 317 27178
imp 27179 89
imp 27180 89
all 27181
imp 27182 89
ind 368
= 59 168
imp 27185 89
all 27186
imp 27187 89
imp 12905 27188
imp 317 27189
all 27190
imp 102 89
imp 27191 27192
imp 27193 89
imp 27194 89
imp 308 27195
imp 27196 89
spec 27181 193 2917
= 304 0
imp 27199 89
all 27200
imp 27201 89
spec 181 0 2917
imp 108 317
imp 313 27204
all 27205
spec 125 51 2917
spec 27206 1 27207
spec 27205 0 27208
mp 317 27209 2917
mp 12905 27210 2917
mp 27202 27203 27211
intro 27212
dne 27213
intro 27214
intro 27215
gen 27216
mp 27191 2917 27217
mp 102 27218 21709
intro 27219
mp 27194 26992 27220
intro 27221
mp 27197 27198 27222
intro 27223
mp 27183 27184 27224
= 8 633
imp 27226 89
all 27227
imp 27228 89
imp 27229 356
imp 317 27230
all 27231
imp 27232 7088
imp 27233 89
imp 27234 89
imp 317 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
* 5 168
= 304 27241
imp 27242 89
all 27243
imp 27244 89
= 59 9008
imp 27246 89
all 27247
imp 27248 89
imp 13538 27249
imp 317 27250
all 27251
= 113 27241
imp 27253 89
all 27254
imp 27255 89
imp 27256 89
imp 27252 27257
imp 27258 89
imp 27259 89
imp 27245 27260
imp 27261 89
spec 27238 26534 2917
= 304 168
imp 27264 89
all 27265
imp 27266 89
spec 323 6 5218
mp 317 27268 2917
spec 308 5 2917
mp 27267 27269 27270
mp 27245 2917 27271
imp 27108 89
= 70 112
imp 27274 89
all 27275
imp 27276 89
= 70 148
imp 27278 89
all 27279
imp 27280 89
imp 27277 27281
spec 337 1 2917
spec 336 5 27283
spec 27282 168 27284
imp 436 488
imp 317 27286
spec 27287 1 2917
mp 317 27288 2917
spec 339 17 24707
spec 209 168 22405
mp 13538 27291 2917
mp 27273 27292 2917
mp 375 27290 27293
mp 352 27289 27294
mp 356 27285 27295
mp 27249 2917 27296
intro 27297
= 64 27241
spec 27247 5 2917
= 4368 9008
subst 4681 1 168 2917 4702
= 376 12262
spec 66 168 2917
spec 27303 5 27304
subst 27301 168 1 27302 27305
mp 27299 27300 27306
intro 27307
mp 27249 2917 27308
intro 27309
mp 27273 27298 27310
intro 27311
dne 27312
intro 27313
intro 27314
gen 27315
mp 27252 2917 27316
= 8 27241
imp 27318 89
all 27319
imp 27320 89
spec 20899 1 20900
spec 22553 26534 27322
mp 121 27323 2917
spec 347 1 2917
spec 346 6 27325
mp 27267 27326 27270
mp 27321 27324 27327
mp 27256 27317 27328
intro 27329
mp 27259 27272 27330
intro 27331
mp 27262 27263 27332
intro 27333
intro 27334
mp 121 2917 2917
intro 27336
intro 27337
mp 361 2917 27338
intro 27339
dne 27340
mp 121 27335 27341
intro 27342
mp 359 2917 2917
intro 27344
intro 27345
mp 361 2917 27346
intro 27347
dne 27348
mp 359 27343 27349
intro 27350
mp 362 2917 2917
intro 27352
intro 27353
mp 364 2917 27354
intro 27355
dne 27356
mp 362 27351 27357
intro 27358
mp 364 2917 21067
intro 27360
dne 27361
mp 317 27359 27362
intro 27363
mp 365 27364 2917
mp 27240 2917 27365
intro 27366
gen 27367
mp 367 2917 27368
intro 27369
dne 27370
intro 27371
gen 27372
mp 27172 27225 27373
gen 27374
mp 370 27159 27375
intro 27376
+ 9075 1
= 27378 69
imp 27379 89
all 27380
imp 27381 89
= 25 9075
imp 27383 89
all 27384
imp 27385 89
= 113 9077
imp 27387 89
all 27388
imp 27389 89
+ 9077 1
= 27391 5
imp 27392 89
all 27393
imp 27394 89
imp 27395 121
imp 27390 27396
spec 22554 8611 22555
spec 27397 59 27398
= 5 8611
spec 5860 8611 5861
= 1 9075
refl 8611
law 27403
subst 27402 8611 5 9752 27404
mp 27400 27401 27405
mp 27386 27399 27406
= 27391 148
imp 27408 89
all 27409
imp 27410 89
imp 317 27411
imp 4402 27412
= 147 5658
imp 27414 89
all 27415
imp 27416 89
imp 108 27417
imp 13805 27418
all 27419
= 2355 112
imp 27421 89
all 27422
imp 27423 89
+ 7968 1
= 27425 148
imp 27426 89
all 27427
imp 27428 89
imp 108 27429
imp 27424 27430
all 27431
all 27432
spec 157 5 2917
spec 27433 5 27434
spec 27420 51 27435
spec 27413 1 27436
mp 4392 27437 21100
mp 317 27438 2917
mp 27382 27407 27439
intro 27440
gen 27441
gen 27442
mp 348 27377 27443
intro 27444
+ 12345 1
= 27446 4752
imp 27447 89
all 27448
imp 27449 89
= 15548 18
imp 27451 89
all 27452
imp 27453 89
imp 27454 22551
all 27455
spec 166 5 2917
spec 27456 1 27457
spec 164 51 27458
= 169 4752
imp 27460 89
all 27461
imp 27462 89
= 27446 168
imp 27464 89
all 27465
imp 27466 89
+ 5616 1
= 27468 371
imp 27469 89
all 27470
imp 27471 89
= 27468 5
imp 27473 89
all 27474
imp 27475 89
imp 4734 27476
imp 27472 27477
+ 5621 1
= 27479 17
imp 27480 89
all 27481
imp 27482 89
= 27479 5
imp 27484 89
all 27485
imp 27486 89
imp 108 27487
imp 27483 27488
all 27489
spec 125 4752 2917
spec 27490 6 27491
spec 27478 4749 27492
= 4752 6
imp 25393 27476
spec 110 4752 2917
spec 27495 6 27496
subst 27108 6 5605 25404 27110
subst 25393 5605 6 27498 25391
mp 27494 27497 27499
mp 27467 27493 27500
= 7 4752
imp 27502 89
all 27503
imp 27504 89
= 737 168
imp 27506 89
all 27507
imp 27508 89
imp 186 4734
imp 27509 27510
spec 6820 193 6821
spec 27511 4749 27512
mp 173 27513 2917
= 193 4749
spec 4744 4749 4745
subst 4753 4749 304 4751 4769
subst 4743 304 4749 27517 4779
mp 27515 27516 27518
mp 27505 27514 27519
mp 27463 27501 27520
mp 27450 27459 27521
intro 27522
gen 27523
gen 27524
mp 341 27445 27525
intro 27526
= 5441 421
imp 27528 89
all 27529
imp 27530 89
* 112 64
= 27532 69
spec 27529 64 2917
= 7949 1
* 326 5
= 7967 4368
refl 27536
law 27538
subst 27537 326 17 2917 27539
= 1 7967
spec 16466 1 16467
spec 7938 5 27542
subst 27541 27536 27532 27543 27539
subst 27535 27536 69 27540 27544
mp 27533 27534 27545
intro 27546
mp 27531 2917 27547
intro 27548
gen 27549
mp 329 2917 27550
intro 27551
dne 27552
intro 27553
gen 27554
gen 27555
gen 27556
mp 338 27527 27557
intro 27558
+ 7254 1
= 27560 69
imp 27561 89
all 27562
imp 27563 89
= 304 7254
imp 27565 89
all 27566
imp 27567 89
= 27560 5
imp 27569 89
all 27570
imp 27571 89
imp 27572 317
imp 27568 27573
spec 27206 7254 27207
spec 27574 59 27575
= 51 7254
= 51 1
imp 27578 317
spec 110 51 2917
spec 27579 7254 27580
= 1 7254
refl 7254
law 27583
subst 27582 7254 51 7255 27584
mp 27577 27581 27585
mp 27568 27576 27586
= 27560 148
imp 27588 89
all 27589
imp 27590 89
imp 317 27591
imp 565 27592
= 22611 5658
imp 27594 89
all 27595
imp 27596 89
imp 108 27597
imp 432 27598
all 27599
spec 22626 5 22627
spec 27600 51 27601
spec 27593 1 27602
mp 313 27603 2917
mp 317 27604 2917
mp 27564 27587 27605
intro 27606
intro 27607
gen 27608
gen 27609
mp 325 27559 27610
intro 27611
imp 97 308
spec 175 0 2917
spec 27613 1 27614
mp 97 27615 12936
gen 27616
mp 309 27612 27617
intro 27618
s 7607
+ 27620 1
= 27621 273
imp 27622 89
all 27623
imp 27624 89
+ 278 7607
= 51 27626
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
imp 27625 27631
imp 27632 89
imp 19857 27633
imp 251 27634
all 27635
all 27636
imp 27637 19869
imp 27638 89
imp 27639 89
imp 19850 27640
imp 27641 89
imp 27642 89
all 27643
imp 27644 89
spec 300 51 2917
= 4346 19909
imp 27647 89
all 27648
imp 27649 89
+ 19914 2711
= 51 27651
imp 27652 89
all 27653
imp 27654 89
imp 27655 89
imp 27650 27656
imp 27657 89
imp 19907 27658
imp 251 27659
all 27660
all 27661
imp 27662 19927
imp 27663 89
imp 27664 89
imp 19892 27665
imp 27666 89
spec 27643 51 2917
mp 27662 2917 20013
mp 19892 27669 19998
intro 27670
mp 27664 19999 27671
intro 27672
mp 27667 27668 27673
intro 27674
mp 27645 27646 27675
intro 27676
gen 27677
mp 303 27619 27678
intro 27679
= 221 220
* 112 193
= 220 27682
imp 27683 13577
imp 1870 27684
= 27682 221
= 112 5
imp 27686 27687
imp 22551 27688
all 27689
spec 226 5 2917
spec 27690 17 27691
spec 27685 1 27692
mp 447 27693 7092
* 112 6
= 1 27695
refl 220
law 27697
subst 27696 220 221 2917 27698
mp 27681 27694 27699
subst 5208 5 17 27700 5216
mp 37 2917 27701
intro 27702
= 27682 220
imp 27704 6515
imp 132 27705
* 127 193
= 27707 221
= 127 5
imp 27708 27709
imp 20896 27710
all 27711
spec 226 17 2917
spec 27712 5 27713
spec 27706 1 27714
mp 117 27715 2917
mp 222 27716 2917
mp 37 2917 27717
intro 27718
mp 7077 27703 27719
intro 27720
dne 27721
intro 27722
gen 27723
gen 27724
gen 27725
mp 230 27680 27726
intro 27727
= 26534 0
= 127 128
= 1 5626
refl 5624
law 27732
subst 27731 5624 112 5630 27733
subst 27730 0 1 12970 27734
subst 4913 113 17 2917 27735
intro 27736
= 27104 0
= 4372 0
imp 27739 191
spec 218 64 2917
spec 27740 1 27741
+ 3145 5
= 27743 1
= 1 27241
mulS 1 5
law 27746
refl 26534
law 27748
subst 27745 26534 27104 27747 27749
subst 27744 26534 0 2917 27750
mp 27738 27742 27751
mp 191 27737 27752
intro 27753
+ 27695 26534
+ 27695 0
= 27755 27756
+ 1 27241
= 27758 4755
= 27241 0
imp 27759 27760
+ 1 9008
= 27762 13
= 9008 5
imp 27763 27764
all 27765
spec 46 26534 2917
spec 27766 0 27767
spec 27761 27695 27768
* 127 168
+ 27770 27241
= 27771 1
* 113 6
* 5309 168
= 27774 1
* 17 6
* 112 168
= 27777 1
+ 27770 0
= 1 27779
add0 27695
law 27781
refl 27756
law 27783
subst 27780 27756 27695 27782 27784
= 1 27770
refl 27695
law 27787
subst 27786 27695 27776 2917 27788
subst 27778 27695 27756 27785 27789
= 27774 2289
refl 27773
law 27792
subst 27791 113 17 2917 27793
subst 27775 27776 27756 27790 27794
+ 2711 112
+ 64 27796
+ 1 27797
= 1 27774
* 9106 5605
* 9109 12340
= 27801 1
+ 1 64
+ 27803 27796
+ 25621 1
+ 5 4372
= 27805 27806
spec 22 64 9185
spec 27807 27796 27808
* 1 5605
* 112 5605
+ 27810 27811
* 5 12340
* 127 12340
+ 27813 27814
= 27815 1
+ 27803 27811
+ 25621 27814
= 27818 27805
= 27814 1
+ 112 2711
spec 5618 2711 5619
+ 9077 148
* 127 51
+ 27824 146
= 27825 1
+ 112 148
+ 127 146
= 27828 128
refl 27827
law 27830
subst 27829 148 2711 5444 27831
= 27825 5595
spec 53 112 2917
refl 27823
law 27835
subst 27833 9077 112 27834 27836
subst 27826 27827 27821 27832 27837
* 127 304
+ 27824 5441
= 27839 27840
spec 25696 51 25697
spec 27841 5 27842
subst 27820 27823 27821 27838 27843
subst 27820 27821 27796 27822 27844
refl 27817
law 27846
subst 27819 27811 27796 27845 27847
+ 1 27814
= 27815 27849
= 27813 1
+ 52 64
+ 8611 3145
+ 1 3145
= 27853 27854
refl 27852
law 27856
subst 27855 52 1 8615 27857
spec 8621 5 8623
subst 27851 27852 27803 27858 27859
refl 27812
law 27861
subst 27850 27810 27803 27860 27862
subst 27816 27817 27804 27848 27863
spec 9143 5605 9145
subst 27802 27812 27804 27864 27865
subst 27802 27804 27798 27809 27866
* 9106 6
* 9109 168
= 27869 9141
refl 27868
law 27871
subst 27870 6 5605 25404 27872
subst 27791 113 9106 9209 27793
subst 27775 27868 27800 27873 27874
subst 27775 27800 27798 27867 27875
subst 27799 27773 27798 27876 27793
+ 27796 27803
+ 4355 127
+ 27879 25621
= 27880 1
+ 64 112
+ 1 27882
+ 2711 27883
+ 3145 127
+ 5 27885
+ 4355 27886
= 27887 1
+ 2711 27882
+ 1 27889
+ 4355 27885
+ 5 27891
= 27892 8
+ 4355 4372
+ 3145 5435
= 27894 27895
spec 25801 64 25802
spec 27896 112 27897
refl 27890
law 27899
subst 27893 27889 27797 27898 27900
spec 25801 1 25802
spec 24856 27882 27902
subst 27888 27890 27798 27901 27903
+ 112 27803
+ 2711 27905
+ 127 25621
+ 4355 27907
= 27908 5435
= 27907 1
+ 112 64
+ 1 27911
+ 127 3145
+ 5 27913
= 27914 8
spec 5618 64 5619
refl 27912
law 27917
subst 27915 27911 27882 27916 27918
spec 9120 64 23434
subst 27910 27912 27883 27919 27920
refl 27906
law 27922
subst 27909 27905 27883 27921 27923
+ 27879 1
+ 4355 128
= 27925 27926
+ 869 5
+ 27928 1
= 27929 25797
all 27930
spec 23 2711 2917
spec 27931 112 27932
spec 27927 27803 27933
subst 27881 27906 27884 27924 27934
subst 27881 27884 27798 27904 27935
+ 27796 26534
+ 27879 27241
= 27938 27925
= 27241 1
= 27241 59
subst 27941 6 5605 25404 27749
subst 27940 27810 27803 27860 27942
refl 27937
law 27944
subst 27939 26534 27803 27943 27945
= 27771 27758
= 27770 1
= 27770 5441
subst 27949 6 5605 25404 27788
subst 27948 27811 27796 27845 27950
refl 27755
law 27952
subst 27947 27695 27796 27951 27953
subst 27772 27937 27878 27946 27954
subst 27772 27878 27798 27936 27955
subst 27772 27798 27773 27877 27956
subst 27772 27773 27756 27795 27957
mp 27757 27769 27958
mp 27729 27754 27959
mp 6515 2917 27960
intro 27961
gen 27962
mp 116 2917 27963
intro 27964
dne 27965
intro 27966
intro 27967
gen 27968
gen 27969
gen 27970
mp 227 27728 27971
intro 27972
+ 5 193
= 27974 0
= 193 0
imp 27975 27976
imp 217 27977
all 27978
= 4755 0
imp 27980 990
ind 217
mp 27981 27982 12629
= 9 0
nz 8
law 27985
s 18
= 27987 1
+ 17 6
= 1 27989
addS 5 1
law 27991
refl 27974
law 27993
subst 27990 27974 9 27992 27994
subst 27988 27974 0 2917 27995
mp 27984 27986 27996
intro 27997
dne 27998
intro 27999
intro 28000
gen 28001
mp 27979 27983 28002
gen 28003
mp 219 27973 28004
intro 28005
spec 19513 1 19514
mp 108 28007 2917
mp 187 28008 2917
mp 186 18902 28009
mp 204 28010 2917
mp 14140 18900 28011
intro 28012
dne 28013
intro 28014
intro 28015
gen 28016
gen 28017
mp 215 28006 28018
intro 28019
spec 1863 1 2917
= 13589 1
= 1 133
refl 135
law 28024
subst 28023 135 17 2917 28025
subst 6517 17 135 28026 6525
= 13589 128
+ 112 193
+ 127 6
= 1 28030
= 28030 1
+ 112 304
+ 127 5605
= 28034 1
+ 51 113
+ 51 5309
= 28037 304
refl 28036
law 28039
subst 28038 113 9106 9209 28040
+ 127 304
+ 51 128
= 28042 28043
spec 23426 51 23427
spec 28044 1 28045
subst 28035 28036 9107 28041 28046
= 28030 128
refl 28029
law 28049
subst 28048 193 304 4779 28050
subst 28032 28033 9107 28047 28051
subst 28031 28029 9107 28052 28050
+ 5580 1
+ 5582 5
= 28055 1
+ 5582 1
= 28057 28043
spec 11300 112 11301
spec 28058 1 28059
subst 28056 28036 9107 28041 28060
= 13589 13
refl 737
law 28063
subst 28062 371 5580 5640 28064
subst 28022 28054 9107 28061 28065
subst 28022 9107 28029 28053 28066
subst 28028 193 5 26088 28067
subst 28022 135 17 28027 28068
mp 1828 28021 28069
intro 28070
mp 1865 2917 28071
intro 28072
gen 28073
mp 196 12983 28074
intro 28075
dne 28076
mp 1831 2917 28077
intro 28078
= 112 113
= 1 5624
refl 12349
law 28082
subst 28081 12349 17 12353 28083
subst 28080 0 1 12970 28084
subst 7147 25 5 2917 28085
mp 37 2917 28086
intro 28087
dne 28088
mp 1831 2917 28089
intro 28090
mp 192 28079 28091
intro 28092
dne 28093
mp 1831 2917 28094
intro 28095
gen 28096
mp 107 2917 28097
intro 28098
dne 28099
intro 28100
intro 28101
gen 28102
gen 28103
mp 211 28020 28104
intro 28105
imp 1414 13479
all 28107
imp 206 28108
all 28109
imp 97 89
imp 28111 12905
all 28112
ind 206
mp 97 2917 12936
intro 28115
dne 28116
intro 28117
gen 28118
mp 28113 28114 28119
spec 175 1 2917
spec 174 17 28121
spec 7089 1 2917
= 634 6
imp 28124 89
all 28125
imp 28126 89
imp 707 28127
spec 175 17 2917
spec 28128 1 28129
mp 121 28130 2917
subst 6817 193 5 26088 28131
mp 1831 2917 28132
intro 28133
mp 360 28123 28134
mp 352 28122 28135
subst 27229 193 5 26088 28136
mp 12793 2917 28137
intro 28138
gen 28139
mp 196 12983 28140
intro 28141
dne 28142
mp 13479 2917 28143
intro 28144
spec 97 6 2917
subst 13538 0 1 12970 28146
mp 13479 2917 28147
intro 28148
mp 192 28145 28149
intro 28150
dne 28151
intro 28152
gen 28153
intro 28154
gen 28155
mp 28110 28120 28156
mp 207 28106 28157
intro 28158
imp 27976 89
= 6 193
imp 28161 89
all 28162
imp 28163 89
imp 28160 28164
imp 198 28165
all 28166
imp 990 89
= 0 193
imp 28169 89
all 28170
imp 28171 89
imp 28168 28172
ind 198
mp 990 2917 12628
intro 28175
dne 28176
intro 28177
mp 28173 28174 28178
= 193 193
spec 28162 1 2917
refl 193
law 28182
mp 28180 28181 28183
intro 28184
intro 28185
intro 28186
gen 28187
mp 28167 28179 28188
mp 199 28159 28189
intro 28190
spec 110 1 2917
spec 109 5 28192
subst 5208 5 1 2917 5216
mp 4681 28193 28194
mp 204 18903 28195
mp 14140 18900 28196
intro 28197
intro 28198
gen 28199
gen 28200
mp 190 28191 28201
intro 28202
nz 1
law 28204
= 27974 4757
+ 1 6
= 28207 4755
= 6 0
imp 28208 28209
+ 1 168
= 28211 13
= 168 5
imp 28212 28213
all 28214
spec 46 193 2917
spec 28215 0 28216
spec 28210 5 28217
= 27989 1
= 1 12349
refl 4757
law 28221
subst 28220 4757 5 14367 28222
subst 25375 5 4757 28223 2917
+ 17 5605
= 28225 1
+ 17 304
= 28227 25384
spec 23271 51 23272
spec 28228 1 28229
subst 28226 9172 25372 25382 28230
= 27989 25
subst 28232 193 304 4779 27994
subst 28219 9171 25372 28231 28233
subst 28219 25372 7 25409 28234
subst 28219 7 4757 28224 28235
mp 28206 28218 28236
mp 27976 28205 28237
mp 89 2917 28238
intro 28239
gen 28240
mp 179 2917 28241
intro 28242
dne 28243
intro 28244
gen 28245
mp 182 28203 28246
intro 28247
spec 27507 1 2917
= 5289 193
= 1 135
refl 25
law 28252
subst 28251 25 5 2917 28253
subst 5208 5 25 28254 5216
= 5289 1
+ 51 42
s 25
= 1 5290
= 5290 1
+ 42 51
+ 5 112
+ 28262 51
= 28263 1
+ 1 12340
spec 9173 17 9175
+ 1 12345
+ 5 5616
= 28268 8
refl 28267
law 28270
subst 28269 12345 12340 12346 28271
+ 28262 1
= 28273 23269
spec 22 17 9185
spec 28274 51 28275
subst 28264 28267 28265 28272 28276
subst 28264 28265 28257 28266 28277
s 42
= 1 28263
+ 42 0
s 28281
+ 28262 0
s 28283
= 28284 193
add0 42
law 28286
refl 28282
law 28288
subst 28285 28281 42 28287 28289
addS 42 0
law 28291
subst 28264 28282 28279 28290 28292
refl 28261
law 28294
subst 28280 28261 28279 28293 28295
= 5290 193
spec 9787 1 9788
refl 28258
law 28299
subst 28297 25 42 28298 28300
subst 28260 28279 28261 28296 28301
subst 28260 28261 28257 28278 28302
subst 28259 28258 28257 28303 28300
+ 5580 5
= 28305 1
+ 51 135
= 28307 304
refl 25384
law 28309
subst 28308 25 42 28298 28310
= 28054 28036
spec 11300 17 11301
spec 28312 1 28313
subst 28306 25384 28257 28311 28314
= 5289 13
refl 169
law 28317
subst 28316 168 12340 12363 28318
subst 28256 25383 28257 28315 28319
subst 28256 28257 28258 28304 28320
subst 28250 25 5 28255 28321
mp 170 28249 28322
intro 28323
mp 27509 2917 28324
intro 28325
gen 28326
mp 107 2917 28327
intro 28328
dne 28329
intro 28330
gen 28331
gen 28332
mp 176 28248 28333
intro 28334
spec 130 1 2917
+ 113 5
= 28337 18
= 15548 113
= 5309 112
imp 28339 28340
= 20623 8
= 20622 5
imp 28342 28343
all 28344
spec 40 113 2917
spec 28345 17 28346
spec 28341 5 28347
+ 5309 17
= 28349 1
+ 1 28262
+ 133 5
= 1 28352
= 28352 1
+ 17 127
+ 28355 5
= 28356 1
+ 5 9106
spec 32 112 23287
+ 17 5309
= 28360 25
refl 23269
law 28362
subst 28361 113 9106 9209 28363
+ 28355 1
+ 17 128
= 28365 28366
spec 9731 112 9732
spec 28367 1 28368
subst 28357 23269 28358 28364 28369
subst 28357 28358 28351 28359 28370
= 28352 13
spec 5618 5 5619
refl 159
law 28374
subst 28372 135 28262 28373 28375
subst 28354 28273 28351 28371 28376
subst 28353 159 28351 28377 28375
+ 9106 5
+ 9109 17
= 28380 1
+ 1 135
+ 5 133
= 28383 8
refl 28382
law 28385
subst 28384 135 28262 28373 28386
spec 9184 5 9186
subst 28381 28382 28351 28387 28388
= 28349 42
refl 28337
law 28391
subst 28390 113 9106 9209 28392
subst 28350 28379 28351 28389 28393
subst 28350 28351 159 28378 28394
subst 28350 159 18 2917 28395
mp 28338 28348 28396
mp 114 28336 28397
intro 28398
mp 132 2917 28399
intro 28400
gen 28401
mp 162 2917 28402
intro 28403
dne 28404
intro 28405
gen 28406
gen 28407
gen 28408
mp 167 28335 28409
intro 28410
= 5521 146
imp 28412 89
all 28413
imp 28414 89
= 5533 5364
imp 28416 89
all 28417
imp 28418 89
+ 2711 5441
+ 5364 28420
= 28421 146
spec 28417 28420 2917
+ 4355 64
+ 5383 28424
= 28425 2648
= 1 22870
refl 547
law 28428
subst 28427 547 127 2917 28429
subst 9037 127 547 28430 9059
* 22870 5
+ 4355 28432
+ 5383 28433
* 22870 1
= 28434 28435
subst 9038 113 17 2917 9056
subst 6517 17 113 28437 6525
= 28434 1
+ 2711 869
+ 5194 28440
+ 64 28441
* 547 113
* 22870 5309
= 1 28444
= 28444 1
+ 5 267
* 28447 9106
+ 17 584
* 28449 9109
= 28450 1
+ 64 2711
+ 5194 869
+ 28452 28453
+ 3145 4355
+ 2570 6085
+ 28455 28456
= 28457 1
+ 2711 28453
+ 64 28459
+ 4355 28456
+ 3145 28461
= 28462 4372
+ 4355 22944
+ 2570 5435
= 28464 28465
spec 25801 5194 25802
spec 28466 869 28467
refl 28460
law 28469
subst 28463 28459 28441 28468 28470
+ 28455 1
= 28472 27895
spec 17589 2711 17590
spec 28473 28453 28474
subst 28458 28460 28442 28471 28475
* 5 9106
* 267 9106
+ 28477 28478
* 17 9109
* 584 9109
+ 28480 28481
= 28482 1
+ 28452 28478
+ 28455 28481
= 28485 28472
= 28481 1
+ 7611 5364
+ 7979 5383
= 28489 1
+ 5194 5364
+ 2570 5383
= 28492 22944
refl 28491
law 28494
subst 28493 5364 869 16473 28495
+ 1 5383
= 28489 28497
refl 28488
law 28499
subst 28498 7611 5194 16517 28500
subst 28490 28491 28453 28496 28501
* 584 8
+ 7979 8648
= 28503 28504
spec 10256 1 10257
spec 28505 112 28506
subst 28487 28488 28453 28502 28507
refl 28484
law 28509
subst 28486 28478 28453 28508 28510
+ 1 28481
= 28482 28512
= 28480 1
+ 59 2711
+ 69 4355
= 28516 5436
refl 28515
law 28518
subst 28517 59 64 16720 28519
spec 72 112 17118
subst 28514 28515 28452 28520 28521
refl 28479
law 28523
subst 28513 28477 28452 28522 28524
subst 28483 28484 28454 28511 28525
* 28449 1
+ 70 8648
= 28527 28528
spec 9774 267 9775
spec 28529 9106 28530
subst 28451 28479 28454 28526 28531
subst 28451 28454 28442 28476 28532
* 28447 113
* 28449 5309
= 28535 28527
refl 28534
law 28537
subst 28536 113 9106 9209 28538
* 1 5309
= 28444 28540
spec 4273 5 4274
refl 28443
law 28543
subst 28541 547 28447 28542 28544
subst 28446 28534 28448 28539 28545
subst 28446 28448 28442 28533 28546
subst 28445 28443 28442 28547 28544
+ 5194 2711
+ 64 28549
+ 869 28550
+ 2570 4355
+ 3145 28552
+ 6085 28553
= 28554 1
+ 869 28549
+ 64 28556
+ 6085 28552
+ 3145 28558
= 28559 4372
= 28558 1
+ 869 2711
+ 5194 28562
+ 6085 4355
+ 2570 28564
= 28565 22944
+ 6085 1
+ 1 6085
= 28567 28568
spec 15 869 2917
spec 28569 2711 28570
refl 28563
law 28572
subst 28566 28562 28440 28571 28573
+ 6085 22944
+ 2570 28567
= 28575 28576
+ 10033 8
+ 10033 1
+ 5 28579
= 28578 28580
all 28581
spec 34 869 2917
spec 28582 5194 28583
spec 28577 2711 28584
subst 28561 28563 28441 28574 28585
refl 28557
law 28587
subst 28560 28556 28441 28586 28588
+ 6085 4372
+ 3145 28567
= 28590 28591
spec 28582 64 28583
spec 28592 28549 28593
subst 28555 28557 28442 28589 28594
* 547 1
+ 2711 28596
+ 869 28597
+ 6085 28433
= 28599 28567
= 28433 1
+ 64 5194
+ 2711 28602
+ 3145 2570
+ 4355 28604
= 28605 1
+ 2711 5194
+ 64 28607
+ 4355 2570
+ 3145 28609
= 28610 4372
spec 5437 5194 5438
refl 28608
law 28613
subst 28611 28607 28549 28612 28614
spec 27896 5194 27897
subst 28606 28608 28550 28615 28616
= 28433 5435
= 28432 1
* 28447 1
* 28449 5
= 28621 1
+ 59 7611
+ 69 7979
= 28624 1
+ 64 7611
+ 3145 7979
= 28627 4372
refl 28626
law 28629
subst 28628 7611 5194 16517 28630
= 28624 17132
refl 28623
law 28633
subst 28632 59 64 16720 28634
subst 28625 28626 28602 28631 28635
spec 28529 1 28530
subst 28622 28623 28602 28636 28637
= 28432 64
refl 28596
law 28640
subst 28639 547 28447 28542 28641
subst 28619 28620 28602 28638 28642
refl 28597
law 28644
subst 28618 28596 28602 28643 28645
subst 28601 28603 28550 28617 28646
refl 28598
law 28648
subst 28600 28597 28550 28647 28649
+ 1 28433
= 28434 28651
+ 5364 28597
refl 28653
law 28654
subst 28652 5364 869 16473 28655
subst 28439 28598 28551 28650 28656
subst 28439 28551 28442 28595 28657
subst 28439 28442 28443 28548 28658
subst 28436 113 17 28438 28659
subst 28426 547 127 28431 28660
mp 28422 28423 28661
intro 28662
mp 28419 2917 28663
intro 28664
gen 28665
mp 116 2917 28666
intro 28667
dne 28668
mp 28415 2917 28669
intro 28670
gen 28671
mp 131 2917 28672
intro 28673
dne 28674
intro 28675
intro 28676
gen 28677
gen 28678
gen 28679
gen 28680
mp 158 28411 28681
intro 28682
+ 1133 1
= 28684 133
imp 28685 89
all 28686
imp 28687 89
+ 5275 1
= 28689 1133
imp 28690 89
all 28691
imp 28692 89
+ 1133 8
= 28694 133
spec 28691 8 2917
+ 5275 18
= 28697 9106
+ 22870 1
= 28697 28699
= 28697 1
+ 112 267
+ 5 28702
+ 1 28703
+ 547 113
+ 22870 5309
= 1 28706
= 28706 1
+ 28447 9106
+ 28449 9109
= 28710 1
+ 1 28702
+ 5 28712
spec 32 28702 23287
+ 267 9106
+ 5 28715
+ 584 9109
+ 17 28717
= 28718 25
= 28717 1
+ 1 1133
+ 5 5275
= 28722 8
spec 4273 112 4274
refl 28721
law 28725
subst 28723 1133 28702 28724 28726
spec 15243 1 15244
spec 11242 112 28728
subst 28720 28721 28712 28727 28729
refl 28716
law 28731
subst 28719 28715 28712 28730 28732
+ 28449 1
+ 17 1204
= 28734 28735
spec 9731 267 9732
spec 28736 9106 28737
subst 28711 28716 28713 28733 28738
subst 28711 28713 28704 28714 28739
+ 28447 113
+ 28449 5309
= 28742 28734
refl 28741
law 28744
subst 28743 113 9106 9209 28745
+ 1 5309
= 28706 28747
refl 28705
law 28749
subst 28748 547 28447 28542 28750
subst 28708 28741 28709 28746 28751
subst 28708 28709 28704 28740 28752
subst 28707 28705 28704 28753 28750
+ 28702 13
+ 127 584
+ 28756 7080
= 28757 1
+ 1 28447
+ 112 28759
+ 5 28449
+ 127 28761
= 28762 1
+ 112 28447
+ 1 28764
+ 127 28449
+ 5 28766
= 28767 8
+ 127 25
= 28769 28366
spec 23426 5 23427
spec 28770 267 28771
refl 28765
law 28773
subst 28768 28764 28703 28772 28774
spec 9120 28447 23434
subst 28763 28765 28704 28775 28776
+ 267 13
+ 112 28778
+ 584 7080
+ 127 28780
= 28781 128
= 28780 1
+ 1 547
+ 5 22870
= 28785 8
refl 28784
law 28787
subst 28786 547 28447 28542 28788
spec 11242 5 28728
subst 28783 28784 28759 28789 28790
refl 28779
law 28792
subst 28782 28778 28759 28791 28793
+ 28756 1
+ 127 1204
= 28795 28796
+ 547 1
= 28798 23423
all 28799
spec 23 112 2917
spec 28800 267 28801
spec 28797 13 28802
subst 28758 28779 28760 28794 28803
subst 28758 28760 28704 28777 28804
+ 28702 8
+ 28756 18
= 28807 28795
refl 28806
law 28809
subst 28808 8 13 23229 28810
+ 1 18
= 28697 28812
refl 28694
law 28814
subst 28813 1133 28702 28724 28815
subst 28701 28806 28755 28811 28816
subst 28701 28755 28704 28805 28817
subst 28701 28704 28705 28754 28818
subst 28700 113 17 28438 28819
subst 28698 547 127 28431 28820
mp 28695 28696 28821
intro 28822
mp 28693 2917 28823
intro 28824
gen 28825
mp 116 2917 28826
intro 28827
dne 28828
mp 28688 2917 28829
intro 28830
gen 28831
mp 131 2917 28832
intro 28833
dne 28834
intro 28835
intro 28836
gen 28837
gen 28838
gen 28839
gen 28840
mp 145 28683 28841
intro 28842
= 9118 17
spec 27422 8 2917
+ 267 18
= 28846 1
= 28846 13
= 1 20622
subst 28849 5309 112 2917 20735
subst 4912 112 5309 28850 5094
+ 1 9109
+ 20622 5
= 1 28853
= 28853 1
+ 20903 5
= 28856 1
+ 5 5617
spec 32 127 23287
+ 17 547
= 28860 25
spec 17569 1 17570
refl 9119
law 28863
subst 28861 128 5617 28862 28864
+ 20903 1
+ 17 2355
= 28866 28867
spec 9731 127 9732
spec 28868 1 28869
subst 28857 9119 28858 28865 28870
subst 28857 28858 28852 28859 28871
= 28853 13
spec 17569 5 17570
refl 15548
law 28875
subst 28873 5309 9109 28874 28876
subst 28855 9183 28852 28872 28877
subst 28854 15548 28852 28878 28876
+ 127 13
+ 267 7080
= 28881 1
+ 5 20622
= 28883 8
refl 28747
law 28885
subst 28884 5309 9109 28874 28886
spec 11243 1 11244
spec 23425 5 28888
subst 28882 28747 28852 28887 28889
= 28846 2355
refl 9118
law 28892
subst 28891 8 13 23229 28893
subst 28847 28880 28852 28890 28894
subst 28847 28852 15548 28879 28895
subst 28848 5309 112 28851 28896
subst 28847 113 17 28438 28897
mp 28844 28845 28898
intro 28899
mp 27424 2917 28900
intro 28901
gen 28902
mp 116 2917 28903
intro 28904
dne 28905
mp 22551 2917 28906
intro 28907
gen 28908
mp 116 2917 28909
intro 28910
dne 28911
intro 28912
intro 28913
gen 28914
gen 28915
gen 28916
mp 126 28843 28917
intro 28918
spec 106 0 2917
= 12349 1
subst 28921 5 1 2917 14367
mp 12619 28920 28922
intro 28923
intro 28924
gen 28925
gen 28926
mp 111 28919 28927
intro 28928
= 4749 193
spec 100 51 2917
= 1 6
subst 28932 193 304 4779 28183
subst 4754 304 193 28933 4751
mp 28930 28931 28934
intro 28935
gen 28936
mp 103 28929 28937
intro 28938
spec 95 1 2917
mp 3 28940 4772
intro 28941
gen 28942
mp 98 28939 28943
intro 28944
= 4755 1
spec 90 0 2917
mp 28946 28947 4761
intro 28948
gen 28949
mp 93 28945 28950
intro 28951
* 69 193
* 17 221
= 28953 28954
imp 84 28955
all 28956
* 5 12372
= 1100 28958
ind 84
* 69 0
= 28961 1
* 5 0
* 17 0
= 28964 70
= 1 28963
mul0 1
law 28967
refl 12372
law 28969
subst 28966 12372 0 28968 28970
refl 28963
law 28972
subst 28965 0 12372 28971 28973
= 1 28964
mul0 5
law 28976
subst 28975 28963 0 28977 28973
subst 9960 28963 28958 28974 28978
mul0 59
law 28980
subst 28962 0 28958 28979 28981
mp 28959 28960 28982
* 421 6
= 28984 1
+ 82 69
* 421 5
+ 28987 421
= 28988 1
+ 83 69
+ 26012 421
= 28991 1
+ 59 5
* 17 28993
+ 69 17
* 112 28995
= 28996 326
= 1 27776
mulS 5 1
law 28999
refl 221
law 29001
subst 28998 221 28993 29000 29002
refl 28994
law 29004
subst 28997 28993 221 29003 29005
= 1 28996
+ 69 1
* 112 29008
+ 26012 326
= 29009 29010
spec 8600 59 8601
spec 29011 5 29012
subst 29007 28994 28990 29013 29005
subst 28992 28994 28954 29006 29014
= 28988 25186
refl 28986
law 29017
subst 29016 82 83 2917 29018
subst 28989 28990 28954 29015 29019
mulS 69 1
law 29021
subst 28985 28986 28954 29020 29022
intro 29023
gen 29024
mp 28957 28983 29025
gen 29026
gen 29027
mp 87 28952 29028
intro 29029
* 9031 5
= 29031 1
* 1 18
* 5 9031
= 29034 1
+ 4368 64
+ 2711 3145
= 29037 1
+ 70 64
+ 148 3145
= 29040 9014
spec 66 1 2917
spec 65 5 29042
refl 29039
law 29044
subst 29041 64 59 29043 29045
= 29037 27854
spec 65 17 29042
refl 29036
law 29049
subst 29047 4368 70 29048 29050
subst 29038 29039 77 29046 29051
* 5 113
+ 2711 59
= 29053 29054
spec 73 17 8622
spec 29055 5 29056
subst 29035 29036 77 29052 29057
* 9031 1
* 1 9031
= 29059 29060
spec 66 18 2917
spec 29061 1 29062
subst 29032 29033 77 29058 29063
gen 29064
gen 29065
gen 29066
mp 81 29030 29067
intro 29068
* 17 27974
+ 69 220
= 29070 29071
imp 72 29072
all 29073
* 5 4755
+ 59 28963
= 29075 29076
ind 72
* 17 4757
= 29079 1
= 69 1
+ 59 0
+ 69 0
= 29083 29008
refl 29082
law 29085
subst 29084 0 28963 28978 29086
= 1 29083
add0 59
law 29089
subst 29088 29082 59 29090 29086
subst 29081 29082 29076 29087 29091
= 29079 70
refl 29075
law 29094
subst 29093 4755 1 4761 29095
subst 29080 59 29076 29092 29096
mp 29077 29078 29097
* 112 27989
= 29099 1
* 17 9
* 112 27987
= 29102 1
+ 68 17
* 112 18
+ 29105 112
= 29106 1
+ 71 17
+ 421 148
+ 29109 112
= 29110 1
+ 70 17
+ 69 29112
+ 148 112
+ 421 29114
= 29115 4403
mulS 17 1
law 29117
subst 27696 220 29112 29118 27698
refl 29113
law 29120
subst 29116 29112 220 29119 29121
+ 29109 1
+ 421 9014
= 29123 29124
+ 7595 5
+ 29126 1
+ 7595 8
= 29127 29128
all 29129
spec 23 69 2917
spec 29130 70 29131
spec 29125 17 29132
subst 29111 29113 29071 29122 29133
= 29106 9106
refl 29104
law 29136
subst 29135 68 71 2917 29137
subst 29107 29108 29071 29134 29138
mulS 17 8
law 29140
subst 29103 29104 29071 29139 29141
= 29099 326
refl 29070
law 29144
subst 29143 27974 9 27992 29145
subst 29100 29101 29071 29142 29146
intro 29147
gen 29148
mp 29074 29098 29149
gen 29150
gen 29151
mp 75 29069 29152
intro 29153
= 221 26870
imp 65 29155
all 29156
= 12372 48
ind 65
= 28963 1
subst 29160 0 48 9888 28968
mp 29158 29159 29161
= 27776 1
= 28995 1
+ 64 5
= 1 19529
spec 62 1 2917
spec 61 5 29167
refl 26870
law 29169
subst 29166 26870 29165 29168 29170
= 28995 42
refl 28993
law 29173
subst 29172 59 64 2917 29174
subst 29164 29165 26870 29171 29175
subst 29163 28993 26870 29176 29000
intro 29177
gen 29178
mp 29157 29162 29179
gen 29180
mp 67 29154 29181
intro 29182
* 6 193
+ 221 193
= 29184 29185
imp 61 29186
all 29187
+ 12372 0
= 26993 29189
ind 61
= 26997 1
+ 28963 0
= 1 29193
add0 12372
law 29195
refl 29189
law 29197
subst 29194 29189 12372 29196 29198
subst 9960 12372 29189 29199 28971
subst 29192 0 29189 29200 27001
mp 29190 29191 29201
* 168 6
= 29203 1
+ 909 168
= 29205 1
+ 60 6
+ 69 5
+ 29208 168
= 29209 1
+ 60 5
s 29211
+ 29208 17
s 29213
= 29214 1
+ 28993 1
s 29216
+ 28995 5
s 29218
= 29219 1
+ 28993 193
+ 28995 6
= 29222 28207
refl 29221
law 29224
subst 29223 28993 221 29003 29225
= 1 29222
addS 28993 1
law 29228
subst 29227 29221 29217 29229 29225
subst 29220 29221 29185 29226 29230
= 29214 193
+ 29208 1
+ 29008 5
= 29233 29234
+ 517 1
+ 4403 5
= 29236 29237
all 29238
spec 29 59 2917
spec 29239 1 29240
spec 29235 5 29241
refl 29212
law 29243
subst 29232 29211 29216 29242 29244
subst 29215 29217 29185 29231 29245
addS 60 5
law 29247
subst 29210 29212 29185 29246 29248
= 29205 28211
subst 29250 58 60 2917 27117
subst 29206 29207 29185 29249 29251
mulS 6 1
law 29253
subst 29204 27115 29185 29252 29254
intro 29255
gen 29256
mp 29188 29202 29257
gen 29258
mp 63 29183 29259
intro 29260
* 51 193
= 29262 193
imp 56 29263
all 29264
* 51 0
= 29266 0
ind 56
mul0 51
law 29269
mp 29267 29268 29270
* 51 6
= 29272 1
+ 55 51
+ 233 51
= 29275 1
+ 55 0
s 29277
+ 233 0
s 29279
= 29280 1
s 55
= 234 193
refl 29282
law 29284
subst 29283 55 1 2917 29285
= 29280 193
add0 55
law 29288
refl 29278
law 29290
subst 29287 29277 55 29289 29291
subst 29281 29282 193 29286 29292
addS 55 0
law 29294
subst 29276 29278 193 29293 29295
mulS 51 1
law 29297
subst 29273 29274 193 29296 29298
intro 29299
gen 29300
mp 29265 29271 29301
mp 57 29261 29302
intro 29303
= 8611 1
+ 12372 1
+ 28963 5
= 29307 1
= 29307 13
refl 29306
law 29310
subst 29309 12372 0 28968 29311
subst 29308 2 1 4772 29312
mulS 1 0
law 29314
subst 29305 29306 1 29313 29315
gen 29316
mp 54 29304 29317
intro 29318
* 0 193
= 29320 0
imp 49 29321
all 29322
* 0 0
= 29324 0
ind 49
mul0 0
law 29327
mp 29325 29326 29328
* 0 6
= 29330 1
+ 48 0
+ 9858 0
= 29333 1
add0 48
law 29335
subst 29334 48 0 2917 29336
mulS 0 1
law 29338
subst 29331 29332 0 29337 29339
intro 29340
gen 29341
mp 29323 29329 29342
mp 50 29319 29343
intro 29344
= 113 25
imp 29346 6515
= 128 8
imp 29348 27709
all 29349
spec 40 17 2917
spec 29350 5 29351
spec 29347 1 29352
= 135 1
= 28262 1
subst 29355 13 8 7094 2917
subst 29354 42 8 29356 28298
mp 36 29353 29357
intro 29358
gen 29359
gen 29360
gen 29361
mp 47 29345 29362
intro 29363
+ 17 193
= 29365 27974
imp 29366 37
imp 38 29367
all 29368
= 4757 4755
imp 29370 104
ind 38
subst 28921 4755 1 4761 2917
subst 5859 4757 1 29373 28223
intro 29374
mp 29371 29372 29375
= 28258 9
inj 25 8
law 29378
+ 112 6
= 29380 1
subst 29381 27974 9 27992 2917
= 1 29380
addS 17 1
law 29384
refl 29365
law 29386
subst 29383 29365 28258 29385 29387
subst 28260 29365 9 29382 29388
mp 29377 29379 29389
mp 36 2917 29390
intro 29391
intro 29392
gen 29393
mp 29369 29376 29394
gen 29395
gen 29396
mp 41 29364 29397
intro 29398
+ 112 18
= 29400 1
+ 9031 5
= 29402 1
+ 7080 1
+ 9721 1
= 29405 23680
spec 9731 17 9732
spec 29406 1 29407
= 29402 13
refl 19
law 29410
subst 29409 18 7080 9789 29411
subst 29403 29404 31 29408 29412
= 1 29402
+ 9031 1
= 29415 23679
spec 15550 5 15551
spec 29416 1 29417
subst 29414 19 20 29418 29411
subst 29401 19 31 29413 29419
gen 29420
gen 29421
gen 29422
mp 35 29399 29423
intro 29424
+ 17 13
+ 135 17
= 1 29427
spec 15550 1 15551
spec 9730 5 29429
refl 26
law 29431
subst 29428 26 29426 29430 29432
= 29400 113
refl 20
law 29435
subst 29434 8 13 23229 29436
subst 29401 29426 26 29433 29437
subst 29403 20 26 29438 29418
gen 29439
gen 29440
gen 29441
mp 30 29425 29442
intro 29443
+ 18 193
+ 17 27974
= 29445 29446
imp 21 29447
all 29448
+ 8 0
+ 5 4755
= 29450 29451
ind 21
+ 18 0
= 29454 1
= 18 25
= 1 4757
refl 4755
law 29458
subst 29457 4755 1 4761 29459
subst 29456 1 4755 29460 14021
add0 8
law 29462
subst 29455 8 29451 29461 29463
mp 29452 29453 29464
+ 9031 6
= 29466 1
s 19
s 29402
= 29469 1
s 20
s 29400
= 29472 1
+ 17 9
+ 112 27987
= 29475 113
refl 29474
law 29477
subst 29476 9 27974 27995 29478
= 1 29475
addS 17 8
law 29481
subst 29480 29474 29471 29482 29478
subst 29473 29474 29446 29479 29483
= 29469 193
refl 29468
law 29486
subst 29485 19 20 2917 29487
subst 29470 29471 29446 29484 29488
addS 18 1
law 29490
subst 29467 29468 29446 29489 29491
intro 29492
gen 29493
mp 29449 29465 29494
gen 29495
gen 29496
mp 24 29444 29497
intro 29498
= 27974 25367
imp 14 29500
all 29501
= 4755 2
ind 14
= 1 4707
refl 2
law 29506
subst 29505 2 1 4772 29507
subst 12619 1 2 29508 4761
mp 29503 29504 29509
s 13
= 1 25370
spec 11 1 2917
spec 10 5 29513
subst 29512 25367 29511 29514 25415
= 27987 193
refl 9
law 29517
subst 29516 8 13 2917 29518
subst 27988 29511 25367 29515 29519
subst 28219 9 25367 29520 27992
intro 29521
gen 29522
mp 29502 29510 29523
gen 29524
mp 16 29499 29525
intro 29526
+ 6 193
s 27974
= 29528 29529
imp 10 29530
all 29531
+ 193 0
= 29533 4756
ind 10
+ 6 0
= 29536 1
subst 28161 1 4755 29460 28183
add0 193
law 29539
subst 29537 193 4756 29538 29540
mp 29534 29535 29541
+ 168 6
= 29543 1
s 7
s 25373
= 29546 1
s 9
s 27987
= 29549 193
refl 29548
law 29551
subst 29550 9 27974 27995 29552
= 29546 193
refl 29545
law 29555
subst 29554 7 9 2917 29556
subst 29547 29548 29529 29553 29557
addS 6 1
law 29559
subst 29544 29545 29529 29558 29560
intro 29561
gen 29562
mp 29532 29542 29563
gen 29564
mp 12 29527 29565
intro 29566
+ 0 193
= 29568 193
imp 3 29569
all 29570
+ 0 0
= 29572 0
ind 3
mp 29573 29574 14084
+ 0 6
= 29576 1
subst 4771 2 1 2917 4774
addS 0 1
law 29579
subst 29577 4738 193 29578 29580
intro 29581
gen 29582
mp 29571 29575 29583
mp 4 29567 29584"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 7 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
