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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n8
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n6
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
v n5
s 103
+ 104 3
= 105 39
imp 106 9
all 107
imp 108 9
= 3 0
imp 109 110
+ 39 3
= 112 103
imp 113 9
all 114
imp 115 9
v n7
+ 117 32
= 118 25
v n13
= 24 120
imp 121 9
all 122
imp 123 9
imp 124 68
all 125
all 126
v n11
s 128
* 129 5
s 130
= 105 131
imp 132 9
all 133
imp 134 9
* 3 131
+ 136 103
= 13 137
imp 138 9
all 139
imp 140 9
imp 141 9
imp 135 142
imp 143 9
imp 144 9
imp 127 145
imp 146 9
imp 147 9
imp 22 148
imp 149 9
imp 150 9
all 151
imp 152 9
imp 153 9
all 154
imp 155 9
v n12
= 24 157
imp 158 9
all 159
imp 160 9
imp 161 68
all 162
all 163
v n10
s 165
* 166 5
s 167
= 73 168
imp 169 9
all 170
imp 171 9
* 3 168
+ 173 39
= 13 174
imp 175 9
all 176
imp 177 9
imp 178 9
imp 172 179
imp 180 9
imp 181 9
imp 164 182
imp 183 9
imp 184 9
imp 22 185
imp 186 9
imp 187 9
all 188
imp 189 9
imp 190 9
all 191
imp 192 9
s 32
+ 194 3
= 195 77
imp 196 9
all 197
imp 198 9
+ 82 32
= 13 200
imp 201 9
all 202
imp 203 9
imp 204 9
imp 199 205
imp 206 9
imp 207 9
imp 71 208
imp 209 9
imp 210 9
imp 22 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
* 5 3
* 220 39
= 221 13
imp 222 9
imp 219 223
imp 224 9
imp 225 9
imp 193 226
imp 227 9
imp 228 9
imp 156 229
imp 230 9
imp 231 9
imp 119 232
imp 233 9
imp 234 9
all 235
imp 236 9
imp 237 9
all 238
imp 239 9
imp 240 9
all 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 116 246
imp 247 9
imp 111 248
imp 249 9
= 13 220
imp 251 9
imp 250 252
imp 253 9
imp 254 9
imp 102 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 9
all 264
imp 265 9
all 266
all 267"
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
hyp
spec 888 1 2043
+ 844 1
= 2045 435
imp 2046 89
all 2047
imp 2048 89
imp 2049 191
+ 435 1
= 2051 583
imp 2052 89
all 2053
imp 2054 89
+ 761 112
= 2056 794
= 902 1159
imp 2058 89
all 2059
imp 2060 89
+ 1164 435
= 17 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
imp 1155 2070
imp 2071 89
imp 2072 89
imp 247 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
= 633 1478
imp 2082 89
all 2083
imp 2084 89
+ 1483 127
= 17 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2085 2091
imp 2092 89
imp 2093 89
imp 1475 2094
imp 2095 89
imp 2096 89
imp 247 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 1618
imp 2106 89
imp 2107 89
imp 2081 2108
imp 2109 89
imp 2110 89
imp 2057 2111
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
imp 2055 2125
imp 2126 89
imp 2050 2127
imp 2128 89
= 17 59
imp 2130 89
imp 2129 2131
imp 2132 89
imp 2133 89
imp 965 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1869 89
all 2146
= 902 17
imp 2148 89
all 2149
imp 2150 89
imp 2151 191
= 25 435
imp 2153 89
all 2154
imp 2155 89
= 1033 761
imp 1503 1735
imp 2158 89
imp 2159 89
imp 2157 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2156 2174
imp 2175 89
imp 2152 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
spec 2041 17 2043
spec 2181 5 2182
imp 1101 191
imp 1184 1618
imp 2185 89
imp 2186 89
imp 1147 2187
imp 2188 89
imp 2189 89
imp 1110 2190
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
imp 2201 89
all 2202
imp 2203 89
imp 1108 2204
imp 2205 89
imp 2184 2206
imp 2207 89
imp 2208 2131
imp 2209 89
imp 2210 89
imp 1094 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
= 419 59
imp 2223 89
imp 2129 2224
imp 2225 89
imp 2226 89
imp 965 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
spec 2220 59 2043
= 902 974
imp 2237 89
all 2238
imp 2239 89
+ 979 435
= 17 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 972 2249
imp 2250 89
imp 2251 89
imp 247 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 1460 191
imp 1538 1618
imp 2262 89
imp 2263 89
imp 1503 2264
imp 2265 89
imp 2266 89
imp 1468 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 1466 2281
imp 2282 89
imp 2261 2283
imp 2284 89
= 69 70
imp 2286 89
imp 2285 2287
imp 2288 89
imp 2289 89
imp 2260 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
spec 2233 5 2043
= 59 59
imp 2297 89
imp 1869 2298
imp 2299 89
imp 2300 89
imp 1437 2301
imp 2302 89
spec 2293 1 2043
mp 1437 2043 2043
mp 1869 2043 2043
refl 59
law 2307
mp 2297 2306 2308
intro 2309
mp 2300 2305 2310
intro 2311
mp 2303 2304 2312
intro 2313
mp 2295 2296 2314
intro 2315
mp 2235 2236 2316
intro 2317
mp 2222 2043 2318
intro 2319
gen 2320
mp 2147 2183 2321
intro 2322
dne 2323
mp 2145 2043 2324
intro 2325
gen 2326
mp 887 2044 2327
intro 2328
dne 2329
gen 2330
gen 2331
intro 2332
s 369
+ 2334 1
= 2335 17
imp 2336 89
all 2337
imp 2338 89
imp 2339 191
= 25 369
imp 2341 89
all 2342
imp 2343 89
= 1033 844
= 902 1923
imp 2346 89
all 2347
imp 2348 89
+ 1928 435
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2349 2355
imp 2356 89
imp 2357 89
imp 1920 2358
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
imp 2369 1735
imp 2370 89
imp 2371 89
imp 2345 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2344 2386
imp 2387 89
imp 2340 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
all 2393
imp 2041 2394
all 2395
imp 311 191
= 25 0
imp 2398 89
all 2399
imp 2400 89
= 1033 0
= 902 234
imp 2403 89
all 2404
imp 2405 89
+ 239 435
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
imp 2414 89
imp 289 2415
imp 2416 89
imp 2417 89
imp 247 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 1735
imp 2427 89
imp 2428 89
imp 2402 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2401 2443
imp 2444 89
imp 2397 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
all 2450
ind 2041
imp 315 890
imp 216 89
all 2454
imp 2455 89
= 892 0
imp 2426 1008
imp 2458 89
imp 2459 89
imp 2457 2460
imp 2461 89
imp 2462 89
all 2463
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
imp 2456 2474
imp 2475 89
imp 2453 2476
imp 2477 89
spec 2448 0 2043
imp 315 2478
spec 1031 0 2043
spec 2480 1 2481
= 0 1
imp 2483 89
imp 2484 315
imp 97 2485
spec 210 0 2043
spec 2486 1 2487
spec 97 1 2043
mp 97 2488 2489
refl 0
law 2491
subst 191 0 1 2043 2492
mp 191 2043 2493
intro 2494
mp 2484 2490 2495
mp 315 2482 2496
mp 2478 2479 2497
intro 2498
mp 2450 2043 2499
intro 2500
imp 315 1231
imp 2426 1880
imp 2503 89
imp 2504 89
imp 2457 2505
imp 2506 89
imp 2507 89
all 2508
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
imp 2456 2519
imp 2520 89
imp 2502 2521
imp 2522 89
spec 2448 51 2043
= 1 5
refl 1
law 2526
subst 2525 1 0 2043 2527
spec 1312 0 2043
subst 2523 0 1 2528 2529
mp 2523 2524 2530
intro 2531
mp 2450 2043 2532
intro 2533
mp 192 2501 2534
intro 2535
dne 2536
gen 2537
mp 2451 2452 2538
spec 198 1 2043
mp 192 2540 2043
= 1973 112
imp 2542 89
all 2543
imp 2544 89
imp 2545 191
= 113 632
imp 2547 89
all 2548
imp 2549 89
= 1771 938
imp 2007 1848
imp 2552 89
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2550 2568
imp 2569 89
imp 2546 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
= 633 17
imp 2576 89
all 2577
imp 2578 89
imp 2579 191
= 25 127
imp 2581 89
all 2582
imp 2583 89
= 1033 590
imp 1796 1735
imp 2586 89
imp 2587 89
imp 2585 2588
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
imp 2584 2602
imp 2603 89
imp 2580 2604
imp 2605 89
imp 2606 89
all 2607
spec 2181 1 2043
= 1644 127
imp 2610 89
all 2611
imp 2612 89
imp 2613 191
= 128 634
imp 2615 89
all 2616
imp 2617 89
= 1467 903
imp 1685 2264
imp 2620 89
imp 2621 89
imp 2619 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2618 2636
imp 2637 89
imp 2614 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 902 369
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
= 736 435
imp 2649 89
all 2650
imp 2651 89
= 1912 761
imp 1503 1951
imp 2654 89
imp 2655 89
imp 2653 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2652 2670
imp 2671 89
imp 2648 2672
imp 2673 89
imp 2674 89
all 2675
= 2045 17
imp 2677 89
all 2678
imp 2679 89
imp 2680 191
= 25 583
imp 2682 89
all 2683
imp 2684 89
= 1033 794
imp 2081 1735
imp 2687 89
imp 2688 89
imp 2686 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2685 2703
imp 2704 89
imp 2681 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
spec 2710 6 2043
s 844
+ 2712 1
= 2713 435
imp 2714 89
all 2715
imp 2716 89
imp 2717 191
= 2051 844
imp 2719 89
all 2720
imp 2721 89
= 2056 1043
s 1148
= 169 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 286
all 2729
all 2730
s 1157
* 2732 5
s 2733
= 902 2734
imp 2735 89
all 2736
imp 2737 89
* 1 2734
+ 2739 435
= 17 2740
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 89
imp 2731 2748
imp 2749 89
imp 2750 89
imp 247 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 2108
imp 2760 89
imp 2761 89
imp 2723 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2722 2776
imp 2777 89
imp 2718 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2613 216
imp 1538 1692
imp 2785 89
imp 2786 89
imp 1685 2787
imp 2788 89
imp 2789 89
imp 2619 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2618 2804
imp 2805 89
imp 2784 2806
imp 2807 89
spec 2781 8 2043
= 2713 5
imp 2810 89
all 2811
imp 2812 89
= 18 0
imp 2813 2814
= 8 844
imp 2816 89
all 2817
imp 2818 89
= 892 1043
+ 583 435
* 59 2821
= 2822 17
imp 2823 89
imp 999 2824
imp 2825 89
imp 2826 89
imp 965 2827
imp 2828 89
imp 2829 89
imp 2759 2830
imp 2831 89
imp 2832 89
imp 2820 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2819 2847
imp 2848 89
imp 2815 2849
imp 2850 89
= 1 127
refl 112
law 2853
subst 2852 112 168 2043 2854
= 902 112
imp 2856 89
all 2857
imp 2858 89
imp 2859 1461
= 113 435
imp 2861 89
all 2862
imp 2863 89
= 1771 761
imp 1503 1823
imp 2866 89
imp 2867 89
imp 2865 2868
imp 2869 89
imp 2870 89
all 2871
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
imp 2864 2882
imp 2883 89
imp 2860 2884
imp 2885 89
= 2045 127
imp 2887 89
all 2888
imp 2889 89
= 17 0
imp 2890 2891
= 128 583
imp 2893 89
all 2894
imp 2895 89
= 1467 794
* 59 583
= 2898 17
imp 2899 89
imp 999 2900
imp 2901 89
imp 2902 89
imp 1538 2903
imp 2904 89
imp 2905 89
imp 2081 2906
imp 2907 89
imp 2908 89
imp 2897 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2896 2923
imp 2924 89
imp 2892 2925
imp 2926 89
= 2045 632
imp 2928 89
all 2929
imp 2930 89
imp 2931 191
= 633 583
imp 2933 89
all 2934
imp 2935 89
= 1578 794
imp 2081 1621
imp 2938 89
imp 2939 89
imp 2937 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2936 2954
imp 2955 89
imp 2932 2956
imp 2957 89
= 2713 632
imp 2959 89
all 2960
imp 2961 89
imp 2962 2398
= 633 844
imp 2964 89
all 2965
imp 2966 89
= 1578 1043
+ 583 127
* 59 2969
= 2970 17
imp 2971 89
imp 999 2972
imp 2973 89
imp 2974 89
imp 1614 2975
imp 2976 89
imp 2977 89
imp 2759 2978
imp 2979 89
imp 2980 89
imp 2968 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2967 2995
imp 2996 89
imp 2963 2997
imp 2998 89
imp 2958 2999
imp 2927 3000
= 1097 435
imp 3002 89
all 3003
imp 3004 89
imp 3005 1461
= 2051 590
imp 3007 89
all 3008
imp 3009 89
= 2056 894
imp 2105 1544
imp 3012 89
imp 3013 89
imp 1147 3014
imp 3015 89
imp 3016 89
imp 3011 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3010 3031
imp 3032 89
imp 3006 3033
imp 3034 89
= 1097 634
imp 3036 89
all 3037
imp 3038 89
imp 3039 191
= 902 590
imp 3041 89
all 3042
imp 3043 89
+ 903 112
= 3045 894
= 633 1660
imp 3047 89
all 3048
imp 3049 89
+ 1665 127
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 89
imp 1657 3059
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
imp 3070 1618
imp 3071 89
imp 3072 89
imp 1147 3073
imp 3074 89
imp 3075 89
imp 3046 3076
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
imp 3087 89
all 3088
imp 3089 89
imp 3044 3090
imp 3091 89
imp 3040 3092
imp 3093 89
s 938
+ 3095 1
= 3096 634
imp 3097 89
all 3098
imp 3099 89
imp 3100 216
= 902 938
imp 3102 89
all 3103
imp 3104 89
= 3045 1511
s 1111
= 169 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 286
all 3112
all 3113
s 1120
* 3115 5
s 3116
= 902 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 435
= 17 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 89
imp 3114 3131
imp 3132 89
imp 3133 89
imp 247 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3070 1692
imp 3143 89
imp 3144 89
imp 3142 3145
imp 3146 89
imp 3147 89
imp 3106 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3105 3162
imp 3163 89
imp 3101 3164
imp 3165 89
imp 3094 3166
imp 3035 3167
all 3168
+ 903 1
= 3170 112
imp 3171 89
all 3172
imp 3173 89
imp 3174 1461
= 113 761
imp 3176 89
all 3177
imp 3178 89
= 1771 1035
v n16
= 169 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 286
all 3186
all 3187
* 2724 5
s 3189
= 902 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 435
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
imp 3203 89
imp 3188 3204
imp 3205 89
imp 3206 89
imp 247 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 1823
imp 3216 89
imp 3217 89
imp 3180 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3179 3232
imp 3233 89
imp 3175 3234
imp 3235 89
= 3170 369
imp 3237 89
all 3238
imp 3239 89
imp 3240 191
= 736 761
imp 3242 89
all 3243
imp 3244 89
= 1912 1035
imp 3215 1951
imp 3247 89
imp 3248 89
imp 3246 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3245 3263
imp 3264 89
imp 3241 3265
imp 3266 89
s 903
+ 3268 1
= 3269 369
imp 3270 89
all 3271
imp 3272 89
imp 3273 216
= 736 903
imp 3275 89
all 3276
imp 3277 89
= 1912 1476
s 3181
= 169 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 286
all 3285
all 3286
s 2724
* 3288 5
s 3289
= 902 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 435
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3287 3304
imp 3305 89
imp 3306 89
imp 247 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 2010
imp 3316 89
imp 3317 89
imp 3279 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3278 3332
imp 3333 89
imp 3274 3334
imp 3335 89
imp 3267 3336
imp 3236 3337
all 3338
all 3339
spec 2036 127 2043
spec 3340 17 3341
spec 3169 5 3342
spec 3001 1 3343
mp 2886 3344 2043
mp 2674 3345 2043
subst 2851 168 112 2855 3346
mp 2808 2809 3347
intro 3348
mp 2783 2043 3349
intro 3350
gen 3351
mp 2676 2711 3352
intro 3353
dne 3354
mp 2643 2043 3355
intro 3356
gen 3357
mp 2608 2609 3358
intro 3359
dne 3360
mp 2575 2043 3361
intro 3362
gen 3363
mp 196 2541 3364
intro 3365
dne 3366
mp 2393 2043 3367
intro 3368
+ 270 1
= 3370 5
imp 3371 89
all 3372
imp 3373 89
imp 3374 1231
= 8 168
imp 3376 89
all 3377
imp 3378 89
= 892 634
= 169 1511
imp 3381 89
all 3382
imp 3383 89
imp 3384 286
all 3385
all 3386
* 3268 5
s 3388
= 902 3389
imp 3390 89
all 3391
imp 3392 89
* 1 3389
+ 3394 435
= 17 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3393 3400
imp 3401 89
imp 3402 89
imp 3387 3403
imp 3404 89
imp 3405 89
imp 247 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 1880
imp 3415 89
imp 3416 89
imp 3380 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3379 3431
imp 3432 89
imp 3375 3433
imp 3434 89
spec 2391 51 2043
= 2335 5
imp 3437 89
all 3438
imp 3439 89
imp 3440 1231
= 8 369
imp 3442 89
all 3443
imp 3444 89
= 892 844
imp 2369 1880
imp 3447 89
imp 3448 89
imp 3446 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3445 3463
imp 3464 89
imp 3441 3465
imp 3466 89
spec 1312 6 2043
subst 3467 0 1 2528 3468
mp 3435 3436 3469
intro 3470
mp 2393 2043 3471
intro 3472
mp 192 3369 3473
intro 3474
dne 3475
gen 3476
intro 3477
gen 3478
mp 2396 2539 3479
mp 2042 2333 3480
intro 3481
imp 1765 89
= 112 17
imp 3484 89
= 17 112
imp 3486 89
= 112 1
imp 3488 89
= 633 5
imp 3490 89
all 3491
imp 3492 89
imp 3489 3493
imp 706 3494
spec 210 17 2043
spec 3495 112 3496
= 902 5
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
= 8 435
imp 3503 89
all 3504
imp 3505 89
imp 3502 3506
spec 1316 112 2043
spec 3507 17 3508
mp 3483 3509 2043
mp 1770 3497 3510
= 1 112
refl 17
law 3513
subst 3512 17 112 2043 3514
mp 3484 2043 3515
intro 3516
mp 3487 3511 3517
imp 1648 2814
imp 1614 2827
imp 3520 89
imp 3521 89
imp 1685 3522
imp 3523 89
imp 3524 89
imp 1650 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 638 3539
imp 3540 89
imp 3519 3541
imp 3542 89
imp 1572 1461
imp 1614 1544
imp 3545 89
imp 3546 89
imp 1503 3547
imp 3548 89
imp 3549 89
imp 1579 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 1577 3564
imp 3565 89
imp 3544 3566
imp 3567 89
imp 1460 2891
imp 1503 2906
imp 3570 89
imp 3571 89
imp 1468 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 1466 3586
imp 3587 89
imp 3569 3588
imp 3589 89
+ 632 5
= 3591 435
= 112 0
imp 2049 3593
* 59 590
= 3595 17
imp 3596 89
imp 999 3597
imp 3598 89
imp 3599 89
imp 2105 3600
imp 3601 89
imp 3602 89
imp 2081 3603
imp 3604 89
imp 3605 89
imp 2057 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 2055 3620
imp 3621 89
imp 3594 3622
imp 3623 89
= 2045 634
imp 3625 89
all 3626
imp 3627 89
imp 3628 191
= 902 583
imp 3630 89
all 3631
imp 3632 89
= 3045 794
imp 2081 3073
imp 3635 89
imp 3636 89
imp 3634 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3633 3651
imp 3652 89
imp 3629 3653
imp 3654 89
= 2713 634
imp 3656 89
all 3657
imp 3658 89
= 113 0
imp 3659 3660
= 902 844
imp 3662 89
all 3663
imp 3664 89
= 3045 1043
+ 590 127
* 59 3667
= 3668 17
imp 3669 89
imp 999 3670
imp 3671 89
imp 3672 89
imp 3070 3673
imp 3674 89
imp 3675 89
imp 2759 3676
imp 3677 89
imp 3678 89
imp 3666 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3665 3693
imp 3694 89
imp 3661 3695
imp 3696 89
imp 3655 3697
imp 3624 3698
imp 3592 3699
+ 634 17
= 3701 583
imp 1101 1461
imp 1184 1544
imp 3704 89
imp 3705 89
imp 1147 3706
imp 3707 89
imp 3708 89
imp 1110 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 1108 3723
imp 3724 89
imp 3703 3725
imp 3726 89
= 1097 844
imp 3728 89
all 3729
imp 3730 89
imp 3731 191
= 2045 590
imp 3733 89
all 3734
imp 3735 89
+ 1043 112
= 3737 894
= 633 2734
imp 3739 89
all 3740
imp 3741 89
+ 2739 127
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 89
imp 2731 3751
imp 3752 89
imp 3753 89
imp 247 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 1618
imp 3763 89
imp 3764 89
imp 1147 3765
imp 3766 89
imp 3767 89
imp 3738 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3736 3782
imp 3783 89
imp 3732 3784
imp 3785 89
= 3096 844
imp 3787 89
all 3788
imp 3789 89
imp 3790 216
= 2045 938
imp 3792 89
all 3793
imp 3794 89
= 3737 1511
imp 3762 1692
imp 3797 89
imp 3798 89
imp 3142 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3795 3816
imp 3817 89
imp 3791 3818
imp 3819 89
imp 3786 3820
imp 3727 3821
imp 3702 3822
all 3823
+ 844 17
= 3825 590
= 3170 590
imp 3827 89
all 3828
imp 3829 89
imp 3830 1461
+ 590 1
= 3832 761
imp 3833 89
all 3834
imp 3835 89
+ 894 112
= 3837 1035
= 633 1122
imp 3839 89
all 3840
imp 3841 89
+ 1127 127
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
imp 1118 3851
imp 3852 89
imp 3853 89
imp 247 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 1544
imp 3863 89
imp 3864 89
imp 3215 3865
imp 3866 89
imp 3867 89
imp 3838 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3836 3882
imp 3883 89
imp 3831 3884
imp 3885 89
= 3170 938
imp 3887 89
all 3888
imp 3889 89
imp 3890 191
= 1097 761
imp 3892 89
all 3893
imp 3894 89
+ 1511 112
= 3896 1035
= 633 3117
imp 3898 89
all 3899
imp 3900 89
+ 3122 127
= 17 3902
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 3901 3907
imp 3908 89
imp 3909 89
imp 3114 3910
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
imp 3921 1618
imp 3922 89
imp 3923 89
imp 3215 3924
imp 3925 89
imp 3926 89
imp 3897 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3895 3941
imp 3942 89
imp 3891 3943
imp 3944 89
= 3269 938
imp 3946 89
all 3947
imp 3948 89
imp 3949 216
= 1097 903
imp 3951 89
all 3952
imp 3953 89
= 3896 1476
imp 3921 1692
imp 3956 89
imp 3957 89
imp 3315 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3954 3975
imp 3976 89
imp 3950 3977
imp 3978 89
imp 3945 3979
imp 3886 3980
imp 3826 3981
all 3982
all 3983
= 1455 761
+ 1043 1
= 3986 127
imp 3987 89
all 3988
imp 3989 89
imp 3990 1461
= 128 794
imp 3992 89
all 3993
imp 3994 89
= 1467 1156
v n17
= 169 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 286
all 4002
all 4003
* 3107 5
s 4005
= 902 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 435
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 89
imp 4004 4020
imp 4021 89
imp 4022 89
imp 247 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 1547
imp 4032 89
imp 4033 89
imp 3996 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 3995 4048
imp 4049 89
imp 3991 4050
imp 4051 89
= 3986 632
imp 4053 89
all 4054
imp 4055 89
imp 4056 191
= 633 794
imp 4058 89
all 4059
imp 4060 89
= 1578 1156
imp 4031 1621
imp 4063 89
imp 4064 89
imp 4062 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4061 4079
imp 4080 89
imp 4057 4081
imp 4082 89
+ 1921 1
= 4084 632
imp 4085 89
all 4086
imp 4087 89
imp 4088 216
= 633 1043
imp 4090 89
all 4091
imp 4092 89
= 1578 1157
s 3997
= 169 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 286
all 4100
all 4101
s 3107
* 4103 5
s 4104
= 902 4105
imp 4106 89
all 4107
imp 4108 89
* 1 4105
+ 4110 435
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
imp 4118 89
imp 4102 4119
imp 4120 89
imp 4121 89
imp 247 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 1695
imp 4131 89
imp 4132 89
imp 4094 4133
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
imp 4093 4147
imp 4148 89
imp 4089 4149
imp 4150 89
imp 4083 4151
imp 4052 4152
imp 3985 4153
all 4154
all 4155
all 4156
spec 1723 127 2043
spec 4157 112 4158
spec 3984 1 4159
spec 3824 17 4160
spec 3700 5 4161
mp 1908 4162 2043
mp 3590 4163 2043
mp 3568 4164 2043
mp 3543 2043 4165
intro 4166
gen 4167
mp 1910 3518 4168
intro 4169
dne 4170
mp 2031 2043 4171
intro 4172
imp 1648 191
imp 1685 1621
imp 4175 89
imp 4176 89
imp 1650 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 638 4191
imp 4192 89
imp 4174 4193
imp 4194 89
= 1 18
= 13 51
= 1 17
= 736 112
imp 4199 89
all 4200
imp 4201 89
imp 4202 1231
= 113 112
imp 4204 89
all 4205
imp 4206 89
= 1771 583
imp 1820 1288
imp 4209 89
imp 4210 89
imp 1070 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4207 4228
imp 4229 89
imp 4203 4230
imp 4231 89
imp 4202 1461
imp 1070 1823
imp 4234 89
imp 4235 89
imp 4208 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4207 4250
imp 4251 89
imp 4233 4252
imp 4253 89
= 633 127
imp 4255 89
all 4256
imp 4257 89
imp 4258 2891
= 128 127
imp 4260 89
all 4261
imp 4262 89
= 1467 590
imp 1796 2906
imp 4265 89
imp 4266 89
imp 4264 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4263 4281
imp 4282 89
imp 4259 4283
imp 4284 89
imp 4258 191
imp 1796 2264
imp 4287 89
imp 4288 89
imp 4264 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4263 4303
imp 4304 89
imp 4286 4305
imp 4306 89
= 17 1
imp 4307 4308
imp 4285 4309
= 902 435
imp 4311 89
all 4312
imp 4313 89
imp 4314 1461
= 2051 435
imp 4316 89
all 4317
imp 4318 89
= 2056 761
imp 1503 3014
imp 4321 89
imp 4322 89
imp 4320 4323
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
imp 4334 89
all 4335
imp 4336 89
imp 4319 4337
imp 4338 89
imp 4315 4339
imp 4340 89
imp 4314 191
imp 1503 2108
imp 4343 89
imp 4344 89
imp 4320 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4319 4359
imp 4360 89
imp 4342 4361
imp 4362 89
imp 4363 104
imp 4341 4364
all 4365
= 2045 112
imp 4367 89
all 4368
imp 4369 89
imp 4370 1461
= 113 583
imp 4372 89
all 4373
imp 4374 89
= 1771 794
imp 2081 1823
imp 4377 89
imp 4378 89
imp 4376 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4375 4393
imp 4394 89
imp 4371 4395
imp 4396 89
imp 4370 191
imp 2081 1848
imp 4399 89
imp 4400 89
imp 4376 4401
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
imp 4375 4415
imp 4416 89
imp 4398 4417
imp 4418 89
imp 4419 104
imp 4397 4420
all 4421
all 4422
spec 1874 17 2043
spec 4423 17 4424
spec 4366 5 4425
spec 4310 51 4426
= 7 127
imp 4428 89
all 4429
imp 4430 89
imp 4431 2891
= 1467 127
imp 1258 2906
imp 4434 89
imp 4435 89
imp 4433 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 706 4450
imp 4451 89
imp 4432 4452
imp 4453 89
subst 4454 112 17 2043 2043
mp 4254 4427 4455
spec 1901 17 2043
mp 4232 4456 4457
refl 5
law 4459
subst 4198 5 51 4458 4460
= 302 51
imp 1642 191
imp 1572 4463
imp 2707 191
imp 2680 4465
all 4466
spec 1760 112 2043
spec 4467 168 4468
spec 4464 1 4469
= 7 632
imp 4471 89
all 4472
imp 4473 89
subst 2852 112 17 2043 2854
spec 92 168 2043
subst 4474 17 112 4475 4476
mp 1906 4470 4477
mp 1972 4478 2043
subst 2525 1 0 4479 2527
add0 51
law 4481
subst 4462 0 1 4480 4482
subst 4197 51 5 4461 4483
refl 8
law 4485
subst 4196 8 51 4484 4486
imp 4474 1231
= 1578 127
imp 1614 1288
imp 4490 89
imp 4491 89
imp 1258 4492
imp 4493 89
imp 4494 89
imp 4489 4495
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
imp 3493 4509
imp 4510 89
imp 4488 4511
imp 4512 89
= 369 193
refl 168
law 4515
subst 4514 17 112 4475 4516
spec 1901 168 2043
subst 4513 168 369 4517 4518
subst 4195 51 8 4487 4519
mp 2031 2043 4520
intro 4521
mp 3485 4173 4522
intro 4523
dne 4524
mp 2031 2043 4525
intro 4526
= 13 0
imp 2285 191
imp 1460 4529
spec 4467 17 4468
spec 4530 5 4531
mp 1765 4532 2043
mp 1844 4533 2043
subst 4198 5 0 4534 4460
= 2 0
= 113 369
imp 4537 89
all 4538
imp 4539 89
imp 706 3501
imp 1460 4541
= 2045 5
imp 4543 89
all 4544
imp 4545 89
imp 108 4546
imp 2680 4547
all 4548
spec 125 369 2043
spec 4549 17 4550
spec 4542 168 4551
mp 1765 4552 2043
spec 102 17 2043
mp 4540 4553 4554
mp 1906 4470 4555
mp 1972 4556 2043
subst 2525 1 0 4557 2527
add0 0
law 4559
subst 4536 0 1 4558 4560
subst 4528 0 5 4535 4561
subst 4196 8 0 4562 4486
= 1644 5
imp 4564 89
all 4565
imp 4566 89
imp 4567 890
= 8 634
imp 4569 89
all 4570
imp 4571 89
= 892 903
imp 1685 1008
imp 4574 89
imp 4575 89
imp 4573 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4572 4590
imp 4591 89
imp 4568 4592
imp 4593 89
imp 4567 4594
spec 1031 369 2043
spec 4595 168 4596
= 1644 6
imp 4598 89
all 4599
imp 4600 89
imp 3501 4601
spec 175 369 2043
spec 4602 17 4603
mp 1765 4604 2043
mp 1977 4597 4605
subst 4195 0 8 4563 4606
mp 2031 2043 4607
intro 4608
mp 3483 4527 4609
intro 4610
dne 4611
intro 4612
intro 4613
gen 4614
gen 4615
gen 4616
gen 4617
mp 2037 3482 4618
intro 4619
= 169 17
imp 4621 89
all 4622
imp 4623 89
imp 4624 1231
= 25 17
imp 4626 89
all 4627
imp 4628 89
= 1033 435
imp 1094 1288
imp 4631 89
imp 4632 89
imp 930 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4629 4650
imp 4651 89
imp 4625 4652
imp 4653 89
* 52 51
= 4655 1
+ 5 0
= 4657 5
+ 17 0
= 4659 17
= 1283 5
imp 4661 4232
imp 1341 4662
imp 1437 4663
imp 1437 4664
imp 4660 4665
+ 112 0
= 4667 112
= 633 974
imp 4669 89
all 4670
imp 4671 89
+ 979 127
= 17 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
imp 4680 89
imp 972 4681
imp 4682 89
imp 4683 89
imp 247 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4258 1231
imp 1538 1288
imp 4694 89
imp 4695 89
imp 1796 4696
imp 4697 89
imp 4698 89
imp 4264 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4263 4713
imp 4714 89
imp 4693 4715
imp 4716 89
imp 1284 4717
imp 1341 4718
imp 4692 4719
imp 2260 4720
imp 4668 4721
all 4722
+ 127 0
= 4724 127
imp 4314 1231
imp 2105 1288
imp 4727 89
imp 4728 89
imp 1503 4729
imp 4730 89
imp 4731 89
imp 4320 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4319 4746
imp 4747 89
imp 4726 4748
imp 4749 89
imp 1284 4750
imp 1341 4751
imp 965 4752
imp 1258 4753
imp 4725 4754
all 4755
all 4756
= 2045 583
imp 4758 89
all 4759
imp 4760 89
imp 4761 1231
= 1104 583
imp 4763 89
all 4764
imp 4765 89
= 1109 794
imp 1184 1288
imp 4768 89
imp 4769 89
imp 2081 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4766 4787
imp 4788 89
imp 4762 4789
imp 4790 89
imp 1284 4791
imp 999 4792
imp 1094 4793
imp 930 4794
imp 4630 4795
all 4796
all 4797
all 4798
= 1097 590
imp 4800 89
all 4801
imp 4802 89
imp 4803 1102
= 3832 590
imp 4805 89
all 4806
imp 4807 89
= 3837 894
imp 3862 1190
imp 4810 89
imp 4811 89
imp 1147 4812
imp 4813 89
imp 4814 89
imp 4809 4815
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
imp 4808 4829
imp 4830 89
imp 4804 4831
imp 4832 89
imp 1096 4833
imp 999 4834
imp 1820 4835
imp 1070 4836
imp 4208 4837
all 4838
all 4839
all 4840
all 4841
= 3170 583
imp 4843 89
all 4844
imp 4845 89
imp 4846 1102
= 1104 761
imp 4848 89
all 4849
imp 4850 89
= 1109 1035
imp 3215 1193
imp 4853 89
imp 4854 89
imp 4852 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4851 4869
imp 4870 89
imp 4847 4871
imp 4872 89
imp 1096 4873
imp 999 4874
imp 1094 4875
imp 1796 4876
imp 2585 4877
all 4878
all 4879
all 4880
all 4881
all 4882
spec 1225 5 2043
spec 4883 5 4884
spec 4842 51 4885
spec 4799 0 4886
spec 4757 1 4887
spec 4723 1 4888
spec 4666 51 4889
add0 5
law 4891
mp 4658 4890 4892
mp 843 4893 2043
mp 843 4894 2043
mp 301 4895 2043
* 5 51
* 4897 51
= 4898 1
spec 53 1 2043
= 4898 52
refl 4655
law 4902
subst 4901 52 1 4900 4903
subst 4899 52 1 4900 4904
mp 4656 4896 4905
mp 4654 2043 4906
intro 4907
gen 4908
mp 887 2044 4909
intro 4910
dne 4911
gen 4912
mp 1902 4620 4913
intro 4914
= 736 905
imp 4916 89
all 4917
imp 4918 89
+ 910 112
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 89
imp 901 4928
imp 4929 89
imp 4930 89
imp 247 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
spec 888 127 2043
= 127 112
imp 999 89
all 4944
spec 888 17 2043
= 435 127
= 69 193
imp 4948 89
all 4949
= 59 0
imp 4951 89
spec 198 59 2043
= 0 59
imp 315 2484
spec 189 0 2043
spec 4955 59 4956
= 302 148
imp 4958 89
all 4959
imp 4960 89
imp 315 4961
imp 564 4962
spec 322 5 2043
spec 4963 1 4964
= 736 1513
imp 4966 89
all 4967
imp 4968 89
+ 1518 112
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
imp 4977 89
imp 1510 4978
imp 4979 89
imp 4980 89
imp 247 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 315
spec 1726 583 2043
spec 4990 5 4991
mp 1820 4992 2043
mp 311 4965 4993
= 736 940
imp 4995 89
all 4996
imp 4997 89
+ 945 112
= 17 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 89
imp 937 5007
imp 5008 89
imp 5009 89
imp 247 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 315
spec 1726 112 2043
spec 5019 1 5020
mp 999 5021 2043
mp 315 4994 5022
mp 319 4957 5023
= 1 69
subst 5025 59 0 2043 2308
mp 4954 5024 5026
intro 5027
mp 4952 4953 5028
= 583 435
* 583 193
* 435 193
= 5031 5032
* 590 193
= 5034 5031
= 590 583
imp 5035 5036
* 761 193
= 5038 221
= 761 5
imp 5039 5040
all 5041
spec 229 583 2043
spec 5042 435 5043
spec 5037 1 5044
* 590 1
* 583 1
= 5046 5047
* 590 419
= 5049 1
* 69 583
* 435 69
* 419 590
= 5053 1
= 127 1
* 69 435
* 419 583
= 5057 1
* 17 435
* 5 5059
* 583 419
= 1 5061
= 5061 1
* 5 17
* 435 5064
* 17 112
* 583 5066
= 5067 1
* 435 17
* 5 5069
* 583 112
* 17 5071
= 5072 70
* 1 583
= 5047 5074
spec 66 435 2043
spec 5075 17 5076
refl 5070
law 5078
subst 5073 5069 5059 5077 5079
* 5 435
* 5081 17
* 17 583
* 5083 1
* 17 5047
= 5084 5085
* 148 1
* 112 59
= 5087 5088
all 5089
spec 86 5 2043
spec 5090 435 5091
spec 5086 17 5092
* 435 5
* 5094 17
* 583 17
* 5096 112
* 1 112
= 5097 5098
spec 5075 5 5076
refl 5095
law 5101
subst 5099 5094 5081 5100 5102
= 1 5097
* 5096 1
* 583 70
= 5105 5106
* 590 5
* 5108 1
* 590 59
= 5109 5110
all 5111
spec 86 435 2043
spec 5112 5 5113
spec 5107 17 5114
subst 5104 5095 5065 5115 5102
subst 5068 5095 5082 5103 5116
subst 5068 5082 5070 5093 5117
subst 5068 5070 5060 5080 5118
= 5061 5047
= 324 5098
spec 66 17 2043
spec 5121 5 5122
refl 5052
law 5124
subst 5120 69 5064 5123 5125
subst 5063 5065 5060 5119 5126
subst 5062 5052 5060 5127 5125
* 5064 435
* 5066 1
* 17 324
= 5130 5131
spec 5090 17 5091
spec 5132 435 5133
= 5057 5074
refl 5056
law 5136
subst 5135 69 5064 5123 5137
subst 5058 5129 5060 5134 5138
subst 5058 5060 5052 5128 5139
= 1 5057
= 2045 1478
imp 5142 89
all 5143
imp 5144 89
+ 1483 583
= 17 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 1475 5154
imp 5155 89
imp 5156 89
imp 247 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
= 3667 761
= 3986 761
imp 5167 89
all 5168
imp 5169 89
= 435 0
imp 5170 5171
+ 761 1
= 5173 794
imp 5174 89
all 5175
imp 5176 89
+ 1035 112
= 5178 1156
= 633 3190
imp 5180 89
all 5181
imp 5182 89
+ 3195 127
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 3188 5192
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
* 59 794
= 5204 17
imp 5205 89
imp 999 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
imp 4031 5212
imp 5213 89
imp 5214 89
imp 5179 5215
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
imp 5226 89
all 5227
imp 5228 89
imp 5177 5229
imp 5230 89
imp 5172 5231
imp 5232 89
+ 1511 1
= 5234 794
imp 5235 89
all 5236
imp 5237 89
= 583 0
imp 5238 5239
+ 794 1
= 5241 894
imp 5242 89
all 5243
imp 5244 89
+ 1156 112
= 5246 1119
v n18
= 169 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 286
all 5253
all 5254
* 3280 5
s 5256
= 902 5257
imp 5258 89
all 5259
imp 5260 89
* 1 5257
+ 5262 435
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5261 5268
imp 5269 89
imp 5270 89
imp 5255 5271
imp 5272 89
imp 5273 89
imp 247 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 633 4006
imp 5283 89
all 5284
imp 5285 89
+ 4011 127
= 17 5287
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5286 5292
imp 5293 89
imp 5294 89
imp 4004 5295
imp 5296 89
imp 5297 89
imp 247 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
* 59 894
= 5307 17
imp 5308 89
imp 999 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 89
imp 5282 5315
imp 5316 89
imp 5317 89
imp 5247 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5245 5332
imp 5333 89
imp 5240 5334
imp 5335 89
+ 761 435
= 5337 794
= 1097 1159
imp 5339 89
all 5340
imp 5341 89
+ 1164 590
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
imp 5350 89
imp 1155 5351
imp 5352 89
imp 5353 89
imp 247 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
* 324 583
= 5363 127
imp 4939 5364
imp 5165 5365
imp 5362 5366
imp 5338 5367
imp 5336 5368
+ 1476 1
= 5370 894
imp 5371 89
all 5372
imp 5373 89
= 590 0
imp 5374 5375
+ 894 1
= 5377 1035
imp 5378 89
all 5379
imp 5380 89
+ 1119 112
= 5382 1148
v n19
= 169 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 286
all 5389
all 5390
* 4095 5
s 5392
= 902 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 435
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 89
imp 5391 5407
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
= 633 5257
imp 5419 89
all 5420
imp 5421 89
+ 5262 127
= 17 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5422 5428
imp 5429 89
imp 5430 89
imp 5255 5431
imp 5432 89
imp 5433 89
imp 247 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
* 59 1035
= 5443 17
imp 5444 89
imp 999 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 5418 5451
imp 5452 89
imp 5453 89
imp 5383 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5381 5468
imp 5469 89
imp 5376 5470
imp 5471 89
+ 794 583
= 5473 894
= 3170 1122
imp 5475 89
all 5476
imp 5477 89
+ 1127 761
= 17 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5478 5484
imp 5485 89
imp 5486 89
imp 1118 5487
imp 5488 89
imp 5489 89
imp 247 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
= 736 1045
imp 5499 89
all 5500
imp 5501 89
+ 1050 112
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 89
imp 1042 5511
imp 5512 89
imp 5513 89
imp 247 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 3595 435
imp 5522 5523
imp 1184 5524
imp 5498 5525
imp 5474 5526
imp 5472 5527
all 5528
+ 1157 1
= 5530 1035
imp 5531 89
all 5532
imp 5533 89
= 761 0
imp 5534 5535
+ 1035 1
= 5537 1156
imp 5538 89
all 5539
imp 5540 89
+ 1148 112
= 5542 1111
v n20
= 169 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 286
all 5549
all 5550
s 5248
* 5552 5
s 5553
= 902 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 435
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
imp 5567 89
imp 5551 5568
imp 5569 89
imp 5570 89
imp 247 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
= 633 5393
imp 5580 89
all 5581
imp 5582 89
+ 5398 127
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5591 89
imp 5391 5592
imp 5593 89
imp 5594 89
imp 247 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
* 59 1156
= 5604 17
imp 5605 89
imp 999 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5611 89
imp 5579 5612
imp 5613 89
imp 5614 89
imp 5543 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5541 5629
imp 5630 89
imp 5536 5631
imp 5632 89
+ 894 590
= 5634 1035
imp 4989 1186
imp 3862 5636
imp 3215 5637
imp 5635 5638
imp 5633 5639
all 5640
all 5641
+ 1120 1
= 5643 1156
imp 5644 89
all 5645
imp 5646 89
= 794 0
imp 5647 5648
+ 1156 1
= 5650 1119
imp 5651 89
all 5652
imp 5653 89
+ 1111 112
= 5655 3181
v n21
= 169 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 286
all 5662
all 5663
s 5384
* 5665 5
s 5666
= 902 5667
imp 5668 89
all 5669
imp 5670 89
* 1 5667
+ 5672 435
= 17 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5671 5678
imp 5679 89
imp 5680 89
imp 5664 5681
imp 5682 89
imp 5683 89
imp 247 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
= 633 5554
imp 5693 89
all 5694
imp 5695 89
+ 5559 127
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
imp 5704 89
imp 5551 5705
imp 5706 89
imp 5707 89
imp 247 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
* 59 1119
= 5717 17
imp 5718 89
imp 999 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
imp 5724 89
imp 5692 5725
imp 5726 89
imp 5727 89
imp 5656 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5654 5742
imp 5743 89
imp 5649 5744
imp 5745 89
imp 999 5205
imp 5203 5747
imp 4031 5748
imp 5179 5749
imp 5746 5750
all 5751
all 5752
all 5753
+ 2724 1
= 5755 1119
imp 5756 89
all 5757
imp 5758 89
imp 5759 1102
+ 1119 1
= 5761 1148
imp 5762 89
all 5763
imp 5764 89
+ 3181 112
= 5766 3997
v n22
= 169 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 286
all 5773
all 5774
s 5544
* 5776 5
s 5777
= 902 5778
imp 5779 89
all 5780
imp 5781 89
* 1 5778
+ 5783 435
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5782 5789
imp 5790 89
imp 5791 89
imp 5775 5792
imp 5793 89
imp 5794 89
imp 247 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 633 5667
imp 5804 89
all 5805
imp 5806 89
+ 5672 127
= 17 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5807 5813
imp 5814 89
imp 5815 89
imp 5664 5816
imp 5817 89
imp 5818 89
imp 247 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 1190
imp 5828 89
imp 5829 89
imp 5803 5830
imp 5831 89
imp 5832 89
imp 5767 5833
imp 5834 89
imp 5835 89
all 5836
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
imp 5765 5847
imp 5848 89
imp 5760 5849
imp 5850 89
imp 5306 1443
imp 5282 5852
imp 5247 5853
imp 5851 5854
all 5855
all 5856
all 5857
all 5858
+ 3107 1
= 5860 583
imp 5861 89
all 5862
imp 5863 89
imp 5864 1102
= 1104 1111
imp 5866 89
all 5867
imp 5868 89
= 1109 5248
v n23
= 169 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 286
all 5876
all 5877
s 5657
* 5879 5
s 5880
= 902 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 435
= 17 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 89
imp 5878 5895
imp 5896 89
imp 5897 89
imp 247 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 1193
imp 5907 89
imp 5908 89
imp 5870 5909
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
imp 5920 89
all 5921
imp 5922 89
imp 5869 5923
imp 5924 89
imp 5865 5925
imp 5926 89
= 1033 1148
imp 5418 1444
imp 5928 5929
imp 5927 5930
all 5931
all 5932
all 5933
all 5934
all 5935
spec 1453 761 2043
spec 5936 590 5937
spec 5859 435 5938
spec 5754 127 5939
spec 5642 112 5940
spec 5529 17 5941
spec 5369 5 5942
mp 5233 5943 2043
mp 5166 5944 2043
mp 5165 5945 2043
mp 1796 5946 2043
mp 965 5947 2043
subst 5141 5056 112 5948 5137
subst 5055 5056 5052 5140 5949
imp 5170 5239
imp 5203 5312
imp 5952 89
imp 5953 89
imp 4031 5954
imp 5955 89
imp 5956 89
imp 5179 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5177 5971
imp 5972 89
imp 5951 5973
imp 5974 89
imp 5238 5375
imp 5306 5448
imp 5977 89
imp 5978 89
imp 5282 5979
imp 5980 89
imp 5981 89
imp 5247 5982
imp 5983 89
imp 5984 89
all 5985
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
imp 5245 5996
imp 5997 89
imp 5976 5998
imp 5999 89
* 324 590
= 6001 127
imp 4939 6002
imp 5165 6003
imp 5362 6004
imp 5338 6005
imp 6000 6006
imp 5374 5535
imp 5442 5609
imp 6009 89
imp 6010 89
imp 5418 6011
imp 6012 89
imp 6013 89
imp 5383 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 5381 6028
imp 6029 89
imp 6008 6030
imp 6031 89
= 1185 435
imp 5522 6033
imp 1184 6034
imp 5498 6035
imp 5474 6036
imp 6032 6037
all 6038
imp 5534 5648
imp 5603 5722
imp 6041 89
imp 6042 89
imp 5579 6043
imp 6044 89
imp 6045 89
imp 5543 6046
imp 6047 89
imp 6048 89
all 6049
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
imp 5541 6060
imp 6061 89
imp 6040 6062
imp 6063 89
imp 4989 5205
imp 3862 6065
imp 3215 6066
imp 5635 6067
imp 6064 6068
all 6069
all 6070
= 894 0
imp 5647 6072
* 59 1148
= 6074 17
imp 6075 89
imp 999 6076
imp 6077 89
imp 6078 89
imp 5716 6079
imp 6080 89
imp 6081 89
imp 5692 6082
imp 6083 89
imp 6084 89
imp 5656 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 5654 6099
imp 6100 89
imp 6073 6101
imp 6102 89
imp 999 5308
imp 5203 6104
imp 4031 6105
imp 5179 6106
imp 6103 6107
all 6108
all 6109
all 6110
spec 5859 583 5938
spec 6111 127 6112
spec 6071 112 6113
spec 6039 17 6114
spec 6007 5 6115
mp 5975 6116 2043
mp 5166 6117 2043
mp 5165 6118 2043
mp 1796 6119 2043
mp 965 6120 2043
subst 5054 112 5052 5950 6121
* 5 5083
= 1 5053
* 5064 583
spec 5132 583 5133
* 1 590
= 5053 6127
refl 5051
law 6129
subst 6128 69 5064 5123 6130
subst 5054 6125 6123 6126 6131
subst 6124 5051 6123 6132 6130
* 583 5064
* 590 5066
= 6135 1
* 5 5096
* 590 112
* 17 6138
= 6139 70
= 5046 6127
spec 66 583 2043
spec 6141 17 6142
refl 6137
law 6144
subst 6140 5096 5083 6143 6145
* 5 583
* 6147 17
* 17 590
* 6149 1
* 17 5046
= 6150 6151
spec 5090 583 5091
spec 6152 17 6153
* 583 5
* 6155 17
* 590 17
* 6157 112
= 6158 5098
spec 6141 5 6142
refl 6156
law 6161
subst 6159 6155 6147 6160 6162
= 1 6158
* 6157 1
* 590 70
= 6165 6166
* 761 5
* 6168 1
* 761 59
= 6169 6170
all 6171
spec 86 583 2043
spec 6172 5 6173
spec 6167 17 6174
subst 6164 6156 6134 6175 6162
subst 6136 6156 6148 6163 6176
subst 6136 6148 6137 6154 6177
subst 6136 6137 6123 6146 6178
= 5049 5046
* 583 69
refl 6181
law 6182
subst 6180 69 5064 5123 6183
subst 5050 6134 6123 6179 6184
subst 5050 6123 5051 6133 6185
subst 5050 5051 5052 6122 6186
subst 5048 69 193 2043 6187
mp 5033 5045 6188
mp 5030 2043 6189
intro 6190
gen 6191
mp 4950 5029 6192
intro 6193
dne 6194
mp 4947 2043 6195
intro 6196
gen 6197
mp 4945 4946 6198
intro 6199
dne 6200
mp 4943 2043 6201
intro 6202
gen 6203
mp 4941 4942 6204
intro 6205
dne 6206
mp 3484 2043 6207
intro 6208
gen 6209
mp 4941 4942 6210
intro 6211
dne 6212
mp 37 2043 6213
intro 6214
gen 6215
mp 1769 3510 6216
intro 6217
dne 6218
mp 104 2043 6219
intro 6220
spec 4530 1 4531
mp 1765 6222 2043
mp 1869 6223 2043
subst 2525 1 0 6224 2527
subst 4308 0 1 6225 4534
mp 104 2043 6226
intro 6227
mp 3483 6221 6228
intro 6229
dne 6230
intro 6231
intro 6232
gen 6233
gen 6234
gen 6235
gen 6236
mp 1875 4915 6237
intro 6238
mp 1732 2043 2043
intro 6240
intro 6241
mp 1755 2043 6242
intro 6243
dne 6244
mp 1731 6245 2043
intro 6246
intro 6247
gen 6248
gen 6249
gen 6250
mp 1761 6239 6251
intro 6252
imp 1368 315
all 6254
imp 1726 6255
all 6256
imp 1341 315
all 6258
ind 1726
spec 1343 1 2043
mp 1341 6261 2043
subst 2525 1 51 6262 2527
spec 306 0 2043
subst 315 51 1 6263 6264
intro 6265
gen 6266
mp 6259 6260 6267
= 169 938
imp 6269 89
all 6270
imp 6271 89
imp 6272 286
all 6273
all 6274
* 1643 5
s 6276
= 736 6277
imp 6278 89
all 6279
imp 6280 89
* 1 6277
+ 6282 112
= 17 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6281 6288
imp 6289 89
imp 6290 89
imp 6275 6291
imp 6292 89
imp 6293 89
imp 247 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
= 5 374
imp 6303 89
imp 999 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6302 6309
spec 1412 5 2043
spec 6310 1 6311
mp 1368 6312 2043
subst 4198 5 1403 2043 4460
= 302 369
imp 6315 89
all 6316
imp 6317 89
= 302 632
imp 6319 89
all 6320
imp 6321 89
= 302 639
imp 6323 89
all 6324
imp 6325 89
imp 315 6326
imp 6322 6327
spec 322 168 2043
spec 6328 1 6329
spec 306 17 2043
mp 6318 6330 6331
imp 999 315
spec 6333 1 2043
mp 1402 6334 2043
mp 315 6332 6335
subst 315 1403 5 6314 6336
intro 6337
mp 1404 2043 2043
intro 6339
intro 6340
mp 1406 2043 6341
intro 6342
dne 6343
mp 1404 6338 6344
intro 6345
mp 1402 2043 2043
intro 6347
intro 6348
mp 1406 2043 6349
intro 6350
dne 6351
mp 1402 6346 6352
intro 6353
mp 1407 6354 2043
mp 311 2043 6355
intro 6356
gen 6357
mp 1409 6313 6358
intro 6359
dne 6360
intro 6361
gen 6362
intro 6363
gen 6364
mp 6257 6268 6365
mp 1727 6253 6366
intro 6367
imp 3659 2814
imp 3070 2827
imp 6370 89
imp 6371 89
imp 2759 6372
imp 6373 89
imp 6374 89
imp 3666 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 3665 6389
imp 6390 89
imp 6369 6391
imp 6392 89
+ 112 17
= 6394 0
imp 3790 6395
+ 590 583
* 59 6397
= 6398 17
imp 6399 89
imp 999 6400
imp 6401 89
imp 6402 89
imp 3762 6403
imp 6404 89
imp 6405 89
imp 3142 6406
imp 6407 89
imp 6408 89
imp 3796 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 3795 6423
imp 6424 89
imp 6396 6425
imp 6426 89
imp 3949 2457
+ 761 590
* 59 6429
= 6430 17
imp 6431 89
imp 999 6432
imp 6433 89
imp 6434 89
imp 3921 6435
imp 6436 89
imp 6437 89
imp 3315 6438
imp 6439 89
imp 6440 89
imp 3955 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 3954 6455
imp 6456 89
imp 6428 6457
imp 6458 89
* 634 1
* 973 6460
* 6461 892
* 938 17
= 6462 6463
* 903 112
s 6465
+ 6466 1
= 6467 3389
imp 6468 89
all 6469
imp 6470 89
+ 3394 6465
= 17 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 89
imp 3387 6480
imp 6481 89
imp 6482 89
imp 247 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
* 1043 127
s 6492
+ 6493 1
= 6494 1923
imp 6495 89
all 6496
imp 6497 89
+ 1928 6492
= 17 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 6506 89
imp 1920 6507
imp 6508 89
imp 6509 89
imp 247 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
* 1511 435
s 6519
+ 6520 1
= 6521 1589
imp 6522 89
all 6523
imp 6524 89
+ 1594 6519
= 17 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6525 6531
imp 6532 89
imp 6533 89
imp 1586 6534
imp 6535 89
imp 6536 89
imp 247 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
+ 844 634
= 6546 938
+ 938 844
= 6548 903
* 1476 583
s 6550
+ 6551 1
= 6552 1660
imp 6553 89
all 6554
imp 6555 89
+ 1665 6550
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
imp 1657 6565
imp 6566 89
imp 6567 89
imp 247 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
= 736 1923
imp 6577 89
all 6578
imp 6579 89
+ 1928 112
= 17 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
imp 1920 6589
imp 6590 89
imp 6591 89
imp 247 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
* 6463 1
* 6601 1686
= 6602 6465
= 4084 903
imp 6604 89
all 6605
imp 6606 89
= 1686 0
imp 6607 6608
= 3170 1043
imp 6610 89
all 6611
imp 6612 89
+ 1476 112
= 6614 1157
= 633 3290
imp 6616 89
all 6617
imp 6618 89
+ 3295 127
= 17 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6619 6625
imp 6626 89
imp 6627 89
imp 3287 6628
imp 6629 89
imp 6630 89
imp 247 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
+ 794 761
* 59 6640
= 6641 17
imp 6642 89
imp 999 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
imp 6648 89
imp 4130 6649
imp 6650 89
imp 6651 89
imp 6615 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6613 6666
imp 6667 89
imp 6609 6668
imp 6669 89
imp 6603 6670
imp 6600 6671
imp 6545 6672
imp 6576 6673
imp 6549 6674
+ 903 938
= 6676 1043
* 1157 590
s 6678
+ 6679 1
= 6680 2734
imp 6681 89
all 6682
imp 6683 89
+ 2739 6678
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 89
imp 2731 6693
imp 6694 89
imp 6695 89
imp 247 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
= 736 1589
imp 6705 89
all 6706
imp 6707 89
+ 1594 112
= 17 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
imp 6716 89
imp 1586 6717
imp 6718 89
imp 6719 89
imp 247 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
= 2822 6492
+ 1587 1
= 6730 1043
imp 6731 89
all 6732
imp 6733 89
= 2821 0
imp 6734 6735
= 3986 1511
imp 6737 89
all 6738
imp 6739 89
+ 1157 112
= 6741 1120
= 169 5552
imp 6743 89
all 6744
imp 6745 89
imp 6746 286
all 6747
all 6748
s 3280
* 6750 5
s 6751
= 902 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 435
= 17 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
imp 6765 89
imp 6749 6766
imp 6767 89
imp 6768 89
imp 247 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
= 633 4105
imp 6778 89
all 6779
imp 6780 89
+ 4110 127
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 4102 6790
imp 6791 89
imp 6792 89
imp 247 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
+ 894 794
* 59 6802
= 6803 17
imp 6804 89
imp 999 6805
imp 6806 89
imp 6807 89
imp 6801 6808
imp 6809 89
imp 6810 89
imp 6777 6811
imp 6812 89
imp 6813 89
imp 6742 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6740 6828
imp 6829 89
imp 6736 6830
imp 6831 89
imp 6729 6832
imp 6728 6833
imp 3070 6834
imp 6704 6835
imp 6677 6836
all 6837
+ 1043 903
= 6839 1511
= 736 1660
imp 6841 89
all 6842
imp 6843 89
+ 1665 112
= 17 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6844 6850
imp 6851 89
imp 6852 89
imp 1657 6853
imp 6854 89
imp 6855 89
imp 247 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
+ 1658 1
= 6865 1511
imp 6866 89
all 6867
imp 6868 89
= 6397 0
imp 6869 6870
= 5234 1476
imp 6872 89
all 6873
imp 6874 89
+ 1120 112
= 6876 2724
= 169 5665
imp 6878 89
all 6879
imp 6880 89
imp 6881 286
all 6882
all 6883
s 4095
* 6885 5
s 6886
= 902 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 435
= 17 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
imp 6900 89
imp 6884 6901
imp 6902 89
imp 6903 89
imp 247 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
= 633 6752
imp 6913 89
all 6914
imp 6915 89
+ 6757 127
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 89
imp 6749 6925
imp 6926 89
imp 6927 89
imp 247 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
+ 1035 894
* 59 6937
= 6938 17
imp 6939 89
imp 999 6940
imp 6941 89
imp 6942 89
imp 6936 6943
imp 6944 89
imp 6945 89
imp 6912 6946
imp 6947 89
imp 6948 89
imp 6877 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6875 6963
imp 6964 89
imp 6871 6965
imp 6966 89
imp 6399 6967
imp 6864 6968
imp 3762 6969
imp 3142 6970
imp 6840 6971
all 6972
all 6973
+ 2732 1
= 6975 1476
imp 6976 89
all 6977
imp 6978 89
= 6429 0
imp 6979 6980
= 5370 1157
imp 6982 89
all 6983
imp 6984 89
+ 2724 112
= 6986 3107
= 169 5776
imp 6988 89
all 6989
imp 6990 89
imp 6991 286
all 6992
all 6993
s 5552
* 6995 5
s 6996
= 902 6997
imp 6998 89
all 6999
imp 7000 89
* 1 6997
+ 7002 435
= 17 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
imp 7010 89
imp 6994 7011
imp 7012 89
imp 7013 89
imp 247 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
= 633 6887
imp 7023 89
all 7024
imp 7025 89
+ 6892 127
= 17 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
imp 7034 89
imp 6884 7035
imp 7036 89
imp 7037 89
imp 247 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
+ 1156 1035
* 59 7047
= 7048 17
imp 7049 89
imp 999 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
imp 7055 89
imp 7022 7056
imp 7057 89
imp 7058 89
imp 6987 7059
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
imp 6985 7073
imp 7074 89
imp 6981 7075
imp 7076 89
imp 6431 7077
imp 999 7078
imp 3921 7079
imp 3315 7080
imp 3955 7081
all 7082
all 7083
all 7084
+ 3115 1
= 7086 1157
imp 7087 89
all 7088
imp 7089 89
imp 7090 1102
= 5530 1120
imp 7092 89
all 7093
imp 7094 89
+ 3107 112
= 7096 3280
= 169 5879
imp 7098 89
all 7099
imp 7100 89
imp 7101 286
all 7102
all 7103
s 5665
* 7105 5
s 7106
= 902 7107
imp 7108 89
all 7109
imp 7110 89
* 1 7107
+ 7112 435
= 17 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 7111 7118
imp 7119 89
imp 7120 89
imp 7104 7121
imp 7122 89
imp 7123 89
imp 247 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
= 633 6997
imp 7133 89
all 7134
imp 7135 89
+ 7002 127
= 17 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7136 7142
imp 7143 89
imp 7144 89
imp 6994 7145
imp 7146 89
imp 7147 89
imp 247 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 1190
imp 7157 89
imp 7158 89
imp 7132 7159
imp 7160 89
imp 7161 89
imp 7097 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7095 7176
imp 7177 89
imp 7091 7178
imp 7179 89
imp 1096 7180
imp 999 7181
imp 6639 7182
imp 4130 7183
imp 6615 7184
all 7185
all 7186
all 7187
all 7188
= 1033 1120
+ 3288 1
= 7191 583
imp 7192 89
all 7193
imp 7194 89
imp 7195 1102
= 1104 2724
imp 7197 89
all 7198
imp 7199 89
= 1109 4095
s 5768
= 169 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 286
all 7207
all 7208
s 5776
* 7210 5
s 7211
= 902 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 435
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 89
imp 7209 7226
imp 7227 89
imp 7228 89
imp 247 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 1193
imp 7238 89
imp 7239 89
imp 7201 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7200 7254
imp 7255 89
imp 7196 7256
imp 7257 89
imp 1096 7258
imp 999 7259
imp 1094 7260
imp 6777 7261
imp 7190 7262
all 7263
all 7264
all 7265
all 7266
all 7267
spec 1225 938 2043
spec 7268 844 7269
spec 7189 892 7270
spec 7085 634 7271
spec 6974 6463 7272
spec 6838 973 7273
spec 6675 6460 7274
= 6548 1
+ 844 435
s 7277
+ 938 583
s 7279
= 7280 193
refl 7278
law 7282
subst 7281 7277 590 2043 7283
+ 435 583
+ 51 7285
+ 51 7286
= 1 7280
= 7280 1
+ 7286 51
+ 583 590
+ 51 7291
+ 7292 51
= 7293 1
+ 7285 51
+ 51 7295
+ 7291 51
+ 51 7297
= 7298 302
= 7297 1
+ 51 583
+ 435 7301
+ 583 302
+ 51 1104
= 7303 7304
+ 590 8
+ 5 3832
= 7306 7307
all 7308
spec 34 435 2043
spec 7309 51 7310
spec 7305 583 7311
+ 583 51
+ 435 7313
+ 590 51
+ 583 7315
= 7316 1104
+ 1 590
= 3832 7318
spec 15 583 2043
spec 7319 51 7320
refl 7314
law 7322
subst 7317 7313 7301 7321 7323
+ 7291 1
+ 583 3832
= 7325 7326
+ 590 5
+ 7328 1
= 7329 7306
all 7330
spec 23 435 2043
spec 7331 583 7332
spec 7327 51 7333
subst 7300 7314 7302 7324 7334
subst 7300 7302 7286 7312 7335
refl 7296
law 7337
subst 7299 7295 7286 7336 7338
+ 7292 1
+ 51 7325
= 7340 7341
+ 51 5
+ 7343 1
+ 51 8
= 7344 7345
all 7346
spec 23 51 2043
spec 7347 7285 7348
spec 7342 51 7349
subst 7294 7296 7287 7339 7350
s 7286
= 1 7293
+ 7286 0
s 7354
+ 7292 0
s 7356
= 7357 193
add0 7286
law 7359
refl 7355
law 7361
subst 7358 7354 7286 7360 7362
addS 7286 0
law 7364
subst 7294 7355 7352 7363 7365
refl 7290
law 7367
subst 7353 7290 7352 7366 7368
= 7279 1
+ 7301 435
+ 51 590
+ 7372 583
= 7373 1
+ 51 2821
+ 51 6397
= 7376 302
spec 7319 435 7320
refl 7375
law 7379
subst 7377 2821 7285 7378 7380
+ 7372 1
+ 51 3832
= 7382 7383
spec 7347 583 7348
spec 7384 435 7385
subst 7374 7375 7286 7381 7386
+ 1 583
= 7279 7388
= 938 1
= 1 7315
= 7315 1
+ 583 0
s 7393
+ 590 0
s 7395
= 7396 193
add0 583
law 7398
refl 7394
law 7400
subst 7397 7393 583 7399 7401
addS 583 0
law 7403
subst 7392 7394 844 7402 7404
refl 7313
law 7406
subst 7391 7313 844 7405 7407
subst 7390 7313 7301 7321 7408
refl 7277
law 7410
subst 7389 844 7301 7409 7411
subst 7370 7371 7286 7387 7412
subst 7281 7277 7286 7413 7283
subst 7289 7352 7290 7369 7414
subst 7289 7290 7287 7351 7415
subst 7288 7278 7287 7416 7283
+ 51 435
+ 7301 7418
+ 7372 7301
= 7420 1
+ 583 7418
+ 51 7422
+ 590 7301
+ 51 7424
= 7425 302
= 7424 1
+ 590 302
= 7428 7383
+ 761 8
+ 5 5173
= 7430 7431
all 7432
spec 34 583 2043
spec 7433 51 7434
spec 7429 435 7435
subst 7427 7375 7286 7381 7436
refl 7423
law 7438
subst 7426 7422 7286 7437 7439
spec 7384 7418 7385
subst 7421 7423 7287 7440 7441
+ 7301 634
+ 7372 844
= 7444 7382
= 844 1
+ 435 51
= 1104 7388
spec 15 435 2043
spec 7448 51 7449
= 1 7313
= 7313 1
+ 435 0
s 7453
= 7394 193
add0 435
law 7456
refl 7454
law 7458
subst 7455 7453 435 7457 7459
addS 435 0
law 7461
subst 7452 7454 634 7460 7462
refl 7447
law 7464
subst 7451 7447 634 7463 7465
subst 7446 7447 7418 7450 7466
refl 7443
law 7468
subst 7445 634 7418 7467 7469
+ 1 844
= 6548 7471
refl 6546
law 7473
subst 7472 844 7301 7409 7474
subst 7276 7443 7419 7470 7475
subst 7276 7419 7287 7442 7476
subst 7276 7287 7278 7417 7477
subst 7276 7278 938 7284 7478
mp 6547 7275 7479
= 736 1478
imp 7481 89
all 7482
imp 7483 89
+ 1483 112
= 17 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7484 7490
imp 7491 89
imp 7492 89
imp 1475 7493
imp 7494 89
imp 7495 89
imp 247 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
* 1476 112
s 7505
+ 7506 1
= 7507 1660
imp 7508 89
all 7509
imp 7510 89
+ 1665 7505
= 17 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7511 7517
imp 7518 89
imp 7519 89
imp 1657 7520
imp 7521 89
imp 7522 89
imp 247 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7504 7531
spec 884 590 2043
spec 7532 17 7533
mp 1796 7534 2043
mp 6545 7480 7535
* 1511 112
s 7537
+ 7538 1
= 7539 1589
imp 7540 89
all 7541
imp 7542 89
+ 1594 7537
= 17 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7543 7549
imp 7550 89
imp 7551 89
imp 1586 7552
imp 7553 89
imp 7554 89
imp 247 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 4989 7563
spec 884 583 2043
spec 7564 5 7565
mp 1820 7566 2043
mp 6518 7536 7567
* 1043 112
s 7569
+ 7570 1
= 7571 1923
imp 7572 89
all 7573
imp 7574 89
+ 1928 7569
= 17 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7575 7581
imp 7582 89
imp 7583 89
imp 1920 7584
imp 7585 89
imp 7586 89
imp 247 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 5522 7595
spec 884 435 2043
spec 7596 1 7597
mp 4939 7598 2043
mp 6491 7568 7599
* 6463 973
* 7601 1686
= 7602 1
* 5 6460
* 7604 127
* 844 7605
* 973 1
* 7607 112
* 634 7608
+ 7606 7609
* 17 973
* 7611 435
* 938 7612
* 6463 5
* 7614 127
* 844 7615
+ 7613 7616
= 7617 1
* 844 17
* 634 17
+ 7619 7620
* 938 112
* 844 112
+ 7622 7623
* 193 112
= 7624 7625
= 1 761
= 1 7279
subst 7628 7277 590 2043 7411
refl 590
law 7630
subst 7627 590 7277 7629 7631
= 7624 1
+ 5059 5083
+ 17 7634
+ 17 7635
* 7278 17
* 7280 112
= 1 7638
= 7638 1
* 7287 17
+ 51 7292
* 7642 112
= 7643 1
* 51 17
* 7286 17
+ 7645 7646
* 51 112
* 7292 112
+ 7648 7649
= 7650 1
+ 17 7646
+ 112 7649
= 7653 113
= 7649 1
* 7285 17
+ 7645 7656
* 7291 112
+ 7648 7658
= 7659 1
+ 17 7656
+ 112 7658
= 7662 113
= 7658 1
+ 5069 5096
+ 5071 6138
= 7666 1
+ 5059 5096
* 112 583
+ 7669 6138
+ 7669 1
= 7670 7671
refl 7668
law 7673
subst 7672 5096 5083 6143 7674
+ 1 6138
= 7666 7676
refl 7665
law 7678
subst 7677 5069 5059 5077 7679
subst 7667 7668 7634 7675 7680
* 7291 1
+ 5047 5046
= 7682 7683
* 7328 1
+ 5046 59
= 7685 7686
all 7687
spec 80 435 2043
spec 7688 583 7689
spec 7684 17 7690
subst 7664 7665 7634 7681 7691
refl 7661
law 7693
subst 7663 7656 7634 7692 7694
+ 1 7658
= 7659 7696
spec 56 17 2043
refl 7657
law 7699
subst 7697 7645 17 7698 7700
subst 7660 7661 7635 7695 7701
* 7292 1
+ 55 7682
= 7703 7704
* 7343 1
+ 55 59
= 7706 7707
all 7708
spec 80 51 2043
spec 7709 7285 7710
spec 7705 17 7711
subst 7655 7657 7635 7702 7712
refl 7652
law 7714
subst 7654 7646 7635 7713 7715
+ 1 7649
= 7650 7717
refl 7647
law 7719
subst 7718 7645 17 7698 7720
subst 7651 7652 7636 7716 7721
* 7642 1
+ 55 7703
= 7723 7724
spec 7709 7286 7710
spec 7725 17 7726
subst 7644 7647 7636 7722 7727
= 7638 5098
refl 7637
law 7730
subst 7729 7278 7287 7416 7731
subst 7640 7641 7636 7728 7732
subst 7639 7637 7636 7733 7731
+ 17 5083
+ 17 5059
+ 7735 7736
* 112 590
+ 112 7738
+ 112 7669
+ 7739 7740
= 7741 1
+ 5083 7736
+ 17 7743
+ 7738 7740
+ 112 7745
= 7746 113
= 7745 1
+ 5083 5059
+ 17 7749
+ 7738 7669
+ 112 7751
= 7752 113
+ 7738 1
+ 1 7738
= 7754 7755
spec 15 5083 2043
spec 7756 5059 7757
refl 7750
law 7759
subst 7753 7749 7634 7758 7760
+ 7738 113
+ 112 7754
= 7762 7763
* 127 761
+ 7765 8
+ 7765 1
+ 5 7767
= 7766 7768
all 7769
spec 34 5083 2043
spec 7770 17 7771
spec 7764 5059 7772
subst 7748 7750 7635 7761 7773
refl 7744
law 7775
subst 7747 7743 7635 7774 7776
+ 7739 1
= 7778 7763
+ 127 5
+ 7780 1
+ 127 8
= 7781 7782
all 7783
spec 23 17 2043
spec 7784 5083 7785
spec 7779 7736 7786
subst 7742 7744 7636 7777 7787
+ 7735 7620
+ 7739 7623
= 7790 7778
= 7623 1
* 7418 17
* 7301 112
= 7794 1
+ 7645 5069
+ 7648 5071
= 7797 1
+ 17 5069
+ 112 5071
= 7800 113
refl 7799
law 7802
subst 7801 5069 5059 5077 7803
+ 1 5071
= 7797 7805
refl 7796
law 7807
subst 7806 7645 17 7698 7808
subst 7798 7799 7736 7804 7809
* 7301 1
+ 55 5047
= 7811 7812
spec 7709 435 7710
spec 7813 17 7814
subst 7795 7796 7736 7810 7815
= 7623 5098
refl 7620
law 7818
subst 7817 634 7418 7467 7819
subst 7792 7793 7736 7816 7820
refl 7789
law 7822
subst 7791 7620 7736 7821 7823
+ 1 7623
= 7624 7825
= 7622 1
* 7301 17
* 7372 112
= 7829 1
+ 7645 5096
+ 7648 6138
= 7832 1
+ 17 5096
+ 112 6138
= 7835 113
refl 7834
law 7837
subst 7836 5096 5083 6143 7838
= 7832 7676
refl 7831
law 7841
subst 7840 7645 17 7698 7842
subst 7833 7834 7735 7839 7843
* 7372 1
+ 55 5046
= 7845 7846
spec 7709 583 7710
spec 7847 17 7848
subst 7830 7831 7735 7844 7849
= 7622 5098
refl 7619
law 7852
subst 7851 844 7301 7409 7853
subst 7827 7828 7735 7850 7854
refl 7621
law 7856
subst 7826 7619 7735 7855 7857
subst 7633 7789 7737 7824 7858
subst 7633 7737 7636 7788 7859
subst 7633 7636 7637 7734 7860
subst 7626 7277 590 7632 7861
* 938 1
+ 7863 7616
= 7864 7624
= 1 7612
+ 583 634
= 7867 590
imp 3830 1102
imp 3215 4812
imp 7870 89
imp 7871 89
imp 3838 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 3836 7886
imp 7887 89
imp 7869 7888
imp 7889 89
+ 590 844
= 7891 761
* 70 435
= 7893 112
imp 6600 7894
imp 1796 7895
imp 5165 7896
imp 7892 7897
imp 5233 7898
+ 761 938
= 7900 794
= 2898 127
imp 6728 7902
imp 2105 7903
imp 5362 7904
imp 7901 7905
imp 5336 7906
all 7907
+ 794 903
= 7909 894
imp 6864 3596
imp 1184 7911
imp 1147 7912
imp 7910 7913
imp 5472 7914
all 7915
all 7916
imp 999 1186
imp 3862 7918
imp 3215 7919
imp 3838 7920
imp 5633 7921
all 7922
all 7923
all 7924
imp 5647 1102
imp 5716 1190
imp 7927 89
imp 7928 89
imp 5692 7929
imp 7930 89
imp 7931 89
imp 5656 7932
imp 7933 89
imp 7934 89
all 7935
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
imp 5654 7946
imp 7947 89
imp 7926 7948
imp 7949 89
imp 5203 1443
imp 4031 7951
imp 5179 7952
imp 7950 7953
all 7954
all 7955
all 7956
all 7957
= 5755 583
imp 7959 89
all 7960
imp 7961 89
imp 7962 1102
= 1104 1148
imp 7964 89
all 7965
imp 7966 89
= 1109 3997
imp 5803 1193
imp 7969 89
imp 7970 89
imp 7968 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7967 7985
imp 7986 89
imp 7963 7987
imp 7988 89
= 1033 1119
imp 5282 1444
imp 7990 7991
imp 7989 7992
all 7993
all 7994
all 7995
all 7996
all 7997
spec 1453 590 2043
spec 7998 583 7999
spec 7958 127 8000
spec 7925 634 8001
spec 7917 17 8002
spec 7908 5 8003
spec 7899 6460 8004
mp 7890 8005 2043
= 7891 1
subst 7628 7277 7286 7413 7411
= 7891 3832
refl 7867
law 8010
subst 8009 634 7418 7467 8011
subst 8007 7422 7286 7437 8012
subst 8007 7286 7277 8008 8013
subst 8007 7277 590 2043 8014
mp 7868 8006 8015
mp 1796 8016 2043
mp 1820 8017 2043
mp 6491 8018 7599
refl 7605
law 8020
subst 7866 7605 17 8019 8021
* 844 1
+ 7622 8023
= 8024 7624
= 1 7615
= 7277 590
imp 3890 3593
imp 3921 3600
imp 8029 89
imp 8030 89
imp 3215 8031
imp 8032 89
imp 8033 89
imp 3897 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 3895 8048
imp 8049 89
imp 8028 8050
imp 8051 89
= 3986 903
imp 8053 89
all 8054
imp 8055 89
imp 8056 1102
= 3170 794
imp 8058 89
all 8059
imp 8060 89
= 6614 1156
imp 6639 1190
imp 8063 89
imp 8064 89
imp 4031 8065
imp 8066 89
imp 8067 89
imp 8062 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8061 8082
imp 8083 89
imp 8057 8084
imp 8085 89
= 7279 761
* 6601 127
= 8088 112
imp 5522 8089
imp 6545 8090
imp 5165 8091
imp 8087 8092
imp 8086 8093
= 5234 1043
imp 8095 89
all 8096
imp 8097 89
imp 8098 5171
= 3986 894
imp 8100 89
all 8101
imp 8102 89
= 6741 1119
imp 6801 5209
imp 8105 89
imp 8106 89
imp 5282 8107
imp 8108 89
imp 8109 89
imp 8104 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8103 8124
imp 8125 89
imp 8099 8126
imp 8127 89
+ 903 590
= 8129 794
= 1539 127
imp 4989 8131
imp 3070 8132
imp 5362 8133
imp 8130 8134
imp 8128 8135
all 8136
= 5370 1511
imp 8138 89
all 8139
imp 8140 89
imp 8141 5239
= 5234 1035
imp 8143 89
all 8144
imp 8145 89
= 6876 1148
imp 6936 5312
imp 8148 89
imp 8149 89
imp 5418 8150
imp 8151 89
imp 8152 89
imp 8147 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8146 8167
imp 8168 89
imp 8142 8169
imp 8170 89
+ 1043 761
= 8172 894
imp 7504 2899
imp 3762 8174
imp 1147 8175
imp 8173 8176
imp 8171 8177
all 8178
all 8179
= 5530 1476
imp 8181 89
all 8182
imp 8183 89
imp 8184 5375
= 5370 1156
imp 8186 89
all 8187
imp 8188 89
= 6986 1111
imp 7046 5448
imp 8191 89
imp 8192 89
imp 5579 8193
imp 8194 89
imp 8195 89
imp 8190 8196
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
imp 8189 8210
imp 8211 89
imp 8185 8212
imp 8213 89
imp 999 3596
imp 3921 8215
imp 3215 8216
imp 3897 8217
imp 8214 8218
all 8219
all 8220
all 8221
= 5643 1157
imp 8223 89
all 8224
imp 8225 89
imp 8226 1102
= 5530 1119
imp 8228 89
all 8229
imp 8230 89
= 7096 3181
imp 5692 7159
imp 8233 89
imp 8234 89
imp 8232 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8231 8249
imp 8250 89
imp 8227 8251
imp 8252 89
imp 6639 1443
imp 4031 8254
imp 8062 8255
imp 8253 8256
all 8257
all 8258
all 8259
all 8260
spec 7998 844 7999
spec 8261 112 8262
spec 8222 435 8263
spec 8180 17 8264
spec 8137 973 8265
spec 8094 1 8266
mp 8052 8267 2043
mp 8027 8268 2043
mp 1796 8269 2043
mp 6518 8270 7567
mp 4939 8271 2043
refl 7608
law 8273
subst 8026 7608 17 8272 8274
subst 8025 17 7608 8275 7857
subst 7865 17 7605 8022 8276
subst 7618 7621 6463 7862 8277
* 5 112
* 1 8279
* 112 435
* 5 8281
* 1 8282
* 435 583
* 112 8284
* 5 8285
* 1 8286
* 5 7669
* 1 8288
* 5 127
* 1 8290
* 127 435
* 5 8292
* 1 8293
* 127 8284
* 5 8295
* 1 8296
* 127 583
* 5 8298
* 1 8299
+ 8297 8300
+ 8294 8301
+ 8291 8302
+ 8289 8303
+ 8287 8304
+ 8283 8305
+ 8280 8306
= 1 7617
+ 8287 8289
+ 8283 8309
+ 8280 8310
+ 8303 8311
* 17 8284
* 5 8313
* 583 590
* 435 8315
* 17 8316
* 5 8317
* 435 590
* 17 8319
* 5 8320
+ 8318 8321
+ 8314 8322
+ 5060 8323
* 17 127
* 5 8325
* 17 8298
* 5 8327
* 127 8315
* 17 8329
* 5 8330
* 127 590
* 17 8332
* 5 8333
+ 8331 8334
+ 8328 8335
+ 8326 8336
+ 8324 8337
= 8338 1
+ 8289 8302
+ 8287 8340
+ 8283 8341
+ 8280 8342
+ 8291 8343
+ 8334 8323
+ 8331 8345
+ 8328 8346
+ 8326 8347
+ 5060 8348
= 8349 1
+ 8291 8342
+ 8280 8351
+ 5060 8347
+ 8326 8353
+ 8326 1
= 8354 8355
= 8353 1
+ 8291 8341
+ 8283 8358
+ 5060 8346
+ 8328 8360
+ 8328 1
= 8361 8362
= 8360 1
+ 8291 8340
+ 8287 8365
+ 5060 8345
+ 8331 8367
+ 8331 1
= 8368 8369
+ 8334 1
+ 5060 8371
+ 5060 1
+ 8334 8373
= 8372 8374
* 17 7669
+ 8376 8
+ 8376 1
+ 5 8378
= 8377 8379
all 8380
spec 34 8291 2043
spec 8381 8289 8382
spec 8375 8302 8383
refl 8366
law 8385
subst 8370 8365 8304 8384 8386
+ 5060 8369
+ 8331 8373
= 8388 8389
spec 8381 8287 8382
spec 8390 8340 8391
subst 8364 8366 8305 8387 8392
refl 8359
law 8394
subst 8363 8358 8305 8393 8395
+ 5060 8362
+ 8328 8373
= 8397 8398
spec 8381 8283 8382
spec 8399 8341 8400
subst 8357 8359 8306 8396 8401
refl 8352
law 8403
subst 8356 8351 8306 8402 8404
+ 5060 8355
+ 8326 8373
= 8406 8407
spec 8381 8280 8382
spec 8408 8342 8409
subst 8350 8352 8307 8405 8410
+ 8302 8311
+ 8291 8412
+ 8323 8337
+ 5060 8414
= 8415 8373
= 8414 1
+ 8289 8301
+ 8287 8418
+ 8283 8419
+ 8280 8420
+ 8294 8421
+ 8334 8322
+ 8331 8423
+ 8328 8424
+ 8326 8425
+ 8314 8426
= 8427 1
+ 8294 8420
+ 8280 8429
+ 8314 8425
+ 8326 8431
= 8432 8355
= 8431 1
+ 8294 8419
+ 8283 8435
+ 8314 8424
+ 8328 8437
= 8438 8362
= 8437 1
+ 8294 8418
+ 8287 8441
+ 8314 8423
+ 8331 8443
= 8444 8369
+ 8314 8371
+ 8314 1
+ 8334 8447
= 8446 8448
* 112 8315
* 17 8450
+ 8451 8
+ 8451 1
+ 5 8453
= 8452 8454
all 8455
spec 34 8294 2043
spec 8456 8289 8457
spec 8449 8301 8458
refl 8442
law 8460
subst 8445 8441 8340 8459 8461
+ 8314 8369
+ 8331 8447
= 8463 8464
spec 8456 8287 8457
spec 8465 8418 8466
subst 8440 8442 8341 8462 8467
refl 8436
law 8469
subst 8439 8435 8341 8468 8470
+ 8314 8362
+ 8328 8447
= 8472 8473
spec 8456 8283 8457
spec 8474 8419 8475
subst 8434 8436 8342 8471 8476
refl 8430
law 8478
subst 8433 8429 8342 8477 8479
+ 8314 8355
+ 8326 8447
= 8481 8482
spec 8456 8280 8457
spec 8483 8420 8484
subst 8428 8430 8343 8480 8485
+ 8301 8311
+ 8294 8487
+ 8322 8337
+ 8314 8489
= 8490 8447
= 8489 1
+ 8289 8300
+ 8287 8493
+ 8283 8494
+ 8280 8495
+ 8297 8496
+ 8334 8321
+ 8331 8498
+ 8328 8499
+ 8326 8500
+ 8318 8501
= 8502 1
+ 8297 8495
+ 8280 8504
+ 8318 8500
+ 8326 8506
= 8507 8355
= 8506 1
+ 8297 8494
+ 8283 8510
+ 8318 8499
+ 8328 8512
= 8513 8362
= 8512 1
+ 8297 8493
+ 8287 8516
+ 8318 8498
+ 8331 8518
= 8519 8369
+ 8318 8371
+ 8318 1
+ 8334 8522
= 8521 8523
* 590 761
* 583 8525
* 112 8526
* 17 8527
+ 8528 8
+ 8528 1
+ 5 8530
= 8529 8531
all 8532
spec 34 8297 2043
spec 8533 8289 8534
spec 8524 8300 8535
refl 8517
law 8537
subst 8520 8516 8418 8536 8538
+ 8318 8369
+ 8331 8522
= 8540 8541
spec 8533 8287 8534
spec 8542 8493 8543
subst 8515 8517 8419 8539 8544
refl 8511
law 8546
subst 8514 8510 8419 8545 8547
+ 8318 8362
+ 8328 8522
= 8549 8550
spec 8533 8283 8534
spec 8551 8494 8552
subst 8509 8511 8420 8548 8553
refl 8505
law 8555
subst 8508 8504 8420 8554 8556
+ 8318 8355
+ 8326 8522
= 8558 8559
spec 8533 8280 8534
spec 8560 8495 8561
subst 8503 8505 8421 8557 8562
+ 8300 8311
+ 8297 8564
+ 8321 8337
+ 8318 8566
= 8567 8522
= 8566 1
+ 8300 8310
+ 8280 8570
+ 8321 8336
+ 8326 8572
= 8573 8355
= 8572 1
+ 8300 8309
+ 8283 8576
+ 8321 8335
+ 8328 8578
= 8579 8362
= 8578 1
+ 8300 8289
+ 8287 8582
+ 8321 8334
+ 8331 8584
= 8585 8369
+ 8321 1
+ 1 8321
= 8587 8588
spec 15 8300 2043
spec 8589 8289 8590
refl 8583
law 8592
subst 8586 8582 8493 8591 8593
+ 8321 8369
+ 8331 8587
= 8595 8596
* 583 761
* 112 8598
* 17 8599
+ 8600 8
+ 8600 1
+ 5 8602
= 8601 8603
all 8604
spec 34 8300 2043
spec 8605 8287 8606
spec 8597 8289 8607
subst 8581 8583 8494 8594 8608
refl 8577
law 8610
subst 8580 8576 8494 8609 8611
+ 8321 8362
+ 8328 8587
= 8613 8614
spec 8605 8283 8606
spec 8615 8309 8616
subst 8575 8577 8495 8612 8617
refl 8571
law 8619
subst 8574 8570 8495 8618 8620
+ 8321 8355
+ 8326 8587
= 8622 8623
spec 8605 8280 8606
spec 8624 8310 8625
subst 8569 8571 8496 8621 8626
refl 8565
law 8628
subst 8568 8564 8496 8627 8629
+ 8322 1
+ 8318 8587
= 8631 8632
+ 8528 5
+ 8634 1
= 8635 8529
all 8636
spec 23 8297 2043
spec 8637 8300 8638
spec 8633 8311 8639
subst 8492 8565 8497 8630 8640
subst 8492 8497 8421 8563 8641
refl 8488
law 8643
subst 8491 8487 8421 8642 8644
+ 8323 1
+ 8314 8631
= 8646 8647
+ 8451 5
+ 8649 1
= 8650 8452
all 8651
spec 23 8294 2043
spec 8652 8301 8653
spec 8648 8311 8654
subst 8417 8488 8422 8645 8655
subst 8417 8422 8343 8486 8656
refl 8413
law 8658
subst 8416 8412 8343 8657 8659
+ 8324 1
+ 5060 8646
= 8661 8662
+ 8376 5
+ 8664 1
= 8665 8377
all 8666
spec 23 8291 2043
spec 8667 8302 8668
spec 8663 8311 8669
subst 8339 8413 8344 8660 8670
subst 8339 8344 8307 8411 8671
+ 8303 7609
+ 8324 7616
= 8674 8661
= 7616 1
+ 8280 8289
* 7418 8677
+ 8326 8334
* 7301 8679
= 8680 1
+ 8283 8287
+ 8677 8682
+ 8328 8331
+ 8679 8684
= 8685 1
+ 8289 8682
+ 8280 8687
+ 8334 8684
+ 8326 8689
= 8690 8355
= 8689 1
+ 8289 8287
+ 8283 8693
+ 8334 8331
+ 8328 8695
= 8696 8362
+ 1 8334
= 8371 8698
spec 15 8289 2043
spec 8699 8287 8700
refl 8694
law 8702
subst 8697 8693 8309 8701 8703
+ 8334 8362
+ 8328 8371
= 8705 8706
* 435 761
* 112 8708
* 17 8709
+ 8710 8
+ 8710 1
+ 5 8712
= 8711 8713
all 8714
spec 34 8289 2043
spec 8715 8283 8716
spec 8707 8287 8717
subst 8692 8694 8310 8704 8718
refl 8688
law 8720
subst 8691 8687 8310 8719 8721
+ 8679 1
+ 8326 8371
= 8723 8724
* 17 8281
+ 8726 5
+ 8727 1
+ 8726 8
= 8728 8729
all 8730
spec 23 8280 2043
spec 8731 8289 8732
spec 8725 8682 8733
subst 8686 8688 8311 8722 8734
* 51 8677
* 435 8677
+ 8736 8737
* 51 8679
* 583 8679
+ 8739 8740
= 8741 1
+ 8677 8737
+ 8679 8740
= 8744 8723
= 8740 1
* 435 8280
* 435 8289
+ 8747 8748
* 583 8326
* 583 8334
+ 8750 8751
= 8752 1
+ 8283 8748
+ 8328 8751
= 8755 8362
= 8751 1
* 435 8288
* 1 8758
* 583 8333
* 5 8760
= 8761 59
= 8760 1
* 435 7669
* 5 8764
* 583 8332
* 17 8766
= 8767 70
= 8766 1
* 8281 583
* 8298 1
* 127 5047
= 8771 8772
* 5094 1
* 435 59
= 8774 8775
all 8776
spec 86 112 2043
spec 8777 435 8778
spec 8773 583 8779
* 435 112
* 8781 583
* 583 127
* 8783 590
= 8784 6127
spec 5075 112 5076
refl 8782
law 8787
subst 8785 8781 8281 8786 8788
= 1 8784
* 8783 1
* 127 1
* 583 8792
= 8791 8793
spec 5112 112 5113
spec 8794 583 8795
subst 8790 8782 8764 8796 8788
subst 8769 8782 8770 8789 8797
subst 8769 8770 8285 8780 8798
refl 8765
law 8800
subst 8768 8764 8285 8799 8801
* 5081 7669
spec 5086 7669 5092
* 5094 7669
* 5096 8332
* 1 8332
= 8806 8807
refl 8805
law 8809
subst 8808 5094 5081 5100 8810
= 1 8806
spec 5107 7669 5114
subst 8812 8805 8758 8813 8810
subst 8763 8805 8803 8811 8814
subst 8763 8803 8765 8804 8815
subst 8763 8765 8286 8802 8816
refl 8759
law 8818
subst 8762 8758 8286 8817 8819
* 1 435
* 8821 8288
* 6147 1
* 5 5047
= 8823 8824
spec 86 1 2043
spec 85 435 8826
spec 8825 8288 8827
* 435 1
* 8829 8288
* 6155 8333
* 1 8333
= 8831 8832
spec 5075 1 5076
refl 8830
law 8835
subst 8833 8829 8821 8834 8836
= 1 8831
* 6155 1
* 583 59
= 8839 8840
spec 5112 1 5113
spec 8841 8288 8842
subst 8838 8830 8748 8843 8836
subst 8757 8830 8822 8837 8844
subst 8757 8822 8759 8828 8845
subst 8757 8759 8287 8820 8846
refl 8754
law 8848
subst 8756 8748 8287 8847 8849
+ 1 8751
= 8752 8851
= 8750 1
* 435 8279
* 1 8854
* 583 8325
* 5 8856
= 8857 59
= 8856 1
* 5 8781
* 17 8783
= 8861 70
refl 8860
law 8863
subst 8862 8781 8281 8786 8864
* 5081 112
spec 5086 112 5092
* 5094 112
* 5096 127
* 1 127
= 8869 8870
refl 8868
law 8872
subst 8871 5094 5081 5100 8873
= 1 8869
spec 5107 112 5114
subst 8875 8868 8854 8876 8873
subst 8859 8868 8866 8874 8877
subst 8859 8866 8860 8867 8878
subst 8859 8860 8282 8865 8879
refl 8855
law 8881
subst 8858 8854 8282 8880 8882
* 8821 8279
spec 8825 8279 8827
* 8829 8279
* 6155 8325
* 1 8325
= 8887 8888
refl 8886
law 8890
subst 8889 8829 8821 8834 8891
= 1 8887
spec 8841 8279 8842
subst 8893 8886 8747 8894 8891
subst 8853 8886 8884 8892 8895
subst 8853 8884 8855 8885 8896
subst 8853 8855 8283 8883 8897
refl 8749
law 8899
subst 8852 8747 8283 8898 8900
subst 8753 8754 8682 8850 8901
* 583 8355
+ 8750 5047
= 8903 8904
* 590 8
+ 5108 5046
= 8906 8907
all 8908
spec 74 435 2043
spec 8909 8280 8910
spec 8905 8289 8911
subst 8746 8749 8682 8902 8912
refl 8743
law 8914
subst 8745 8737 8682 8913 8915
+ 1 8740
= 8741 8917
= 8739 1
* 51 8280
* 51 8289
+ 8920 8921
* 51 8326
* 51 8334
+ 8923 8924
= 8925 1
+ 8280 8921
+ 8326 8924
= 8928 8355
spec 56 8289 2043
refl 8927
law 8931
subst 8929 8921 8289 8930 8932
+ 1 8924
= 8925 8934
spec 56 8280 2043
refl 8922
law 8937
subst 8935 8920 8280 8936 8938
subst 8926 8927 8677 8933 8939
* 51 8355
+ 8923 55
= 8941 8942
* 51 8
+ 233 55
= 8944 8945
all 8946
spec 74 51 2043
spec 8947 8280 8948
spec 8943 8289 8949
subst 8919 8922 8677 8940 8950
refl 8738
law 8952
subst 8918 8736 8677 8951 8953
subst 8742 8743 8683 8916 8954
spec 7813 8677 7814
subst 8681 8738 8683 8955 8956
subst 8681 8683 8311 8735 8957
* 7418 7608
* 7301 7615
= 8960 7811
= 7615 1
* 1 6147
+ 64 8963
* 8964 112
* 5 6149
+ 5064 8966
* 8967 127
= 8968 1
* 64 112
* 8963 112
+ 8970 8971
* 5064 127
* 8966 127
+ 8973 8974
= 8975 1
+ 8280 8971
+ 8326 8974
= 8978 8355
= 8974 1
* 6147 112
* 1 8981
* 6149 127
* 5 8983
= 8984 59
= 8983 1
* 5 5071
* 590 127
* 17 8988
= 8989 70
spec 6141 112 6142
refl 8987
law 8992
subst 8990 5071 7669 8991 8993
spec 6152 112 6153
subst 8986 8987 8288 8994 8995
refl 8982
law 8997
subst 8985 8981 8288 8996 8998
* 8966 1
* 5 6150
= 9000 9001
spec 85 6147 8826
spec 9002 112 9003
subst 8980 8982 8289 8999 9004
refl 8977
law 9006
subst 8979 8971 8289 9005 9007
+ 1 8974
= 8975 9009
* 5064 1
* 5 70
= 9011 9012
spec 85 5 8826
spec 9013 112 9014
refl 8972
law 9016
subst 9010 8970 8280 9015 9017
subst 8976 8977 8677 9008 9018
* 8967 1
+ 9011 9000
= 9020 9021
+ 5066 5
* 9023 1
+ 5130 59
= 9024 9025
all 9026
spec 80 64 2043
spec 9027 8963 9028
spec 9022 112 9029
subst 8969 8972 8677 9019 9030
= 7615 8870
= 7614 1
+ 5 6147
* 9034 1
+ 17 6149
* 9036 5
= 9037 1
+ 59 8823
* 6149 5
+ 69 9040
= 9041 1
+ 64 8823
+ 5064 9040
+ 5064 1
= 9044 9045
= 9040 1
* 5 5074
* 5 590
* 17 9049
= 9050 1
* 64 583
spec 9013 583 9014
* 69 590
= 9054 6127
* 1 17
= 70 9056
spec 66 5 2043
spec 9057 1 9058
refl 2898
law 9060
subst 9055 59 64 9059 9061
= 1 9054
spec 5090 1 5091
spec 84 583 9064
subst 9063 2898 9048 9065 9061
subst 9051 2898 9052 9062 9066
subst 9051 9052 8963 9053 9067
* 17 5108
= 9069 70
spec 6141 1 6142
refl 8824
law 9072
subst 9070 5047 5074 9071 9073
spec 6152 1 6153
subst 9047 8824 9048 9074 9075
subst 9047 9048 8963 9068 9076
refl 9043
law 9078
subst 9046 8823 8963 9077 9079
+ 1 9040
= 9041 9081
refl 9039
law 9083
subst 9082 59 64 9059 9084
subst 9042 9043 8964 9080 9085
* 9036 1
+ 70 6150
= 9087 9088
* 135 1
+ 324 59
= 9090 9091
all 9092
spec 80 5 2043
spec 9093 6147 9094
spec 9089 1 9095
subst 9038 9039 8964 9086 9096
= 7614 64
= 6463 1
* 7301 5
* 7372 17
= 9101 1
+ 233 6155
+ 7645 6157
= 9104 1
+ 5 6155
+ 17 6157
= 9107 25
refl 9106
law 9109
subst 9108 6155 6147 6160 9110
+ 1 6157
= 9104 9112
spec 56 5 2043
refl 9103
law 9115
subst 9113 233 5 9114 9116
subst 9105 9106 9034 9111 9117
spec 7847 5 7848
subst 9102 9103 9034 9118 9119
= 6463 9056
refl 973
law 9122
subst 9121 844 7301 7409 9123
subst 9099 9100 9034 9120 9124
refl 7607
law 9126
subst 9098 973 9034 9125 9127
subst 9033 9035 8964 9097 9128
subst 9032 7607 8964 9129 8274
subst 8962 8965 8677 9031 9130
refl 8959
law 9132
subst 8961 7608 8677 9131 9133
* 1 7615
= 7616 9135
refl 7609
law 9137
subst 9136 634 7418 7467 9138
subst 8676 8959 8678 9134 9139
subst 8676 8678 8311 8958 9140
refl 8673
law 9142
subst 8675 7609 8311 9141 9143
+ 1 7616
= 7617 9145
= 7613 1
+ 8291 8294
* 7301 9148
+ 5060 8314
* 7372 9150
= 9151 1
+ 9148 8301
+ 9150 1
+ 5060 8447
= 9154 9155
spec 8667 8294 8668
spec 9156 8301 9157
* 51 9148
* 583 9148
+ 9159 9160
* 51 9150
* 590 9150
+ 9162 9163
= 9164 1
+ 9148 9160
+ 9150 9163
= 9167 9154
= 9163 1
+ 8300 8297
spec 8589 8297 8590
* 583 8291
* 583 8294
+ 9172 9173
* 590 5060
* 590 8314
+ 9175 9176
= 9177 1
+ 8300 9173
+ 8321 9176
= 9180 8587
= 9176 1
* 583 8293
* 1 9183
* 590 8313
* 5 9185
= 9186 59
= 9185 1
* 583 8292
* 5 9189
* 590 8284
* 17 9191
= 9192 70
= 9191 1
* 583 435
* 127 9195
* 590 583
* 435 9197
= 9198 8829
spec 6141 435 6142
refl 9196
law 9201
subst 9199 9195 8284 9200 9202
* 8298 435
* 8319 1
* 435 5046
= 9205 9206
all 8841
spec 86 127 2043
spec 9208 583 9209
spec 9207 435 9210
* 8783 435
* 590 435
* 9213 583
= 9214 5074
spec 6141 127 6142
refl 9212
law 9217
subst 9215 8783 8298 9216 9218
= 1 9214
* 9213 1
* 590 8829
= 9221 9222
spec 6172 127 6173
spec 9223 435 9224
subst 9220 9212 9189 9225 9218
subst 9194 9212 9204 9219 9226
subst 9194 9204 9196 9211 9227
subst 9194 9196 8295 9203 9228
refl 9190
law 9230
subst 9193 9189 8295 9229 9231
* 6147 8292
spec 6152 8292 6153
* 6155 8292
* 6157 8284
* 1 8284
= 9236 9237
refl 9235
law 9239
subst 9238 6155 6147 6160 9240
= 1 9236
spec 6167 8292 6174
subst 9242 9235 9183 9243 9240
subst 9188 9235 9233 9241 9244
subst 9188 9233 9190 9234 9245
subst 9188 9190 8296 9232 9246
refl 9184
law 9248
subst 9187 9183 8296 9247 9249
* 5074 8293
* 9049 1
* 5 5046
= 9252 9253
spec 85 583 8826
spec 9254 8293 9255
* 5047 8293
* 5108 8313
* 1 8313
= 9258 9259
refl 9257
law 9261
subst 9260 5047 5074 9071 9262
= 1 9258
spec 6172 1 6173
spec 5111 8293 9265
subst 9264 9257 9173 9266 9262
subst 9182 9257 9251 9263 9267
subst 9182 9251 9184 9256 9268
subst 9182 9184 8297 9250 9269
refl 9179
law 9271
subst 9181 9173 8297 9270 9272
+ 1 9176
= 9177 9274
= 9175 1
* 583 8290
* 1 9277
* 590 5059
* 5 9279
= 9280 59
= 9279 1
* 5 8783
* 17 9213
= 9284 70
refl 9283
law 9286
subst 9285 8783 8298 9216 9287
* 6147 127
spec 6152 127 6153
* 6155 127
* 6157 435
= 9292 8821
refl 9291
law 9294
subst 9293 6155 6147 6160 9295
= 1 9292
spec 6167 127 6174
subst 9297 9291 9277 9298 9295
subst 9282 9291 9289 9296 9299
subst 9282 9289 9283 9290 9300
subst 9282 9283 8299 9288 9301
refl 9278
law 9303
subst 9281 9277 8299 9302 9304
* 5074 8290
spec 9254 8290 9255
* 5047 8290
* 5108 5059
* 1 5059
= 9309 9310
refl 9308
law 9312
subst 9311 5047 5074 9071 9313
= 1 9309
spec 5111 8290 9265
subst 9315 9308 9172 9316 9313
subst 9276 9308 9306 9314 9317
subst 9276 9306 9278 9307 9318
subst 9276 9278 8300 9305 9319
refl 9174
law 9321
subst 9275 9172 8300 9320 9322
subst 9178 9179 9170 9273 9323
* 590 8373
+ 9175 5046
= 9325 9326
* 761 8
* 761 1
+ 6168 9329
= 9328 9330
all 9331
spec 74 583 2043
spec 9332 8291 9333
spec 9327 8294 9334
subst 9169 9174 9170 9324 9335
subst 9169 9170 8301 9171 9336
refl 9166
law 9338
subst 9168 9160 8301 9337 9339
+ 1 9163
= 9164 9341
= 9162 1
* 51 8291
* 51 8294
+ 9344 9345
* 51 5060
* 51 8314
+ 9347 9348
= 9349 1
+ 8291 9345
+ 5060 9348
= 9352 8373
spec 56 8294 2043
refl 9351
law 9355
subst 9353 9345 8294 9354 9356
+ 1 9348
= 9349 9358
spec 56 8291 2043
refl 9346
law 9361
subst 9359 9344 8291 9360 9362
subst 9350 9351 9148 9357 9363
* 51 8373
+ 9347 55
= 9365 9366
spec 8947 8291 8948
spec 9367 8294 9368
subst 9343 9346 9148 9364 9369
refl 9161
law 9371
subst 9342 9159 9148 9370 9372
subst 9165 9166 9153 9340 9373
spec 7847 9148 7848
subst 9152 9161 9153 9374 9375
subst 9152 9153 8303 9158 9376
* 7301 7605
* 7372 7612
= 9379 7845
= 7612 1
* 1 5081
+ 64 9382
* 9383 127
+ 5064 6123
* 9385 435
= 9386 1
* 64 127
* 9382 127
+ 9388 9389
* 6123 435
+ 5129 9391
= 9392 1
+ 8291 9389
+ 5060 9391
= 9395 8373
= 9391 1
* 5081 127
* 1 9398
* 5083 435
* 5 9400
= 9401 59
= 9400 1
* 435 127
* 5 9404
* 17 9195
= 9406 70
spec 5075 127 5076
refl 9405
law 9409
subst 9407 9404 8292 9408 9410
spec 5086 127 5092
subst 9403 9405 8293 9411 9412
refl 9399
law 9414
subst 9402 9398 8293 9413 9415
* 6123 1
* 5 5084
= 9417 9418
spec 85 5081 8826
spec 9419 127 9420
subst 9397 9399 8294 9416 9421
refl 9394
law 9423
subst 9396 9389 8294 9422 9424
+ 1 9391
= 9392 9426
spec 9013 127 9014
refl 9390
law 9429
subst 9427 9388 8291 9428 9430
subst 9393 9394 9148 9425 9431
* 9385 1
+ 9011 9417
= 9433 9434
spec 9027 9382 9028
spec 9435 127 9436
subst 9387 9390 9148 9432 9437
= 7612 8821
= 7611 1
+ 1 8821
* 5 9441
* 17 9034
= 9443 1
* 5 8821
+ 59 9445
* 17 6147
+ 69 9447
= 9448 1
+ 64 9445
+ 5064 9447
= 9451 9045
= 9447 1
* 64 435
spec 9013 435 9014
= 5051 5074
refl 1539
law 9457
subst 9456 59 64 9059 9458
= 1 5051
spec 84 435 9064
subst 9460 1539 9445 9461 9458
subst 9453 1539 9454 9459 9462
subst 9453 9454 9382 9455 9463
refl 9450
law 9465
subst 9452 9445 9382 9464 9466
+ 1 9447
= 9448 9468
refl 9446
law 9470
subst 9469 59 64 9059 9471
subst 9449 9450 9383 9467 9472
* 112 8
+ 148 324
= 9474 9475
all 9476
spec 74 5 2043
spec 9477 1 9478
spec 72 8821 9479
subst 9444 9446 9383 9473 9480
= 7611 70
= 973 1
* 7418 1
= 9100 1
+ 55 8829
= 9103 1
+ 1 8829
= 9106 8
refl 9488
law 9490
subst 9489 8829 8821 8834 9491
+ 1 6155
= 9103 9493
spec 56 1 2043
refl 9486
law 9496
subst 9494 55 1 9495 9497
subst 9487 9488 9441 9492 9498
spec 7813 1 7814
subst 9485 9486 9441 9499 9500
= 973 64
refl 6460
law 9503
subst 9502 634 7418 7467 9504
subst 9483 9484 9441 9501 9505
refl 7604
law 9507
subst 9482 6460 9441 9506 9508
subst 9440 9442 9383 9481 9509
subst 9439 7604 9383 9510 8021
subst 9381 9384 9148 9438 9511
refl 9378
law 9513
subst 9380 7605 9148 9512 9514
* 1 7612
= 7613 9516
refl 7606
law 9518
subst 9517 844 7301 7409 9519
subst 9147 9378 9149 9515 9520
subst 9147 9149 8303 9377 9521
refl 7610
law 9523
subst 9146 7606 8303 9522 9524
subst 7618 8673 8312 9144 9525
subst 7618 8312 8307 8672 9526
subst 8308 7610 8307 9527 9524
* 5 8284
* 1 9529
+ 9530 8963
+ 9382 9531
+ 64 9532
+ 112 127
* 9533 9534
* 17 8315
* 5 9536
+ 9537 8966
+ 6123 9538
+ 5064 9539
+ 127 435
* 9540 9541
= 9542 1
+ 8280 8291
+ 9544 8342
+ 8326 5060
+ 9546 8347
= 9547 1
+ 9546 1
= 9549 8407
spec 8731 8291 8732
spec 9550 8342 9551
subst 9548 8352 8307 8405 9552
* 64 9534
* 9532 9534
+ 9554 9555
* 5064 9541
* 9539 9541
+ 9557 9558
= 9559 1
+ 9544 9555
+ 9546 9558
= 9562 9549
= 9558 1
+ 8283 8294
+ 9565 8419
+ 8328 8314
+ 9567 8424
= 9568 1
+ 9567 1
= 9570 8473
* 112 8319
* 17 9572
+ 9573 5
+ 9574 1
+ 9573 8
= 9575 9576
all 9577
spec 23 8283 2043
spec 9578 8294 9579
spec 9571 8419 9580
subst 9569 8436 8342 8471 9581
* 9382 9534
* 9531 9534
+ 9583 9584
* 6123 9541
* 9538 9541
+ 9586 9587
= 9588 1
+ 9565 9584
+ 9567 9587
= 9591 9570
= 9587 1
+ 8287 8297
+ 9594 8493
+ 8331 8318
+ 9596 8498
= 9597 1
+ 9596 1
= 9599 8541
* 435 8525
* 112 9601
* 17 9602
+ 9603 5
+ 9604 1
+ 9603 8
= 9605 9606
all 9607
spec 23 8287 2043
spec 9608 8297 9609
spec 9600 8493 9610
subst 9598 8517 8419 8539 9611
* 9530 9534
* 8963 9534
+ 9613 9614
* 9537 9541
* 8966 9541
+ 9616 9617
= 9618 1
+ 9594 9614
+ 9596 9617
= 9621 9599
= 9617 1
* 8963 127
+ 8971 9624
* 8966 435
+ 8974 9626
= 9627 1
+ 8289 9624
+ 8334 9626
= 9630 8371
= 9626 1
* 1 9289
* 6149 435
* 5 9634
= 9635 59
= 9634 1
subst 9637 9283 8299 9288 9290
refl 9633
law 9639
subst 9636 9289 8299 9638 9640
spec 9002 127 9003
subst 9632 9633 8300 9641 9642
refl 9629
law 9644
subst 9631 9624 8300 9643 9645
+ 1 9626
= 9627 9647
refl 9625
law 9649
subst 9648 8971 8289 9005 9650
subst 9628 9629 8493 9646 9651
* 8966 128
+ 8974 9000
= 9653 9654
* 112 761
* 17 9656
* 9657 8
* 9657 5
* 9657 1
+ 9659 9660
= 9658 9661
all 9662
spec 74 8963 2043
spec 9663 112 9664
spec 9655 127 9665
subst 9623 9625 8493 9652 9666
refl 9620
law 9668
subst 9622 9614 8493 9667 9669
+ 1 9617
= 9618 9671
= 9616 1
* 9530 112
* 9530 127
+ 9674 9675
* 9537 127
* 9537 435
+ 9677 9678
= 9679 1
+ 8287 9675
+ 8331 9678
= 9682 8369
= 9678 1
* 9529 127
* 1 9685
* 9536 435
* 5 9687
= 9688 59
= 9687 1
* 8284 127
* 5 9691
* 8315 435
* 17 9693
= 9694 70
= 9693 1
* 435 8298
* 583 8319
= 9698 1
* 8292 583
* 8284 1
* 435 5047
= 9701 9702
spec 9208 435 9209
spec 9703 583 9704
* 9404 583
* 9195 590
= 9707 6127
refl 9706
law 9709
subst 9708 9404 8292 9408 9710
= 1 9707
* 9195 1
* 583 8829
= 9713 9714
spec 5112 127 5113
spec 9715 583 9716
subst 9712 9706 9697 9717 9710
subst 9699 9706 9700 9711 9718
subst 9699 9700 8295 9705 9719
* 435 8783
* 583 9213
= 9722 5047
refl 9721
law 9724
subst 9723 8783 8298 9216 9725
* 8315 1
* 583 5046
= 9727 9728
spec 5112 583 5113
spec 9729 127 9730
subst 9696 9721 9697 9726 9731
subst 9696 9697 8295 9720 9732
refl 9692
law 9734
subst 9695 9691 8295 9733 9735
* 9536 1
* 17 9727
= 9737 9738
spec 5090 8284 5091
spec 9739 127 9740
subst 9690 9692 8296 9736 9741
refl 9686
law 9743
subst 9689 9685 8296 9742 9744
* 9537 1
* 5 9737
= 9746 9747
spec 85 9529 8826
spec 9748 127 9749
subst 9684 9686 8297 9745 9750
refl 9681
law 9752
subst 9683 9675 8297 9751 9753
+ 1 9678
= 9679 9755
= 9677 1
* 9529 112
* 1 9758
* 9536 127
* 5 9760
= 9761 59
= 9760 1
* 8284 112
* 5 9764
* 8315 127
* 17 9766
= 9767 70
= 9766 1
* 435 5071
* 583 8988
= 9771 5047
refl 9770
law 9773
subst 9772 5071 7669 8991 9774
spec 9729 112 9730
subst 9769 9770 8764 9775 9776
subst 9769 8764 8285 8799 9777
refl 9765
law 9779
subst 9768 9764 8285 9778 9780
spec 9739 112 9740
subst 9763 9765 8286 9781 9782
refl 9759
law 9784
subst 9762 9758 8286 9783 9785
spec 9748 112 9749
subst 9757 9759 8287 9786 9787
refl 9676
law 9789
subst 9756 9674 8287 9788 9790
subst 9680 9681 9594 9754 9791
* 9537 128
+ 9677 9746
= 9793 9794
* 112 8525
* 17 9796
* 9797 8
* 9797 5
* 9797 1
+ 9799 9800
= 9798 9801
all 9802
spec 74 9530 2043
spec 9803 112 9804
spec 9795 127 9805
subst 9673 9676 9594 9792 9806
refl 9615
law 9808
subst 9672 9613 9594 9807 9809
subst 9619 9620 9595 9670 9810
* 9538 1
+ 9746 9000
= 9812 9813
+ 9797 5
* 9815 1
+ 9800 59
= 9816 9817
all 9818
spec 80 9530 2043
spec 9819 8963 9820
spec 9814 9534 9821
subst 9593 9615 9595 9811 9822
subst 9593 9595 8419 9612 9823
refl 9590
law 9825
subst 9592 9584 8419 9824 9826
+ 1 9587
= 9588 9828
= 9586 1
* 9382 112
+ 9831 9389
* 6123 127
+ 9833 9391
= 9834 1
+ 8283 9389
+ 8328 9391
= 9837 8362
refl 9836
law 9839
subst 9838 9389 8294 9422 9840
= 9834 9426
= 9833 1
* 1 8866
* 5083 127
* 5 9845
= 9846 59
= 9845 1
subst 9848 8860 8282 8865 8867
refl 9844
law 9850
subst 9847 8866 8282 9849 9851
spec 9419 112 9420
subst 9843 9844 8283 9852 9853
refl 9832
law 9855
subst 9842 9831 8283 9854 9856
subst 9835 9836 9565 9841 9857
* 6123 128
+ 9833 9417
= 9859 9860
* 17 7738
* 9862 8
* 9862 5
* 9862 1
+ 9864 9865
= 9863 9866
all 9867
spec 74 9382 2043
spec 9868 112 9869
spec 9861 127 9870
subst 9830 9832 9565 9858 9871
refl 9585
law 9873
subst 9829 9583 9565 9872 9874
subst 9589 9590 9566 9827 9875
* 9539 1
+ 9417 9812
= 9877 9878
+ 9862 5
* 9880 1
+ 9865 59
= 9881 9882
all 9883
spec 80 9382 2043
spec 9884 9531 9885
spec 9879 9534 9886
subst 9564 9585 9566 9876 9887
subst 9564 9566 8342 9582 9888
refl 9561
law 9890
subst 9563 9555 8342 9889 9891
+ 1 9558
= 9559 9893
= 9557 1
+ 8970 9388
+ 8973 5129
= 9897 1
+ 8280 9388
+ 8326 5129
= 9900 8355
refl 9899
law 9902
subst 9901 9388 8291 9428 9903
+ 1 5129
= 9897 9905
refl 9896
law 9907
subst 9906 8970 8280 9015 9908
subst 9898 9899 9544 9904 9909
* 5064 128
+ 8973 9011
= 9911 9912
* 5066 8
* 5066 5
+ 9915 5130
= 9914 9916
all 9917
spec 74 64 2043
spec 9918 112 9919
spec 9913 127 9920
subst 9895 9896 9544 9910 9921
refl 9556
law 9923
subst 9894 9554 9544 9922 9924
subst 9560 9561 9545 9892 9925
* 9540 1
+ 9011 9877
= 9927 9928
spec 9027 9532 9028
spec 9929 9534 9930
subst 9543 9556 9545 9926 9931
subst 9543 9545 8307 9553 9932
* 9533 892
* 9540 1686
= 9935 9927
+ 1 435
= 2051 9937
spec 15 127 2043
spec 9938 112 9939
refl 9934
law 9941
subst 9936 892 9534 9940 9942
* 1 1686
= 7602 9944
= 7601 1
* 9034 9441
* 9036 9034
= 9948 1
+ 9383 9531
+ 9385 1
+ 6123 1
+ 5064 9952
= 9951 9953
+ 9023 1
+ 5066 8
= 9955 9956
all 9957
spec 23 64 2043
spec 9958 9382 9959
spec 9954 9531 9960
* 6147 9441
+ 9442 9962
* 6149 9034
+ 9443 9964
= 9965 1
+ 9383 9962
+ 9385 9964
= 9968 9951
= 9964 1
+ 8963 9530
+ 8966 1
+ 1 8966
= 9972 9973
spec 15 8963 2043
spec 9974 9530 9975
* 6147 8821
+ 8823 9977
* 6149 6147
+ 9040 9979
= 9980 1
+ 8963 9977
+ 8966 9979
= 9983 9972
= 9979 1
* 5 9237
* 5 8315
* 17 9987
= 9988 1
* 64 8284
spec 9013 8284 9014
* 59 8284
* 69 8315
* 1 8315
= 9993 9994
refl 9992
law 9996
subst 9995 59 64 9059 9997
= 1 9993
spec 84 8284 9064
subst 9999 9992 9986 10000 9997
subst 9989 9992 9990 9998 10001
subst 9989 9990 9530 9991 10002
* 583 8821
* 5 10004
* 590 6147
* 17 10006
= 10007 70
= 10006 1
* 1 9195
* 5 9197
= 10011 59
refl 10010
law 10013
subst 10012 9195 8284 9200 10014
* 5074 435
spec 9254 435 9255
* 5047 435
* 5108 583
= 10019 5074
refl 10018
law 10021
subst 10020 5047 5074 9071 10022
= 1 10019
spec 5111 435 9265
subst 10024 10018 10004 10025 10022
subst 10009 10018 10016 10023 10026
subst 10009 10016 10010 10017 10027
subst 10009 10010 9237 10015 10028
refl 10005
law 10030
subst 10008 10004 9237 10029 10031
spec 6152 8821 6153
subst 9985 10005 9986 10032 10033
subst 9985 9986 9530 10003 10034
refl 9982
law 10036
subst 9984 9977 9530 10035 10037
+ 1 9979
= 9980 10039
refl 9978
law 10041
subst 10040 8823 8963 9077 10042
subst 9981 9982 9971 10038 10043
* 6149 8
+ 9040 6150
= 10045 10046
* 9656 8
* 9656 5
* 9656 1
+ 10049 10050
= 10048 10051
all 10052
spec 74 6147 2043
spec 10053 1 10054
spec 10047 8821 10055
subst 9970 9978 9971 10044 10056
subst 9970 9971 9531 9976 10057
refl 9967
law 10059
subst 9969 9962 9531 10058 10060
+ 1 9964
= 9965 10062
refl 9963
law 10064
subst 10063 9442 9383 9481 10065
subst 9966 9967 9950 10061 10066
spec 9089 9441 9095
subst 9949 9963 9950 10067 10068
subst 9949 9950 9533 9961 10069
* 9034 6460
* 9036 973
= 10072 9087
refl 10071
law 10074
subst 10073 6460 9441 9506 10075
* 1 973
= 7601 10077
refl 6461
law 10079
subst 10078 973 9034 9125 10080
subst 9946 10071 9947 10076 10081
subst 9946 9947 9533 10070 10082
refl 6462
law 10084
subst 9945 6461 9533 10083 10085
subst 7603 9934 9535 9943 10086
subst 7603 9535 8307 9933 10087
subst 7603 8307 7610 9528 10088
subst 7603 7610 6463 8278 10089
mp 6464 7600 10090
mp 6459 2043 10091
intro 10092
gen 10093
mp 4941 4942 10094
intro 10095
dne 10096
mp 6427 2043 10097
intro 10098
gen 10099
mp 4941 4942 10100
intro 10101
dne 10102
mp 6393 2043 10103
intro 10104
gen 10105
mp 4941 4942 10106
intro 10107
dne 10108
intro 10109
intro 10110
intro 10111
gen 10112
gen 10113
gen 10114
gen 10115
gen 10116
mp 1724 6368 10117
intro 10118
mp 1211 2043 2043
intro 10120
intro 10121
mp 1213 2043 10122
intro 10123
dne 10124
spec 1106 112 2043
mp 1034 10126 2043
intro 10127
mp 1108 10125 10128
= 5056 112
= 5057 127
* 127 112
* 10132 590
= 10133 435
* 9404 761
= 10135 583
* 9195 794
= 10137 1
= 1 590
= 3986 1122
imp 10140 89
all 10141
imp 10142 89
+ 1127 794
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 1118 10152
imp 10153 89
imp 10154 89
imp 247 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
= 5234 3190
imp 10164 89
all 10165
imp 10166 89
+ 3195 894
= 17 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 3188 10176
imp 10177 89
imp 10178 89
imp 247 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
= 736 3190
imp 10188 89
all 10189
imp 10190 89
+ 3195 112
= 17 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 10191 10197
imp 10198 89
imp 10199 89
imp 3188 10200
imp 10201 89
imp 10202 89
imp 247 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
= 590 1
imp 10211 10212
imp 10187 10213
= 736 4006
imp 10215 89
all 10216
imp 10217 89
+ 4011 112
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
imp 4004 10227
imp 10228 89
imp 10229 89
imp 247 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 104
imp 5306 10239
all 10240
spec 1441 894 2043
spec 10241 583 10242
spec 10214 17 10243
mp 10163 10244 2043
mp 1147 10245 2043
refl 583
law 10247
subst 10139 583 17 10246 10248
* 8821 794
= 10250 112
= 1 583
= 3170 1159
imp 10253 89
all 10254
imp 10255 89
+ 1164 761
= 17 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10256 10262
imp 10263 89
imp 10264 89
imp 1155 10265
imp 10266 89
imp 10267 89
imp 247 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
= 736 1122
imp 10277 89
all 10278
imp 10279 89
+ 1127 112
= 17 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10280 10286
imp 10287 89
imp 10288 89
imp 1118 10289
imp 10290 89
imp 10291 89
imp 247 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
= 583 1
imp 10300 10301
imp 10163 10302
imp 10211 104
imp 5203 10304
all 10305
spec 1441 794 2043
spec 10306 435 10307
spec 10303 5 10308
mp 10276 10309 2043
mp 1184 10310 2043
refl 435
law 10312
subst 10252 435 5 10311 10313
* 70 794
= 10315 112
= 1 435
= 1097 1513
imp 10318 89
all 10319
imp 10320 89
+ 1518 590
= 17 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 10321 10327
imp 10328 89
imp 10329 89
imp 1510 10330
imp 10331 89
imp 10332 89
imp 247 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
= 3170 1478
imp 10342 89
all 10343
imp 10344 89
+ 1483 761
= 17 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10345 10351
imp 10352 89
imp 10353 89
imp 1475 10354
imp 10355 89
imp 10356 89
imp 247 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
= 435 1
imp 7504 10366
imp 10365 10367
= 736 1159
imp 10369 89
all 10370
imp 10371 89
+ 1164 112
= 17 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 10380 89
imp 1155 10381
imp 10382 89
imp 10383 89
imp 247 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 104
imp 1184 10393
all 10394
spec 1441 590 2043
spec 10395 127 10396
spec 10368 1 10397
mp 10341 10398 2043
imp 582 286
all 10400
all 10401
* 369 5
s 10403
= 633 10404
imp 10405 89
all 10406
imp 10407 89
* 1 10404
+ 10409 127
= 17 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10408 10415
imp 10416 89
imp 10417 89
imp 10402 10418
imp 10419 89
imp 10420 89
imp 247 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
+ 794 590
= 1109 10430
+ 1 127
+ 1 761
= 10432 10433
= 127 761
imp 10434 10435
= 9937 13
= 435 5
imp 10437 10438
all 10439
spec 46 112 2043
spec 10440 590 10441
spec 10436 794 10442
+ 894 127
= 10444 1
+ 894 761
= 1 10446
refl 10430
law 10448
subst 10447 10430 894 2043 10449
subst 10445 894 10430 10450 2043
mp 10431 10443 10451
subst 10429 112 590 10452 2043
mp 4989 10399 10453
refl 127
law 10455
subst 10317 127 1 10454 10456
subst 10316 1 127 10457 2043
subst 10251 5 435 10314 10458
subst 10138 17 583 10249 10459
intro 10460
mp 1186 2043 2043
intro 10462
intro 10463
mp 1188 2043 10464
intro 10465
dne 10466
mp 1186 10461 10467
intro 10468
mp 999 2043 2043
intro 10470
intro 10471
mp 1188 2043 10472
intro 10473
dne 10474
mp 999 10469 10475
intro 10476
mp 1189 2043 2043
intro 10478
intro 10479
mp 1191 2043 10480
intro 10481
dne 10482
mp 1189 10477 10483
intro 10484
mp 1184 2043 2043
intro 10486
intro 10487
mp 1191 2043 10488
intro 10489
dne 10490
mp 1184 10485 10491
intro 10492
mp 1192 2043 2043
intro 10494
intro 10495
mp 1194 2043 10496
intro 10497
dne 10498
mp 1192 10493 10499
intro 10500
mp 1147 2043 2043
intro 10502
intro 10503
mp 1194 2043 10504
intro 10505
dne 10506
mp 1147 10501 10507
intro 10508
mp 1195 2043 2043
intro 10510
intro 10511
mp 1197 2043 10512
intro 10513
dne 10514
mp 1195 10509 10515
intro 10516
mp 1110 2043 2043
intro 10518
intro 10519
mp 1197 2043 10520
intro 10521
dne 10522
mp 1110 10517 10523
intro 10524
mp 1198 10525 2043
mp 10136 2043 10526
intro 10527
gen 10528
mp 1200 2043 10529
intro 10530
dne 10531
mp 10134 2043 10532
intro 10533
gen 10534
mp 1203 2043 10535
intro 10536
dne 10537
mp 10131 2043 10538
intro 10539
gen 10540
mp 1206 2043 10541
intro 10542
dne 10543
mp 10130 2043 10544
intro 10545
gen 10546
mp 1209 10129 10547
intro 10548
dne 10549
intro 10550
intro 10551
intro 10552
intro 10553
intro 10554
gen 10555
gen 10556
gen 10557
gen 10558
gen 10559
gen 10560
gen 10561
mp 1454 10119 10562
intro 10563
= 633 6277
imp 10565 89
all 10566
imp 10567 89
+ 6282 127
= 17 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
imp 10568 10574
imp 10575 89
imp 10576 89
imp 6275 10577
imp 10578 89
imp 10579 89
imp 247 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 6302 104
imp 10588 10589
all 10590
all 10591
imp 1441 10592
all 10593
imp 1341 104
imp 1282 10595
all 10596
all 10597
ind 1441
spec 1343 5 2043
mp 1282 10600 2043
subst 4308 51 1 6263 10601
intro 10602
intro 10603
gen 10604
gen 10605
mp 10598 10599 10606
= 17 374
imp 10608 89
imp 999 10609
imp 10610 89
imp 10611 89
all 10612
= 169 903
imp 10614 89
all 10615
imp 10616 89
imp 10617 286
all 10618
all 10619
* 2712 5
s 10621
= 736 10622
imp 10623 89
all 10624
imp 10625 89
* 1 10622
+ 10627 112
= 17 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10626 10633
imp 10634 89
imp 10635 89
imp 10620 10636
imp 10637 89
imp 10638 89
imp 247 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
= 5 642
imp 10648 89
imp 5018 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10647 10654
spec 1412 17 2043
spec 10655 5 10656
mp 10588 10657 2043
= 17 642
imp 10659 89
imp 5018 10660
imp 10661 89
imp 10662 89
all 10663
= 633 10622
imp 10665 89
all 10666
imp 10667 89
+ 10627 127
= 17 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10668 10674
imp 10675 89
imp 10676 89
imp 10620 10677
imp 10678 89
imp 10679 89
imp 247 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
= 169 1043
imp 10689 89
all 10690
imp 10691 89
imp 10692 286
all 10693
all 10694
* 3095 5
s 10696
= 736 10697
imp 10698 89
all 10699
imp 10700 89
* 1 10697
+ 10702 112
= 17 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10701 10708
imp 10709 89
imp 10710 89
imp 10695 10711
imp 10712 89
imp 10713 89
imp 247 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
= 5 6460
imp 10723 89
imp 4939 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10722 10729
spec 1412 112 2043
spec 10730 5 10731
mp 10688 10732 2043
= 7620 1
mp 10659 2043 2043
intro 10735
intro 10736
mp 10661 2043 10737
intro 10738
dne 10739
subst 3512 17 642 10740 3514
= 7620 6460
imp 4939 4308
imp 930 10743
imp 5522 104
imp 1820 10745
all 10746
spec 10747 5 2043
spec 10744 1 10748
= 112 639
imp 10750 89
imp 965 10751
mp 965 2043 2043
intro 10753
intro 10754
mp 10752 2043 10755
intro 10756
dne 10757
mp 965 10749 10758
mp 5018 2043 2043
intro 10760
intro 10761
mp 10661 2043 10762
intro 10763
dne 10764
mp 5018 10759 10765
refl 639
law 10767
subst 10742 5 1 10766 10768
subst 10734 642 17 10741 10769
mp 10750 2043 2043
intro 10771
intro 10772
mp 10752 2043 10773
intro 10774
dne 10775
subst 5055 639 17 10770 10776
mp 3484 2043 10777
intro 10778
gen 10779
mp 10664 10733 10780
intro 10781
dne 10782
mp 37 2043 10783
intro 10784
gen 10785
mp 10613 10658 10786
intro 10787
dne 10788
intro 10789
intro 10790
gen 10791
gen 10792
intro 10793
gen 10794
mp 10594 10607 10795
mp 1442 10564 10796
intro 10797
imp 10613 89
= 112 642
imp 10800 89
imp 5018 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
s 7620
= 7 10807
imp 10808 89
all 10809
imp 10810 89
* 1 10807
+ 10812 5
= 112 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10811 10818
imp 10819 89
imp 10820 89
all 10821
= 435 259
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 257 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
all 10832
spec 406 5 2043
spec 10833 1 10834
spec 404 112 10835
= 127 6460
imp 10837 89
imp 4939 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
spec 10841 1 2043
= 127 240
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 238 10849
imp 10850 89
= 583 259
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 257 10856
imp 10857 89
= 583 278
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 276 10863
imp 10864 89
imp 10858 10865
imp 969 10866
all 10867
all 10868
= 169 974
imp 10870 89
all 10871
imp 10872 89
+ 979 17
= 127 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10873 10879
imp 10880 89
imp 10881 89
imp 10869 10882
imp 10883 89
imp 10884 89
imp 10851 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
spec 5016 17 2043
s 7645
= 232 10892
imp 10893 89
all 10894
imp 10895 89
* 1 10892
+ 10897 51
= 112 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10896 10903
imp 10904 89
* 270 127
s 10906
= 269 10907
imp 10908 89
all 10909
imp 10910 89
* 1 10907
+ 10912 267
= 435 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10911 10918
imp 10919 89
imp 818 10920
imp 1372 10921
all 10922
all 10923
imp 10924 10821
imp 10925 89
imp 10926 89
imp 10905 10927
imp 10928 89
spec 10888 5 2043
mp 10905 2043 2043
= 7 455
imp 10932 89
all 10933
imp 10934 89
* 1 455
+ 10936 5
= 583 10937
imp 10938 89
all 10939
imp 10940 89
imp 10941 89
imp 10935 10942
imp 10943 89
+ 10404 1
* 2334 435
s 10946
= 10945 10947
imp 10948 89
all 10949
imp 10950 89
* 1 10947
+ 10952 10403
= 583 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10951 10958
imp 10959 89
imp 10944 10960
imp 3278 10961
* 270 583
s 10963
= 269 10964
imp 10965 89
all 10966
imp 10967 89
* 1 10964
+ 10969 267
= 590 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10968 10975
imp 10976 89
imp 599 10977
imp 10692 10978
all 10979
spec 10980 5 2043
spec 10962 1 10981
= 3832 938
imp 10983 89
all 10984
imp 10985 89
= 5173 5
imp 10987 89
all 10988
imp 10989 89
= 736 5
imp 10991 89
all 10992
imp 10993 89
imp 10990 10994
imp 3245 10995
imp 108 3493
imp 2579 10997
all 10998
spec 125 6 2043
spec 10999 583 11000
spec 10996 844 11001
mp 1372 11002 2043
spec 102 583 2043
mp 10986 11003 11004
mp 6272 10982 11005
mp 818 11006 2043
intro 11007
intro 11008
gen 11009
gen 11010
mp 10924 2043 11011
mp 10820 11012 2043
intro 11013
mp 10926 10931 11014
intro 11015
mp 10929 10930 11016
intro 11017
mp 10890 10891 11018
intro 11019
mp 5018 2043 11020
+ 1377 1
* 1643 17
s 11023
= 11022 11024
imp 11025 89
all 11026
imp 11027 89
* 1 11024
+ 11029 1376
= 112 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11028 11035
imp 11036 89
= 633 11024
imp 11038 89
all 11039
imp 11040 89
+ 11029 127
= 112 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
* 2712 112
s 11050
= 902 11051
imp 11052 89
all 11053
imp 11054 89
* 1 11051
+ 11056 435
= 127 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 11055 11062
imp 11063 89
= 7 11051
imp 11065 89
all 11066
imp 11067 89
+ 11056 5
= 127 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11068 11074
imp 11075 89
imp 11076 5055
imp 11064 11077
* 3095 127
s 11079
= 169 11080
imp 11081 89
all 11082
imp 11083 89
* 1 11080
+ 11085 17
= 435 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11084 11091
imp 11092 89
= 7 11080
imp 11094 89
all 11095
imp 11096 89
+ 11085 5
= 435 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11097 11103
imp 11104 89
imp 11105 104
imp 11093 11106
all 11107
= 169 455
imp 11109 89
all 11110
imp 11111 89
+ 10936 17
= 583 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11112 11118
imp 11119 89
imp 10944 104
imp 11120 11121
all 11122
all 11123
= 590 533
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 531 11129
imp 11130 89
= 590 688
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 687 11136
imp 11137 89
imp 11138 104
imp 11131 11139
all 11140
all 11141
all 11142
spec 701 17 2043
spec 11143 5 11144
spec 11124 632 11145
spec 11108 112 11146
spec 11078 642 11147
mp 11049 11148 2043
= 902 634
imp 11150 89
all 11151
imp 11152 89
= 2045 844
imp 11154 89
all 11155
imp 11156 89
s 7623
= 7 11158
imp 11159 89
all 11160
imp 11161 89
* 1 11158
+ 11163 5
= 127 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11162 11169
imp 11170 89
+ 974 1
= 11172 11051
imp 11173 89
all 11174
imp 11175 89
+ 11056 973
= 127 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11176 11182
imp 11183 89
imp 11171 11184
imp 11157 11185
imp 6272 10921
all 11187
spec 11188 127 2043
spec 11186 1 11189
spec 92 632 2043
mp 11153 11190 11191
mp 10820 11192 2043
mp 11037 11149 11193
mp 10800 11021 11194
intro 11195
mp 10803 10844 11196
intro 11197
mp 10843 2043 11198
intro 11199
gen 11200
mp 10822 10836 11201
intro 11202
dne 11203
intro 11204
mp 1356 2043 2043
intro 11206
intro 11207
mp 1358 2043 11208
intro 11209
dne 11210
mp 1356 11205 11211
intro 11212
mp 851 2043 2043
intro 11214
intro 11215
mp 1358 2043 11216
intro 11217
dne 11218
mp 851 11213 11219
intro 11220
mp 1359 2043 2043
intro 11222
intro 11223
mp 1361 2043 11224
intro 11225
dne 11226
mp 1359 11221 11227
intro 11228
mp 247 2043 2043
intro 11230
intro 11231
mp 1361 2043 11232
intro 11233
dne 11234
mp 247 11229 11235
intro 11236
mp 1362 11237 2043
mp 10806 2043 11238
intro 11239
gen 11240
mp 1364 2043 11241
intro 11242
dne 11243
mp 10799 2043 11244
intro 11245
gen 11246
mp 1367 2043 11247
intro 11248
dne 11249
intro 11250
gen 11251
gen 11252
mp 1413 10798 11253
intro 11254
= 5 51
= 17 51
= 633 10892
imp 11258 89
all 11259
imp 11260 89
+ 10897 127
= 112 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
= 7 10892
imp 11270 89
all 11271
imp 11272 89
+ 10897 5
= 112 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11273 11279
imp 11280 89
imp 11281 3488
imp 11269 11282
s 7648
= 169 11284
imp 11285 89
all 11286
imp 11287 89
* 1 11284
+ 11289 17
= 127 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11288 11295
imp 11296 89
= 7 11284
imp 11298 89
all 11299
imp 11300 89
+ 11289 5
= 127 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11301 11307
imp 11308 89
imp 11309 104
imp 11297 11310
all 11311
= 583 533
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 531 11317
imp 11318 89
= 583 688
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 687 11324
imp 11325 89
imp 11326 104
imp 11319 11327
all 11328
all 11329
all 11330
spec 701 5 2043
spec 11331 1 11332
spec 699 0 11333
spec 11312 17 11334
spec 11283 51 11335
mp 1329 11336 2043
mp 247 11337 2043
intro 11338
mp 1329 2043 2043
intro 11340
intro 11341
mp 1331 2043 11342
intro 11343
dne 11344
mp 1329 11339 11345
intro 11346
mp 289 2043 2043
intro 11348
intro 11349
mp 1331 2043 11350
intro 11351
dne 11352
mp 289 11347 11353
intro 11354
mp 1332 2043 2043
intro 11356
intro 11357
mp 1334 2043 11358
intro 11359
dne 11360
mp 1332 11355 11361
intro 11362
mp 1334 2043 11232
intro 11364
dne 11365
mp 247 11363 11366
intro 11367
mp 1335 11368 2043
mp 11257 2043 11369
intro 11370
gen 11371
mp 1337 2043 11372
intro 11373
dne 11374
mp 11256 2043 11375
intro 11376
gen 11377
mp 1340 2043 11378
intro 11379
dne 11380
intro 11381
gen 11382
mp 1344 11255 11383
intro 11384
imp 204 89
spec 630 1 2043
spec 629 5 11387
mp 11386 11388 2043
mp 186 2043 11389
intro 11390
dne 11391
intro 11392
gen 11393
gen 11394
mp 1317 11385 11395
intro 11396
imp 251 1231
= 2 17
imp 11399 89
all 11400
imp 11401 89
= 1233 435
imp 930 1291
imp 11404 89
imp 11405 89
imp 11403 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11402 11420
imp 11421 89
imp 11398 11422
imp 11423 89
* 55 51
= 11425 1
+ 0 5
= 11427 5
+ 0 17
= 11429 17
= 11425 5
= 736 0
imp 11432 89
all 11433
imp 11434 89
imp 11435 1231
= 2 112
imp 11437 89
all 11438
imp 11439 89
= 1233 583
imp 1070 1291
imp 11442 89
imp 11443 89
imp 11441 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11440 11458
imp 11459 89
imp 11436 11460
imp 11461 89
imp 11431 11462
imp 1402 11463
imp 301 11464
imp 1437 11465
imp 11430 11466
= 1233 112
= 633 0
imp 11469 89
all 11470
imp 11471 89
imp 11472 1231
= 2 127
imp 11474 89
all 11475
imp 11476 89
= 1233 590
imp 1796 1291
imp 11479 89
imp 11480 89
imp 11478 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11477 11495
imp 11496 89
imp 11473 11497
imp 11498 89
imp 1284 11499
imp 999 11500
imp 1282 11501
imp 2260 11502
imp 11468 11503
all 11504
+ 0 127
= 11506 127
= 902 0
imp 11508 89
all 11509
imp 11510 89
imp 11511 1231
= 2 435
imp 11513 89
all 11514
imp 11515 89
= 1233 761
imp 1503 1291
imp 11518 89
imp 11519 89
imp 11517 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11516 11534
imp 11535 89
imp 11512 11536
imp 11537 89
imp 1284 11538
imp 5018 11539
imp 1282 11540
imp 1258 11541
imp 11507 11542
all 11543
all 11544
= 2045 0
imp 11546 89
all 11547
imp 11548 89
imp 11549 1231
= 2 583
imp 11551 89
all 11552
imp 11553 89
= 1233 794
imp 2081 1291
imp 11556 89
imp 11557 89
imp 11555 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11554 11572
imp 11573 89
imp 11550 11574
imp 11575 89
imp 1284 11576
imp 999 11577
imp 1282 11578
imp 930 11579
imp 11403 11580
all 11581
all 11582
all 11583
= 1097 0
imp 11585 89
all 11586
imp 11587 89
imp 11588 1102
= 2 590
imp 11590 89
all 11591
imp 11592 89
= 1233 894
imp 1282 1190
imp 11595 89
imp 11596 89
imp 1147 11597
imp 11598 89
imp 11599 89
imp 11594 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11593 11614
imp 11615 89
imp 11589 11616
imp 11617 89
imp 1096 11618
imp 999 11619
imp 1282 11620
imp 1070 11621
imp 11441 11622
all 11623
all 11624
all 11625
all 11626
spec 4883 0 4884
spec 11627 51 11628
spec 11584 5 11629
spec 11545 1 11630
spec 11505 51 11631
spec 11467 1 11632
spec 3 5 2043
mp 11428 11633 11634
mp 843 11635 2043
mp 301 11636 2043
mp 843 11637 2043
* 233 51
= 11639 1
= 11639 52
refl 11425
law 11642
subst 11641 55 1 9495 11643
subst 11640 52 1 4900 11644
mp 11426 11638 11645
mp 11424 2043 11646
intro 11647
gen 11648
mp 887 2044 11649
intro 11650
dne 11651
gen 11652
mp 1313 11397 11653
intro 11654
spec 181 583 2043
= 3832 5
imp 11657 89
all 11658
imp 11659 89
= 3170 5
imp 11661 89
all 11662
imp 11663 89
imp 11660 11664
imp 3830 11665
= 3986 17
imp 11667 89
all 11668
imp 11669 89
= 3986 5
imp 11671 89
all 11672
imp 11673 89
imp 108 11674
imp 11670 11675
all 11676
spec 125 844 2043
spec 11677 435 11678
spec 11666 583 11679
mp 1101 11680 2043
mp 1108 11681 10128
mp 4803 11656 11682
intro 11683
dne 11684
intro 11685
mp 1103 2043 11686
+ 761 583
= 11688 794
imp 5522 3597
imp 11690 89
imp 11691 89
imp 2105 11692
imp 11693 89
imp 11694 89
imp 2081 11695
imp 11696 89
imp 11697 89
imp 11689 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
spec 1208 112 2043
+ 590 435
= 11711 761
= 1097 1478
imp 11713 89
all 11714
imp 11715 89
+ 1483 590
= 17 11717
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 11716 11722
imp 11723 89
imp 11724 89
imp 1475 11725
imp 11726 89
imp 11727 89
imp 247 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 7902 89
imp 4939 11737
imp 11738 89
imp 11739 89
imp 1538 11740
imp 11741 89
imp 11742 89
imp 11736 11743
imp 11744 89
imp 11745 89
imp 11712 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
spec 11707 17 2043
= 2969 590
= 2045 1513
imp 11757 89
all 11758
imp 11759 89
+ 1518 583
= 17 11761
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 11760 11766
imp 11767 89
imp 11768 89
imp 1510 11769
imp 11770 89
imp 11771 89
imp 247 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 7894 89
imp 5018 11781
imp 11782 89
imp 11783 89
imp 1070 11784
imp 11785 89
imp 11786 89
imp 11780 11787
imp 11788 89
imp 11789 89
imp 11756 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
spec 11752 5 2043
spec 11793 1 2043
mp 1034 2043 2043
mp 1070 2043 2043
mp 1094 2043 2043
mp 1096 10470 2043
intro 11801
mp 1617 11800 11802
intro 11803
mp 1734 11799 11804
intro 11805
mp 1737 11798 11806
intro 11807
mp 1740 11797 11808
intro 11809
mp 11795 11796 11810
intro 11811
mp 11754 11755 11812
intro 11813
mp 11709 11710 11814
intro 11815
intro 11816
mp 1211 11687 11817
intro 11818
intro 11819
intro 11820
intro 11821
intro 11822
intro 11823
gen 11824
gen 11825
gen 11826
gen 11827
gen 11828
gen 11829
gen 11830
mp 1226 11655 11831
intro 11832
intro 2492
mp 891 2043 11834
spec 181 5 2043
imp 108 10994
imp 1731 11837
spec 10999 1 11000
spec 11838 5 11839
mp 186 11840 2043
mp 204 11841 2043
mp 4624 11836 11842
intro 11843
dne 11844
intro 11845
mp 1026 11835 11846
intro 11847
intro 11848
gen 11849
gen 11850
mp 1032 11833 11851
intro 11852
imp 1368 89
all 11854
imp 11855 89
imp 888 11856
all 11857
imp 1341 89
all 11859
imp 11860 89
ind 888
spec 11859 51 2043
mp 301 11863 2043
intro 11864
mp 11861 11862 11865
imp 6302 89
all 11867
imp 11868 89
spec 11867 58 2043
* 634 112
s 11871
+ 11872 1
= 11873 6277
imp 11874 89
all 11875
imp 11876 89
+ 6282 11871
= 17 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 11885 89
imp 6275 11886
imp 11887 89
imp 11888 89
imp 247 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 1402 11897
spec 884 5 2043
spec 11898 1 11899
mp 843 11900 2043
mp 882 11870 11901
intro 11902
mp 11869 2043 11903
intro 11904
gen 11905
mp 887 2043 11906
intro 11907
dne 11908
intro 11909
gen 11910
mp 11858 11866 11911
mp 889 11853 11912
intro 11913
* 634 127
s 11915
+ 11916 1
= 11917 6277
imp 11918 89
all 11919
imp 11920 89
+ 6282 11915
= 17 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
imp 11929 89
imp 6275 11930
imp 11931 89
imp 11932 89
imp 247 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
* 844 435
s 11942
+ 11943 1
= 11944 10622
imp 11945 89
all 11946
imp 11947 89
+ 10627 11942
= 17 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11948 11954
imp 11955 89
imp 11956 89
imp 10620 11957
imp 11958 89
imp 11959 89
imp 247 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
= 7 452
imp 11969 89
all 11970
imp 11971 89
* 1 452
+ 11973 5
= 583 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11972 11979
imp 11980 89
imp 11981 266
imp 10617 11982
all 11983
all 11984
imp 11985 89
imp 11956 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 599 266
imp 10692 11994
all 11995
all 11996
imp 11997 89
imp 10710 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
* 369 17
= 794 763
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 760 12012
imp 12013 89
imp 12014 266
imp 754 12015
all 12016
all 12017
imp 12018 89
imp 750 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
all 12027
all 12028
spec 786 5 2043
spec 12029 1 12030
spec 784 369 12031
spec 12006 12007 12032
* 938 583
s 12034
+ 12035 1
= 12036 10697
imp 12037 89
all 12038
imp 12039 89
+ 10702 12034
= 17 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12040 12046
imp 12047 89
imp 12048 89
imp 10695 12049
imp 12050 89
imp 12051 89
imp 247 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
* 903 590
s 12061
+ 12062 1
= 12063 3389
imp 12064 89
all 12065
imp 12066 89
+ 3394 12061
= 17 12068
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
imp 12067 12073
imp 12074 89
imp 12075 89
imp 3387 12076
imp 12077 89
imp 12078 89
imp 247 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
= 112 240
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 238 12092
imp 12093 89
= 435 278
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 276 12099
imp 12100 89
imp 10829 12101
imp 10692 12102
all 12103
all 12104
= 112 12041
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12040 12110
imp 12111 89
imp 12112 89
imp 12105 12113
imp 12114 89
imp 12115 89
imp 12094 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
spec 12085 5 2043
spec 12119 1 2043
= 232 11284
imp 12124 89
all 12125
imp 12126 89
+ 11289 51
= 127 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12127 12133
imp 12134 89
= 302 844
imp 12136 89
all 12137
imp 12138 89
= 302 938
imp 12140 89
all 12141
imp 12142 89
* 51 127
s 12144
= 7 12145
imp 12146 89
all 12147
imp 12148 89
* 1 12145
+ 12150 5
= 435 12151
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 12149 12156
imp 12157 89
imp 12158 11281
imp 12143 12159
spec 11984 0 2043
spec 12160 51 12161
spec 306 435 2043
mp 12139 12162 12163
mp 12135 12164 2043
mp 247 2043 12165
= 5 590
imp 12167 89
* 270 435
s 12169
= 269 12170
imp 12171 89
all 12172
imp 12173 89
* 1 12170
+ 12175 267
= 583 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 12174 12181
imp 12182 89
= 3370 903
imp 12184 89
all 12185
imp 12186 89
= 2335 1043
imp 12188 89
all 12189
imp 12190 89
* 2334 583
s 12192
= 7 12193
imp 12194 89
all 12195
imp 12196 89
* 1 12193
+ 12198 5
= 590 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12197 12204
imp 12205 89
* 2334 127
s 12207
= 7 12208
imp 12209 89
all 12210
imp 12211 89
* 1 12208
+ 12213 5
= 435 12214
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 12212 12219
imp 12220 89
imp 12206 12221
imp 12191 12222
imp 770 11981
imp 3384 12224
all 12225
spec 12226 6 2043
spec 12223 58 12227
= 2335 6
imp 12229 89
all 12230
imp 12231 89
imp 10994 12232
spec 175 6 2043
spec 12233 590 12234
mp 969 12235 2043
mp 12187 12228 12236
= 736 794
imp 12238 89
all 12239
imp 12240 89
* 369 583
s 12242
= 7 12243
imp 12244 89
all 12245
imp 12246 89
* 1 12243
+ 12248 5
= 590 12249
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 12247 12254
imp 12255 89
= 10945 12193
imp 12257 89
all 12258
imp 12259 89
+ 12198 10403
= 590 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12260 12266
imp 12267 89
imp 12256 12268
imp 12241 12269
* 270 590
s 12271
= 269 12272
imp 12273 89
all 12274
imp 12275 89
* 1 12272
+ 12277 267
= 761 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12276 12283
imp 12284 89
imp 770 12285
imp 898 12286
all 12287
spec 12288 5 2043
spec 12270 1 12289
mp 969 12290 2043
all 12226
imp 1917 804
all 12293
all 12294
= 736 1043
imp 12296 89
all 12297
imp 12298 89
imp 695 12256
imp 12299 12300
imp 12295 12301
* 168 794
s 12303
= 7 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 5
= 894 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
imp 12317 770
imp 1583 12318
all 12319
all 12320
imp 11981 770
imp 3384 12322
imp 12321 12323
all 12324
* 168 894
s 12326
= 7 12327
imp 12328 89
all 12329
imp 12330 89
* 1 12327
+ 12332 5
= 1035 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 12331 12338
imp 12339 89
imp 12340 803
imp 582 12341
all 12342
all 12343
imp 599 803
imp 811 12345
imp 12344 12346
all 12347
all 12348
* 168 1035
s 12350
= 7 12351
imp 12352 89
all 12353
imp 12354 89
* 1 12351
+ 12356 5
= 1156 12357
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 12355 12362
imp 12363 89
= 894 592
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 589 12369
imp 12370 89
imp 12364 12371
imp 582 12372
all 12373
all 12374
= 761 714
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 712 12380
imp 12381 89
imp 12382 12317
imp 811 12383
imp 12375 12384
all 12385
all 12386
all 12387
* 168 1156
s 12389
= 7 12390
imp 12391 89
all 12392
imp 12393 89
* 1 12390
+ 12395 5
= 1119 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12394 12401
imp 12402 89
imp 12403 599
imp 582 12404
all 12405
all 12406
imp 818 12340
imp 811 12408
imp 12407 12409
all 12410
all 12411
all 12412
all 12413
= 1148 796
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 793 12419
imp 12420 89
imp 12421 599
imp 582 12422
all 12423
all 12424
= 1156 592
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 589 12430
imp 12431 89
imp 818 12432
imp 811 12433
imp 12425 12434
all 12435
all 12436
all 12437
all 12438
all 12439
spec 827 435 2043
spec 12440 127 12441
spec 12414 112 12442
spec 12388 17 12443
spec 12349 938 12444
spec 12325 5 12445
spec 12302 1 12446
mp 12292 12447 2043
mp 10617 12448 2043
mp 266 12449 2043
mp 11981 12291 12450
mp 12183 12237 12451
intro 12452
= 25 761
imp 12454 89
all 12455
imp 12456 89
imp 4308 89
imp 12458 10994
imp 121 12459
spec 210 5 2043
spec 12460 590 12461
= 736 6
imp 12463 89
all 12464
imp 12465 89
imp 12466 121
spec 338 5 2043
spec 12467 590 12468
mp 10617 12469 2043
mp 12457 12462 12470
mp 12168 12471 2043
mp 969 12453 12472
mp 285 2043 12473
intro 12474
* 6 17
s 12476
+ 12477 1
s 6
* 12479 127
s 12480
= 12478 12481
imp 12482 89
all 12483
imp 12484 89
* 1 12481
+ 12486 12476
= 435 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
imp 12485 12492
imp 12493 89
subst 4198 5 590 2043 4460
+ 1045 1
* 1921 127
s 12497
= 12496 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 1044
= 435 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
= 7 6466
imp 12512 89
all 12513
imp 12514 89
* 1 6466
+ 12516 5
= 127 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12515 12522
imp 12523 89
= 1097 6466
imp 12525 89
all 12526
imp 12527 89
+ 12516 590
= 127 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12528 12534
imp 12535 89
= 3170 6493
imp 12537 89
all 12538
imp 12539 89
* 1 6493
+ 12541 761
= 435 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 12540 12547
imp 12548 89
= 7 6493
imp 12550 89
all 12551
imp 12552 89
+ 12541 5
= 435 12554
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 12553 12559
imp 12560 89
imp 12561 10212
imp 12549 12562
= 169 6520
imp 12564 89
all 12565
imp 12566 89
* 1 6520
+ 12568 17
= 583 12569
imp 12570 89
all 12571
imp 12572 89
imp 12573 89
imp 12567 12574
imp 12575 89
= 7 6520
imp 12577 89
all 12578
imp 12579 89
+ 12568 5
= 583 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12580 12586
imp 12587 89
imp 12588 104
imp 12576 12589
all 12590
= 169 12243
imp 12592 89
all 12593
imp 12594 89
+ 12248 17
= 590 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12595 12601
imp 12602 89
imp 12256 104
imp 12603 12604
all 12605
all 12606
= 761 533
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 531 12612
imp 12613 89
= 761 688
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 687 12619
imp 12620 89
imp 12621 104
imp 12614 12622
all 12623
all 12624
all 12625
spec 701 112 2043
spec 12626 17 12627
spec 12607 590 12628
spec 12591 583 12629
spec 12563 1 12630
* 903 435
s 12632
= 1097 12633
imp 12634 89
all 12635
imp 12636 89
* 1 12633
+ 12638 590
= 583 12639
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 12637 12644
imp 12645 89
= 3170 903
imp 12647 89
all 12648
imp 12649 89
= 3986 1043
imp 12651 89
all 12652
imp 12653 89
* 1043 583
s 12655
= 7 12656
imp 12657 89
all 12658
imp 12659 89
* 1 12656
+ 12661 5
= 590 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12660 12667
imp 12668 89
imp 12669 12561
imp 12654 12670
spec 12226 590 2043
spec 12671 583 12672
spec 92 938 2043
mp 12650 12673 12674
mp 12646 12675 2043
mp 12536 12631 12676
= 169 496
imp 12678 89
all 12679
imp 12680 89
* 1 496
+ 12682 17
= 435 12683
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12681 12688
imp 12689 89
subst 12690 5 590 2043 2043
mp 12524 12677 12691
subst 12511 583 1 12692 2043
subst 12494 590 5 12495 12693
mp 285 2043 12694
intro 12695
mp 12168 12475 12696
intro 12697
dne 12698
intro 12699
intro 12700
gen 12701
gen 12702
mp 10620 2043 12703
mp 11956 12704 2043
intro 12705
mp 11959 12166 12706
intro 12707
mp 11962 12123 12708
intro 12709
mp 12121 12122 12710
intro 12711
intro 12712
mp 11985 2043 2043
intro 12714
intro 12715
mp 11987 2043 12716
intro 12717
dne 12718
mp 11985 12713 12719
intro 12720
mp 11956 2043 2043
intro 12722
intro 12723
mp 11987 2043 12724
intro 12725
dne 12726
mp 11956 12721 12727
intro 12728
mp 11988 12729 2043
mp 12087 2043 12730
intro 12731
gen 12732
mp 11990 2043 12733
intro 12734
dne 12735
mp 12060 2043 12736
intro 12737
gen 12738
mp 11993 12033 12739
intro 12740
dne 12741
intro 12742
mp 750 2043 2043
intro 12744
intro 12745
mp 833 2043 12746
intro 12747
dne 12748
mp 750 12743 12749
intro 12750
mp 831 2043 2043
intro 12752
intro 12753
mp 833 2043 12754
intro 12755
dne 12756
mp 831 12751 12757
intro 12758
mp 834 2043 2043
intro 12760
intro 12761
mp 836 2043 12762
intro 12763
dne 12764
mp 834 12759 12765
intro 12766
mp 836 2043 11232
intro 12768
dne 12769
mp 247 12767 12770
intro 12771
mp 837 12772 2043
mp 11968 2043 12773
intro 12774
gen 12775
mp 839 2043 12776
intro 12777
dne 12778
mp 11941 2043 12779
intro 12780
gen 12781
mp 842 2043 12782
intro 12783
dne 12784
intro 12785
gen 12786
gen 12787
mp 885 11914 12788
intro 12789
* 369 590
s 12791
= 7 12792
imp 12793 89
all 12794
imp 12795 89
* 1 12792
+ 12797 5
= 761 12798
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 12796 12803
imp 12804 89
imp 12805 89
all 12806
imp 803 89
all 12808
imp 12809 89
= 894 259
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 257 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
all 12820
spec 406 583 2043
spec 12821 435 12822
spec 12810 5 12823
= 169 12792
imp 12825 89
all 12826
imp 12827 89
+ 12797 17
= 761 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 12828 12834
imp 12835 89
* 632 761
s 12837
= 7 12838
imp 12839 89
all 12840
imp 12841 89
* 1 12838
+ 12843 5
= 794 12844
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 12842 12849
imp 12850 89
* 632 583
s 12852
= 169 12853
imp 12854 89
all 12855
imp 12856 89
* 1 12853
+ 12858 17
= 590 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12857 12864
imp 12865 89
= 7 12853
imp 12867 89
all 12868
imp 12869 89
+ 12858 5
= 590 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 12870 12876
imp 12877 89
imp 12878 104
imp 12866 12879
* 634 590
s 12881
= 169 12882
imp 12883 89
all 12884
imp 12885 89
* 1 12882
+ 12887 17
= 761 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12886 12893
imp 12894 89
= 7 12882
imp 12896 89
all 12897
imp 12898 89
+ 12887 5
= 761 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12899 12905
imp 12906 89
imp 12907 104
imp 12895 12908
all 12909
* 369 761
s 12911
= 169 12912
imp 12913 89
all 12914
imp 12915 89
* 1 12912
+ 12917 17
= 794 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12916 12923
imp 12924 89
= 7 12912
imp 12926 89
all 12927
imp 12928 89
+ 12917 5
= 794 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12929 12935
imp 12936 89
imp 12937 104
imp 12925 12938
all 12939
all 12940
= 894 533
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
imp 531 12946
imp 12947 89
= 894 688
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 687 12953
imp 12954 89
imp 12955 104
imp 12948 12956
all 12957
all 12958
all 12959
spec 701 435 2043
spec 12960 127 12961
spec 12941 17 12962
spec 12910 1 12963
spec 12880 5 12964
imp 12851 12878
imp 1577 12966
imp 754 12318
all 12968
spec 12969 17 2043
spec 12967 1 12970
mp 1911 12971 2043
mp 12805 12972 2043
mp 10944 12965 12973
mp 11120 12974 2043
subst 12851 1 5 12975 2043
mp 12836 2043 12976
intro 12977
gen 12978
mp 12807 12824 12979
intro 12980
dne 12981
intro 12982
intro 12983
intro 12984
gen 12985
gen 12986
gen 12987
gen 12988
gen 12989
gen 12990
gen 12991
mp 828 12790 12992
intro 12993
imp 434 354
imp 315 12995
all 12996
+ 435 17
+ 12998 1
= 12999 5
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
imp 13006 89
imp 315 13007
imp 13008 89
imp 13009 89
all 13010
+ 1771 1
= 13012 5
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 357 13017
imp 13018 89
imp 13019 89
imp 315 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
spec 367 113 2043
spec 13025 5 13026
imp 803 266
imp 1372 13028
all 13029
all 13030
imp 13031 89
imp 1425 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
imp 770 721
imp 754 13041
all 13042
all 13043
imp 13044 89
all 13045
= 2051 5
imp 13047 89
all 13048
imp 13049 89
imp 3506 354
imp 315 13051
all 13052
= 1104 5
imp 13054 89
all 13055
imp 13056 89
imp 803 721
imp 1372 13058
all 13059
all 13060
imp 13061 89
all 13062
imp 13063 89
imp 13057 13064
imp 13053 13065
imp 315 13066
imp 12317 721
imp 582 13068
all 13069
all 13070
imp 13071 89
all 13072
imp 13073 89
imp 11660 13074
imp 357 13075
imp 315 13076
all 13077
= 1035 592
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 589 13083
imp 13084 89
imp 13085 721
imp 582 13086
all 13087
all 13088
imp 13089 89
all 13090
imp 13091 89
imp 10990 13092
imp 357 13093
imp 315 13094
all 13095
all 13096
spec 734 127 2043
spec 13097 112 13098
spec 13078 17 13099
spec 13067 1 13100
mp 315 13101 2043
mp 12997 13102 2043
= 2051 12998
imp 13104 89
all 13105
imp 13106 89
= 1104 1771
imp 13108 89
all 13109
imp 13110 89
imp 13016 13057
imp 13111 13112
= 3832 17
imp 13114 89
all 13115
imp 13116 89
imp 108 11660
imp 13117 13118
all 13119
spec 125 127 2043
spec 13120 7780 13121
spec 13113 1 13122
= 7780 7780
spec 13105 5 2043
refl 7780
law 13126
mp 13124 13125 13127
intro 13128
mp 13107 13123 13129
mp 13003 13130 2043
mp 13050 13103 13131
imp 12317 266
imp 969 13133
all 13134
all 13135
imp 13136 89
imp 2248 13137
imp 13138 89
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
= 633 11872
imp 13146 89
all 13147
imp 13148 89
* 1 11872
+ 13150 127
= 5 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
= 127 11974
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 11972 13163
imp 13164 89
= 112 11974
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
imp 11972 13170
imp 13171 89
imp 13165 13172
imp 1372 13173
all 13174
all 13175
imp 13176 89
imp 13158 13177
imp 13178 89
imp 13179 89
all 13180
imp 3506 487
imp 315 13182
all 13183
= 8 583
imp 13185 89
all 13186
imp 13187 89
imp 13188 568
imp 315 13189
all 13190
* 844 127
s 13192
= 169 13193
imp 13194 89
all 13195
imp 13196 89
* 1 13193
+ 13198 17
= 5 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13197 13204
imp 13205 89
= 435 592
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 589 13211
imp 13212 89
imp 13213 606
imp 969 13214
all 13215
all 13216
imp 13217 89
imp 13206 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 350 13223
imp 13191 13224
imp 564 13225
imp 350 439
imp 315 13227
all 13228
= 5 11113
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 11112 13234
imp 13235 89
= 583 763
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 760 13241
imp 13242 89
= 112 763
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 760 13248
imp 13249 89
imp 13243 13250
imp 582 13251
all 13252
all 13253
imp 13254 89
imp 13236 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 434 13260
imp 13229 13261
imp 430 13262
all 13263
spec 622 1 2043
spec 621 5 13265
spec 13264 112 13266
spec 13226 17 13267
mp 311 13268 2043
mp 13184 13269 2043
= 13012 17
imp 13271 89
all 13272
imp 13273 89
= 113 1771
imp 13275 89
all 13276
imp 13277 89
= 128 3667
imp 13279 89
all 13280
imp 13281 89
+ 3667 1
= 13283 5
imp 13284 89
all 13285
imp 13286 89
imp 13287 706
imp 13282 13288
= 2051 17
imp 13290 89
all 13291
imp 13292 89
imp 108 13050
imp 13293 13294
all 13295
spec 125 17 2043
spec 13296 12998 13297
spec 13289 5 13298
+ 17 435
= 13300 12998
spec 13276 435 2043
+ 1 112
= 113 13303
spec 15 17 2043
spec 13304 435 13305
mp 13301 13302 13306
intro 13307
mp 13278 13299 13308
mp 13274 13309 2043
mp 117 13270 13310
= 2045 940
imp 13312 89
all 13313
imp 13314 89
+ 945 583
= 17 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13315 13321
imp 13322 89
imp 12340 266
imp 934 13324
all 13325
all 13326
imp 13327 89
imp 13323 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
spec 13334 1 2043
imp 803 13172
imp 1372 13338
all 13339
all 13340
imp 13341 89
imp 13158 13342
imp 13343 89
spec 13140 17 2043
mp 13158 2043 2043
= 435 12249
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 12247 13351
imp 13352 89
= 127 12249
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 12247 13358
imp 13359 89
imp 13353 13360
imp 3245 13361
= 435 763
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 760 13367
imp 13368 89
imp 13243 13369
imp 934 13370
all 13371
spec 13372 5 2043
spec 13362 1 13373
mp 1372 13374 2043
* 369 794
s 13376
= 7 13377
imp 13378 89
all 13379
imp 13380 89
* 1 13377
+ 13382 5
= 894 13383
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
imp 13381 13388
imp 13389 89
imp 13390 13353
imp 3245 13391
imp 12340 13243
imp 934 13393
all 13394
spec 13395 5 2043
spec 13392 1 13396
mp 1372 13397 2043
mp 803 13398 2043
mp 13165 13375 13399
intro 13400
intro 13401
gen 13402
gen 13403
mp 13341 13346 13404
intro 13405
mp 13344 13345 13406
intro 13407
mp 13142 13337 13408
intro 13409
intro 13410
mp 13176 2043 2043
intro 13412
intro 13413
mp 13178 2043 13414
intro 13415
dne 13416
mp 13176 13411 13417
intro 13418
intro 13346
intro 13420
mp 13178 2043 13421
intro 13422
dne 13423
mp 13158 13419 13424
intro 13425
mp 13179 13426 2043
mp 13336 2043 13427
intro 13428
gen 13429
mp 13181 13311 13430
intro 13431
dne 13432
mp 13145 2043 13433
intro 13434
gen 13435
mp 13046 13132 13436
intro 13437
dne 13438
intro 13439
mp 13003 2043 2043
intro 13441
intro 13442
mp 13005 2043 13443
intro 13444
dne 13445
mp 13003 13440 13446
intro 13447
mp 12997 2043 2043
intro 13449
intro 13450
mp 13005 2043 13451
intro 13452
dne 13453
mp 12997 13448 13454
intro 13455
mp 13006 2043 2043
intro 13457
intro 13458
mp 13008 2043 13459
intro 13460
dne 13461
mp 13006 13456 13462
intro 13463
mp 315 2043 2043
intro 13465
intro 13466
mp 13008 2043 13467
intro 13468
dne 13469
mp 315 13464 13470
intro 13471
mp 13009 13472 2043
mp 13040 2043 13473
intro 13474
gen 13475
mp 13011 13027 13476
intro 13477
dne 13478
gen 13479
gen 13480
gen 13481
gen 13482
mp 787 12994 13483
intro 13484
= 169 127
imp 13486 89
all 13487
imp 13488 89
imp 770 13172
imp 13489 13490
all 13491
all 13492
imp 13493 89
all 13494
imp 13495 89
imp 350 13496
all 13497
spec 13497 5 2043
spec 92 5 2043
mp 4629 13499 13500
intro 13501
= 169 632
imp 13503 89
all 13504
imp 13505 89
imp 13506 13490
all 13507
all 13508
imp 13509 89
all 13510
imp 13511 89
imp 494 13512
imp 13497 13513
all 13514
imp 251 722
all 13516
all 13517
imp 13518 89
all 13519
imp 13520 89
imp 11402 13521
ind 13497
= 0 259
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 257 13528
imp 13529 89
imp 11981 13530
imp 251 13531
all 13532
all 13533
spec 13519 0 2043
imp 97 10994
imp 11435 13536
spec 10999 0 11000
spec 13537 5 13538
mp 251 13539 2043
spec 97 5 2043
mp 11402 13540 13541
mp 4624 11836 13542
intro 13543
dne 13544
intro 13545
intro 13546
gen 13547
gen 13548
mp 13534 13535 13549
intro 13550
intro 13551
mp 13522 13523 13552
mp 350 2043 2043
= 169 634
imp 13555 89
all 13556
imp 13557 89
imp 803 606
imp 13558 13559
all 13560
all 13561
imp 13562 89
all 13563
imp 13564 89
imp 12256 89
all 13566
imp 770 89
all 13568
imp 13569 89
= 794 259
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 257 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
all 13580
spec 406 435 2043
spec 13581 127 13582
spec 13570 5 13583
imp 12317 13250
imp 848 13585
all 13586
all 13587
imp 13588 89
all 13589
imp 13590 89
* 632 435
s 13592
= 169 13593
imp 13594 89
all 13595
imp 13596 89
* 1 13593
+ 13598 17
= 5 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13597 13604
imp 13605 89
imp 13369 13250
imp 754 13607
all 13608
all 13609
imp 13610 89
imp 13606 13611
imp 13612 89
imp 13613 89
all 13614
= 302 435
imp 13616 89
all 13617
imp 13618 89
= 59 583
imp 13620 89
all 13621
imp 13622 89
imp 3506 13623
imp 315 13624
all 13625
* 634 583
s 13627
= 169 13628
imp 13629 89
all 13630
imp 13631 89
* 1 13628
+ 13633 17
= 5 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13632 13639
imp 13640 89
= 583 796
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 793 13646
imp 13647 89
= 112 796
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 793 13653
imp 13654 89
imp 13648 13655
imp 1372 13656
all 13657
all 13658
imp 13659 89
imp 13641 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 3506 13665
imp 13626 13666
imp 13619 13667
= 302 583
imp 13669 89
all 13670
imp 13671 89
= 59 590
imp 13673 89
all 13674
imp 13675 89
imp 350 13676
imp 315 13677
all 13678
= 5 12829
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 12828 13684
imp 13685 89
= 590 12310
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 12308 13691
imp 13692 89
= 112 12310
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 12308 13698
imp 13699 89
imp 13693 13700
imp 582 13701
all 13702
all 13703
imp 13704 89
imp 13686 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13188 13710
imp 13679 13711
imp 13672 13712
all 13713
= 761 592
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 589 13719
imp 13720 89
imp 13721 606
imp 582 13722
all 13723
all 13724
imp 13725 89
imp 578 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 350 13731
imp 571 13732
imp 564 13733
all 13734
all 13735
spec 622 5 2043
spec 13736 112 13737
spec 13714 17 13738
spec 13668 1 13739
mp 430 13740 2043
= 8 590
imp 13742 89
all 13743
imp 13744 89
imp 13745 13623
imp 315 13746
spec 13747 1 2043
mp 315 13748 2043
imp 13050 108
imp 2156 13750
spec 125 1 2043
spec 124 112 13752
spec 13751 435 13753
mp 434 13754 2043
mp 2896 13755 2043
mp 13188 13749 13756
intro 13757
intro 13758
gen 13759
mp 442 13741 13760
= 3832 127
imp 13762 89
all 13763
imp 13764 89
imp 10990 108
imp 12457 13766
spec 124 583 13752
spec 13767 112 13768
* 632 590
s 13770
= 7 13771
imp 13772 89
all 13773
imp 13774 89
* 1 13771
+ 13776 5
= 761 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13775 13782
imp 13783 89
= 8 761
imp 13785 89
all 13786
imp 13787 89
imp 13784 13788
= 8 794
imp 13790 89
all 13791
imp 13792 89
imp 803 13793
all 13794
= 8 894
imp 13796 89
all 13797
imp 13798 89
imp 12817 13799
all 13800
all 13801
spec 627 583 2043
spec 13802 435 13803
spec 13795 17 13804
spec 13789 1 13805
mp 12256 13806 2043
mp 13745 13769 13807
mp 13765 13808 2043
mp 434 13761 13809
imp 12340 13655
imp 6272 13811
all 13812
all 13813
imp 13814 89
all 13815
imp 13816 89
spec 13815 1 2043
= 5 435
imp 13819 89
= 736 590
imp 13821 89
all 13822
imp 13823 89
= 583 12930
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 12929 13829
imp 13830 89
= 127 12930
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 12929 13836
imp 13837 89
imp 13831 13838
imp 13824 13839
= 435 12310
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 12308 13845
imp 13846 89
imp 13693 13847
imp 969 13848
all 13849
spec 13850 5 2043
spec 13840 1 13851
mp 754 13852 2043
* 369 894
s 13854
= 7 13855
imp 13856 89
all 13857
imp 13858 89
* 1 13855
+ 13860 5
= 1035 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13859 13866
imp 13867 89
imp 13868 13831
imp 13824 13869
imp 12364 13693
imp 969 13871
all 13872
spec 13873 5 2043
spec 13870 1 13874
mp 754 13875 2043
mp 12317 13876 2043
mp 13369 13853 13877
intro 13878
spec 12460 435 12461
spec 12467 435 12468
mp 848 13881 2043
mp 2685 13880 13882
mp 13820 13883 2043
mp 754 13879 13884
mp 13250 2043 13885
intro 13886
* 6 761
s 13888
= 169 13889
imp 13890 89
all 13891
imp 13892 89
* 1 13889
+ 13894 17
= 127 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13893 13900
imp 13901 89
subst 4198 5 435 2043 4460
* 844 794
s 13904
= 7 13905
imp 13906 89
all 13907
imp 13908 89
* 1 13905
+ 13910 5
= 894 13911
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
imp 13909 13916
imp 13917 89
* 938 761
s 13919
= 7 13920
imp 13921 89
all 13922
imp 13923 89
* 1 13920
+ 13925 5
= 127 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13924 13931
imp 13932 89
= 633 13905
imp 13934 89
all 13935
imp 13936 89
+ 13910 127
= 894 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13937 13943
imp 13944 89
* 938 894
s 13946
= 902 13947
imp 13948 89
all 13949
imp 13950 89
* 1 13947
+ 13952 435
= 1035 13953
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 13951 13958
imp 13959 89
= 7 13947
imp 13961 89
all 13962
imp 13963 89
+ 13952 5
= 1035 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13964 13970
imp 13971 89
imp 13972 5055
imp 13960 13973
* 903 1035
s 13975
= 169 13976
imp 13977 89
all 13978
imp 13979 89
* 1 13976
+ 13981 17
= 1156 13982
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
= 1156 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13993 13999
imp 14000 89
imp 14001 104
imp 13989 14002
all 14003
* 369 1156
s 14005
= 169 14006
imp 14007 89
all 14008
imp 14009 89
* 1 14006
+ 14011 17
= 1119 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14010 14017
imp 14018 89
= 7 14006
imp 14020 89
all 14021
imp 14022 89
+ 14011 5
= 1119 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14023 14029
imp 14030 89
imp 14031 104
imp 14019 14032
all 14033
all 14034
= 1148 533
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 531 14040
imp 14041 89
= 1148 688
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 687 14047
imp 14048 89
imp 14049 104
imp 14042 14050
all 14051
all 14052
all 14053
spec 701 794 2043
spec 14054 761 14055
spec 14035 435 14056
spec 14004 112 14057
spec 13974 1 14058
mp 13945 14059 2043
mp 13918 14060 2043
subst 13933 112 1 14061 2043
intro 14062
* 6 894
s 14064
= 169 14065
imp 14066 89
all 14067
imp 14068 89
* 1 14065
+ 14070 17
= 1035 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14069 14076
imp 14077 89
subst 10252 435 5 13903 10313
subst 14078 5 435 14079 2043
mp 13918 14063 14080
subst 13902 435 5 13903 14081
mp 13250 2043 14082
intro 14083
mp 13820 13887 14084
intro 14085
dne 14086
intro 14087
intro 14088
gen 14089
gen 14090
mp 13588 13818 14091
intro 14092
intro 14093
mp 13610 2043 2043
intro 14095
intro 14096
mp 13612 2043 14097
intro 14098
dne 14099
mp 13610 14094 14100
intro 14101
mp 13606 2043 2043
intro 14103
intro 14104
mp 13612 2043 14105
intro 14106
dne 14107
mp 13606 14102 14108
intro 14109
mp 13613 14110 2043
mp 13817 2043 14111
intro 14112
gen 14113
mp 13615 13810 14114
intro 14115
dne 14116
mp 13591 2043 14117
intro 14118
gen 14119
mp 13567 13584 14120
intro 14121
dne 14122
mp 13565 2043 14123
intro 14124
gen 14125
mp 13495 13554 14126
intro 14127
dne 14128
intro 14129
= 25 168
imp 14131 89
all 14132
imp 14133 89
imp 186 108
imp 14134 14135
spec 124 193 13752
spec 14136 17 14137
spec 102 1 2043
mp 102 14138 14139
mp 494 14140 2043
mp 350 14130 14141
intro 14142
intro 14143
gen 14144
mp 13515 13553 14145
mp 13498 13502 14146
intro 14147
intro 14148
intro 14149
gen 14150
gen 14151
gen 14152
gen 14153
mp 735 13485 14154
intro 14155
+ 541 5
= 14157 435
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 687 14162
imp 14163 89
+ 541 17
= 14165 435
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 531 14170
imp 14171 89
= 736 13593
imp 14173 89
all 14174
imp 14175 89
* 13593 1
+ 14177 112
= 14178 583
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14176 14183
imp 14184 89
= 7 13593
imp 14186 89
all 14187
imp 14188 89
+ 14177 5
= 14190 583
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 14189 14195
imp 14196 89
imp 14197 4308
imp 14185 14198
* 13628 1
+ 14200 17
= 14201 590
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 13632 14206
imp 14207 89
= 7 13628
imp 14209 89
all 14210
imp 14211 89
+ 14200 5
= 14213 590
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14212 14218
imp 14219 89
imp 14220 104
imp 14208 14221
all 14222
= 658 761
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 657 14228
imp 14229 89
= 375 761
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 373 14235
imp 14236 89
imp 14237 104
imp 14230 14238
all 14239
all 14240
spec 677 127 2043
spec 14241 252 14242
spec 14223 5 14243
spec 14199 1 14244
+ 13598 5
= 583 14246
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 14189 14251
imp 14252 89
imp 14253 14197
* 585 1
+ 14255 5
= 14256 590
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 589 14261
imp 14262 89
imp 599 14263
all 14264
= 761 259
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
imp 257 14270
imp 14271 89
= 389 761
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 257 14277
imp 14278 89
imp 14272 14279
all 14280
all 14281
spec 682 127 2043
spec 14282 112 14283
spec 14265 17 14284
spec 14254 5 14285
mp 540 14286 2043
mp 14172 14245 14287
spec 14254 1 14285
mp 695 14289 2043
mp 14164 14288 14290
intro 14291
intro 14292
gen 14293
gen 14294
gen 14295
gen 14296
gen 14297
mp 702 14156 14298
intro 14299
mp 257 2043 2043
intro 14301
intro 14302
mp 265 2043 14303
intro 14304
dne 14305
mp 257 2043 14306
mp 263 2043 2043
intro 14308
intro 14309
mp 265 2043 14310
intro 14311
dne 14312
spec 14167 1 2043
* 499 5
+ 14315 17
= 14316 1
subst 10317 127 259 2043 10456
= 14316 42
= 541 532
spec 66 253 2043
spec 14320 1 14321
refl 389
law 14323
subst 14319 388 258 14322 14324
subst 14317 259 127 14318 14325
mp 390 14314 14326
intro 14327
mp 14169 2043 14328
intro 14329
gen 14330
mp 262 14313 14331
intro 14332
dne 14333
mp 393 14307 14334
intro 14335
intro 14336
gen 14337
gen 14338
gen 14339
gen 14340
mp 683 14300 14341
intro 14342
imp 644 89
all 14344
+ 639 17
= 640 14346
= 10432 13303
imp 14348 4943
spec 10440 17 10441
spec 14349 639 14350
+ 7620 127
= 14352 1
+ 6460 112
+ 7620 112
= 14354 14355
imp 350 4308
imp 121 14357
spec 214 5 2043
spec 14358 1 14359
= 736 634
imp 14361 89
all 14362
imp 14363 89
+ 1376 112
= 14365 583
+ 6460 127
= 14367 583
imp 14368 204
imp 14366 14369
imp 2967 14370
+ 973 127
= 14372 590
+ 8023 435
= 14374 590
imp 14375 204
imp 14373 14376
imp 3105 14377
all 14378
= 2045 903
imp 14380 89
all 14381
imp 14382 89
+ 939 435
= 14384 761
+ 7863 17
= 14386 761
imp 14387 204
imp 14385 14388
imp 14383 14389
all 14390
all 14391
+ 904 112
= 14393 794
* 903 1
+ 14395 17
= 14396 794
imp 14397 204
imp 14394 14398
imp 4093 14399
all 14400
all 14401
all 14402
= 640 894
= 643 894
imp 14405 204
imp 14404 14406
imp 638 14407
all 14408
all 14409
all 14410
all 14411
spec 652 435 2043
spec 14412 127 14413
spec 14403 17 14414
spec 14392 112 14415
spec 14379 1 14416
spec 14371 5 14417
mp 14364 14418 2043
mp 644 14419 2043
mp 641 14420 2043
mp 108 14360 14421
= 14352 583
= 14354 583
imp 14424 350
imp 14423 14425
imp 3665 14426
+ 973 435
= 14428 590
+ 8023 127
= 14430 590
imp 14431 204
imp 14429 14432
imp 3795 14433
all 14434
+ 939 583
= 14436 761
imp 14437 14388
imp 3954 14438
all 14439
all 14440
spec 14403 112 14414
spec 14441 17 14442
spec 14435 5 14443
spec 14427 1 14444
mp 638 14445 2043
mp 641 14446 2043
mp 644 14447 2043
mp 204 14422 14448
subst 4198 5 1 14449 4460
subst 2525 1 5 14450 2527
refl 14346
law 14452
subst 14356 5 1 14451 14453
= 1 14365
refl 643
law 14456
subst 14455 643 435 2043 14457
subst 10301 643 14346 14454 14458
subst 14353 435 14346 14459 2043
mp 14347 14351 14460
mp 3484 2043 14461
intro 14462
gen 14463
mp 14345 2043 14464
intro 14465
dne 14466
mp 37 2043 14467
intro 14468
gen 14469
mp 661 2043 14470
intro 14471
dne 14472
intro 14473
mp 669 2043 2043
intro 14475
intro 14476
mp 671 2043 14477
intro 14478
dne 14479
mp 669 14474 14480
intro 14481
mp 373 2043 2043
intro 14483
intro 14484
mp 671 2043 14485
intro 14486
dne 14487
mp 373 14482 14488
intro 14489
mp 672 14490 2043
intro 14491
mp 662 2043 2043
intro 14493
intro 14494
mp 664 2043 14495
intro 14496
dne 14497
mp 662 14492 14498
intro 14499
mp 657 2043 2043
intro 14501
intro 14502
mp 664 2043 14503
intro 14504
dne 14505
mp 657 14500 14506
intro 14507
mp 665 14508 2043
intro 14509
intro 14510
gen 14511
gen 14512
gen 14513
gen 14514
mp 678 14343 14515
intro 14516
s 14352
+ 14518 1
= 14519 14352
imp 14520 89
all 14521
imp 14522 89
spec 181 640 2043
+ 14365 1
= 14525 14352
imp 14526 89
all 14527
imp 14528 89
= 14519 14365
imp 14530 89
all 14531
imp 14532 89
+ 7623 435
s 14534
+ 14535 1
+ 7619 127
= 14536 14537
imp 14538 89
all 14539
imp 14540 89
+ 14537 1
= 14542 5
imp 14543 89
all 14544
imp 14545 89
= 14536 5
imp 14547 89
all 14548
imp 14549 89
imp 14546 14550
imp 14541 14551
* 938 127
+ 14553 583
s 14554
+ 14555 1
= 14556 17
imp 14557 89
all 14558
imp 14559 89
= 14556 5
imp 14561 89
all 14562
imp 14563 89
imp 108 14564
imp 14560 14565
all 14566
s 640
spec 125 14568 2043
spec 14567 643 14569
spec 14552 640 14570
+ 7620 634
+ 14572 1
= 14573 14365
imp 14574 89
all 14575
imp 14576 89
= 14519 14572
imp 14578 89
all 14579
imp 14580 89
+ 7623 844
= 14536 14582
imp 14583 89
all 14584
imp 14585 89
+ 14582 1
= 14587 5
imp 14588 89
all 14589
imp 14590 89
imp 14591 14550
imp 14586 14592
+ 639 632
spec 14567 14594 14569
spec 14593 643 14595
+ 7620 632
+ 14597 1
= 14598 14572
imp 14599 89
all 14600
imp 14601 89
= 14519 14597
imp 14603 89
all 14604
imp 14605 89
+ 7623 634
= 14536 14607
imp 14608 89
all 14609
imp 14610 89
+ 14607 1
= 14612 5
imp 14613 89
all 14614
imp 14615 89
imp 14616 14550
imp 14611 14617
+ 639 369
spec 14567 14619 14569
spec 14618 14594 14620
= 14568 14619
= 14518 1
imp 14623 14550
spec 110 14568 2043
spec 14624 14619 14625
= 1 14597
addS 639 112
law 14628
refl 14619
law 14630
subst 14627 14619 14568 14629 14631
mp 14622 14626 14632
mp 14606 14621 14633
+ 7620 1
= 14635 7620
imp 14636 89
all 14637
imp 14638 89
+ 7623 1
= 14640 7623
imp 14641 89
all 14642
imp 14643 89
+ 7623 5
= 14612 14645
imp 14646 89
all 14647
imp 14648 89
imp 3501 14649
imp 14644 14650
+ 14553 1
= 14652 14553
imp 14653 89
all 14654
imp 14655 89
+ 14553 17
+ 14657 1
+ 14553 5
= 14658 14659
imp 14660 89
all 14661
imp 14662 89
imp 108 14663
imp 14656 14664
all 14665
+ 12632 1
= 14667 112
imp 14668 89
all 14669
imp 14670 89
+ 12632 17
+ 14672 1
= 14673 135
imp 14674 89
all 14675
imp 14676 89
imp 108 14677
imp 14671 14678
all 14679
all 14680
spec 144 639 2043
spec 14681 639 14682
spec 14666 369 14683
spec 14651 632 14684
spec 92 639 2043
mp 14639 14685 14686
mp 638 14687 2043
mp 14602 14634 14688
mp 14581 14596 14689
+ 1376 1
= 14691 14365
imp 14692 89
all 14693
imp 14694 89
= 14573 1376
imp 14696 89
all 14697
imp 14698 89
= 14587 7619
imp 14700 89
all 14701
imp 14702 89
+ 7619 1
= 14704 5
imp 14705 89
all 14706
imp 14707 89
imp 14708 14591
imp 14703 14709
+ 14553 938
+ 14711 1
= 14712 17
imp 14713 89
all 14714
imp 14715 89
= 14712 5
imp 14717 89
all 14718
imp 14719 89
imp 108 14720
imp 14716 14721
all 14722
spec 125 14594 2043
spec 14723 642 14724
spec 14710 643 14725
* 634 168
+ 14727 1
= 14728 1376
imp 14729 89
all 14730
imp 14731 89
= 14573 14727
imp 14733 89
all 14734
imp 14735 89
* 844 369
= 14587 14737
imp 14738 89
all 14739
imp 14740 89
+ 14737 1
= 14742 5
imp 14743 89
all 14744
imp 14745 89
imp 14746 14591
imp 14741 14747
* 632 6
spec 14723 14749 14724
spec 14748 642 14750
= 14594 14749
= 14572 1
imp 14753 14591
spec 110 14594 2043
spec 14754 14749 14755
= 1 14727
mulS 632 5
law 14758
refl 14749
law 14760
subst 14757 14749 14594 14759 14761
mp 14752 14756 14762
mp 14736 14751 14763
= 14742 973
imp 14765 89
all 14766
imp 14767 89
imp 10994 14768
imp 11157 14769
= 1097 938
imp 14771 89
all 14772
imp 14773 89
+ 6463 1
= 14775 939
imp 14776 89
all 14777
imp 14778 89
imp 108 14779
imp 14774 14780
all 14781
* 903 17
+ 14783 1
= 14784 148
imp 14785 89
all 14786
imp 14787 89
imp 108 14788
imp 3174 14789
all 14790
all 14791
spec 157 632 2043
spec 14792 632 14793
spec 14782 6 14794
spec 14770 1 14795
mp 11153 14796 11191
mp 186 14797 2043
mp 14732 14764 14798
mp 14699 14726 14799
= 643 643
spec 14693 17 2043
mp 14801 14802 14457
intro 14803
mp 14695 14800 14804
mp 14577 14690 14805
mp 14533 14571 14806
= 643 640
= 14365 1
imp 14809 14546
spec 110 643 2043
spec 14810 640 14811
= 1 14352
refl 640
law 14814
subst 14813 640 435 2043 14815
subst 14809 435 640 14816 2043
mp 14808 14812 14817
mp 14529 14807 14818
mp 14523 14524 14819
intro 14820
mp 186 14821 11389
intro 14822
dne 14823
intro 14824
intro 14825
intro 14826
gen 14827
gen 14828
gen 14829
gen 14830
gen 14831
gen 14832
mp 653 14517 14833
intro 14834
imp 2525 89
spec 210 1 2043
spec 209 5 14837
imp 358 350
spec 206 5 2043
spec 14839 1 14840
mp 200 14841 2043
mp 204 14838 14842
imp 4308 121
spec 110 5 2043
spec 14844 1 14845
subst 2525 1 5 2043 2527
mp 104 14846 14847
mp 108 2043 14848
intro 14849
mp 14836 14843 14850
intro 14851
gen 14852
gen 14853
mp 631 14835 14854
intro 14855
+ 5 258
= 14857 127
spec 2154 258 2043
* 5 499
+ 17 14860
= 14861 1
= 25 42
spec 15 5 2043
spec 14863 258 14864
subst 14862 259 127 14318 14865
mp 14858 14859 14866
intro 14867
mp 2156 2043 14868
intro 14869
gen 14870
mp 262 14313 14871
intro 14872
dne 14873
intro 14874
gen 14875
gen 14876
gen 14877
gen 14878
mp 628 14856 14879
intro 14880
* 6 435
s 14882
* 14883 1
* 13593 17
s 14885
= 14884 14886
imp 14887 89
all 14888
imp 14889 89
imp 4431 14890
all 14891
imp 14892 89
all 14893
imp 204 439
imp 315 14895
all 14896
* 6 583
s 14898
* 14899 1
* 12243 17
s 14901
= 14900 14902
imp 14903 89
all 14904
imp 14905 89
imp 494 14906
all 14907
imp 14908 89
all 14909
imp 14910 89
imp 14897 14911
imp 430 14912
spec 513 17 2043
spec 14913 5 14914
mp 564 14915 2043
mp 571 14916 2043
+ 13598 112
= 5 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 14176 14923
imp 14924 89
imp 770 13250
imp 754 14926
all 14927
all 14928
imp 14929 89
imp 14925 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
s 14315
* 498 435
+ 14937 17
* 14936 14938
+ 435 14939
= 14940 533
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 531 14945
imp 14946 89
* 13628 112
s 14948
* 13627 590
+ 14950 127
* 14949 14951
+ 590 14952
= 14953 592
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 589 14958
imp 14959 89
imp 599 14960
imp 582 14961
all 14962
all 14963
imp 14964 89
imp 14947 14965
imp 14966 89
s 388
* 252 127
+ 14969 5
* 14968 14970
+ 127 14971
spec 14933 14972 2043
= 25 498
imp 14974 89
all 14975
imp 14976 89
imp 121 12466
spec 175 5 2043
spec 14978 252 14979
= 128 498
imp 14981 89
all 14982
imp 14983 89
imp 13050 121
imp 2864 14985
= 128 17
imp 14987 89
all 14988
imp 14989 89
imp 108 706
imp 14990 14991
all 14992
spec 125 5 2043
spec 14993 112 14994
spec 14986 252 14995
mp 2584 14996 2043
+ 12144 1
= 14998 498
imp 14999 89
all 15000
imp 15001 89
= 128 12144
imp 15003 89
all 15004
imp 15005 89
* 51 435
= 2051 15007
imp 15008 89
all 15009
imp 15010 89
+ 15007 1
= 15012 5
imp 15013 89
all 15014
imp 15015 89
imp 15016 13050
imp 15011 15017
= 1104 17
imp 15019 89
all 15020
imp 15021 89
imp 108 13057
imp 15022 15023
all 15024
spec 125 112 2043
spec 15025 7648 15026
spec 15018 252 15027
= 112 7648
imp 5055 13050
spec 110 112 2043
spec 15030 7648 15031
= 1 12144
spec 56 112 2043
refl 7648
law 15035
subst 15033 7648 112 15034 15036
mp 15029 15032 15037
mp 15006 15028 15038
= 15012 639
imp 15040 89
all 15041
imp 15042 89
imp 13050 15043
imp 6322 15044
= 302 634
imp 15046 89
all 15047
imp 15048 89
+ 7645 1
= 15050 1376
imp 15051 89
all 15052
imp 15053 89
imp 108 15054
imp 15049 15055
all 15056
= 15050 148
imp 15058 89
all 15059
imp 15060 89
imp 108 15061
imp 564 15062
all 15063
all 15064
spec 157 51 2043
spec 15065 168 15066
spec 15057 112 15067
spec 15045 112 15068
mp 6318 15069 6331
spec 92 112 2043
mp 4263 15070 15071
mp 15002 15039 15072
mp 14984 14997 15073
mp 14977 14980 15074
mp 531 2043 15075
* 1 14970
+ 15077 127
* 15078 253
+ 15079 5
= 14972 15080
spec 14942 15078 2043
s 541
* 15083 14938
+ 435 15084
* 1 14938
+ 15086 435
* 15087 499
+ 15088 17
= 15085 15089
s 14177
* 13592 583
+ 15092 5
* 15091 15093
+ 583 15094
* 1 15093
+ 15096 583
* 15097 13593
+ 15098 5
= 15095 15099
all 15100
s 14200
* 13627 17
+ 15103 5
* 15102 15104
+ 17 15105
* 1 15104
+ 15107 17
* 15108 13628
+ 15109 5
= 15106 15110
all 15111
all 15112
spec 526 252 2043
spec 15113 127 15114
spec 15101 5 15115
spec 15090 1 15116
mp 15081 15082 15117
intro 15118
mp 14944 15076 15119
intro 15120
mp 14947 2043 15121
= 14255 14952
imp 15123 89
all 15124
imp 15125 89
* 12792 1
= 15127 5
imp 15128 89
all 15129
imp 15130 89
+ 761 5
= 15132 12829
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 12828 15137
imp 15138 89
imp 15131 15139
imp 12836 15140
+ 15092 112
* 14886 15142
= 169 12838
imp 15144 89
all 15145
imp 15146 89
+ 12843 17
= 794 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 15147 15153
imp 15154 89
* 12838 1
= 15156 5
imp 15157 89
all 15158
imp 15159 89
+ 794 5
= 15161 15148
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
imp 15147 15166
imp 15167 89
imp 15160 15168
imp 15155 15169
all 15170
= 169 13377
imp 15172 89
all 15173
imp 15174 89
+ 13382 17
= 894 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15175 15181
imp 15182 89
* 13377 1
= 15184 5
imp 15185 89
all 15186
imp 15187 89
+ 894 5
= 15189 15176
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 15175 15194
imp 15195 89
imp 15188 15196
imp 15183 15197
all 15198
all 15199
= 1035 533
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 531 15205
imp 15206 89
+ 1035 5
= 15208 533
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 531 15213
imp 15214 89
imp 545 15215
imp 15207 15216
all 15217
all 15218
all 15219
spec 559 583 2043
spec 15220 435 15221
spec 15200 5 15222
spec 15171 1 15223
spec 15141 15143 15224
mp 599 15225 2043
= 14255 14949
imp 15227 89
all 15228
imp 15229 89
* 844 590
s 15231
* 15232 127
s 15233
= 15127 15234
imp 15235 89
all 15236
imp 15237 89
* 15234 5
= 15127 15239
imp 15240 89
all 15241
imp 15242 89
imp 15238 15243
= 15156 17
imp 15245 89
all 15246
imp 15247 89
= 15156 69
imp 15249 89
all 15250
imp 15251 89
imp 15248 15252
all 15253
spec 335 14883 2043
spec 15254 14886 15255
spec 15244 15142 15256
= 7 583
imp 15258 89
all 15259
imp 15260 89
* 6 590
s 15262
* 15263 1
= 15264 15234
imp 15265 89
all 15266
imp 15267 89
imp 15261 15268
spec 15269 5 2043
mp 582 15270 2043
mp 15230 15257 15271
mp 15126 15226 15272
intro 15273
intro 15274
gen 15275
gen 15276
mp 14964 15122 15277
intro 15278
mp 14967 14973 15279
intro 15280
mp 14935 2043 15281
intro 15282
gen 15283
mp 14894 14917 15284
intro 15285
dne 15286
intro 15287
intro 15288
intro 15289
gen 15290
gen 15291
gen 15292
gen 15293
mp 623 14881 15294
intro 15295
mp 531 2043 2043
intro 15297
intro 15298
mp 539 2043 15299
intro 15300
dne 15301
mp 531 2043 15302
mp 537 2043 2043
intro 15304
intro 15305
mp 539 2043 15306
intro 15307
dne 15308
+ 583 17
= 15310 14918
imp 15311 89
all 15312
imp 15313 89
= 14177 17
imp 15315 89
all 15316
+ 13633 127
= 1467 15318
imp 15319 89
all 15320
imp 15321 89
* 8 13593
+ 15323 112
= 15310 15324
spec 15320 8 2043
* 18 13628
+ 15327 127
= 13303 15328
* 5 13593
+ 15330 112
subst 10139 583 15331 2043 10248
* 17 13628
+ 15333 127
+ 15334 1
= 15335 15328
* 13628 5
= 1 15337
refl 14177
law 15339
subst 15338 14177 17 2043 15340
subst 3512 17 14177 15341 3514
+ 15334 15337
= 15343 1
* 1 8292
+ 5081 112
+ 8293 15346
+ 5 15347
+ 8821 15348
+ 15345 15349
+ 1 15350
= 1 15328
= 15328 1
+ 8293 5081
+ 5 15354
+ 8821 15355
+ 15345 15356
+ 1 15357
+ 15358 112
+ 8313 5083
+ 17 15360
+ 6147 15361
+ 9529 15362
+ 5 15363
+ 15364 127
= 15365 1
+ 15357 112
+ 1 15367
+ 15363 127
+ 5 15369
= 15370 8
= 15369 1
+ 15356 112
+ 15345 15373
+ 15362 127
+ 9529 15375
+ 9529 1
= 15376 15377
= 15375 1
+ 15355 112
+ 8821 15380
+ 15361 127
+ 6147 15382
+ 6147 1
= 15383 15384
= 15382 1
+ 15354 112
+ 5 15387
+ 15360 127
+ 17 15389
= 15390 25
+ 15360 1
+ 5083 1
+ 8313 15393
= 15392 15394
+ 8450 5
+ 15396 1
+ 8450 8
= 15397 15398
all 15399
spec 23 8293 2043
spec 15400 5081 15401
spec 15395 112 15402
refl 15388
law 15404
subst 15391 15387 15347 15403 15405
+ 15361 1
+ 17 15392
= 15407 15408
+ 112 8
= 159 15410
all 15411
spec 23 5 2043
spec 15412 15354 15413
spec 15409 112 15414
subst 15386 15388 15348 15406 15415
refl 15381
law 15417
subst 15385 15380 15348 15416 15418
+ 15362 1
+ 6147 15407
= 15420 15421
+ 6149 5
+ 15423 1
+ 6149 8
= 15424 15425
all 15426
spec 23 8821 2043
spec 15427 15355 15428
spec 15422 112 15429
subst 15379 15381 15349 15419 15430
refl 15374
law 15432
subst 15378 15373 15349 15431 15433
+ 15363 1
+ 9529 15420
= 15435 15436
+ 9536 5
+ 15438 1
+ 9536 8
= 15439 15440
all 15441
spec 23 15345 2043
spec 15442 15356 15443
spec 15437 112 15444
subst 15372 15374 15350 15434 15445
refl 15368
law 15447
subst 15371 15367 15350 15446 15448
+ 15364 1
+ 5 15435
= 15450 15451
spec 23 1 2043
spec 22 15357 15453
spec 15452 112 15454
subst 15366 15368 15351 15449 15455
= 15328 10432
= 15327 1
+ 8292 435
+ 51 15459
* 13 15460
+ 5 17
+ 8284 583
+ 51 15463
* 15462 15464
= 15465 1
+ 15345 8821
+ 1 15467
+ 15468 15355
+ 9529 6147
+ 5 15470
+ 15471 15361
= 15472 1
+ 15467 15355
+ 1 15474
+ 15470 15361
+ 5 15476
= 15477 8
+ 15470 1
+ 9529 15384
= 15479 15480
spec 15442 8821 15443
spec 15481 15355 15482
refl 15475
law 15484
subst 15478 15474 15357 15483 15485
+ 15471 1
+ 5 15479
= 15487 15488
spec 22 15467 15453
spec 15489 15355 15490
subst 15473 15475 15358 15486 15491
* 1 15460
* 5 15460
+ 15493 15494
* 5 15464
* 17 15464
+ 15496 15497
= 15498 1
+ 15468 15494
+ 15471 15497
= 15501 15487
= 15497 1
* 5 15459
+ 4897 15504
* 17 51
* 17 15463
+ 15506 15507
= 15508 1
+ 5 15504
+ 17 15507
= 15511 25
+ 8284 1
* 17 15513
+ 8313 70
= 15514 15515
spec 9477 8292 9478
spec 15516 435 15517
refl 15510
law 15519
subst 15512 15504 15354 15518 15520
+ 1 15507
= 15508 15522
spec 53 5 2043
refl 15505
law 15525
subst 15523 4897 5 15524 15526
subst 15509 15510 15355 15521 15527
* 17 302
+ 15506 70
= 15529 15530
spec 9477 51 9478
spec 15531 15459 15532
subst 15503 15505 15355 15528 15533
refl 15500
law 15535
subst 15502 15494 15355 15534 15536
+ 1 15497
= 15498 15538
= 15496 1
* 1 15459
+ 52 15541
* 5 15463
+ 4897 15543
= 15544 1
+ 1 15541
+ 5 15543
= 15547 8
* 5 15513
+ 9529 59
= 15549 15550
spec 74 1 2043
spec 73 8292 15552
spec 15551 435 15553
refl 15546
law 15555
subst 15548 15541 15467 15554 15556
+ 1 15543
= 15544 15558
refl 15542
law 15560
subst 15559 52 1 4900 15561
subst 15545 15546 15468 15557 15562
* 5 302
+ 4897 59
= 15564 15565
spec 73 51 15552
spec 15566 15459 15567
subst 15540 15542 15468 15563 15568
refl 15495
law 15570
subst 15539 15493 15468 15569 15571
subst 15499 15500 15469 15537 15572
* 15462 1
+ 59 70
= 15574 15575
spec 80 1 2043
spec 79 5 15577
spec 15576 15460 15578
subst 15466 15495 15469 15573 15579
subst 15466 15469 15358 15492 15580
* 13 13593
* 15462 13628
= 15583 15574
= 13628 1
+ 15459 51
+ 15463 51
= 15587 1
+ 8292 7418
+ 8284 302
+ 51 15513
= 15590 15591
+ 8315 8
+ 8315 1
+ 5 15594
= 15593 15595
all 15596
spec 34 8292 2043
spec 15597 51 15598
spec 15592 435 15599
+ 8292 7447
+ 8284 7313
= 15602 15513
refl 15601
law 15604
subst 15603 7447 7418 7450 15605
+ 15463 1
+ 8284 1104
= 15607 15608
+ 8315 5
+ 15610 1
= 15611 15593
all 15612
spec 23 8292 2043
spec 15613 435 15614
spec 15609 51 15615
subst 15588 15601 15589 15606 15616
subst 15588 15589 15460 15600 15617
s 15459
= 1 15587
+ 15459 0
s 15621
+ 15463 0
s 15623
= 15624 193
add0 15459
law 15626
refl 15622
law 15628
subst 15625 15621 15459 15627 15629
addS 15459 0
law 15631
subst 15588 15622 15619 15630 15632
refl 15586
law 15634
subst 15620 15586 15619 15633 15635
= 13628 193
= 13627 1
+ 51 127
* 15639 435
* 7418 583
= 15641 1
+ 435 8292
spec 7448 8292 7449
+ 15007 8292
* 51 583
+ 15646 8284
+ 1 8284
= 15647 15648
spec 56 435 2043
refl 15645
law 15651
subst 15649 15007 435 15650 15652
= 9484 9486
spec 7709 127 7710
spec 15654 435 15655
subst 15642 15645 15643 15653 15656
subst 15642 15643 15459 15644 15657
= 13627 5074
= 634 1
+ 127 51
spec 9938 51 9939
= 1 7447
= 7447 1
s 4724
= 7454 193
add0 127
law 15667
refl 15665
law 15669
subst 15666 4724 127 15668 15670
addS 127 0
law 15672
subst 15664 15665 632 15671 15673
refl 15661
law 15675
subst 15663 15661 632 15674 15676
subst 15660 15661 15639 15662 15677
refl 13592
law 15679
subst 15659 632 15639 15678 15680
subst 15638 15640 15459 15658 15681
refl 13593
law 15683
subst 15637 13592 15459 15682 15684
subst 15585 15619 15586 15636 15685
subst 15585 15586 15460 15618 15686
refl 15582
law 15688
subst 15584 13593 15460 15687 15689
= 15327 13633
spec 14863 1 14864
refl 15323
law 15693
subst 15691 8 13 15692 15694
subst 15458 15582 15461 15690 15695
subst 15458 15461 15358 15581 15696
refl 15324
law 15698
subst 15457 15323 15358 15697 15699
subst 15353 15359 15351 15456 15700
subst 15352 15324 15351 15701 15699
+ 15348 15468
+ 5083 127
+ 8313 15704
+ 17 15705
+ 15706 15471
= 15707 1
+ 8821 15347
+ 15345 15709
+ 1 15710
+ 5 15711
+ 6147 15705
+ 9529 15713
+ 5 15714
+ 17 15715
= 15716 1
+ 5 15710
+ 1 15718
+ 17 15714
+ 5 15720
= 15721 8
= 15720 1
+ 5 15709
+ 15345 15724
+ 17 15713
+ 9529 15726
= 15727 15377
+ 17 15384
+ 6147 25
= 15729 15730
+ 5 113
= 15410 15732
all 15733
spec 34 5 2043
spec 15734 8821 15735
spec 15731 15347 15736
refl 15725
law 15738
subst 15728 15724 15349 15737 15739
+ 17 15377
+ 9529 25
= 15741 15742
spec 15734 15345 15735
spec 15743 15709 15744
subst 15723 15725 15350 15740 15745
refl 15719
law 15747
subst 15722 15718 15350 15746 15748
spec 15734 1 15735
spec 32 15710 15750
subst 15717 15719 15351 15749 15751
+ 15347 15468
+ 5 15753
+ 15705 15471
+ 17 15755
= 15756 25
= 15755 1
+ 8821 15346
+ 15345 15759
+ 1 15760
+ 8293 15761
+ 6147 15704
+ 9529 15763
+ 5 15764
+ 8313 15765
= 15766 1
+ 8293 15760
+ 1 15768
+ 8313 15764
+ 5 15770
= 15771 8
= 15770 1
+ 8293 15759
+ 15345 15774
+ 8313 15763
+ 9529 15776
= 15777 15377
+ 8313 15384
+ 8313 1
+ 6147 15780
= 15779 15781
+ 8450 1
+ 5 15783
= 15398 15784
all 15785
spec 34 8293 2043
spec 15786 8821 15787
spec 15782 15346 15788
refl 15775
law 15790
subst 15778 15774 15709 15789 15791
+ 8313 15377
+ 9529 15780
= 15793 15794
spec 15786 15345 15787
spec 15795 15759 15796
subst 15773 15775 15710 15792 15797
refl 15769
law 15799
subst 15772 15768 15710 15798 15800
+ 8313 8
+ 5 15780
= 15802 15803
spec 15786 1 15787
spec 15804 15760 15805
subst 15767 15769 15711 15801 15806
+ 15346 15468
+ 8293 15808
+ 15704 15471
+ 8313 15810
= 15811 15780
= 15810 1
+ 8821 112
+ 15345 15814
+ 1 15815
+ 5081 15816
+ 6147 127
+ 9529 15818
+ 5 15819
+ 5083 15820
= 15821 1
+ 5081 15815
+ 1 15823
+ 5083 15819
+ 5 15825
= 15826 8
= 15825 1
+ 5081 15814
+ 15345 15829
+ 5083 15818
+ 9529 15831
= 15832 15377
+ 5083 15384
+ 6147 15393
= 15834 15835
+ 7738 8
+ 5 7754
= 15837 15838
all 15839
spec 34 5081 2043
spec 15840 8821 15841
spec 15836 112 15842
refl 15830
law 15844
subst 15833 15829 15759 15843 15845
+ 5083 15377
+ 9529 15393
= 15847 15848
spec 15840 15345 15841
spec 15849 15814 15850
subst 15828 15830 15760 15846 15851
refl 15824
law 15853
subst 15827 15823 15760 15852 15854
+ 5083 8
+ 5 15393
= 15856 15857
spec 15840 1 15841
spec 15858 15815 15859
subst 15822 15824 15761 15855 15860
+ 112 15468
+ 5081 15862
+ 127 15471
+ 5083 15864
= 15865 15393
= 15864 1
+ 112 15467
+ 1 15868
+ 127 15470
+ 5 15870
= 15871 8
= 15870 1
+ 112 8821
+ 15345 15874
+ 127 6147
+ 9529 15876
= 15877 15377
= 128 10432
spec 15 112 2043
spec 15879 8821 15880
refl 15875
law 15882
subst 15878 15874 15814 15881 15883
+ 127 15377
+ 9529 128
= 15885 15886
+ 435 8
+ 5 2051
= 15888 15889
all 15890
spec 34 112 2043
spec 15891 15345 15892
spec 15887 8821 15893
subst 15873 15875 15815 15884 15894
refl 15869
law 15896
subst 15872 15868 15815 15895 15897
+ 5 128
= 7782 15899
spec 15891 1 15892
spec 15900 15467 15901
subst 15867 15869 15816 15898 15902
refl 15863
law 15904
subst 15866 15862 15816 15903 15905
+ 15704 1
+ 5083 128
= 15907 15908
+ 7738 5
+ 15910 1
= 15911 15837
all 15912
spec 23 5081 2043
spec 15913 112 15914
spec 15909 15468 15915
subst 15813 15863 15817 15906 15916
subst 15813 15817 15761 15861 15917
refl 15809
law 15919
subst 15812 15808 15761 15918 15920
+ 15705 1
+ 8313 15907
= 15922 15923
spec 15400 15346 15401
spec 15924 15468 15925
subst 15758 15809 15762 15921 15926
subst 15758 15762 15711 15807 15927
refl 15754
law 15929
subst 15757 15753 15711 15928 15930
+ 15706 1
+ 17 15922
= 15932 15933
spec 15412 15347 15413
spec 15934 15468 15935
subst 15708 15754 15712 15931 15936
subst 15708 15712 15351 15752 15937
+ 15348 14177
+ 15706 15337
= 15940 15932
= 15337 1
* 15460 1
* 15464 5
= 15944 1
* 15459 1
+ 55 15946
* 15463 5
+ 233 15948
= 15949 1
+ 1 15946
+ 5 15948
= 15952 8
= 15948 1
* 8292 1
+ 15955 8829
* 8284 5
+ 15957 6155
= 15958 1
+ 15345 8829
+ 9529 6155
= 15961 15377
refl 15960
law 15963
subst 15962 8829 8821 8834 15964
= 15958 9493
= 15957 1
* 127 8821
* 435 6147
= 15969 1
* 8870 435
* 5081 1
* 5 8829
= 15972 15973
spec 85 127 8826
spec 15974 435 15975
* 8792 435
* 5094 583
= 15978 5074
= 8829 8821
spec 66 127 2043
spec 15980 1 15981
refl 15977
law 15983
subst 15979 8792 8870 15982 15984
= 1 15978
spec 9208 1 9209
spec 8776 435 15987
subst 15986 15977 15968 15988 15984
subst 15970 15977 15971 15985 15989
subst 15970 15971 15345 15976 15990
* 127 8829
* 435 6155
= 15993 8829
refl 15992
law 15995
subst 15994 8829 8821 8834 15996
spec 9703 1 9704
subst 15967 15992 15968 15997 15998
subst 15967 15968 15345 15991 15999
refl 15956
law 16001
subst 15966 15955 15345 16000 16002
subst 15959 15960 15467 15965 16003
* 15463 1
+ 9701 5047
= 16005 16006
* 15610 1
+ 9727 59
= 16008 16009
all 16010
spec 80 8292 2043
spec 16011 435 16012
spec 16007 1 16013
subst 15954 15956 15467 16004 16014
refl 15951
law 16016
subst 15953 15946 15467 16015 16017
+ 1 15948
= 15949 16019
refl 15947
law 16021
subst 16020 55 1 9495 16022
subst 15950 15951 15468 16018 16023
* 15464 1
+ 55 16005
= 16025 16026
spec 7709 15459 7710
spec 16027 1 16028
subst 15945 15947 15468 16024 16029
= 15337 64
subst 16031 13593 15460 15687 15340
subst 15942 15943 15468 16030 16032
refl 15939
law 16034
subst 15941 14177 15468 16033 16035
+ 1 15337
= 15343 16037
= 15334 1
= 15334 10432
= 15333 1
= 15333 70
refl 15330
law 16043
subst 16042 13593 15460 15687 16044
subst 16041 15494 15355 15534 16045
refl 15331
law 16047
subst 16040 15330 15355 16046 16048
subst 16039 15380 15348 15416 16049
+ 15331 14177
refl 16051
law 16052
subst 16038 15331 15348 16050 16053
subst 15344 15939 15703 16036 16054
subst 15344 15703 15351 15938 16055
subst 15344 15351 15324 15702 16056
subst 15336 14177 17 15342 16057
subst 15329 15331 583 15332 16058
mp 15325 15326 16059
intro 16060
mp 15322 2043 16061
intro 16062
gen 16063
mp 15317 2043 16064
intro 16065
dne 16066
mp 15314 2043 16067
intro 16068
gen 16069
mp 536 15309 16070
intro 16071
dne 16072
mp 550 15303 16073
intro 16074
intro 16075
intro 16076
gen 16077
gen 16078
gen 16079
gen 16080
gen 16081
mp 560 15296 16082
intro 16083
+ 10132 17
* 737 16085
+ 112 16086
= 16087 1
* 1 5066
* 112 112
* 17 16090
* 1 16091
+ 17 5066
+ 5 16093
+ 16092 16094
+ 16089 16095
+ 8280 16096
+ 64 16097
* 5 16085
+ 16099 112
* 16100 632
+ 16101 17
= 1 16102
= 16102 1
+ 16092 16093
+ 16089 16105
+ 8280 16106
+ 64 16107
+ 16108 5
* 112 127
* 5 16110
* 127 127
* 112 16112
* 5 16113
+ 112 16110
+ 16114 16115
+ 16111 16116
+ 8326 16117
+ 5064 16118
+ 16119 17
= 16120 1
+ 16107 5
+ 64 16122
+ 16118 17
+ 5064 16124
= 16125 9045
= 16124 1
+ 16106 5
+ 8280 16128
+ 16117 17
+ 8326 16130
= 16131 8355
= 16130 1
+ 16105 5
+ 16089 16134
+ 16116 17
+ 16111 16136
+ 16111 1
= 16137 16138
= 16136 1
+ 16093 5
+ 16092 16141
+ 16115 17
+ 16114 16143
+ 16114 1
= 16144 16145
= 16143 1
+ 5 5066
+ 17 16148
+ 112 25
+ 17 113
= 16150 16151
all 15900
spec 34 17 2043
spec 16153 5 16154
spec 16152 5066 16155
+ 17 9023
+ 16110 17
+ 112 16158
= 16159 113
+ 16110 1
+ 1 16110
= 16161 16162
spec 15 5066 2043
spec 16163 5 16164
refl 16157
law 16166
subst 16160 9023 16148 16165 16167
+ 16115 1
+ 112 16161
= 16169 16170
spec 7784 5066 7785
spec 16171 5 16172
subst 16147 16157 16149 16168 16173
subst 16147 16149 16094 16156 16174
refl 16142
law 16176
subst 16146 16141 16094 16175 16177
+ 16116 1
+ 16114 16169
= 16179 16180
* 435 435
* 127 16182
* 17 16183
+ 16184 5
+ 16185 1
+ 16184 8
= 16186 16187
all 16188
spec 23 16092 2043
spec 16189 16093 16190
spec 16181 5 16191
subst 16140 16142 16095 16178 16192
refl 16135
law 16194
subst 16139 16134 16095 16193 16195
+ 16117 1
+ 16111 16179
= 16197 16198
* 17 8292
+ 16200 5
+ 16201 1
+ 16200 8
= 16202 16203
all 16204
spec 23 16089 2043
spec 16205 16105 16206
spec 16199 5 16207
subst 16133 16135 16096 16196 16208
refl 16129
law 16210
subst 16132 16128 16096 16209 16211
+ 16118 1
+ 8326 16197
= 16213 16214
spec 8731 16106 8732
spec 16215 5 16216
subst 16127 16129 16097 16212 16217
refl 16123
law 16219
subst 16126 16122 16097 16218 16220
+ 16119 1
+ 5064 16213
= 16222 16223
spec 9958 16107 9959
spec 16224 5 16225
subst 16121 16123 16098 16221 16226
= 16102 42
= 16101 1
+ 16089 17
+ 64 16230
+ 51 112
* 16231 16232
+ 16111 112
+ 5064 16234
* 16235 15639
= 16236 1
+ 64 8280
+ 16238 16106
+ 5064 8326
+ 16240 1
+ 5064 8355
= 16241 16242
spec 9958 8280 9959
spec 16243 16106 16244
* 64 16232
* 16230 16232
+ 16246 16247
* 5064 15639
* 16234 15639
+ 16249 16250
= 16251 1
+ 16238 16247
+ 16240 16250
= 16254 16241
= 16250 1
+ 16089 16092
+ 16257 16093
+ 16111 16114
+ 16259 1
+ 16111 16145
= 16260 16261
spec 16205 16092 16206
spec 16262 16093 16263
* 16089 16232
* 17 16232
+ 16265 16266
* 16111 15639
* 112 15639
+ 16268 16269
= 16270 1
+ 16257 16266
+ 16259 16269
= 16273 16260
= 16269 1
+ 15506 5066
* 112 51
+ 16277 16110
= 16278 16162
spec 53 17 2043
refl 16276
law 16281
subst 16279 15506 17 16280 16282
* 112 302
+ 16277 324
= 16284 16285
* 127 8
* 127 5
+ 16288 8792
= 16287 16289
all 16290
spec 74 17 2043
spec 16291 51 16292
spec 16286 112 16293
subst 16275 16276 16093 16283 16294
refl 16272
law 16296
subst 16274 16266 16093 16295 16297
+ 1 16269
= 16270 16299
= 16268 1
* 16089 51
* 16089 112
+ 16302 16303
* 16111 51
* 16111 127
+ 16305 16306
= 16307 1
+ 16089 16303
+ 16111 16306
= 16310 16138
= 16306 1
* 5066 112
* 1 16313
* 16110 127
* 5 16315
= 16316 59
* 16110 1
* 112 8792
= 16318 16319
* 16288 1
* 127 59
= 16321 16322
all 16323
spec 86 17 2043
spec 16324 112 16325
spec 16320 112 16326
refl 16314
law 16328
subst 16317 16313 16091 16327 16329
* 16111 1
* 5 16318
= 16331 16332
spec 85 5066 8826
spec 16333 112 16334
subst 16312 16314 16092 16330 16335
refl 16309
law 16337
subst 16311 16303 16092 16336 16338
+ 1 16306
= 16307 16340
spec 53 16089 2043
refl 16304
law 16343
subst 16341 16302 16089 16342 16344
subst 16308 16309 16257 16339 16345
* 16111 302
+ 16305 16331
= 16347 16348
* 16200 8
* 16200 5
* 16200 1
+ 16351 16352
= 16350 16353
all 16354
spec 74 16089 2043
spec 16355 51 16356
spec 16349 112 16357
subst 16301 16304 16257 16346 16358
refl 16267
law 16360
subst 16300 16265 16257 16359 16361
subst 16271 16272 16258 16298 16362
* 16234 1
+ 16331 324
= 16364 16365
* 16201 1
+ 16352 59
= 16367 16368
all 16369
spec 80 16089 2043
spec 16370 17 16371
spec 16366 16232 16372
subst 16256 16267 16258 16363 16373
subst 16256 16258 16106 16264 16374
refl 16253
law 16376
subst 16255 16247 16106 16375 16377
+ 1 16250
= 16251 16379
= 16249 1
* 64 51
+ 16382 8970
* 5064 51
+ 16384 8973
= 16385 1
+ 64 8970
+ 5064 8973
= 16388 9045
refl 16387
law 16390
subst 16389 8970 8280 9015 16391
+ 1 8973
= 16385 16393
spec 53 64 2043
refl 16383
law 16396
subst 16394 16382 64 16395 16397
subst 16386 16387 16238 16392 16398
* 5064 302
+ 16384 9011
= 16400 16401
spec 9918 51 9919
spec 16402 112 16403
subst 16381 16383 16238 16399 16404
refl 16248
law 16406
subst 16380 16246 16238 16405 16407
subst 16252 16253 16239 16378 16408
* 16235 1
+ 9011 16364
= 16410 16411
spec 9027 16230 9028
spec 16412 16232 16413
subst 16237 16248 16239 16409 16414
subst 16237 16239 16108 16245 16415
* 16231 369
* 16235 632
= 16418 16410
= 632 1
+ 112 51
spec 15879 51 15880
= 1 15661
= 15661 1
s 4667
= 15665 193
add0 112
law 16427
refl 16425
law 16429
subst 16426 4667 112 16428 16430
addS 112 0
law 16432
subst 16424 16425 369 16431 16433
refl 16421
law 16435
subst 16423 16421 369 16434 16436
subst 16420 16421 16232 16422 16437
refl 16417
law 16439
subst 16419 369 16232 16438 16440
* 1 632
= 16101 16442
= 16100 1
+ 64 16089
+ 16445 17
+ 5064 16111
+ 16447 1
+ 5064 16138
= 16448 16449
spec 9958 16089 9959
spec 16450 17 16451
= 16100 13303
= 16099 1
* 1 16148
* 5 25
+ 5064 59
= 16456 16457
spec 73 5 15552
spec 16458 5066 16459
= 16099 59
= 16085 1
= 16085 42
= 8792 8870
spec 66 112 2043
spec 16464 17 16465
refl 516
law 16467
subst 16463 419 5066 16466 16468
subst 16462 9023 16148 16165 16469
refl 519
law 16471
subst 16461 516 16148 16470 16472
subst 16454 16455 16445 16460 16473
refl 520
law 16475
subst 16453 519 16445 16474 16476
subst 16444 16446 16231 16452 16477
refl 521
law 16479
subst 16443 520 16231 16478 16480
subst 16229 16417 16233 16441 16481
subst 16229 16233 16108 16416 16482
refl 522
law 16484
subst 16228 521 16108 16483 16485
subst 16104 16109 16098 16227 16486
subst 16103 522 16098 16487 16485
+ 16092 16148
+ 16089 16489
+ 8280 16490
+ 64 16491
+ 17 16492
+ 17 16110
+ 16114 16494
+ 16111 16495
+ 8326 16496
+ 5064 16497
+ 112 16498
= 16499 1
+ 17 16491
+ 64 16501
+ 112 16497
+ 5064 16503
= 16504 9045
= 16503 1
+ 17 16490
+ 8280 16507
+ 112 16496
+ 8326 16509
= 16510 8355
= 16509 1
+ 17 16489
+ 16089 16513
+ 112 16495
+ 16111 16515
= 16516 16138
= 16515 1
+ 16092 16149
+ 112 16494
+ 16114 16520
= 16521 16145
refl 16519
law 16523
subst 16522 16149 16094 16156 16524
+ 112 16145
+ 16114 113
= 16526 16527
spec 16153 16092 16154
spec 16528 16148 16529
subst 16518 16519 16095 16525 16530
refl 16514
law 16532
subst 16517 16513 16095 16531 16533
+ 112 16138
+ 16111 113
= 16535 16536
spec 16153 16089 16154
spec 16537 16489 16538
subst 16512 16514 16096 16534 16539
refl 16508
law 16541
subst 16511 16507 16096 16540 16542
+ 112 8355
+ 8326 113
= 16544 16545
spec 16153 8280 16154
spec 16546 16490 16547
subst 16506 16508 16097 16543 16548
refl 16502
law 16550
subst 16505 16501 16097 16549 16551
+ 112 9045
+ 5064 113
= 16553 16554
spec 16153 64 16154
spec 16555 16491 16556
subst 16500 16502 16098 16552 16557
= 16087 113
= 16086 1
+ 1 5098
+ 51 16561
* 16562 16148
+ 5 8290
+ 51 16564
* 16565 16494
= 16566 1
+ 8280 16257
+ 64 16568
+ 16148 16569
+ 8326 16259
+ 5064 16571
+ 16494 16572
= 16573 1
+ 16092 5066
+ 16089 16575
+ 8280 16576
+ 64 16577
+ 5 16578
+ 16114 16110
+ 16111 16580
+ 8326 16581
+ 5064 16582
+ 17 16583
= 16584 1
+ 5 16577
+ 64 16586
+ 17 16582
+ 5064 16588
= 16589 9045
= 16588 1
+ 5 16576
+ 8280 16592
+ 17 16581
+ 8326 16594
= 16595 8355
= 16594 1
+ 5 16575
+ 16089 16598
+ 17 16580
+ 16111 16600
= 16601 16138
+ 17 16145
+ 16114 25
= 16603 16604
spec 15734 16092 15735
spec 16605 5066 16606
refl 16599
law 16608
subst 16602 16598 16489 16607 16609
+ 17 16138
+ 16111 25
= 16611 16612
spec 15734 16089 15735
spec 16613 16575 16614
subst 16597 16599 16490 16610 16615
refl 16593
law 16617
subst 16596 16592 16490 16616 16618
+ 17 8355
+ 8326 25
= 16620 16621
spec 15734 8280 15735
spec 16622 16576 16623
subst 16591 16593 16491 16619 16624
refl 16587
law 16626
subst 16590 16586 16491 16625 16627
+ 17 9045
+ 5064 25
= 16629 16630
spec 15734 64 15735
spec 16631 16577 16632
subst 16585 16587 16492 16628 16633
+ 5066 16569
+ 5 16635
+ 16110 16572
+ 17 16637
= 16638 25
= 16637 1
+ 5066 16568
+ 64 16641
+ 16110 16571
+ 5064 16643
= 16644 9045
= 16643 1
+ 5066 16257
+ 8280 16647
+ 16110 16259
+ 8326 16649
= 16650 8355
= 16649 1
+ 5066 16092
+ 16089 16653
+ 16110 16114
+ 16111 16655
= 16656 16138
spec 16163 16092 16164
refl 16654
law 16659
subst 16657 16653 16575 16658 16660
+ 16110 16138
+ 16111 16161
= 16662 16663
+ 8292 8
+ 8292 1
+ 5 16666
= 16665 16667
all 16668
spec 34 5066 2043
spec 16669 16089 16670
spec 16664 16092 16671
subst 16652 16654 16576 16661 16672
refl 16648
law 16674
subst 16651 16647 16576 16673 16675
+ 16110 8355
+ 8326 16161
= 16677 16678
spec 16669 8280 16670
spec 16679 16257 16680
subst 16646 16648 16577 16676 16681
refl 16642
law 16683
subst 16645 16641 16577 16682 16684
+ 16110 9045
+ 5064 16161
= 16686 16687
spec 16669 64 16670
spec 16688 16568 16689
subst 16640 16642 16578 16685 16690
refl 16636
law 16692
subst 16639 16635 16578 16691 16693
+ 16494 1
+ 17 16161
= 16695 16696
spec 15412 5066 15413
spec 16697 16569 16698
subst 16574 16636 16579 16694 16699
subst 16574 16579 16492 16634 16700
* 51 16148
* 16561 16148
+ 16702 16703
* 51 16494
* 16564 16494
+ 16705 16706
= 16707 1
+ 16148 16703
+ 16494 16706
= 16710 16695
= 16706 1
+ 8280 16092
+ 16445 16713
+ 8326 16114
+ 16447 16715
= 16716 1
+ 16089 16713
+ 64 16718
+ 16111 16715
+ 5064 16720
= 16721 9045
+ 16111 8355
+ 8326 16138
= 16723 16724
+ 16200 1
+ 5 16726
= 16203 16727
all 16728
spec 34 16089 2043
spec 16729 8280 16730
spec 16725 16092 16731
refl 16719
law 16733
subst 16722 16718 16568 16732 16734
spec 16450 16713 16451
subst 16717 16719 16569 16735 16736
* 5098 16148
+ 16455 16738
* 5 16494
* 8290 16494
+ 16740 16741
= 16742 1
+ 16445 16738
+ 16447 16741
= 16745 16448
= 16741 1
* 5098 5
* 5098 5066
+ 16748 16749
* 8290 17
* 8290 16110
+ 16751 16752
= 16753 1
+ 8280 16749
+ 8326 16752
= 16756 8355
= 16752 1
* 112 5066
* 1 16759
* 127 16110
* 5 16761
= 16762 59
= 16761 1
* 419 112
* 10132 127
= 16766 8870
refl 16765
law 16768
subst 16767 419 5066 16466 16769
= 1 16766
* 10132 1
* 127 324
= 16772 16773
spec 8777 17 8778
spec 16774 112 16775
subst 16771 16765 16759 16776 16769
subst 16764 16765 16313 16770 16777
subst 16764 16313 16091 16327 16778
refl 16760
law 16780
subst 16763 16759 16091 16779 16781
* 8290 1
* 5 8792
= 16783 16784
spec 85 112 8826
spec 16785 5066 16786
subst 16758 16760 16092 16782 16787
refl 16755
law 16789
subst 16757 16749 16092 16788 16790
+ 1 16752
= 16753 16792
= 16751 1
* 1 148
* 5 146
= 16796 59
spec 16464 5 16465
refl 16795
law 16799
subst 16797 148 8279 16798 16800
spec 16785 5 16786
subst 16794 16795 8280 16801 16802
refl 16750
law 16804
subst 16793 16748 8280 16803 16805
subst 16754 16755 16713 16791 16806
* 8290 25
+ 16751 16783
= 16808 16809
* 5059 8
* 5059 5
* 5059 1
+ 16812 16813
= 16811 16814
all 16815
spec 74 5098 2043
spec 16816 5 16817
spec 16810 5066 16818
subst 16747 16750 16713 16807 16819
refl 16744
law 16821
subst 16746 16738 16713 16820 16822
+ 1 16741
= 16742 16824
refl 16739
law 16826
subst 16825 16455 16445 16460 16827
subst 16743 16744 16714 16823 16828
* 16564 1
+ 59 16783
= 16830 16831
spec 79 5098 15577
spec 16832 16148 16833
subst 16712 16739 16714 16829 16834
subst 16712 16714 16569 16737 16835
refl 16709
law 16837
subst 16711 16703 16569 16836 16838
+ 1 16706
= 16707 16840
= 16705 1
* 51 5066
+ 233 16843
* 51 16110
+ 7645 16845
= 16846 1
+ 5 16843
+ 17 16845
= 16849 25
spec 56 5066 2043
refl 16848
law 16852
subst 16850 16843 5066 16851 16853
+ 1 16845
= 16846 16855
refl 16844
law 16857
subst 16856 233 5 9114 16858
subst 16847 16848 16148 16854 16859
* 51 25
+ 7645 55
= 16861 16862
spec 8947 5 8948
spec 16863 5066 16864
subst 16842 16844 16148 16860 16865
refl 16704
law 16867
subst 16841 16702 16148 16866 16868
subst 16708 16709 16570 16839 16869
* 16565 1
+ 55 16830
= 16871 16872
spec 7709 16561 7710
spec 16873 16148 16874
subst 16567 16704 16570 16870 16875
subst 16567 16570 16492 16701 16876
* 16562 516
* 16565 16085
= 16879 16871
refl 16878
law 16881
subst 16880 516 16148 16470 16882
* 1 16085
= 16086 16884
= 737 1
+ 16561 51
+ 16564 51
= 16888 1
+ 51 5098
+ 1 16890
+ 5 302
= 16892 7345
spec 34 1 2043
spec 33 51 16894
spec 16893 5098 16895
+ 5098 51
+ 1 16897
+ 8290 51
+ 5 16899
= 16900 8
+ 8290 1
+ 1 8290
= 16902 16903
spec 15 5098 2043
spec 16904 51 16905
refl 16898
law 16907
subst 16901 16897 16890 16906 16908
+ 16564 1
+ 5 16902
= 16910 16911
spec 22 5098 15453
spec 16912 51 16913
subst 16889 16898 16891 16909 16914
subst 16889 16891 16562 16896 16915
s 16561
= 1 16888
+ 16561 0
s 16919
+ 16564 0
s 16921
= 16922 193
add0 16561
law 16924
refl 16920
law 16926
subst 16923 16919 16561 16925 16927
addS 16561 0
law 16929
subst 16889 16920 16917 16928 16930
refl 16887
law 16932
subst 16918 16887 16917 16931 16933
= 737 193
= 639 1
* 16232 1
* 15639 5
= 16938 1
+ 55 324
+ 233 16288
= 16941 1
+ 1 324
+ 5 16288
= 16944 8
spec 16464 1 16465
refl 16943
law 16947
subst 16945 324 5098 16946 16948
+ 1 16288
= 16941 16950
refl 16940
law 16952
subst 16951 55 1 9495 16953
subst 16942 16943 16561 16949 16954
* 15639 1
+ 55 8792
= 16956 16957
spec 7709 112 7710
spec 16958 1 16959
subst 16939 16940 16561 16955 16960
= 639 64
refl 374
law 16963
subst 16962 369 16232 16438 16964
subst 16936 16937 16561 16961 16965
refl 515
law 16967
subst 16935 374 16561 16966 16968
subst 16886 16917 16887 16934 16969
subst 16886 16887 16562 16916 16970
refl 517
law 16972
subst 16885 515 16562 16971 16973
subst 16560 16878 16563 16883 16974
subst 16560 16563 16492 16877 16975
refl 518
law 16977
subst 16559 517 16492 16976 16978
subst 16088 16493 16098 16558 16979
subst 16088 16098 522 16488 16980
gen 16981
gen 16982
gen 16983
gen 16984
mp 527 16084 16985
intro 16986
imp 494 14890
all 16988
imp 16989 89
all 16990
imp 16991 89
imp 204 16992
all 16993
spec 16993 1 2043
spec 92 1 2043
mp 92 16995 16996
intro 16997
imp 373 14890
all 16999
imp 17000 89
all 17001
imp 17002 89
imp 450 17003
imp 16993 17004
all 17005
imp 1230 505
all 17007
imp 17008 89
all 17009
imp 17010 89
imp 97 17011
ind 16993
* 6 112
s 17014
* 17015 1
* 253 0
s 17017
= 17016 17018
imp 17019 89
all 17020
imp 17021 89
imp 1230 17022
all 17023
spec 17009 0 2043
spec 181 1 2043
imp 97 186
imp 251 17027
all 11838
spec 125 193 2043
spec 17029 0 17030
spec 17028 1 17031
mp 1230 17032 2043
mp 97 17033 2489
mp 180 17026 17034
intro 17035
dne 17036
intro 17037
gen 17038
mp 17024 17025 17039
intro 17040
intro 17041
mp 17012 17013 17042
spec 14136 5 14137
mp 102 17044 14139
mp 450 17045 2043
mp 204 2043 17046
* 13628 17
s 17048
= 14900 17049
imp 17050 89
all 17051
imp 17052 89
imp 4474 17053
all 17054
imp 17055 89
all 17056
imp 17057 89
* 455 5
= 17059 15091
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
* 585 5
= 17066 15102
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 4431 17073
imp 4263 17074
imp 13626 17075
imp 13619 17076
imp 13188 13676
imp 315 17078
all 17079
* 756 5
s 15127
= 17081 17082
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
imp 450 17089
imp 2156 17090
imp 17080 17091
imp 13672 17092
all 17093
= 302 590
imp 17095 89
all 17096
imp 17097 89
= 59 761
imp 17099 89
all 17100
imp 17101 89
imp 434 17102
imp 315 17103
all 17104
* 789 5
* 12912 1
s 17107
= 17106 17108
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 450 17115
imp 446 17116
imp 17105 17117
imp 17098 17118
all 17119
all 17120
spec 471 112 2043
spec 17121 17 17122
spec 17094 17 17123
spec 17077 5 17124
mp 430 17125 2043
mp 442 17126 2043
spec 92 17 2043
mp 4207 17127 17128
mp 811 17129 2043
= 7 634
imp 17131 89
all 17132
imp 17133 89
* 15232 17
s 17135
= 15264 17136
imp 17137 89
all 17138
imp 17139 89
imp 17134 17140
all 17141
imp 17142 89
all 17143
imp 17144 89
= 7 844
imp 17146 89
all 17147
imp 17148 89
* 13889 1
* 13920 17
s 17151
= 17150 17152
imp 17153 89
all 17154
imp 17155 89
imp 17149 17156
all 17157
imp 17158 89
all 17159
imp 17160 89
* 127 17136
+ 17162 17
* 15232 17163
s 17164
= 15264 17165
imp 17166 89
all 17167
imp 17168 89
imp 17134 17169
all 17170
* 17 15091
+ 17172 1
spec 17159 17173 2043
* 789 1
= 17175 5
imp 17176 89
all 17177
imp 17178 89
s 15337
* 14949 17180
* 112 17180
+ 17182 5
* 13628 17183
s 17184
= 1 17165
* 15232 1
s 17187
* 127 17188
+ 17189 1
* 15232 17190
s 17191
* 15234 17188
= 17192 17193
* 13920 1
s 17195
* 5 17196
+ 17197 1
* 13920 17198
s 17199
* 13920 5
s 17201
* 17202 17196
= 17200 17203
all 17204
spec 482 13628 2043
spec 17205 112 17206
spec 17194 5 17207
refl 17185
law 17209
subst 17186 17185 17181 17208 17210
imp 2852 89
* 15234 17136
= 15264 17213
imp 17214 89
all 17215
imp 17216 89
* 13920 435
s 17218
= 17175 17219
imp 17220 89
all 17221
imp 17222 89
* 17219 5
= 17175 17224
imp 17225 89
all 17226
imp 17227 89
imp 17223 17228
= 15184 17
imp 17230 89
all 17231
imp 17232 89
= 15184 69
imp 17234 89
all 17235
imp 17236 89
imp 17233 17237
all 17238
* 193 583
s 17240
spec 335 17241 2043
spec 17239 14949 17242
spec 17229 17180 17243
= 7 435
imp 17245 89
all 17246
imp 17247 89
= 17150 17219
imp 17249 89
all 17250
imp 17251 89
imp 15261 17252
spec 17253 1 2043
spec 209 127 14837
spec 338 1 2043
spec 337 127 17256
mp 17134 17257 2043
mp 3506 17255 17258
mp 17212 17259 2043
mp 17248 17254 17260
mp 15268 17244 17261
mp 17217 2043 17262
intro 17263
* 13920 112
s 17265
* 17219 17266
= 17150 17267
imp 17268 89
all 17269
imp 17270 89
subst 2525 1 127 2043 2527
* 844 761
s 17273
* 17274 1
= 17275 5
imp 17276 89
all 17277
imp 17278 89
* 17180 14949
= 1 17213
* 15234 1
* 1 15234
= 17282 17283
spec 66 14949 2043
spec 17284 17180 17285
refl 17181
law 17287
subst 17281 17181 17280 17286 17288
* 12882 1
= 17290 17136
imp 17291 89
all 17292
imp 17293 89
= 17275 17266
imp 17295 89
all 17296
imp 17297 89
* 17266 5
= 17275 17299
imp 17300 89
all 17301
imp 17302 89
imp 17298 17303
* 938 794
s 17305
* 17306 1
= 17307 17
imp 17308 89
all 17309
imp 17310 89
= 17307 69
imp 17312 89
all 17313
imp 17314 89
imp 17311 17315
all 17316
spec 335 12853 2043
spec 17317 17180 17318
spec 17304 14949 17319
* 12853 17
= 17321 17180
spec 17292 17 2043
mp 17322 17323 2043
intro 17324
mp 17294 17320 17325
subst 17279 17280 17181 17289 17326
subst 17271 127 1 17272 17327
mp 17217 2043 17328
intro 17329
mp 17212 17264 17330
intro 17331
dne 17332
subst 17179 17181 17185 17211 17333
intro 17334
gen 17335
mp 17171 17174 17336
intro 17337
mp 17161 2043 17338
intro 17339
gen 17340
mp 17062 2043 17341
intro 17342
dne 17343
mp 17145 2043 17344
intro 17345
gen 17346
mp 17065 17130 17347
intro 17348
dne 17349
mp 17058 2043 17350
intro 17351
gen 17352
mp 16991 17047 17353
intro 17354
dne 17355
intro 17356
intro 17357
gen 17358
mp 17006 17043 17359
mp 16994 16998 17360
intro 17361
intro 17362
gen 17363
gen 17364
mp 514 16987 17365
intro 17366
s 148
* 17 17368
+ 17369 5
* 112 17370
s 17371
= 17372 1
* 17 17
* 5 17374
* 1 17375
+ 9056 5064
+ 17376 17377
+ 51 17378
s 419
* 17380 17368
= 1 17381
= 17381 1
+ 51 5064
+ 51 9056
* 17384 17385
+ 51 5066
+ 51 8279
* 17387 17388
= 17389 1
+ 17376 5064
+ 17385 17391
* 5 16091
+ 17393 5066
+ 17388 17394
= 17395 1
+ 9056 17391
+ 51 17397
+ 8279 17394
+ 51 17399
= 17400 302
+ 17393 1
+ 8279 17402
+ 8279 1
+ 17393 17404
= 17403 17405
+ 8325 8
+ 8325 1
+ 5 17408
= 17407 17409
all 17410
spec 34 9056 2043
spec 17411 17376 17412
spec 17406 5064 17413
refl 17398
law 17415
subst 17401 17397 17378 17414 17416
+ 17388 1
+ 51 17404
= 17418 17419
spec 7347 9056 7348
spec 17420 17391 17421
subst 17396 17398 17379 17417 17422
* 51 17385
* 5064 17385
+ 17424 17425
* 51 17388
* 5066 17388
+ 17427 17428
= 17429 1
+ 17385 17425
+ 17388 17428
= 17432 17418
= 17428 1
+ 5064 17376
+ 5066 1
+ 1 5066
= 17436 17437
spec 15 5064 2043
spec 17438 17376 17439
* 5064 9056
+ 16384 17441
* 5066 51
* 5066 8279
+ 17443 17444
= 17445 1
+ 5064 17441
+ 5066 17444
= 17448 17436
= 17444 1
* 1 17374
* 5 17451
* 5 16090
* 17 17453
= 17454 1
* 64 17374
spec 9013 17374 9014
* 59 17374
* 69 16090
* 1 16090
= 17459 17460
refl 17458
law 17462
subst 17461 59 64 9059 17463
= 1 17459
spec 84 17374 9064
subst 17465 17458 17452 17466 17463
subst 17455 17458 17456 17464 17467
subst 17455 17456 17376 17457 17468
* 17 9056
* 5 17470
* 112 8279
* 17 17472
= 17473 70
= 17472 1
* 9056 17
* 8279 1
* 5 324
= 17477 17478
spec 85 17 8826
spec 17479 17 17480
* 70 17
* 148 112
= 17483 5098
spec 5121 1 5122
refl 17482
law 17486
subst 17484 70 9056 17485 17487
= 1 17483
spec 16324 1 16325
spec 5089 17 17490
subst 17489 17482 17470 17491 17487
subst 17475 17482 17476 17488 17492
subst 17475 17476 17451 17481 17493
refl 17471
law 17495
subst 17474 17470 17451 17494 17496
spec 5132 9056 5133
subst 17450 17471 17452 17497 17498
subst 17450 17452 17376 17469 17499
refl 17447
law 17501
subst 17449 17441 17376 17500 17502
+ 1 17444
= 17445 17504
spec 53 5064 2043
refl 17442
law 17507
subst 17505 16384 5064 17506 17508
subst 17446 17447 17435 17503 17509
* 5066 302
+ 17443 5130
= 17511 17512
* 16110 8
* 16110 5
+ 17515 16318
= 17514 17516
all 17517
spec 74 5064 2043
spec 17518 51 17519
spec 17513 9056 17520
subst 17434 17442 17435 17510 17521
subst 17434 17435 17391 17440 17522
refl 17431
law 17524
subst 17433 17425 17391 17523 17525
+ 1 17428
= 17429 17527
= 17427 1
* 51 51
* 51 9056
+ 17530 17531
* 51 8279
+ 17530 17533
= 17534 1
+ 51 17531
+ 51 17533
= 17537 302
spec 56 9056 2043
refl 17536
law 17540
subst 17538 17531 9056 17539 17541
+ 1 17533
= 17534 17543
spec 56 51 2043
refl 17532
law 17546
subst 17544 17530 51 17545 17547
subst 17535 17536 17385 17542 17548
* 51 302
+ 17530 55
= 17550 17551
spec 8947 51 8948
spec 17552 9056 17553
subst 17529 17532 17385 17549 17554
refl 17426
law 17556
subst 17528 17424 17385 17555 17557
subst 17430 17431 17392 17526 17558
* 17387 1
+ 55 5130
= 17560 17561
spec 7709 5064 7710
spec 17562 17385 17563
subst 17390 17426 17392 17559 17564
subst 17390 17392 17379 17423 17565
* 17384 473
* 17387 17368
= 17568 17560
= 17368 1
+ 9056 51
+ 1 8279
= 17404 17572
spec 15 9056 2043
spec 17573 51 17574
s 9056
+ 8279 51
= 1 17577
= 17577 1
+ 9056 0
s 17580
+ 8279 0
s 17582
= 17583 193
add0 9056
law 17585
refl 17581
law 17587
subst 17584 17580 9056 17586 17588
addS 9056 0
law 17590
subst 17579 17581 17576 17589 17591
refl 17571
law 17593
subst 17578 17571 17576 17592 17594
= 17368 193
refl 473
law 17597
subst 17596 70 9056 17485 17598
subst 17570 17576 17571 17595 17599
subst 17570 17571 17385 17575 17600
refl 17567
law 17602
subst 17569 473 17385 17601 17603
* 1 17368
= 17381 17605
= 17380 1
+ 5064 51
spec 17438 51 17439
s 5064
+ 5066 51
= 1 17611
= 17611 1
+ 5064 0
s 17614
+ 5066 0
s 17616
= 17617 193
add0 5064
law 17619
refl 17615
law 17621
subst 17618 17614 5064 17620 17622
addS 5064 0
law 17624
subst 17613 17615 17610 17623 17625
refl 17608
law 17627
subst 17612 17608 17610 17626 17628
= 17380 193
refl 478
law 17631
subst 17630 69 5064 5123 17632
subst 17607 17610 17608 17629 17633
subst 17607 17608 17384 17609 17634
refl 479
law 17636
subst 17606 478 17384 17635 17637
subst 17383 17567 17386 17604 17638
subst 17383 17386 17379 17566 17639
subst 17382 479 17379 17640 17637
+ 17378 51
+ 8279 5066
+ 17393 17643
+ 17644 51
= 17645 1
+ 51 17377
+ 17376 17647
+ 17393 302
+ 51 17402
= 17649 17650
* 17 16113
+ 17652 8
+ 17652 1
+ 5 17654
= 17653 17655
all 17656
spec 34 17376 2043
spec 17657 51 17658
spec 17651 17377 17659
+ 17377 51
+ 17376 17661
+ 17643 51
+ 17393 17663
= 17664 17402
= 17663 1
+ 9056 17384
+ 8279 302
= 17668 17419
spec 17411 51 17412
spec 17669 5064 17670
+ 9056 17608
+ 8279 17611
= 17673 17404
refl 17672
law 17675
subst 17674 17608 17384 17609 17676
+ 17643 1
+ 8279 17436
= 17678 17679
+ 8325 5
+ 17681 1
= 17682 17407
all 17683
spec 23 9056 2043
spec 17684 5064 17685
spec 17680 51 17686
subst 17666 17672 17667 17677 17687
subst 17666 17667 17647 17671 17688
refl 17662
law 17690
subst 17665 17661 17647 17689 17691
+ 17644 1
+ 17393 17678
= 17693 17694
+ 17652 5
+ 17696 1
= 17697 17653
all 17698
spec 23 17376 2043
spec 17699 17377 17700
spec 17695 51 17701
subst 17646 17662 17648 17692 17702
subst 17646 17648 17379 17660 17703
s 17378
= 1 17645
+ 17378 0
s 17707
+ 17644 0
s 17709
= 17710 193
add0 17378
law 17712
refl 17708
law 17714
subst 17711 17707 17378 17713 17715
addS 17378 0
law 17717
subst 17646 17708 17705 17716 17718
refl 17642
law 17720
subst 17706 17642 17705 17719 17721
= 17372 193
= 17371 1
* 1 5064
+ 17725 5
+ 1 17726
* 17 17727
* 5 5066
+ 17729 17
+ 5 17730
* 112 17731
= 17732 1
* 17 17726
+ 70 17734
* 112 17730
+ 148 17736
= 17737 1
+ 9056 17734
+ 8279 17736
= 17740 17404
= 17736 1
* 17 17725
+ 17743 69
* 112 17729
+ 17745 419
= 17746 1
+ 17376 69
+ 17393 419
= 17749 17402
refl 17748
law 17751
subst 17750 69 5064 5123 17752
+ 1 419
= 17746 17754
= 17745 1
* 17 5064
* 1 17757
* 5 16759
= 17759 59
= 16759 1
* 5064 17
spec 5132 17 5133
* 69 17
= 16765 5098
refl 17764
law 17766
subst 17765 69 5064 5123 17767
= 1 16765
* 419 1
* 112 70
= 17770 17771
spec 16324 5 16325
spec 17772 17 17773
subst 17769 17764 17757 17774 17767
subst 17761 17764 17762 17768 17775
subst 17761 17762 17375 17763 17776
refl 17758
law 17778
subst 17760 17757 17375 17777 17779
* 9056 5064
spec 17479 5064 17480
* 70 5064
* 148 5066
= 17784 16089
refl 17783
law 17786
subst 17785 70 9056 17485 17787
= 1 17784
spec 5089 5064 17490
subst 17789 17783 17743 17790 17787
subst 17756 17783 17781 17788 17791
subst 17756 17781 17758 17782 17792
subst 17756 17758 17376 17780 17793
refl 17744
law 17795
subst 17755 17743 17376 17794 17796
subst 17747 17748 17391 17753 17797
+ 17729 1
* 112 17799
+ 17745 324
= 17800 17801
spec 16291 17725 16292
spec 17802 5 17803
subst 17742 17744 17391 17798 17804
refl 17739
law 17806
subst 17741 17734 17391 17805 17807
+ 1 17736
= 17737 17809
refl 17735
law 17811
subst 17810 70 9056 17485 17812
subst 17738 17739 17397 17808 17813
spec 16291 1 16292
spec 9476 17726 17815
subst 17733 17735 17397 17814 17816
subst 17733 17397 17378 17414 17817
= 17371 324
= 17370 1
+ 17726 1
+ 17730 5
= 17822 1
+ 17725 13
+ 17729 8
+ 5 17799
= 17825 17826
* 17 16110
+ 17828 8
+ 17828 1
+ 5 17830
= 17829 17831
all 17832
spec 34 17725 2043
spec 17833 1 17834
spec 17827 5 17835
+ 17725 8
+ 17729 18
= 17838 17799
refl 17837
law 17840
subst 17839 8 13 15692 17841
+ 17730 1
+ 17729 25
= 17843 17844
+ 17828 5
+ 17846 1
= 17847 17829
all 17848
spec 23 17725 2043
spec 17849 5 17850
spec 17845 1 17851
subst 17823 17837 17824 17842 17852
subst 17823 17824 17727 17836 17853
= 17370 13
= 17369 1
* 5 17385
* 17 17388
= 17858 1
+ 5 17725
spec 14863 17725 14864
* 5 9056
+ 4897 17862
* 17 8279
+ 15506 17864
= 17865 1
+ 5 17862
+ 17 17864
= 17868 25
= 17864 1
* 64 17
spec 9013 17 9014
* 59 17
* 69 112
= 17874 5098
refl 17873
law 17876
subst 17875 59 64 9059 17877
= 1 17874
spec 84 17 9064
subst 17879 17873 17862 17880 17877
subst 17870 17873 17871 17878 17881
subst 17870 17871 17725 17872 17882
refl 17867
law 17884
subst 17869 17862 17725 17883 17885
+ 1 17864
= 17865 17887
refl 17863
law 17889
subst 17888 4897 5 15524 17890
subst 17866 17867 17860 17886 17891
spec 15531 9056 15532
subst 17859 17863 17860 17892 17893
subst 17859 17860 17726 17861 17894
= 17369 70
refl 474
law 17897
subst 17896 473 17385 17601 17898
subst 17856 17857 17726 17895 17899
refl 475
law 17901
subst 17855 474 17726 17900 17902
subst 17820 17821 17727 17854 17903
refl 476
law 17905
subst 17819 475 17727 17904 17906
subst 17724 17728 17378 17818 17907
refl 477
law 17909
subst 17723 476 17378 17908 17910
subst 17373 17705 17642 17722 17911
subst 17373 17642 17379 17704 17912
subst 17373 17379 479 17641 17913
gen 17914
gen 17915
gen 17916
mp 483 17367 17917
intro 17918
* 12243 5
* 12853 1
s 17921
= 17920 17922
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
= 58 435
imp 17930 89
all 17931
spec 13625 193 2043
spec 306 1 2043
mp 306 17933 17934
imp 706 186
imp 13489 17936
spec 17029 17 17030
spec 17937 112 17938
+ 193 5
= 17940 17
spec 492 5 2043
+ 6 17
= 17943 1
+ 51 13
+ 168 5
= 1 17946
= 17946 1
+ 51 17
+ 17949 5
= 17950 1
+ 51 18
= 17952 302
refl 7345
law 17954
subst 17953 8 13 15692 17955
+ 17949 1
+ 51 25
= 17957 17958
spec 7347 5 7348
spec 17959 1 17960
subst 17951 7345 17945 17956 17961
= 17946 13
= 168 1
+ 5 51
spec 14863 51 14864
+ 17 51
= 1 17967
= 17967 1
s 4657
s 4659
= 17971 193
refl 17970
law 17973
subst 17972 4657 5 4892 17974
addS 5 0
law 17976
subst 17969 17970 6 17975 17977
refl 17965
law 17979
subst 17968 17965 6 17978 17980
subst 17964 17965 7343 17966 17981
refl 7
law 17983
subst 17963 6 7343 17982 17984
subst 17948 7344 17945 17962 17985
subst 17947 7 17945 17986 17984
+ 302 5
spec 7347 1 7348
spec 7346 5 17989
= 17943 42
= 6 1
+ 1 51
spec 15 1 2043
spec 14 51 17994
= 1 17965
= 17965 1
+ 1 0
s 17998
= 17970 193
add0 1
law 18001
refl 17999
law 18003
subst 18000 17998 1 18002 18004
addS 1 0
law 18006
subst 17997 17999 193 18005 18007
refl 17993
law 18009
subst 17996 17993 193 18008 18010
subst 17992 17993 302 17995 18011
refl 17940
law 18013
subst 17991 193 302 18012 18014
subst 17944 17988 17945 17990 18015
subst 17944 17945 7 17987 18016
subst 17944 7 17 2043 18017
mp 17941 17942 18018
intro 18019
mp 494 17939 18020
mp 1770 18021 2043
mp 4431 17935 18022
* 13771 5
s 17290
= 18024 18025
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
* 12243 1
* 12242 12242
* 12242 18034
s 18035
= 18033 18036
imp 18037 89
all 18038
= 302 12242
imp 18040 89
all 18041
imp 18042 89
spec 417 451 2043
spec 6328 435 6329
mp 6318 18045 6331
mp 13672 18046 2043
mp 18043 18044 18047
* 634 761
s 18049
* 18050 5
s 17275
= 18051 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
* 632 17
* 632 13770
* 18060 18061
+ 18062 5
* 13771 18063
= 18064 18025
imp 18065 89
all 18066
imp 18067 89
* 369 12242
* 10403 18069
+ 18070 1
spec 18057 18071 2043
* 12243 18071
* 12853 18070
s 18074
= 18073 18075
spec 18066 18070 2043
= 18064 1
* 12243 18070
+ 18079 18033
* 13771 18062
+ 18081 18024
= 18082 1
+ 18079 18036
* 13770 13770
* 13770 18085
s 18086
+ 18081 18087
= 18088 1
* 584 18070
s 18090
+ 18079 18091
* 12791 18062
s 18093
+ 18081 18094
= 18095 1
+ 12243 584
* 18097 18070
s 18098
+ 13771 12791
* 18100 18062
s 18101
* 1 18062
s 18103
= 18102 18104
= 1 12882
= 12882 1
+ 369 168
* 18108 583
s 18109
+ 632 369
* 18111 590
s 18112
= 18113 1
+ 12242 584
s 18115
= 1 18100
+ 13771 1
+ 13770 1
s 18119
= 18118 18120
spec 11 12242 2043
spec 18121 584 18122
refl 18097
law 18124
subst 18117 18097 18116 18123 18125
= 18113 193
* 18111 1
+ 642 374
= 18128 18129
+ 634 5
* 18131 1
+ 6460 59
= 18132 18133
all 18134
spec 80 369 2043
spec 18135 168 18136
spec 18130 583 18137
refl 18110
law 18139
subst 18127 18109 18115 18138 18140
subst 18114 18116 18097 18126 18141
s 6127
= 12882 18143
s 1455
= 1 18111
addS 369 17
law 18147
refl 18108
law 18149
subst 18146 18108 18145 18148 18150
= 634 193
+ 632 112
= 1 18153
refl 1455
law 18155
subst 18154 1455 127 2043 18156
refl 632
law 18158
subst 18152 127 1455 18157 18159
subst 15660 18145 18108 18151 18160
refl 12853
law 18162
subst 18144 632 18108 18161 18163
subst 18107 18110 18097 18142 18164
subst 18106 12853 18097 18165 18163
refl 18099
law 18167
subst 18105 18097 12853 18166 18168
+ 18079 18090
s 18170
+ 18081 18093
s 18172
= 18173 193
= 1 18101
* 18100 1
* 13771 1
* 12791 1
+ 18177 18178
= 18176 18179
+ 18050 5
* 18181 1
* 18050 1
+ 18183 59
= 18182 18184
all 18185
spec 80 12243 2043
spec 18186 584 18187
spec 18180 18070 18188
refl 18098
law 18190
subst 18175 18098 18170 18189 18191
refl 18171
law 18193
subst 18174 18170 18098 18192 18194
addS 18079 18090
law 18196
subst 18096 18171 18099 18195 18197
subst 18096 18099 18075 18169 18198
+ 18081 193
= 18088 18200
= 1 18093
= 18093 1
* 168 10403
* 583 18069
* 18204 18205
* 590 18061
* 1 18207
= 18208 18086
* 369 18060
= 1 18210
= 18210 1
* 369 267
* 632 12007
= 18214 642
refl 18213
law 18216
subst 18215 267 583 2043 18217
+ 17729 8279
+ 5064 18219
+ 5 18220
= 1 18214
= 18214 1
+ 5 5064
* 16232 18224
* 15639 16093
= 18226 1
+ 18224 18219
+ 16093 1
+ 17 17436
= 18229 18230
spec 15412 5064 15413
spec 18231 18219 18232
* 51 18224
* 112 18224
+ 18234 18235
* 51 16093
* 127 16093
+ 18237 18238
= 18239 1
+ 18224 18235
+ 16093 18238
= 18242 18229
= 18238 1
+ 8279 17729
+ 1 8325
= 17408 18246
spec 15 8279 2043
spec 18247 17729 18248
* 112 5064
+ 148 18250
* 127 5066
+ 146 18252
= 18253 1
+ 8279 18250
+ 8325 18252
= 18256 17408
= 18252 1
* 5 419
* 17 10132
= 18260 70
refl 18259
law 18262
subst 18261 419 5066 16466 18263
* 8279 17
* 8325 1
* 17 8792
= 18266 18267
spec 5090 112 5091
spec 18268 17 18269
* 148 17
* 146 112
= 18272 5098
refl 18271
law 18274
subst 18273 148 8279 16798 18275
= 1 18272
* 146 1
* 127 70
= 18278 18279
spec 8777 5 8778
spec 18280 17 18281
subst 18277 18271 18250 18282 18275
subst 18258 18271 18265 18276 18283
subst 18258 18265 18259 18270 18284
subst 18258 18259 17729 18264 18285
refl 18255
law 18287
subst 18257 18250 17729 18286 18288
+ 1 18252
= 18253 18290
refl 18251
law 18292
subst 18291 148 8279 16798 18293
subst 18254 18255 18245 18289 18294
* 127 25
+ 146 8792
= 18296 18297
* 435 8
+ 5094 8829
= 18299 18300
all 18301
spec 74 112 2043
spec 18302 5 18303
spec 18298 5064 18304
subst 18244 18251 18245 18295 18305
subst 18244 18245 18219 18249 18306
refl 18241
law 18308
subst 18243 18235 18219 18307 18309
+ 1 18238
= 18239 18311
= 18237 1
* 51 5064
+ 233 18314
+ 7645 16843
= 18316 1
+ 5 18314
+ 17 16843
= 18319 25
spec 56 5064 2043
refl 18318
law 18322
subst 18320 18314 5064 18321 18323
+ 1 16843
= 18316 18325
refl 18315
law 18327
subst 18326 233 5 9114 18328
subst 18317 18318 18224 18324 18329
spec 16863 5064 16864
subst 18313 18315 18224 18330 18331
refl 18236
law 18333
subst 18312 18234 18224 18332 18334
subst 18240 18241 18228 18310 18335
spec 16958 18224 16959
subst 18227 18236 18228 18336 18337
subst 18227 18228 18221 18233 18338
* 16232 267
* 15639 12007
= 18341 16956
= 12007 1
* 17949 5
* 16232 17
= 18345 1
+ 233 69
+ 7645 419
= 18348 1
+ 5 69
+ 17 419
= 18351 25
refl 18350
law 18353
subst 18352 69 5064 5123 18354
= 18348 17754
refl 18347
law 18357
subst 18356 233 5 9114 18358
subst 18349 18350 18224 18355 18359
= 16937 16940
spec 7709 17 7710
spec 18361 5 18362
subst 18346 18347 18224 18360 18363
= 12007 9056
= 369 1
spec 13304 51 13305
= 1 16421
= 16421 1
= 16425 193
add0 17
law 18371
refl 17971
law 18373
subst 18370 4659 17 18372 18374
addS 17 0
law 18376
subst 18369 17971 168 18375 18377
refl 17967
law 18379
subst 18368 17967 168 18378 18380
subst 18366 17967 17949 18367 18381
refl 267
law 18383
subst 18365 168 17949 18382 18384
subst 18343 18344 18224 18364 18385
refl 18340
law 18387
subst 18342 267 18224 18386 18388
* 1 12007
= 18214 18390
subst 18391 369 16232 16438 18217
subst 18223 18340 18225 18389 18392
subst 18223 18225 18221 18339 18393
subst 18222 18213 18221 18394 18217
+ 5 8279
* 17949 18396
+ 17 8325
* 16232 18398
= 18399 1
+ 5064 17729
+ 18396 18401
+ 5066 17828
+ 18398 18403
= 18404 1
+ 8279 18401
+ 5 18406
+ 8325 18403
+ 17 18408
= 18409 25
= 18408 1
+ 5064 18245
+ 8325 17828
+ 5066 18413
= 18414 17436
refl 18412
law 18416
subst 18415 18245 18219 18249 18417
+ 8325 17436
+ 5066 17408
= 18419 18420
+ 8281 8
+ 8281 1
+ 5 18423
= 18422 18424
all 18425
spec 34 8279 2043
spec 18426 5064 18427
spec 18421 17729 18428
subst 18411 18412 18220 18418 18429
refl 18407
law 18431
subst 18410 18406 18220 18430 18432
+ 18398 1
+ 17 17408
= 18434 18435
spec 15412 8279 15413
spec 18436 18401 18437
subst 18405 18407 18221 18433 18438
* 51 18396
* 17 18396
+ 18440 18441
* 51 18398
* 112 18398
+ 18443 18444
= 18445 1
+ 18396 18441
+ 18398 18444
= 18448 18434
= 18444 1
+ 69 17864
* 112 8325
+ 419 18452
= 18453 1
+ 5064 17864
+ 5066 18452
= 18456 17436
= 18452 1
* 5064 112
spec 5132 112 5133
* 419 127
= 18461 8870
refl 17874
law 18463
subst 18462 69 5064 5123 18464
= 1 18461
spec 17772 112 17773
subst 18466 17874 17864 18467 18464
subst 18458 17874 18459 18465 18468
subst 18458 18459 17729 18460 18469
refl 18455
law 18471
subst 18457 17864 17729 18470 18472
+ 1 18452
= 18453 18474
refl 18451
law 18476
subst 18475 69 5064 5123 18477
subst 18454 18455 18401 18473 18478
* 112 25
+ 419 324
= 18480 18481
spec 16291 5 16292
spec 18482 8279 18483
subst 18450 18451 18401 18479 18484
refl 18447
law 18486
subst 18449 18441 18401 18485 18487
+ 1 18444
= 18445 18489
= 18443 1
+ 233 17533
* 51 8325
+ 7645 18493
= 18494 1
+ 5 17533
+ 17 18493
= 18497 25
spec 56 8279 2043
refl 18496
law 18500
subst 18498 17533 8279 18499 18501
+ 1 18493
= 18494 18503
refl 18492
law 18505
subst 18504 233 5 9114 18506
subst 18495 18496 18396 18502 18507
spec 16863 8279 16864
subst 18491 18492 18396 18508 18509
refl 18442
law 18511
subst 18490 18440 18396 18510 18512
subst 18446 18447 18402 18488 18513
spec 18361 18396 18362
subst 18400 18442 18402 18514 18515
subst 18400 18402 18221 18439 18516
* 17949 10403
* 16232 18060
= 18519 16937
= 18060 1
* 16232 5
* 15639 17
= 18523 1
+ 233 148
+ 7645 146
= 18526 1
+ 5 148
+ 17 146
= 18529 25
refl 18528
law 18531
subst 18530 148 8279 16798 18532
+ 1 146
= 18526 18534
refl 18525
law 18536
subst 18535 233 5 9114 18537
subst 18527 18528 18396 18533 18538
spec 16958 5 16959
subst 18524 18525 18396 18539 18540
= 18060 9056
refl 10403
law 18543
subst 18542 369 16232 16438 18544
subst 18521 18522 18396 18541 18545
refl 18518
law 18547
subst 18520 10403 18396 18546 18548
* 1 18060
= 18210 18550
refl 18204
law 18552
subst 18551 168 17949 18382 18553
subst 18212 18518 18397 18549 18554
subst 18212 18397 18221 18517 18555
subst 18212 18221 18213 18395 18556
subst 18212 18213 12242 18218 18557
subst 18211 18204 12242 18558 18553
* 13770 1
= 18560 18086
= 1 18207
= 18207 1
* 583 369
* 18564 12242
* 590 632
* 18566 13770
* 1 13770
= 18567 18568
spec 6141 369 6142
refl 18565
law 18571
subst 18569 18564 12242 18570 18572
= 1 18567
* 18566 1
* 590 642
= 18575 18576
spec 6172 369 6173
spec 18577 12242 18578
subst 18574 18565 18205 18579 18572
subst 18563 18565 18034 18573 18580
refl 18205
law 18582
subst 18562 18205 18034 18581 18583
refl 18035
law 18585
subst 18561 18034 18205 18584 18586
subst 18209 12242 18204 18559 18587
* 18060 1
* 12791 18589
* 18210 5046
= 18590 18591
* 12837 59
* 639 9329
= 18593 18594
all 18595
* 7620 59
* 1376 70
= 18597 18598
all 18599
all 18600
spec 425 168 2043
spec 18601 583 18602
spec 18596 10403 18603
spec 18592 18069 18604
subst 18203 18206 18035 18588 18605
refl 18090
law 18607
subst 18202 18090 18035 18606 18608
refl 18084
law 18610
subst 18201 18035 18090 18609 18611
subst 18089 18092 18075 18199 18612
+ 18081 1
= 18082 18614
refl 18080
law 18616
subst 18615 18033 18036 2043 18617
subst 18083 18084 18075 18613 18618
+ 18062 1
* 13771 18620
+ 18081 18177
= 18621 18622
* 18050 8
+ 18051 18183
= 18624 18625
all 18626
spec 74 12243 2043
spec 18627 18070 18628
spec 18623 1 18629
subst 18078 18080 18075 18619 18630
mp 18076 18077 18631
intro 18632
mp 18068 18072 18633
intro 18634
mp 18059 2043 18635
intro 18636
gen 18637
mp 18039 18048 18638
intro 18639
dne 18640
mp 18032 2043 18641
intro 18642
gen 18643
mp 17932 18023 18644
intro 18645
dne 18646
mp 17929 2043 18647
intro 18648
gen 18649
mp 449 2043 18650
intro 18651
dne 18652
intro 18653
intro 18654
intro 18655
intro 18656
gen 18657
gen 18658
gen 18659
gen 18660
mp 472 17919 18661
intro 18662
* 10132 69
= 18664 1
* 112 83
* 112 69
* 127 18667
= 18668 1
* 112 9012
* 146 148
= 1 18671
spec 18280 70 18281
refl 421
law 18674
subst 18672 421 18670 18673 18675
= 18668 8792
= 18667 1
* 17 148
= 1 18679
= 18679 1
= 18679 70
refl 9012
law 18683
subst 18682 70 9056 17485 18684
subst 18681 17862 17725 17883 18685
subst 18680 9012 17725 18686 18684
* 17 64
= 18250 1
* 1 69
= 18259 59
refl 18690
law 18692
subst 18691 69 5064 5123 18693
* 9056 5
spec 17479 5 17480
* 70 5
= 18271 9056
refl 18697
law 18699
subst 18698 70 9056 17485 18700
= 1 18271
spec 5089 5 17490
subst 18702 18697 18688 18703 18700
subst 18689 18697 18695 18701 18704
subst 18689 18695 18690 18696 18705
subst 18689 18690 17725 18694 18706
= 18667 324
refl 83
law 18709
subst 18708 59 64 9059 18710
subst 18678 18688 17725 18707 18711
subst 18678 17725 9012 18687 18712
refl 18666
law 18714
subst 18677 83 9012 18713 18715
subst 18669 18670 421 18676 18716
spec 16774 59 16775
subst 18665 18666 421 18717 18718
gen 18719
gen 18720
gen 18721
gen 18722
mp 426 18663 18723
intro 18724
spec 408 1 2043
mp 315 18726 2043
* 17 17374
s 18728
= 1403 18729
imp 18730 89
all 18731
imp 18732 89
s 59
* 6 18734
= 18735 412
spec 18731 18734 2043
s 64
* 193 18738
* 1 1
* 1 18740
s 18741
= 18739 18742
subst 4198 5 193 2043 4460
* 6 5
s 18745
* 12479 18746
= 18747 1
+ 18740 18741
+ 18740 18749
+ 18740 18750
+ 1 18751
+ 1 18752
+ 1 18753
+ 51 18754
+ 51 18755
* 193 193
* 193 18757
s 18758
* 6 6
* 6 18760
s 18761
= 1 18762
= 18762 1
+ 18755 51
+ 410 411
+ 410 18766
+ 410 18767
+ 5 18768
+ 5 18769
+ 5 18770
+ 51 18771
+ 18772 51
= 18773 1
+ 18754 51
+ 51 18775
+ 18771 51
+ 51 18777
= 18778 302
= 18777 1
+ 51 18753
+ 1 18781
spec 16893 18753 16895
+ 18753 51
+ 1 18784
+ 18770 51
+ 5 18786
= 18787 8
= 18786 1
+ 51 18752
+ 1 18790
spec 16893 18752 16895
+ 18752 51
+ 1 18793
+ 18769 51
+ 5 18795
= 18796 8
= 18795 1
+ 51 18751
+ 1 18799
spec 16893 18751 16895
+ 18751 51
+ 1 18802
+ 18768 51
+ 5 18804
= 18805 8
= 18804 1
+ 51 18750
+ 18740 18808
+ 410 302
+ 410 1
+ 51 18811
= 18810 18812
+ 17374 8
+ 17374 1
+ 5 18815
= 18814 18816
all 18817
spec 34 18740 2043
spec 18818 51 18819
spec 18813 18750 18820
+ 18750 51
+ 18740 18822
+ 18767 51
+ 410 18824
= 18825 18811
= 18824 1
+ 51 18749
+ 18740 18828
spec 18813 18749 18820
+ 18749 51
+ 18740 18831
+ 18766 51
+ 410 18833
= 18834 18811
= 18833 1
+ 51 18741
+ 18740 18837
spec 18813 18741 18820
+ 18741 51
+ 18740 18840
+ 411 51
+ 410 18842
= 18843 18811
+ 411 1
+ 1 411
= 18845 18846
spec 15 18741 2043
spec 18847 51 18848
refl 18841
law 18850
subst 18844 18840 18837 18849 18851
+ 18766 1
+ 410 18845
= 18853 18854
+ 17374 5
+ 18856 1
= 18857 18814
all 18858
spec 23 18740 2043
spec 18859 18741 18860
spec 18855 51 18861
subst 18836 18841 18838 18852 18862
subst 18836 18838 18828 18839 18863
refl 18832
law 18865
subst 18835 18831 18828 18864 18866
+ 18767 1
+ 410 18853
= 18868 18869
spec 18859 18749 18860
spec 18870 51 18871
subst 18827 18832 18829 18867 18872
subst 18827 18829 18808 18830 18873
refl 18823
law 18875
subst 18826 18822 18808 18874 18876
+ 18768 1
+ 410 18868
= 18878 18879
spec 18859 18750 18860
spec 18880 51 18881
subst 18807 18823 18809 18877 18882
subst 18807 18809 18799 18821 18883
refl 18803
law 18885
subst 18806 18802 18799 18884 18886
+ 18769 1
+ 5 18878
= 18888 18889
spec 22 18751 15453
spec 18890 51 18891
subst 18798 18803 18800 18887 18892
subst 18798 18800 18790 18801 18893
refl 18794
law 18895
subst 18797 18793 18790 18894 18896
+ 18770 1
+ 5 18888
= 18898 18899
spec 22 18752 15453
spec 18900 51 18901
subst 18789 18794 18791 18897 18902
subst 18789 18791 18781 18792 18903
refl 18785
law 18905
subst 18788 18784 18781 18904 18906
+ 18771 1
+ 5 18898
= 18908 18909
spec 22 18753 15453
spec 18910 51 18911
subst 18780 18785 18782 18907 18912
subst 18780 18782 18755 18783 18913
refl 18776
law 18915
subst 18779 18775 18755 18914 18916
+ 18772 1
+ 51 18908
= 18918 18919
spec 7347 18754 7348
spec 18920 51 18921
subst 18774 18776 18756 18917 18922
s 18755
= 1 18773
+ 18755 0
s 18926
+ 18772 0
s 18928
= 18929 193
add0 18755
law 18931
refl 18927
law 18933
subst 18930 18926 18755 18932 18934
addS 18755 0
law 18936
subst 18774 18927 18924 18935 18937
refl 18765
law 18939
subst 18925 18765 18924 18938 18940
= 18762 193
= 18761 1
+ 1 18740
+ 1 18944
+ 51 18945
* 302 18946
+ 5 410
+ 5 18948
+ 51 18949
* 7343 18950
= 18951 1
+ 1 18750
+ 18946 18953
+ 5 18767
+ 18950 18955
= 18956 1
+ 18945 18953
+ 51 18958
+ 18949 18955
+ 51 18960
= 18961 302
= 18960 1
+ 18944 18953
+ 1 18964
+ 18948 18955
+ 5 18966
= 18967 8
= 18966 1
+ 18740 18953
+ 1 18970
+ 410 18955
+ 5 18972
= 18973 8
+ 410 8
+ 5 18811
= 18975 18976
spec 18818 1 18819
spec 18977 18750 18978
refl 18971
law 18980
subst 18974 18970 18752 18979 18981
+ 18948 1
= 18983 18976
spec 22 18740 15453
spec 18984 18953 18985
subst 18969 18971 18753 18982 18986
refl 18965
law 18988
subst 18968 18964 18753 18987 18989
+ 18949 1
+ 5 18983
= 18991 18992
spec 22 18944 15453
spec 18993 18953 18994
subst 18963 18965 18754 18990 18995
refl 18959
law 18997
subst 18962 18958 18754 18996 18998
+ 18950 1
+ 51 18991
= 19000 19001
spec 7347 18945 7348
spec 19002 18953 19003
subst 18957 18959 18755 18999 19004
* 51 18946
* 1 18946
+ 19006 19007
* 51 18950
* 5 18950
+ 19009 19010
= 19011 1
+ 18946 19007
+ 18950 19010
= 19014 19000
= 19010 1
* 1 18945
+ 52 19017
* 5 18949
+ 4897 19019
= 19020 1
+ 1 19017
+ 5 19019
= 19023 8
= 19019 1
* 1 18944
+ 18740 19026
* 5 18948
+ 410 19028
= 19029 18811
* 5 8
+ 410 59
= 19031 19032
spec 73 1 15552
spec 19033 18740 19034
refl 19027
law 19036
subst 19030 19026 18749 19035 19037
spec 19033 18944 19034
subst 19025 19027 18750 19038 19039
refl 19022
law 19041
subst 19024 19017 18750 19040 19042
+ 1 19019
= 19020 19044
refl 19018
law 19046
subst 19045 52 1 4900 19047
subst 19021 19022 18953 19043 19048
spec 15566 18945 15567
subst 19016 19018 18953 19049 19050
refl 19013
law 19052
subst 19015 19007 18953 19051 19053
+ 1 19010
= 19011 19055
= 19009 1
* 51 18945
+ 17530 19058
* 51 18949
+ 17530 19060
= 19061 1
+ 51 19058
+ 51 19060
= 19064 302
= 19060 1
* 51 18944
+ 55 19067
* 51 18948
+ 233 19069
= 19070 1
+ 1 19067
+ 5 19069
= 19073 8
= 19069 1
* 51 18740
+ 55 19076
* 51 410
+ 233 19078
= 19079 1
+ 1 19076
+ 5 19078
= 19082 8
spec 56 18740 2043
refl 19081
law 19085
subst 19083 19076 18740 19084 19086
+ 1 19078
= 19079 19088
refl 19077
law 19090
subst 19089 55 1 9495 19091
subst 19080 19081 18944 19087 19092
spec 8947 1 8948
spec 8946 18740 19094
subst 19075 19077 18944 19093 19095
refl 19072
law 19097
subst 19074 19067 18944 19096 19098
+ 1 19069
= 19070 19100
refl 19068
law 19102
subst 19101 55 1 9495 19103
subst 19071 19072 18945 19099 19104
spec 8946 18944 19094
subst 19066 19068 18945 19105 19106
refl 19063
law 19108
subst 19065 19058 18945 19107 19109
+ 1 19060
= 19061 19111
refl 19059
law 19113
subst 19112 17530 51 17545 19114
subst 19062 19063 18946 19110 19115
spec 17552 18945 17553
subst 19057 19059 18946 19116 19117
refl 19008
law 19119
subst 19056 19006 18946 19118 19120
subst 19012 19013 18954 19054 19121
spec 7709 1 7710
spec 7708 18946 19123
subst 18952 19008 18954 19122 19124
subst 18952 18954 18755 19005 19125
* 302 18757
* 7343 18760
= 19128 7706
= 18760 1
* 302 302
* 7343 7343
= 19132 1
+ 302 18944
spec 7346 18944 17989
* 1 302
+ 17550 19136
* 51 7343
* 5 7343
+ 19138 19139
= 19140 1
+ 302 19136
+ 7343 19139
= 19143 7344
= 19139 1
+ 52 18740
+ 4897 410
+ 1 410
= 19147 19148
refl 19146
law 19150
subst 19149 52 1 4900 19151
spec 15566 1 15567
subst 19145 19146 18944 19152 19153
refl 19142
law 19155
subst 19144 19136 18944 19154 19156
+ 1 19139
= 19140 19158
= 19138 1
+ 17530 233
= 19161 1
+ 51 55
+ 51 233
= 19164 302
refl 19163
law 19166
subst 19165 55 1 9495 19167
+ 1 233
= 19161 19169
refl 17551
law 19171
subst 19170 17530 51 17545 19172
subst 19162 19163 302 19168 19173
spec 17552 1 17553
subst 19160 17551 302 19174 19175
refl 19137
law 19177
subst 19159 17550 302 19176 19178
subst 19141 19142 19134 19157 19179
spec 7708 302 19123
subst 19133 19137 19134 19180 19181
subst 19133 19134 18946 19135 19182
* 302 193
* 7343 6
= 19185 7706
refl 19184
law 19187
subst 19186 193 302 18012 19188
* 1 6
= 18760 19190
refl 18757
law 19192
subst 19191 193 302 18012 19193
subst 19130 19184 19131 19189 19194
subst 19130 19131 18946 19183 19195
refl 19127
law 19197
subst 19129 18757 18946 19196 19198
* 1 18760
= 18761 19200
refl 18758
law 19202
subst 19201 193 302 18012 19203
subst 18943 19127 18947 19199 19204
subst 18943 18947 18755 19126 19205
refl 18759
law 19207
subst 18942 18758 18755 19206 19208
subst 18764 18924 18765 18941 19209
subst 18764 18765 18756 18923 19210
subst 18763 18759 18756 19211 19208
+ 51 302
+ 51 18944
* 19213 19214
+ 51 7343
+ 51 18948
* 19216 19217
= 19218 1
+ 1 18953
+ 51 19220
+ 19214 19221
+ 5 18955
+ 51 19223
+ 19217 19224
= 19225 1
+ 18944 19221
+ 51 19227
+ 18948 19224
+ 51 19229
= 19230 302
= 19229 1
+ 18740 19221
+ 1 19233
+ 410 19224
+ 5 19235
= 19236 8
= 19235 1
+ 18740 19220
+ 51 19239
+ 410 19223
+ 51 19241
= 19242 302
= 19241 1
spec 18977 18953 18978
subst 19244 18971 18753 18982 19245
refl 19240
law 19247
subst 19243 19239 18753 19246 19248
spec 18813 19220 18820
subst 19238 19240 18781 19249 19250
refl 19234
law 19252
subst 19237 19233 18781 19251 19253
spec 18984 19221 18985
subst 19232 19234 18782 19254 19255
subst 19232 18782 18755 18783 19256
refl 19228
law 19258
subst 19231 19227 18755 19257 19259
+ 19217 1
+ 51 18983
= 19261 19262
spec 7347 18944 7348
spec 19263 19221 19264
subst 19226 19228 18756 19260 19265
* 51 19214
* 302 19214
+ 19267 19268
* 51 19217
* 7343 19217
+ 19270 19271
= 19272 1
+ 19214 19268
+ 19217 19271
= 19275 19261
= 19271 1
+ 1 18749
+ 19214 19278
+ 5 18766
+ 19217 19280
= 19281 1
+ 18944 19278
+ 51 19283
+ 18948 19280
+ 51 19285
= 19286 302
= 19285 1
+ 18740 19278
+ 1 19289
+ 410 19280
+ 5 19291
= 19292 8
spec 18977 18749 18978
refl 19290
law 19295
subst 19293 19289 18953 19294 19296
spec 18984 19278 18985
subst 19288 19290 19220 19297 19298
refl 19284
law 19300
subst 19287 19283 19220 19299 19301
spec 19263 19278 19264
subst 19282 19284 19221 19302 19303
* 1 19214
+ 19267 19305
* 5 19217
+ 19270 19307
= 19308 1
+ 19214 19305
+ 19217 19307
= 19311 19261
= 19307 1
+ 52 19026
+ 4897 19028
= 19315 1
+ 1 19026
+ 5 19028
= 19318 8
refl 19317
law 19320
subst 19319 19026 18749 19035 19321
+ 1 19028
= 19315 19323
refl 19314
law 19325
subst 19324 52 1 4900 19326
subst 19316 19317 19278 19322 19327
spec 15566 18944 15567
subst 19313 19314 19278 19328 19329
refl 19310
law 19331
subst 19312 19305 19278 19330 19332
+ 1 19307
= 19308 19334
= 19270 1
+ 17530 19067
+ 17530 19069
= 19338 1
+ 51 19067
+ 51 19069
= 19341 302
refl 19340
law 19343
subst 19342 19067 18944 19096 19344
= 19338 19100
refl 19337
law 19347
subst 19346 17530 51 17545 19348
subst 19339 19340 19214 19345 19349
spec 17552 18944 17553
subst 19336 19337 19214 19350 19351
refl 19306
law 19353
subst 19335 19267 19214 19352 19354
subst 19309 19310 19279 19333 19355
spec 7708 19214 19123
subst 19277 19306 19279 19356 19357
subst 19277 19279 19221 19304 19358
refl 19274
law 19360
subst 19276 19268 19221 19359 19361
+ 1 19271
= 19272 19363
refl 19269
law 19365
subst 19364 19267 19214 19352 19366
subst 19273 19274 19222 19362 19367
* 19216 1
+ 55 7706
= 19369 19370
spec 7709 302 7710
spec 19371 19214 19372
subst 19219 19269 19222 19368 19373
subst 19219 19222 18756 19266 19374
* 193 1
s 19376
* 19213 19377
* 19216 18746
= 19379 19369
= 18746 1
+ 18944 51
+ 18948 51
= 19383 1
+ 51 18740
+ 1 19385
spec 16893 18740 16895
+ 18740 51
+ 1 19388
+ 410 51
+ 5 19390
= 19391 8
= 18811 19148
spec 15 18740 2043
spec 19393 51 19394
refl 19389
law 19396
subst 19392 19388 19385 19395 19397
spec 18984 51 18985
subst 19384 19389 19386 19398 19399
subst 19384 19386 19214 19387 19400
s 18944
= 1 19383
+ 18944 0
s 19404
+ 18948 0
s 19406
= 19407 193
add0 18944
law 19409
refl 19405
law 19411
subst 19408 19404 18944 19410 19412
addS 18944 0
law 19414
subst 19384 19405 19402 19413 19415
refl 19382
law 19417
subst 19403 19382 19402 19416 19418
= 18746 193
= 18745 1
* 302 1
* 7343 5
= 19423 1
+ 55 18740
+ 233 410
= 19426 19148
refl 19425
law 19428
subst 19427 55 1 9495 19429
spec 7708 1 19123
subst 19424 19425 18944 19430 19431
= 18745 64
refl 19376
law 19434
subst 19433 193 302 18012 19435
subst 19421 19422 18944 19432 19436
refl 19377
law 19438
subst 19420 19376 18944 19437 19439
subst 19381 19402 19382 19419 19440
subst 19381 19382 19214 19401 19441
refl 19378
law 19443
subst 19380 19377 19214 19442 19444
* 1 18746
= 18747 19446
s 193
= 12479 1
+ 302 51
+ 7343 51
= 19451 1
+ 51 17993
+ 51 17965
= 19454 302
refl 19453
law 19456
subst 19455 17993 302 17995 19457
spec 7346 51 17989
subst 19452 19453 19213 19458 19459
s 302
= 1 19451
+ 302 0
s 19463
+ 7343 0
s 19465
= 19466 193
add0 302
law 19468
refl 19464
law 19470
subst 19467 19463 302 19469 19471
addS 302 0
law 19473
subst 19452 19464 19461 19472 19474
refl 19450
law 19476
subst 19462 19450 19461 19475 19477
= 12479 193
refl 19448
law 19480
subst 19479 193 302 18012 19481
subst 19449 19461 19450 19478 19482
subst 19449 19450 19213 19460 19483
* 19448 19377
refl 19485
law 19486
subst 19447 19448 19213 19484 19487
subst 18748 19378 19215 19445 19488
subst 18748 19215 18756 19375 19489
subst 18748 18756 18759 19212 19490
subst 18743 193 5 18744 19491
mp 18736 18737 19492
intro 19493
mp 18733 2043 19494
intro 19495
gen 19496
mp 196 18727 19497
intro 19498
dne 19499
intro 19500
gen 19501
mp 418 18725 19502
intro 19503
spec 4955 1 4956
mp 315 19505 2043
mp 2483 19506 2528
intro 19507
mp 192 2540 19508
intro 19509
gen 19510
mp 409 19504 19511
intro 19512
imp 396 89
all 19514
= 14157 17
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 687 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
* 193 5
spec 386 19526 2043
spec 19525 17 19527
imp 695 89
all 19529
imp 19530 89
spec 19529 1 2043
imp 14164 695
* 452 1
+ 19534 5
= 19535 583
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
imp 11972 19540
imp 19541 89
imp 19542 11981
all 19543
= 389 590
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
imp 257 19549
imp 19550 89
= 590 259
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
imp 257 19556
imp 19557 89
imp 19551 19558
all 19559
all 19560
spec 400 112 2043
spec 19561 17 19562
spec 19544 5 19563
spec 19533 1 19564
mp 396 19565 2043
mp 266 19532 19566
intro 19567
mp 19531 2043 19568
intro 19569
gen 19570
mp 19515 19528 19571
intro 19572
dne 19573
gen 19574
gen 19575
gen 19576
mp 407 19513 19577
intro 19578
mp 395 2043 14303
intro 19580
dne 19581
mp 257 2043 19582
mp 393 2043 2043
intro 19584
intro 19585
mp 395 2043 19586
intro 19587
dne 19588
spec 535 1 2043
= 1 14316
subst 19591 389 127 2043 14324
subst 10366 389 259 14325 19592
mp 260 19590 19593
intro 19594
mp 537 2043 19595
intro 19596
gen 19597
mp 392 19589 19598
intro 19599
dne 19600
mp 263 19583 19601
intro 19602
intro 19603
gen 19604
gen 19605
gen 19606
gen 19607
mp 401 19579 19608
intro 19609
= 375 168
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
imp 373 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 385 19620
all 19621
= 7 168
imp 19623 89
all 19624
imp 19625 89
+ 1403 5
= 19627 0
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 19626 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
ind 385
+ 58 0
= 19639 0
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 306 19644
imp 19645 89
spec 19635 0 2043
mp 306 2043 17934
* 193 0
+ 19649 0
= 19650 0
spec 19641 0 2043
* 6 0
+ 19653 0
= 19654 1
mul0 193
law 19656
add0 19649
law 19658
subst 19655 19649 0 19657 19659
mp 19651 19652 19660
intro 19661
mp 19643 19648 19662
intro 19663
mp 19646 19647 19664
intro 19665
mp 19637 19638 19666
+ 642 5
= 19668 369
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
imp 4474 19673
imp 19674 89
imp 19675 89
all 19676
imp 19677 89
mp 379 2043 2043
intro 19679
intro 19680
mp 381 2043 19681
intro 19682
dne 19683
+ 6460 5
= 19685 632
imp 19686 89
all 19687
imp 19688 89
imp 19689 89
imp 17134 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
= 6 369
imp 19696 89
= 3370 632
imp 19698 89
all 19699
imp 19700 89
+ 642 168
= 19702 369
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19701 19707
imp 19708 89
spec 19693 6 2043
imp 17964 89
imp 19711 3440
imp 10994 19712
spec 210 6 2043
spec 19713 369 19714
mp 13506 19715 2043
mp 19697 19716 2043
mp 19701 2043 19717
+ 374 6
= 19719 168
spec 19704 1 2043
+ 639 168
= 19722 1
s 375
s 14346
= 19725 193
refl 19724
law 19727
subst 19726 375 17 2043 19728
addS 374 5
law 19730
subst 19723 19724 168 19729 19731
mp 19720 19721 19732
intro 19733
mp 19706 19718 19734
intro 19735
mp 19709 19710 19736
intro 19737
mp 19695 2043 19738
intro 19739
+ 642 0
= 19741 369
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 6322 19746
imp 19747 89
spec 19693 0 2043
spec 306 112 2043
mp 6322 2043 19750
* 369 193
+ 19752 0
= 19753 168
spec 19743 193 2043
+ 14749 0
= 19756 1
+ 374 369
= 14594 1
+ 64 1
+ 64 168
= 19760 19761
= 1 632
= 1 168
refl 6
law 19765
subst 19764 6 369 2043 19766
refl 369
law 19768
subst 19763 369 6 19767 19769
+ 58 6
refl 19771
law 19772
subst 19762 6 369 19770 19773
subst 19759 19719 168 19732 19774
mulS 369 1
law 19776
add0 19752
law 19778
subst 19757 19752 19758 19777 19779
subst 19757 19758 168 19775 19780
mp 19754 19755 19781
intro 19782
mp 19745 19751 19783
intro 19784
mp 19748 19749 19785
intro 19786
mp 19695 2043 19787
intro 19788
mp 19697 19740 19789
intro 19790
dne 19791
mp 19695 2043 19792
intro 19793
gen 19794
mp 378 19684 19795
intro 19796
dne 19797
intro 19798
mp 381 2043 14485
intro 19800
dne 19801
mp 373 19799 19802
mp 19678 2043 19803
intro 19804
gen 19805
mp 384 2043 19806
intro 19807
dne 19808
intro 19809
gen 19810
mp 19622 19667 19811
gen 19812
mp 387 19610 19813
intro 19814
imp 3445 354
imp 315 19816
all 19817
imp 19818 358
imp 19819 89
imp 19820 89
imp 315 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 366 19826
all 19827
imp 2456 354
imp 315 19829
all 19830
imp 19831 200
imp 19832 89
imp 19833 89
imp 315 19834
imp 19835 89
imp 19836 89
all 19837
imp 19838 89
ind 366
= 59 168
imp 19841 89
all 19842
imp 19843 89
imp 2456 19844
imp 315 19845
all 19846
imp 102 89
imp 19847 19848
imp 19849 89
imp 19850 89
imp 306 19851
imp 19852 89
spec 19837 193 2043
= 302 0
imp 19855 89
all 19856
imp 19857 89
spec 181 0 2043
imp 108 315
imp 311 19860
all 19861
spec 125 51 2043
spec 19862 1 19863
spec 19861 0 19864
mp 315 19865 2043
mp 2456 19866 2043
mp 19858 19859 19867
intro 19868
dne 19869
intro 19870
intro 19871
gen 19872
mp 19847 2043 19873
mp 102 19874 14139
intro 19875
mp 19850 19648 19876
intro 19877
mp 19853 19854 19878
intro 19879
mp 19839 19840 19880
= 8 632
imp 19882 89
all 19883
imp 19884 89
imp 19885 354
imp 315 19886
all 19887
imp 706 89
imp 19888 19889
imp 19890 89
imp 19891 89
imp 315 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
* 5 168
= 302 19898
imp 19899 89
all 19900
imp 19901 89
* 17 369
= 59 19903
imp 19904 89
all 19905
imp 19906 89
imp 3445 19907
imp 315 19908
all 19909
= 113 19898
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 19910 19915
imp 19916 89
imp 19917 89
imp 19902 19918
imp 19919 89
spec 19895 19190 2043
= 302 168
imp 19922 89
all 19923
imp 19924 89
spec 322 1 2043
spec 321 6 19926
mp 315 19927 2043
spec 306 5 2043
mp 19925 19928 19929
mp 19902 2043 19930
imp 19764 89
= 70 112
imp 19933 89
all 19934
imp 19935 89
= 70 148
imp 19937 89
all 19938
imp 19939 89
imp 19936 19940
spec 335 1 2043
spec 334 5 19942
spec 19941 168 19943
imp 434 487
imp 315 19945
spec 19946 1 2043
mp 315 19947 2043
spec 337 17 17256
spec 209 168 14837
mp 3445 19950 2043
mp 19932 19951 2043
mp 373 19949 19952
mp 350 19948 19953
mp 354 19944 19954
mp 19907 2043 19955
intro 19956
= 64 19898
spec 19905 5 2043
= 9056 19903
subst 2525 1 168 2043 2527
* 1 369
= 374 19962
spec 66 168 2043
spec 19963 5 19964
subst 19960 168 1 19961 19965
mp 19958 19959 19966
intro 19967
mp 19907 2043 19968
intro 19969
mp 19932 19957 19970
intro 19971
dne 19972
intro 19973
intro 19974
gen 19975
mp 19910 2043 19976
= 8 19898
imp 19978 89
all 19979
imp 19980 89
spec 13296 1 13297
spec 14992 19190 19982
mp 121 19983 2043
spec 345 1 2043
spec 344 6 19985
mp 19925 19986 19929
mp 19981 19984 19987
mp 19914 19977 19988
intro 19989
mp 19917 19931 19990
intro 19991
mp 19920 19921 19992
intro 19993
intro 19994
mp 121 2043 2043
intro 19996
intro 19997
mp 359 2043 19998
intro 19999
dne 20000
mp 121 19995 20001
intro 20002
mp 357 2043 2043
intro 20004
intro 20005
mp 359 2043 20006
intro 20007
dne 20008
mp 357 20003 20009
intro 20010
mp 360 2043 2043
intro 20012
intro 20013
mp 362 2043 20014
intro 20015
dne 20016
mp 360 20011 20017
intro 20018
mp 362 2043 13467
intro 20020
dne 20021
mp 315 20019 20022
intro 20023
mp 363 20024 2043
mp 19897 2043 20025
intro 20026
gen 20027
mp 365 2043 20028
intro 20029
dne 20030
intro 20031
gen 20032
mp 19828 19881 20033
gen 20034
mp 368 19815 20035
intro 20036
+ 15506 1
= 20038 69
imp 20039 89
all 20040
imp 20041 89
= 25 15506
imp 20043 89
all 20044
imp 20045 89
= 113 16277
imp 20047 89
all 20048
imp 20049 89
+ 16277 1
= 20051 5
imp 20052 89
all 20053
imp 20054 89
imp 20055 121
imp 20050 20056
spec 14993 4897 14994
spec 20057 59 20058
= 5 4897
spec 14844 4897 14845
= 1 15506
refl 4897
law 20063
subst 20062 4897 5 15524 20064
mp 20060 20061 20065
mp 20046 20059 20066
= 20051 148
imp 20068 89
all 20069
imp 20070 89
imp 315 20071
imp 4207 20072
= 147 16288
imp 20074 89
all 20075
imp 20076 89
imp 108 20077
imp 4263 20078
all 20079
= 2051 112
imp 20081 89
all 20082
imp 20083 89
+ 5069 1
= 20085 148
imp 20086 89
all 20087
imp 20088 89
imp 108 20089
imp 20084 20090
all 20091
all 20092
spec 157 5 2043
spec 20093 5 20094
spec 20080 51 20095
spec 20073 1 20096
mp 4629 20097 13500
mp 315 20098 2043
mp 20042 20067 20099
intro 20100
gen 20101
gen 20102
mp 346 20037 20103
intro 20104
+ 17967 1
= 20106 17965
imp 20107 89
all 20108
imp 20109 89
= 7781 18
imp 20111 89
all 20112
imp 20113 89
imp 20114 14990
all 20115
spec 166 5 2043
spec 20116 1 20117
spec 164 51 20118
= 169 17965
imp 20120 89
all 20121
imp 20122 89
= 20106 168
imp 20124 89
all 20125
imp 20126 89
+ 16421 1
= 20128 369
imp 20129 89
all 20130
imp 20131 89
= 20128 5
imp 20133 89
all 20134
imp 20135 89
imp 10994 20136
imp 20132 20137
+ 15661 1
= 20139 17
imp 20140 89
all 20141
imp 20142 89
= 20139 5
imp 20144 89
all 20145
imp 20146 89
imp 108 20147
imp 20143 20148
all 20149
spec 125 17965 2043
spec 20150 6 20151
spec 20138 17993 20152
= 17965 6
imp 17969 20136
spec 110 17965 2043
spec 20155 6 20156
subst 19764 6 7343 17982 19766
subst 17969 7343 6 20158 17966
mp 20154 20157 20159
mp 20127 20153 20160
= 7 17965
imp 20162 89
all 20163
imp 20164 89
= 736 168
imp 20166 89
all 20167
imp 20168 89
imp 186 10994
imp 20169 20170
spec 10999 193 11000
spec 20171 17993 20172
mp 173 20173 2043
= 193 17993
imp 17992 186
spec 110 193 2043
spec 20176 17993 20177
subst 17996 17993 302 17995 18010
subst 17992 302 17993 20179 18012
mp 20175 20178 20180
mp 20165 20174 20181
mp 20123 20161 20182
mp 20110 20119 20183
intro 20184
gen 20185
gen 20186
mp 339 20105 20187
intro 20188
= 8792 419
imp 20190 89
all 20191
imp 20192 89
* 112 64
= 20194 69
spec 20191 64 2043
* 127 5064
= 20197 1
* 324 5
* 16288 17
= 20200 9056
refl 20199
law 20202
subst 20201 324 17 2043 20203
= 1 20200
spec 8777 1 8778
spec 16323 5 20206
subst 20205 20199 20194 20207 20203
subst 20198 20199 69 20204 20208
mp 20195 20196 20209
intro 20210
mp 20193 2043 20211
intro 20212
gen 20213
mp 327 2043 20214
intro 20215
dne 20216
intro 20217
gen 20218
gen 20219
gen 20220
mp 336 20189 20221
intro 20222
+ 17530 1
= 20224 69
imp 20225 89
all 20226
imp 20227 89
= 302 17530
imp 20229 89
all 20230
imp 20231 89
= 20224 5
imp 20233 89
all 20234
imp 20235 89
imp 20236 315
imp 20232 20237
spec 19862 17530 19863
spec 20238 59 20239
= 51 17530
= 51 1
imp 20242 315
spec 110 51 2043
spec 20243 17530 20244
= 1 17530
refl 17530
law 20247
subst 20246 17530 51 17545 20248
mp 20241 20245 20249
mp 20232 20240 20250
= 20224 148
imp 20252 89
all 20253
imp 20254 89
imp 315 20255
imp 564 20256
= 15050 16288
imp 20258 89
all 20259
imp 20260 89
imp 108 20261
imp 430 20262
all 20263
spec 15065 5 15066
spec 20264 51 20265
spec 20257 1 20266
mp 311 20267 2043
mp 315 20268 2043
mp 20228 20251 20269
intro 20270
intro 20271
gen 20272
gen 20273
mp 323 20223 20274
intro 20275
imp 97 306
spec 175 0 2043
spec 20277 1 20278
mp 97 20279 2489
gen 20280
mp 307 20276 20281
intro 20282
= 51 240
imp 20284 89
all 20285
imp 20286 89
imp 20287 89
imp 238 20288
imp 20289 89
= 51 259
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 257 20295
imp 20296 89
= 51 278
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
imp 276 20302
imp 20303 89
imp 20297 20304
imp 251 20305
all 20306
all 20307
imp 20290 89
imp 20308 20309
imp 20310 89
imp 20311 89
imp 20290 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
spec 299 51 2043
s 17530
= 232 20319
imp 20320 89
all 20321
imp 20322 89
* 1 20319
+ 20324 51
= 51 20325
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 20323 20330
imp 20331 89
* 168 51
s 20333
= 7 20334
imp 20335 89
all 20336
imp 20337 89
* 1 20334
+ 20339 5
= 51 20340
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
imp 20338 20345
imp 20346 89
* 270 51
s 20348
= 269 20349
imp 20350 89
all 20351
imp 20352 89
* 1 20349
+ 20354 267
= 51 20355
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
imp 20353 20360
imp 20361 89
imp 20347 20362
imp 251 20363
all 20364
all 20365
imp 20332 89
imp 20366 20367
imp 20368 89
imp 20369 89
imp 20332 20370
imp 20371 89
spec 20315 51 2043
+ 231 0
= 20374 20319
spec 20321 0 2043
= 20374 1
+ 51 51
= 1 20319
= 20319 1
= 1 20378
= 20378 1
+ 51 0
s 20383
= 20384 193
refl 20384
law 20386
subst 20385 20383 51 4482 20387
addS 51 0
law 20389
subst 20382 20384 231 20388 20390
refl 20378
law 20392
subst 20381 20378 231 20391 20393
= 20319 193
refl 20319
law 20396
subst 20395 17530 51 17545 20397
subst 20380 231 20378 20394 20398
subst 20379 20319 20378 20399 20397
+ 20378 0
add0 20378
law 20402
= 20374 17998
refl 20374
law 20405
subst 20404 231 20378 20394 20406
subst 20377 20401 20378 20403 20407
subst 20377 20378 20319 20400 20408
mp 20375 20376 20409
intro 20410
mp 20323 2043 20411
* 0 20319
+ 20413 51
= 51 20414
spec 20327 0 2043
= 1 20414
= 20414 1
+ 0 51
spec 3 51 2043
= 20414 17993
= 20413 1
* 0 20378
spec 49 20378 2043
= 20413 48
refl 20413
law 20426
subst 20425 20319 20378 20399 20427
subst 20422 20423 0 20424 20428
refl 20414
law 20430
subst 20421 20413 0 20429 20431
subst 20418 20419 51 20420 20432
subst 20417 20414 51 20433 20431
mp 20415 20416 20434
intro 20435
mp 20329 20412 20436
intro 20437
mp 20332 2043 20438
mp 20366 2043 13549
mp 20332 20440 20438
intro 20441
mp 20369 20439 20442
intro 20443
mp 20372 20373 20444
intro 20445
mp 20317 20318 20446
intro 20447
mp 301 20283 20448
intro 20449
imp 117 89
= 221 220
* 112 193
= 220 20453
imp 20454 3486
imp 1770 20455
= 20453 221
= 112 5
imp 20457 20458
imp 14990 20459
all 20460
spec 226 5 2043
spec 20461 17 20462
spec 20456 1 20463
imp 19889 434
spec 206 17 2043
spec 20465 5 20466
mp 20451 20467 2043
mp 446 20464 20468
* 112 6
= 1 20470
refl 220
law 20472
subst 20471 220 221 2043 20473
mp 20452 20469 20474
subst 4198 5 17 20475 4460
mp 37 2043 20476
intro 20477
= 20453 220
imp 20479 3484
imp 132 20480
* 127 193
= 20482 221
= 127 5
imp 20483 20484
imp 13293 20485
all 20486
spec 226 17 2043
spec 20487 5 20488
spec 20481 1 20489
mp 117 20490 2043
mp 222 20491 2043
mp 37 2043 20492
intro 20493
mp 20451 20478 20494
intro 20495
dne 20496
intro 20497
gen 20498
gen 20499
gen 20500
mp 230 20450 20501
intro 20502
= 19190 0
= 127 128
= 1 4724
refl 4667
law 20507
subst 20506 4667 112 16428 20508
subst 20505 0 1 2528 20509
subst 5055 113 17 2043 20510
intro 20511
= 19760 0
= 9045 0
imp 20514 191
spec 218 64 2043
spec 20515 1 20516
+ 5064 5
= 20518 1
= 1 19898
mulS 1 5
law 20521
refl 19190
law 20523
subst 20520 19190 19760 20522 20524
subst 20519 19190 0 2043 20525
mp 20513 20517 20526
mp 191 20512 20527
intro 20528
+ 20470 19190
+ 20470 0
= 20530 20531
+ 1 19898
= 20533 17998
= 19898 0
imp 20534 20535
+ 1 19903
= 20537 13
= 19903 5
imp 20538 20539
all 20540
spec 46 19190 2043
spec 20541 0 20542
spec 20536 20470 20543
* 127 168
+ 20545 19898
= 20546 1
* 113 6
* 7780 168
= 20549 1
* 17 6
* 112 168
= 20552 1
+ 20545 0
= 1 20554
add0 20470
law 20556
refl 20531
law 20558
subst 20555 20531 20470 20557 20559
= 1 20545
refl 20470
law 20562
subst 20561 20470 20551 2043 20563
subst 20553 20470 20531 20560 20564
* 1 168
= 20549 20566
refl 20548
law 20568
subst 20567 113 17 2043 20569
subst 20550 20551 20531 20565 20570
+ 8279 112
+ 64 20572
+ 1 20573
= 1 20549
* 13303 7343
+ 5 127
* 20577 17949
= 20578 1
+ 1 64
+ 20580 20572
+ 18224 1
+ 5 9045
= 20582 20583
spec 22 64 15453
spec 20584 20572 20585
* 1 7343
* 112 7343
+ 20587 20588
* 5 17949
* 127 17949
+ 20590 20591
= 20592 1
+ 20580 20588
+ 18224 20591
= 20595 20582
= 20591 1
+ 112 8279
spec 15879 8279 15880
+ 16277 148
* 127 51
+ 20601 146
= 20602 1
+ 112 148
+ 127 146
= 20605 128
refl 20604
law 20607
subst 20606 148 8279 16798 20608
= 20602 18534
spec 53 112 2043
refl 20600
law 20612
subst 20610 16277 112 20611 20613
subst 20603 20604 20598 20609 20614
* 127 302
+ 20601 8792
= 20616 20617
spec 18302 51 18303
spec 20618 5 20619
subst 20597 20600 20598 20615 20620
subst 20597 20598 20572 20599 20621
refl 20594
law 20623
subst 20596 20588 20572 20622 20624
+ 1 20591
= 20592 20626
= 20590 1
+ 52 64
+ 4897 5064
+ 1 5064
= 20630 20631
refl 20629
law 20633
subst 20632 52 1 4900 20634
spec 15566 5 15567
subst 20628 20629 20580 20635 20636
refl 20589
law 20638
subst 20627 20587 20580 20637 20639
subst 20593 20594 20581 20625 20640
* 20577 1
+ 59 8792
= 20642 20643
spec 79 112 15577
spec 20644 7343 20645
subst 20579 20589 20581 20641 20646
subst 20579 20581 20574 20586 20647
* 13303 6
* 20577 168
= 20650 20642
refl 20649
law 20652
subst 20651 6 7343 17982 20653
spec 15879 1 15880
subst 20567 113 13303 20655 20569
subst 20550 20649 20576 20654 20656
subst 20550 20576 20574 20648 20657
subst 20575 20548 20574 20658 20569
+ 20572 20580
+ 8325 127
+ 20661 18224
= 20662 1
+ 64 112
+ 1 20664
+ 8279 20665
+ 5064 127
+ 5 20667
+ 8325 20668
= 20669 1
+ 8279 20664
+ 1 20671
+ 8325 20667
+ 5 20673
= 20674 8
+ 8325 9045
+ 5064 17408
= 20676 20677
spec 18426 64 18427
spec 20678 112 20679
refl 20672
law 20681
subst 20675 20671 20573 20680 20682
spec 18426 1 18427
spec 17410 20664 20684
subst 20670 20672 20574 20683 20685
+ 112 20580
+ 8279 20687
+ 127 18224
+ 8325 20689
= 20690 17408
= 20689 1
+ 112 64
+ 1 20693
+ 127 5064
+ 5 20695
= 20696 8
spec 15879 64 15880
refl 20694
law 20699
subst 20697 20693 20664 20698 20700
spec 15900 64 15901
subst 20692 20694 20665 20701 20702
refl 20688
law 20704
subst 20691 20687 20665 20703 20705
+ 20661 1
+ 8325 128
= 20707 20708
+ 8281 5
+ 20710 1
= 20711 18422
all 20712
spec 23 8279 2043
spec 20713 112 20714
spec 20709 20580 20715
subst 20663 20688 20666 20706 20716
subst 20663 20666 20574 20686 20717
+ 20572 19190
+ 20661 19898
= 20720 20707
= 19898 1
= 19898 59
subst 20723 6 7343 17982 20524
subst 20722 20587 20580 20637 20724
refl 20719
law 20726
subst 20721 19190 20580 20725 20727
= 20546 20533
= 20545 1
= 20545 8792
subst 20731 6 7343 17982 20563
subst 20730 20588 20572 20622 20732
refl 20530
law 20734
subst 20729 20470 20572 20733 20735
subst 20547 20719 20660 20728 20736
subst 20547 20660 20574 20718 20737
subst 20547 20574 20548 20659 20738
subst 20547 20548 20531 20571 20739
mp 20532 20544 20740
mp 20504 20529 20741
mp 3484 2043 20742
intro 20743
gen 20744
mp 116 2043 20745
intro 20746
dne 20747
intro 20748
intro 20749
gen 20750
gen 20751
gen 20752
mp 227 20503 20753
intro 20754
+ 5 193
= 20756 0
= 193 0
imp 20757 20758
imp 217 20759
all 20760
= 17998 0
imp 20762 890
ind 217
mp 20763 20764 11834
= 9 0
nz 8
law 20767
s 18
= 20769 1
+ 17 6
= 1 20771
addS 5 1
law 20773
refl 20756
law 20775
subst 20772 20756 9 20774 20776
subst 20770 20756 0 2043 20777
mp 20766 20768 20778
intro 20779
dne 20780
intro 20781
intro 20782
gen 20783
mp 20761 20765 20784
gen 20785
mp 219 20755 20786
intro 20787
spec 12460 1 12461
mp 108 20789 2043
mp 187 20790 2043
mp 186 11840 20791
mp 204 20792 2043
mp 4624 11836 20793
intro 20794
dne 20795
intro 20796
intro 20797
gen 20798
gen 20799
mp 215 20788 20800
intro 20801
spec 1763 1 2043
= 3591 1
= 1 133
refl 135
law 20806
subst 20805 135 17 2043 20807
subst 3512 17 135 20808 3514
= 3591 128
+ 51 13303
+ 112 193
+ 127 6
= 1 20813
= 20813 1
+ 112 302
+ 127 7343
= 20817 1
+ 51 113
+ 51 7780
= 20820 302
refl 20819
law 20822
subst 20821 113 13303 20655 20823
+ 127 302
+ 51 128
= 20825 20826
spec 15891 51 15892
spec 20827 1 20828
subst 20818 20819 20811 20824 20829
= 20813 128
refl 20812
law 20832
subst 20831 193 302 18012 20833
subst 20815 20816 20811 20830 20834
subst 20814 20812 20811 20835 20833
+ 16232 1
+ 15639 5
= 20838 1
+ 15639 1
= 20840 20826
spec 7347 112 7348
spec 20841 1 20842
subst 20839 20819 20811 20824 20843
= 3591 13
refl 736
law 20846
subst 20845 369 16232 16438 20847
subst 20804 20837 20811 20844 20848
subst 20804 20811 20812 20836 20849
subst 20810 193 5 18744 20850
subst 20804 135 17 20809 20851
mp 1728 20803 20852
intro 20853
mp 1765 2043 20854
intro 20855
gen 20856
mp 196 2541 20857
intro 20858
dne 20859
mp 1731 2043 20860
intro 20861
= 112 113
= 1 4667
refl 4659
law 20865
subst 20864 4659 17 18372 20866
subst 20863 0 1 2528 20867
subst 3488 25 5 2043 20868
mp 37 2043 20869
intro 20870
dne 20871
mp 1731 2043 20872
intro 20873
mp 192 20862 20874
intro 20875
dne 20876
mp 1731 2043 20877
intro 20878
gen 20879
mp 107 2043 20880
intro 20881
dne 20882
intro 20883
intro 20884
gen 20885
gen 20886
mp 211 20802 20887
intro 20888
imp 1314 3379
all 20890
imp 206 20891
all 20892
imp 97 89
imp 20894 2456
all 20895
ind 206
mp 97 2043 2489
intro 20898
dne 20899
intro 20900
gen 20901
mp 20896 20897 20902
spec 175 1 2043
spec 174 17 20904
spec 20465 1 2043
= 633 6
imp 20907 89
all 20908
imp 20909 89
imp 706 20910
spec 175 17 2043
spec 20911 1 20912
mp 121 20913 2043
subst 3493 193 5 18744 20914
mp 1731 2043 20915
intro 20916
mp 358 20906 20917
mp 350 20905 20918
subst 19885 193 5 18744 20919
mp 2344 2043 20920
intro 20921
gen 20922
mp 196 2541 20923
intro 20924
dne 20925
mp 3379 2043 20926
intro 20927
spec 97 6 2043
subst 3445 0 1 2528 20929
mp 3379 2043 20930
intro 20931
mp 192 20928 20932
intro 20933
dne 20934
intro 20935
gen 20936
intro 20937
gen 20938
mp 20893 20903 20939
mp 207 20889 20940
intro 20941
imp 20758 89
= 6 193
imp 20944 89
all 20945
imp 20946 89
imp 20943 20947
imp 198 20948
all 20949
imp 890 89
= 0 193
imp 20952 89
all 20953
imp 20954 89
imp 20951 20955
ind 198
mp 890 2043 2492
intro 20958
dne 20959
intro 20960
mp 20956 20957 20961
= 193 193
spec 20945 1 2043
refl 193
law 20965
mp 20963 20964 20966
intro 20967
intro 20968
intro 20969
gen 20970
mp 20950 20962 20971
mp 199 20942 20972
intro 20973
spec 110 1 2043
spec 109 5 20975
subst 4198 5 1 2043 4460
mp 2525 20976 20977
mp 204 11841 20978
mp 4624 11836 20979
intro 20980
intro 20981
gen 20982
gen 20983
mp 190 20974 20984
intro 20985
nz 1
law 20987
= 20756 4657
+ 1 6
= 20990 17998
= 6 0
imp 20991 20992
+ 1 168
= 20994 13
= 168 5
imp 20995 20996
all 20997
spec 46 193 2043
spec 20998 0 20999
spec 20993 5 21000
= 20771 1
= 1 4659
refl 4657
law 21004
subst 21003 4657 5 4892 21005
subst 17948 5 4657 21006 2043
+ 17 7343
= 21008 1
+ 17 302
= 21010 17958
spec 15734 51 15735
spec 21011 1 21012
subst 21009 7345 17945 17956 21013
= 20771 25
subst 21015 193 302 18012 20776
subst 21002 16892 17945 21014 21016
subst 21002 17945 7 17987 21017
subst 21002 7 4657 21007 21018
mp 20989 21001 21019
mp 20758 20988 21020
mp 89 2043 21021
intro 21022
gen 21023
mp 179 2043 21024
intro 21025
dne 21026
intro 21027
gen 21028
mp 182 20986 21029
intro 21030
spec 20167 1 2043
+ 369 5
= 21033 193
= 1 135
refl 25
law 21036
subst 21035 25 5 2043 21037
subst 4198 5 25 21038 4460
= 21033 1
+ 51 42
s 25
s 135
= 1 21043
= 21043 1
+ 42 51
+ 5 112
+ 21047 51
= 21048 1
+ 1 17949
spec 16893 17 16895
+ 1 17967
+ 5 16421
= 21053 8
refl 21052
law 21055
subst 21054 17967 17949 18367 21056
+ 21047 1
= 21058 15732
spec 22 17 15453
spec 21059 51 21060
subst 21049 21052 21050 21057 21061
subst 21049 21050 21041 21051 21062
s 42
= 1 21048
+ 42 0
s 21066
+ 21047 0
s 21068
= 21069 193
add0 42
law 21071
refl 21067
law 21073
subst 21070 21066 42 21072 21074
addS 42 0
law 21076
subst 21049 21067 21064 21075 21077
refl 21046
law 21079
subst 21065 21046 21064 21078 21080
= 21043 193
spec 13304 1 13305
refl 21042
law 21084
subst 21082 25 42 21083 21085
subst 21045 21064 21046 21081 21086
subst 21045 21046 21041 21063 21087
subst 21044 21042 21041 21088 21085
+ 16232 5
= 21090 1
+ 51 135
= 21092 302
refl 17958
law 21094
subst 21093 25 42 21083 21095
= 20837 20819
spec 7347 17 7348
spec 21097 1 21098
subst 21091 17958 21041 21096 21099
= 21033 13
refl 169
law 21102
subst 21101 168 17949 18382 21103
subst 21040 17957 21041 21100 21104
subst 21040 21041 21042 21089 21105
subst 21034 25 5 21039 21106
mp 170 21032 21107
intro 21108
mp 20169 2043 21109
intro 21110
gen 21111
mp 107 2043 21112
intro 21113
dne 21114
intro 21115
gen 21116
gen 21117
mp 176 21031 21118
intro 21119
spec 130 1 2043
+ 113 5
= 21122 18
= 7781 113
= 7780 112
imp 21124 21125
= 12999 8
= 12998 5
imp 21127 21128
all 21129
spec 40 113 2043
spec 21130 17 21131
spec 21126 5 21132
+ 7780 17
= 21134 1
+ 1 21047
+ 133 5
= 1 21137
= 21137 1
+ 17 127
+ 21140 5
= 21141 1
+ 5 13303
spec 32 112 15750
+ 17 7780
= 21145 25
refl 15732
law 21147
subst 21146 113 13303 20655 21148
+ 21140 1
+ 17 128
= 21150 21151
spec 15412 112 15413
spec 21152 1 21153
subst 21142 15732 21143 21149 21154
subst 21142 21143 21136 21144 21155
= 21137 13
spec 15879 5 15880
refl 159
law 21159
subst 21157 135 21047 21158 21160
subst 21139 21058 21136 21156 21161
subst 21138 159 21136 21162 21160
+ 13303 5
+ 20577 17
= 21165 1
+ 1 135
+ 5 133
= 21168 8
refl 21167
law 21170
subst 21169 135 21047 21158 21171
+ 20577 1
= 21173 15899
spec 22 112 15453
spec 21174 5 21175
subst 21166 21167 21136 21172 21176
= 21134 42
refl 21122
law 21179
subst 21178 113 13303 20655 21180
subst 21135 21164 21136 21177 21181
subst 21135 21136 159 21163 21182
subst 21135 159 18 2043 21183
mp 21123 21133 21184
mp 114 21121 21185
intro 21186
mp 132 2043 21187
intro 21188
gen 21189
mp 162 2043 21190
intro 21191
dne 21192
intro 21193
gen 21194
gen 21195
gen 21196
mp 167 21120 21197
intro 21198
+ 8781 1
= 21200 146
imp 21201 89
all 21202
imp 21203 89
+ 8783 1
= 21205 8781
imp 21206 89
all 21207
imp 21208 89
+ 8279 8792
+ 8781 21210
= 21211 146
spec 21207 21210 2043
+ 8325 64
+ 8783 21214
= 21215 5098
= 1 15310
refl 546
law 21218
subst 21217 546 127 2043 21219
subst 10317 127 546 21220 10456
* 15310 5
+ 8325 21222
+ 8783 21223
* 15310 1
= 21224 21225
= 1 7780
refl 113
law 21228
subst 21227 113 17 2043 21229
subst 3512 17 113 21230 3514
= 21224 1
+ 8279 8281
+ 8821 21233
+ 64 21234
* 546 113
* 15310 7780
= 1 21237
= 21237 1
+ 5 435
* 21240 13303
+ 17 583
* 21242 20577
= 21243 1
+ 64 8279
+ 8821 8281
+ 21245 21246
+ 5064 8325
+ 6147 8298
+ 21248 21249
= 21250 1
+ 8279 21246
+ 64 21252
+ 8325 21249
+ 5064 21254
= 21255 9045
+ 8325 15384
+ 6147 17408
= 21257 21258
spec 18426 8821 18427
spec 21259 8281 21260
refl 21253
law 21262
subst 21256 21252 21234 21261 21263
+ 21248 1
= 21265 20677
spec 9958 8279 9959
spec 21266 21246 21267
subst 21251 21253 21235 21264 21268
* 5 13303
* 435 13303
+ 21270 21271
* 17 20577
* 583 20577
+ 21273 21274
= 21275 1
+ 21245 21271
+ 21248 21274
= 21278 21265
= 21274 1
+ 8829 8781
+ 6155 8783
= 21282 1
+ 8821 8781
+ 6147 8783
= 21285 15384
refl 21284
law 21287
subst 21286 8781 8281 8786 21288
+ 1 8783
= 21282 21290
refl 21281
law 21292
subst 21291 8829 8821 8834 21293
subst 21283 21284 21246 21289 21294
* 583 8
+ 6155 5047
= 21296 21297
spec 8909 1 8910
spec 21298 112 21299
subst 21280 21281 21246 21295 21300
refl 21277
law 21302
subst 21279 21271 21246 21301 21303
+ 1 21274
= 21275 21305
= 21273 1
+ 59 8279
+ 69 8325
= 21309 18246
refl 21308
law 21311
subst 21310 59 64 9059 21312
spec 72 112 9479
subst 21307 21308 21245 21313 21314
refl 21272
law 21316
subst 21306 21270 21245 21315 21317
subst 21276 21277 21247 21304 21318
* 21242 1
+ 70 5047
= 21320 21321
spec 9093 435 9094
spec 21322 13303 21323
subst 21244 21272 21247 21319 21324
subst 21244 21247 21235 21269 21325
* 21240 113
* 21242 7780
= 21328 21320
refl 21327
law 21330
subst 21329 113 13303 20655 21331
* 1 7780
= 21237 21333
spec 7448 5 7449
refl 21236
law 21336
subst 21334 546 21240 21335 21337
subst 21239 21327 21241 21332 21338
subst 21239 21241 21235 21326 21339
subst 21238 21236 21235 21340 21337
+ 8821 8279
+ 64 21342
+ 8281 21343
+ 6147 8325
+ 5064 21345
+ 8298 21346
= 21347 1
+ 8281 21342
+ 64 21349
+ 8298 21345
+ 5064 21351
= 21352 9045
= 21351 1
+ 8281 8279
+ 8821 21355
+ 8298 8325
+ 6147 21357
= 21358 15384
+ 8298 1
+ 1 8298
= 21360 21361
spec 15 8281 2043
spec 21362 8279 21363
refl 21356
law 21365
subst 21359 21355 21233 21364 21366
+ 8298 15384
+ 6147 21360
= 21368 21369
+ 8319 8
+ 8319 1
+ 5 21372
= 21371 21373
all 21374
spec 34 8281 2043
spec 21375 8821 21376
spec 21370 8279 21377
subst 21354 21356 21234 21367 21378
refl 21350
law 21380
subst 21353 21349 21234 21379 21381
+ 8298 9045
+ 5064 21360
= 21383 21384
spec 21375 64 21376
spec 21385 21342 21386
subst 21348 21350 21235 21382 21387
* 546 1
+ 8279 21389
+ 8281 21390
+ 8298 21223
= 21392 21360
= 21223 1
+ 64 8821
+ 8279 21395
+ 5064 6147
+ 8325 21397
= 21398 1
+ 8279 8821
+ 64 21400
+ 8325 6147
+ 5064 21402
= 21403 9045
spec 18247 8821 18248
refl 21401
law 21406
subst 21404 21400 21342 21405 21407
spec 20678 8821 20679
subst 21399 21401 21343 21408 21409
= 21223 17408
= 21222 1
* 21240 1
* 21242 5
= 21414 1
+ 59 8829
+ 69 6155
= 21417 1
+ 64 8829
+ 5064 6155
= 21420 9045
refl 21419
law 21422
subst 21421 8829 8821 8834 21423
= 21417 9493
refl 21416
law 21426
subst 21425 59 64 9059 21427
subst 21418 21419 21395 21424 21428
spec 21322 1 21323
subst 21415 21416 21395 21429 21430
= 21222 64
refl 21389
law 21433
subst 21432 546 21240 21335 21434
subst 21412 21413 21395 21431 21435
refl 21390
law 21437
subst 21411 21389 21395 21436 21438
subst 21394 21396 21343 21410 21439
refl 21391
law 21441
subst 21393 21390 21343 21440 21442
+ 1 21223
= 21224 21444
+ 8781 21390
refl 21446
law 21447
subst 21445 8781 8281 8786 21448
subst 21232 21391 21344 21443 21449
subst 21232 21344 21235 21388 21450
subst 21232 21235 21236 21341 21451
subst 21226 113 17 21231 21452
subst 21216 546 127 21221 21453
mp 21212 21213 21454
intro 21455
mp 21209 2043 21456
intro 21457
gen 21458
mp 116 2043 21459
intro 21460
dne 21461
mp 21204 2043 21462
intro 21463
gen 21464
mp 131 2043 21465
intro 21466
dne 21467
intro 21468
intro 21469
gen 21470
gen 21471
gen 21472
gen 21473
mp 158 21199 21474
intro 21475
+ 1033 1
= 21477 133
imp 21478 89
all 21479
imp 21480 89
+ 2969 1
= 21482 1033
imp 21483 89
all 21484
imp 21485 89
+ 1033 8
= 21487 133
spec 21484 8 2043
+ 2969 18
= 21490 13303
+ 15310 1
= 21490 21492
= 21490 1
+ 112 435
+ 5 21495
+ 1 21496
+ 546 113
+ 15310 7780
= 1 21499
= 21499 1
+ 21240 13303
+ 21242 20577
= 21503 1
+ 1 21495
+ 5 21505
spec 32 21495 15750
+ 435 13303
+ 5 21508
+ 583 20577
+ 17 21510
= 21511 25
= 21510 1
+ 1 1033
+ 5 2969
= 21515 8
spec 7448 112 7449
refl 21514
law 21518
subst 21516 1033 21495 21517 21519
+ 583 8
+ 5 1104
= 21521 21522
spec 7309 1 7310
spec 21523 112 21524
subst 21513 21514 21505 21520 21525
refl 21509
law 21527
subst 21512 21508 21505 21526 21528
+ 21242 1
+ 17 1104
= 21530 21531
spec 15412 435 15413
spec 21532 13303 21533
subst 21504 21509 21506 21529 21534
subst 21504 21506 21497 21507 21535
+ 21240 113
+ 21242 7780
= 21538 21530
refl 21537
law 21540
subst 21539 113 13303 20655 21541
+ 1 7780
= 21499 21543
refl 21498
law 21545
subst 21544 546 21240 21335 21546
subst 21501 21537 21502 21542 21547
subst 21501 21502 21497 21536 21548
subst 21500 21498 21497 21549 21546
+ 21495 13
+ 127 583
+ 21552 15462
= 21553 1
+ 1 21240
+ 112 21555
+ 5 21242
+ 127 21557
= 21558 1
+ 112 21240
+ 1 21560
+ 127 21242
+ 5 21562
= 21563 8
+ 127 25
= 21565 21151
spec 15891 5 15892
spec 21566 435 21567
refl 21561
law 21569
subst 21564 21560 21496 21568 21570
spec 15900 21240 15901
subst 21559 21561 21497 21571 21572
+ 435 13
+ 112 21574
+ 583 15462
+ 127 21576
= 21577 128
= 21576 1
+ 1 546
+ 5 15310
= 21581 8
refl 21580
law 21583
subst 21582 546 21240 21335 21584
spec 21523 5 21524
subst 21579 21580 21555 21585 21586
refl 21575
law 21588
subst 21578 21574 21555 21587 21589
+ 21552 1
+ 127 1104
= 21591 21592
+ 546 1
= 21594 15888
all 21595
spec 23 112 2043
spec 21596 435 21597
spec 21593 13 21598
subst 21554 21575 21556 21590 21599
subst 21554 21556 21497 21573 21600
+ 21495 8
+ 21552 18
= 21603 21591
refl 21602
law 21605
subst 21604 8 13 15692 21606
+ 1 18
= 21490 21608
refl 21487
law 21610
subst 21609 1033 21495 21517 21611
subst 21494 21602 21551 21607 21612
subst 21494 21551 21497 21601 21613
subst 21494 21497 21498 21550 21614
subst 21493 113 17 21231 21615
subst 21491 546 127 21221 21616
mp 21488 21489 21617
intro 21618
mp 21486 2043 21619
intro 21620
gen 21621
mp 116 2043 21622
intro 21623
dne 21624
mp 21481 2043 21625
intro 21626
gen 21627
mp 131 2043 21628
intro 21629
dne 21630
intro 21631
intro 21632
gen 21633
gen 21634
gen 21635
gen 21636
mp 145 21476 21637
intro 21638
= 7782 17
spec 20082 8 2043
+ 435 18
= 21642 1
= 21642 13
= 1 12998
subst 21645 7780 112 2043 13127
subst 2852 112 7780 21646 2854
+ 1 20577
+ 12998 5
= 1 21649
= 21649 1
+ 13300 5
= 21652 1
+ 5 10432
spec 32 127 15750
+ 17 546
= 21656 25
spec 9938 1 9939
refl 15899
law 21659
subst 21657 128 10432 21658 21660
+ 13300 1
+ 17 2051
= 21662 21663
spec 15412 127 15413
spec 21664 1 21665
subst 21653 15899 21654 21661 21666
subst 21653 21654 21648 21655 21667
= 21649 13
spec 9938 5 9939
refl 7781
law 21671
subst 21669 7780 20577 21670 21672
subst 21651 21173 21648 21668 21673
subst 21650 7781 21648 21674 21672
+ 127 13
+ 435 15462
= 21677 1
+ 5 12998
= 21679 8
refl 21543
law 21681
subst 21680 7780 20577 21670 21682
all 21523
spec 34 127 2043
spec 21684 1 21685
spec 15890 5 21686
subst 21678 21543 21648 21683 21687
= 21642 2051
refl 7782
law 21690
subst 21689 8 13 15692 21691
subst 21643 21676 21648 21688 21692
subst 21643 21648 7781 21675 21693
subst 21644 7780 112 21647 21694
subst 21643 113 17 21231 21695
mp 21640 21641 21696
intro 21697
mp 20084 2043 21698
intro 21699
gen 21700
mp 116 2043 21701
intro 21702
dne 21703
mp 14990 2043 21704
intro 21705
gen 21706
mp 116 2043 21707
intro 21708
dne 21709
intro 21710
intro 21711
gen 21712
gen 21713
gen 21714
mp 126 21639 21715
intro 21716
= 4657 1
spec 106 0 2043
= 4659 1
subst 21720 5 1 2043 4892
mp 21718 21719 21721
intro 21722
intro 21723
gen 21724
gen 21725
mp 111 21717 21726
intro 21727
= 17993 193
spec 100 51 2043
= 1 6
subst 21731 193 302 18012 20966
subst 17997 302 193 21732 17995
mp 21729 21730 21733
intro 21734
gen 21735
mp 103 21728 21736
intro 21737
spec 95 1 2043
spec 3 1 2043
mp 3 21739 21740
intro 21741
gen 21742
mp 98 21738 21743
intro 21744
= 17998 1
spec 90 0 2043
mp 21746 21747 18002
intro 21748
gen 21749
mp 93 21745 21750
intro 21751
* 69 193
* 17 221
= 21753 21754
imp 84 21755
all 21756
* 1 0
* 5 21758
= 1000 21759
ind 84
* 69 0
= 21762 1
* 5 0
* 17 0
= 21765 70
= 1 21764
mul0 1
law 21768
refl 21758
law 21770
subst 21767 21758 0 21769 21771
refl 21764
law 21773
subst 21766 0 21758 21772 21774
= 1 21765
mul0 5
law 21777
subst 21776 21764 0 21778 21774
subst 2483 21764 21759 21775 21779
mul0 59
law 21781
subst 21763 0 21759 21780 21782
mp 21760 21761 21783
* 419 6
= 21785 1
+ 82 69
* 419 5
+ 21788 419
= 21789 1
+ 83 69
+ 18667 419
= 21792 1
+ 59 5
* 17 21794
+ 69 17
* 112 21796
= 21797 324
= 1 20551
mulS 5 1
law 21800
refl 221
law 21802
subst 21799 221 21794 21801 21803
refl 21795
law 21805
subst 21798 21794 221 21804 21806
= 1 21797
+ 69 1
* 112 21809
+ 18667 324
= 21810 21811
spec 16291 59 16292
spec 21812 5 21813
subst 21808 21795 21791 21814 21806
subst 21793 21795 21754 21807 21815
= 21789 17754
refl 21787
law 21818
subst 21817 82 83 2043 21819
subst 21790 21791 21754 21816 21820
mulS 69 1
law 21822
subst 21786 21787 21754 21821 21823
intro 21824
gen 21825
mp 21757 21784 21826
gen 21827
gen 21828
mp 87 21752 21829
intro 21830
* 6394 5
= 21832 1
* 1 18
* 5 6394
= 21835 1
+ 9056 64
+ 8279 5064
= 21838 1
+ 70 64
+ 148 5064
+ 148 1
= 21841 21842
spec 66 1 2043
spec 65 5 21844
refl 21840
law 21846
subst 21843 64 59 21845 21847
= 21838 20631
spec 65 17 21844
refl 21837
law 21851
subst 21849 9056 70 21850 21852
subst 21839 21840 77 21848 21853
* 5 113
+ 8279 59
= 21855 21856
spec 73 17 15552
spec 21857 5 21858
subst 21836 21837 77 21854 21859
* 6394 1
* 1 6394
= 21861 21862
spec 66 18 2043
spec 21863 1 21864
subst 21833 21834 77 21860 21865
gen 21866
gen 21867
gen 21868
mp 81 21831 21869
intro 21870
* 17 20756
+ 69 220
= 21872 21873
imp 72 21874
all 21875
* 5 17998
+ 59 21764
= 21877 21878
ind 72
* 17 4657
= 21881 1
= 69 1
+ 59 0
+ 69 0
= 21885 21809
refl 21884
law 21887
subst 21886 0 21764 21779 21888
= 1 21885
add0 59
law 21891
subst 21890 21884 59 21892 21888
subst 21883 21884 21878 21889 21893
= 21881 70
refl 21877
law 21896
subst 21895 17998 1 18002 21897
subst 21882 59 21878 21894 21898
mp 21879 21880 21899
* 112 20771
= 21901 1
* 17 9
* 112 20769
= 21904 1
+ 68 17
* 112 18
+ 21907 112
= 21908 1
+ 71 17
+ 419 148
+ 21911 112
= 21912 1
+ 70 17
+ 69 21914
+ 148 112
+ 419 21916
+ 419 1
= 21917 21918
mulS 17 1
law 21920
subst 20471 220 21914 21921 20473
refl 21915
law 21923
subst 21919 21914 220 21922 21924
+ 21911 1
+ 419 21842
= 21926 21927
+ 10132 5
+ 21929 1
+ 10132 8
= 21930 21931
all 21932
spec 23 69 2043
spec 21933 70 21934
spec 21928 17 21935
subst 21913 21915 21873 21925 21936
= 21908 13303
refl 21906
law 21939
subst 21938 68 71 2043 21940
subst 21909 21910 21873 21937 21941
mulS 17 8
law 21943
subst 21905 21906 21873 21942 21944
= 21901 324
refl 21872
law 21947
subst 21946 20756 9 20774 21948
subst 21902 21903 21873 21945 21949
intro 21950
gen 21951
mp 21876 21900 21952
gen 21953
gen 21954
mp 75 21871 21955
intro 21956
= 221 19526
imp 65 21958
all 21959
= 21758 48
ind 65
= 21764 1
* 0 5
= 1 21964
spec 49 1 2043
refl 48
law 21967
subst 21965 48 0 21966 21968
subst 21963 0 48 21969 21769
mp 21961 21962 21970
= 20551 1
= 21796 1
+ 64 5
= 1 12476
spec 62 1 2043
spec 61 5 21976
refl 19526
law 21978
subst 21975 19526 21974 21977 21979
= 21796 42
refl 21794
law 21982
subst 21981 59 64 2043 21983
subst 21973 21974 19526 21980 21984
subst 21972 21794 19526 21985 21801
intro 21986
gen 21987
mp 21960 21971 21988
gen 21989
mp 67 21957 21990
intro 21991
* 6 193
+ 221 193
= 21993 21994
imp 61 21995
all 21996
+ 21758 0
= 19649 21998
ind 61
= 19653 1
+ 21764 0
= 1 22002
add0 21758
law 22004
refl 21998
law 22006
subst 22003 21998 21758 22005 22007
subst 2483 21758 21998 22008 21772
subst 22001 0 21998 22009 19657
mp 21999 22000 22010
* 168 6
= 22012 1
+ 267 168
= 22014 1
+ 60 6
+ 69 5
+ 22017 168
= 22018 1
+ 60 5
s 22020
+ 22017 17
s 22022
= 22023 1
+ 21794 1
s 22025
+ 21796 5
s 22027
= 22028 1
+ 21794 193
+ 21796 6
= 22031 20990
refl 22030
law 22033
subst 22032 21794 221 21804 22034
= 1 22031
addS 21794 1
law 22037
subst 22036 22030 22026 22038 22034
subst 22029 22030 21994 22035 22039
= 22023 193
+ 22017 1
+ 21809 5
= 22042 22043
+ 516 1
+ 21918 5
= 22045 22046
all 22047
spec 29 59 2043
spec 22048 1 22049
spec 22044 5 22050
refl 22021
law 22052
subst 22041 22020 22025 22051 22053
subst 22024 22026 21994 22040 22054
addS 60 5
law 22056
subst 22019 22021 21994 22055 22057
= 22014 20994
subst 22059 58 60 2043 19773
subst 22015 22016 21994 22058 22060
mulS 6 1
law 22062
subst 22013 19771 21994 22061 22063
intro 22064
gen 22065
mp 21997 22011 22066
gen 22067
mp 63 21992 22068
intro 22069
* 51 193
= 22071 193
imp 56 22072
all 22073
* 51 0
= 22075 0
ind 56
mul0 51
law 22078
mp 22076 22077 22079
* 51 6
= 22081 1
+ 55 51
+ 233 51
= 22084 1
+ 55 0
s 22086
+ 233 0
s 22088
= 22089 1
s 55
= 234 193
refl 22091
law 22093
subst 22092 55 1 2043 22094
= 22089 193
add0 55
law 22097
refl 22087
law 22099
subst 22096 22086 55 22098 22100
subst 22090 22091 193 22095 22101
addS 55 0
law 22103
subst 22085 22087 193 22102 22104
mulS 51 1
law 22106
subst 22082 22083 193 22105 22107
intro 22108
gen 22109
mp 22074 22080 22110
mp 57 22070 22111
intro 22112
= 4897 1
+ 21758 1
+ 21764 5
= 22116 1
= 22116 13
refl 22115
law 22119
subst 22118 21758 0 21769 22120
subst 22117 2 1 21740 22121
mulS 1 0
law 22123
subst 22114 22115 1 22122 22124
gen 22125
mp 54 22113 22126
intro 22127
* 0 193
= 22129 0
imp 49 22130
all 22131
* 0 0
= 22133 0
ind 49
mul0 0
law 22136
mp 22134 22135 22137
* 0 6
= 22139 1
+ 48 0
+ 21964 0
= 22142 1
add0 48
law 22144
subst 22143 48 0 2043 22145
mulS 0 1
law 22147
subst 22140 22141 0 22146 22148
intro 22149
gen 22150
mp 22132 22138 22151
mp 50 22128 22152
intro 22153
= 113 25
imp 22155 3484
= 128 8
imp 22157 20484
all 22158
spec 40 17 2043
spec 22159 5 22160
spec 22156 1 22161
= 135 1
= 21047 1
spec 14 5 17994
subst 22164 13 8 22165 2043
subst 22163 42 8 22166 21083
mp 36 22162 22167
intro 22168
gen 22169
gen 22170
gen 22171
mp 47 22154 22172
intro 22173
+ 17 193
= 22175 20756
imp 22176 37
imp 38 22177
all 22178
= 4657 17998
imp 22180 104
ind 38
subst 21720 17998 1 18002 2043
subst 4308 4657 1 22183 21006
intro 22184
mp 22181 22182 22185
= 21042 9
inj 25 8
law 22188
+ 112 6
= 22190 1
subst 22191 20756 9 20774 2043
= 1 22190
addS 17 1
law 22194
refl 22175
law 22196
subst 22193 22175 21042 22195 22197
subst 21045 22175 9 22192 22198
mp 22187 22189 22199
mp 36 2043 22200
intro 22201
intro 22202
gen 22203
mp 22179 22186 22204
gen 22205
gen 22206
mp 41 22174 22207
intro 22208
+ 112 18
= 22210 1
+ 6394 5
= 22212 1
+ 15462 1
+ 17 112
+ 22215 1
= 22216 16151
spec 15412 17 15413
spec 22217 1 22218
= 22212 13
spec 13304 5 13305
refl 19
law 22222
subst 22220 18 15462 22221 22223
subst 22213 22214 31 22219 22224
= 1 22212
+ 6394 1
= 22227 16150
spec 7784 5 7785
spec 22228 1 22229
subst 22226 19 20 22230 22223
subst 22211 19 31 22225 22231
gen 22232
gen 22233
gen 22234
mp 35 22209 22235
intro 22236
+ 17 13
+ 135 17
= 1 22239
spec 7784 1 7785
spec 15411 5 22241
refl 26
law 22243
subst 22240 26 22238 22242 22244
= 22210 113
refl 20
law 22247
subst 22246 8 13 15692 22248
subst 22211 22238 26 22245 22249
subst 22213 20 26 22250 22230
gen 22251
gen 22252
gen 22253
mp 30 22237 22254
intro 22255
+ 18 193
+ 17 20756
= 22257 22258
imp 21 22259
all 22260
+ 8 0
+ 5 17998
= 22262 22263
ind 21
+ 18 0
= 22266 1
= 18 25
= 1 4657
refl 17998
law 22270
subst 22269 17998 1 18002 22271
subst 22268 1 17998 22272 4486
add0 8
law 22274
subst 22267 8 22263 22273 22275
mp 22264 22265 22276
+ 6394 6
= 22278 1
s 19
s 22212
= 22281 1
s 20
s 22210
= 22284 1
+ 17 9
+ 112 20769
= 22287 113
refl 22286
law 22289
subst 22288 9 20756 20777 22290
= 1 22287
addS 17 8
law 22293
subst 22292 22286 22283 22294 22290
subst 22285 22286 22258 22291 22295
= 22281 193
refl 22280
law 22298
subst 22297 19 20 2043 22299
subst 22282 22283 22258 22296 22300
addS 18 1
law 22302
subst 22279 22280 22258 22301 22303
intro 22304
gen 22305
mp 22261 22277 22306
gen 22307
gen 22308
mp 24 22256 22309
intro 22310
= 20756 17940
imp 14 22312
all 22313
= 17998 2
ind 14
= 1 11427
refl 2
law 22318
subst 22317 2 1 21740 22319
subst 21718 1 2 22320 18002
mp 22315 22316 22321
s 13
= 1 17943
spec 11 1 2043
spec 10 5 22325
subst 22324 17940 22323 22326 18014
= 20769 193
refl 9
law 22329
subst 22328 8 13 2043 22330
subst 20770 22323 17940 22327 22331
subst 21002 9 17940 22332 20774
intro 22333
gen 22334
mp 22314 22322 22335
gen 22336
mp 16 22311 22337
intro 22338
+ 6 193
s 20756
= 22340 22341
imp 10 22342
all 22343
+ 193 0
= 22345 17999
ind 10
+ 6 0
= 22348 1
subst 20944 1 17998 22272 20966
add0 193
law 22351
subst 22349 193 17999 22350 22352
mp 22346 22347 22353
+ 168 6
= 22355 1
s 7
s 17946
= 22358 1
s 9
s 20769
= 22361 193
refl 22360
law 22363
subst 22362 9 20756 20777 22364
= 22358 193
refl 22357
law 22367
subst 22366 7 9 2043 22368
subst 22359 22360 22341 22365 22369
addS 6 1
law 22371
subst 22356 22357 22341 22370 22372
intro 22373
gen 22374
mp 22344 22354 22375
gen 22376
mp 12 22339 22377
intro 22378
+ 0 193
= 22380 193
imp 3 22381
all 22382
+ 0 0
= 22384 0
ind 3
mp 22385 22386 4560
+ 0 6
= 22388 1
s 2
s 11427
= 22391 193
refl 22390
law 22393
subst 22392 2 1 2043 22394
addS 0 1
law 22396
subst 22389 22390 193 22395 22397
intro 22398
gen 22399
mp 22383 22387 22400
mp 4 22379 22401"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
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
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4))))))))) :=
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
