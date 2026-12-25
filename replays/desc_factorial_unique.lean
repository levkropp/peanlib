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
v n9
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
v n7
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
v n6
s 103
+ 104 3
v n5
= 105 106
imp 107 9
all 108
imp 109 9
= 3 0
imp 110 111
+ 106 3
= 113 103
imp 114 9
all 115
imp 116 9
v n8
+ 118 32
= 119 25
v n14
= 24 121
imp 122 9
all 123
imp 124 9
imp 125 68
all 126
all 127
s 106
+ 129 3
v n12
s 131
* 132 5
s 133
= 130 134
imp 135 9
all 136
imp 137 9
* 3 134
+ 139 106
= 13 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 128 148
imp 149 9
imp 150 9
imp 22 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
v n13
= 24 160
imp 161 9
all 162
imp 163 9
imp 164 68
all 165
all 166
v n11
s 168
* 169 5
s 170
= 73 171
imp 172 9
all 173
imp 174 9
* 3 171
+ 176 39
= 13 177
imp 178 9
all 179
imp 180 9
imp 181 9
imp 175 182
imp 183 9
imp 184 9
imp 167 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
= 24 118
imp 197 9
all 198
imp 199 9
imp 200 68
all 201
all 202
s 32
+ 204 3
* 104 5
s 206
= 205 207
imp 208 9
all 209
imp 210 9
* 3 207
+ 212 32
= 13 213
imp 214 9
all 215
imp 216 9
imp 217 9
imp 211 218
imp 219 9
imp 220 9
imp 203 221
imp 222 9
imp 223 9
imp 22 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
* 5 3
* 233 39
= 234 13
imp 235 9
imp 232 236
imp 237 9
imp 238 9
imp 196 239
imp 240 9
imp 241 9
imp 159 242
imp 243 9
imp 244 9
imp 120 245
imp 246 9
imp 247 9
all 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 253 9
all 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 117 259
imp 260 9
imp 112 261
imp 262 9
= 32 233
imp 264 9
imp 263 265
imp 266 9
imp 267 9
imp 102 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
= 13 233
imp 277 9
imp 263 278
imp 279 9
imp 280 9
imp 102 281
imp 282 9
imp 283 9
all 284
imp 285 9
imp 286 9
all 287
imp 288 9
= 5 3
imp 289 290
imp 276 291
all 292
all 293
all 294
all 295"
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
imp 999 89
all 2139
hyp
spec 888 17 2141
+ 844 1
= 2143 435
imp 2144 89
all 2145
imp 2146 89
imp 2147 191
+ 435 1
= 2149 583
imp 2150 89
all 2151
imp 2152 89
+ 761 112
= 2154 794
= 902 1159
imp 2156 89
all 2157
imp 2158 89
+ 1164 435
= 17 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 2167 89
imp 1155 2168
imp 2169 89
imp 2170 89
imp 247 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 633 1478
imp 2180 89
all 2181
imp 2182 89
+ 1483 127
= 17 2184
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2191 89
imp 1475 2192
imp 2193 89
imp 2194 89
imp 247 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 1618
imp 2204 89
imp 2205 89
imp 2179 2206
imp 2207 89
imp 2208 89
imp 2155 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2153 2223
imp 2224 89
imp 2148 2225
imp 2226 89
imp 2227 89
all 2228
= 1097 17
imp 2230 89
all 2231
imp 2232 89
imp 2233 191
= 25 590
imp 2235 89
all 2236
imp 2237 89
= 1033 894
imp 1147 1735
imp 2240 89
imp 2241 89
imp 2239 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2238 2256
imp 2257 89
imp 2234 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
spec 2041 127 2141
spec 2263 112 2264
= 112 17
= 127 1
= 1 112
+ 903 1
= 2269 590
imp 2270 89
all 2271
imp 2272 89
imp 2273 191
+ 590 1
= 2275 761
imp 2276 89
all 2277
imp 2278 89
+ 894 112
= 2280 1035
v n16
= 169 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 286
all 2287
all 2288
s 1148
* 2290 5
s 2291
= 902 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 435
= 17 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 89
imp 2289 2306
imp 2307 89
imp 2308 89
imp 247 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
= 633 1122
imp 2318 89
all 2319
imp 2320 89
+ 1127 127
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 1118 2330
imp 2331 89
imp 2332 89
imp 247 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 1618
imp 2342 89
imp 2343 89
imp 2317 2344
imp 2345 89
imp 2346 89
imp 2281 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2279 2361
imp 2362 89
imp 2274 2363
imp 2364 89
imp 2365 2069
imp 2366 89
imp 2367 89
imp 1820 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
+ 1043 1
= 2377 761
imp 2378 89
all 2379
imp 2380 89
imp 2381 191
+ 761 1
= 2383 794
imp 2384 89
all 2385
imp 2386 89
+ 1035 112
= 2388 1156
v n17
= 169 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 286
all 2395
all 2396
s 1111
* 2398 5
s 2399
= 902 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 435
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2397 2414
imp 2415 89
imp 2416 89
imp 247 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
= 633 2292
imp 2426 89
all 2427
imp 2428 89
+ 2297 127
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2289 2438
imp 2439 89
imp 2440 89
imp 247 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 1618
imp 2450 89
imp 2451 89
imp 2425 2452
imp 2453 89
imp 2454 89
imp 2389 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2387 2469
imp 2470 89
imp 2382 2471
imp 2472 89
= 435 59
imp 2474 89
imp 2473 2475
imp 2476 89
imp 2477 89
imp 1538 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
= 112 70
imp 2067 2487
imp 930 2488
imp 2486 2489
+ 1511 1
= 2491 794
imp 2492 89
all 2493
imp 2494 89
imp 2495 191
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
s 2282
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
= 633 2400
imp 2540 89
all 2541
imp 2542 89
+ 2405 127
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2543 2549
imp 2550 89
imp 2551 89
imp 2397 2552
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
imp 2563 1618
imp 2564 89
imp 2565 89
imp 2539 2566
imp 2567 89
imp 2568 89
imp 2503 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2501 2583
imp 2584 89
imp 2496 2585
imp 2586 89
= 583 59
imp 2588 89
imp 2587 2589
imp 2590 89
imp 2591 89
imp 2203 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2365 2068
imp 1820 2601
imp 2600 2602
all 2603
+ 1476 1
= 2605 894
imp 2606 89
all 2607
imp 2608 89
imp 2609 191
+ 894 1
= 2611 1035
imp 2612 89
all 2613
imp 2614 89
+ 1119 112
= 2616 1148
v n19
= 169 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 286
all 2623
all 2624
s 2390
* 2626 5
s 2627
= 902 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 435
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
imp 2641 89
imp 2625 2642
imp 2643 89
imp 2644 89
imp 247 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
= 633 2514
imp 2654 89
all 2655
imp 2656 89
+ 2519 127
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
imp 2665 89
imp 2511 2666
imp 2667 89
imp 2668 89
imp 247 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 1618
imp 2678 89
imp 2679 89
imp 2653 2680
imp 2681 89
imp 2682 89
imp 2617 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2615 2697
imp 2698 89
imp 2610 2699
imp 2700 89
imp 2701 2069
imp 2702 89
imp 2703 89
imp 1184 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2473 2130
imp 1538 2713
imp 2712 2714
all 2715
all 2716
+ 1157 1
= 2718 583
imp 2719 89
all 2720
imp 2721 89
imp 2722 191
= 1104 1156
imp 2724 89
all 2725
imp 2726 89
= 1109 1111
v n20
= 169 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 286
all 2734
all 2735
s 2504
* 2737 5
s 2738
= 902 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 435
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
imp 2752 89
imp 2736 2753
imp 2754 89
imp 2755 89
imp 247 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 2046
imp 2765 89
imp 2766 89
imp 2728 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2727 2781
imp 2782 89
imp 2723 2783
imp 2784 89
imp 2785 2069
imp 2786 89
imp 2787 89
imp 1094 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 2491 127
imp 2797 89
all 2798
imp 2799 89
imp 2800 191
= 128 894
imp 2802 89
all 2803
imp 2804 89
= 1467 1119
imp 2539 2108
imp 2807 89
imp 2808 89
imp 2806 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2805 2823
imp 2824 89
imp 2801 2825
imp 2826 89
imp 2827 2130
imp 2104 2828
imp 2796 2829
all 2830
all 2831
all 2832
spec 2137 435 2141
spec 2833 127 2834
spec 2717 17 2835
spec 2604 5 2836
spec 2490 1 2837
mp 2376 2838 2141
mp 965 2839 2141
mp 2227 2840 2141
refl 17
law 2842
subst 2268 17 59 2841 2843
imp 2365 2475
imp 2845 89
imp 2846 89
imp 1820 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2473 2589
imp 2856 89
imp 2857 89
imp 1538 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
= 127 70
imp 2067 2867
imp 930 2868
imp 2866 2869
= 590 59
imp 2871 89
imp 2587 2872
imp 2873 89
imp 2874 89
imp 2203 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2365 2474
imp 1820 2884
imp 2883 2885
all 2886
spec 2717 112 2835
spec 2887 5 2888
spec 2870 1 2889
mp 2855 2890 2141
mp 965 2891 2141
mp 2227 2892 2141
subst 2267 59 17 2844 2893
mp 2266 2141 2894
intro 2895
gen 2896
mp 2229 2265 2897
intro 2898
dne 2899
mp 37 2141 2900
intro 2901
gen 2902
mp 2140 2142 2903
intro 2904
dne 2905
intro 2906
intro 2907
gen 2908
gen 2909
gen 2910
gen 2911
intro 2912
= 112 69
= 127 419
= 435 1
* 127 112
= 64 2917
= 1 17
= 2143 905
imp 2920 89
all 2921
imp 2922 89
+ 910 583
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 901 2932
imp 2933 89
imp 2934 89
imp 247 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
= 736 1045
imp 2944 89
all 2945
imp 2946 89
+ 1050 112
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 1042 2956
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
= 17 1
imp 2967 2968
imp 1070 2969
= 736 1513
imp 2971 89
all 2972
imp 2973 89
+ 1518 112
= 17 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 89
imp 1510 2983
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
imp 2994 104
imp 1538 2995
all 2996
spec 1441 435 2141
spec 2997 5 2998
spec 2970 112 2999
mp 1094 3000 2141
mp 2943 3001 2141
refl 5
law 3003
subst 2919 5 112 3002 3004
* 127 1
= 3006 2917
= 1 5
= 17 0
imp 1101 3009
* 59 583
= 3011 17
imp 3012 89
imp 999 3013
imp 3014 89
imp 3015 89
imp 1184 3016
imp 3017 89
imp 3018 89
imp 1147 3019
imp 3020 89
imp 3021 89
imp 1110 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 1108 3036
imp 3037 89
imp 3010 3038
imp 3039 89
imp 2273 1461
imp 2341 1544
imp 3042 89
imp 3043 89
imp 2317 3044
imp 3045 89
imp 3046 89
imp 2281 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 2279 3061
imp 3062 89
imp 3041 3063
imp 3064 89
imp 2365 104
imp 3065 3066
imp 2381 1461
imp 2449 1544
imp 3069 89
imp 3070 89
imp 2425 3071
imp 3072 89
imp 3073 89
imp 2389 3074
imp 3075 89
imp 3076 89
all 3077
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
imp 2387 3088
imp 3089 89
imp 3068 3090
imp 3091 89
imp 2473 104
imp 3092 3093
all 3094
= 2491 112
imp 3096 89
all 3097
imp 3098 89
imp 3099 1461
= 113 894
imp 3101 89
all 3102
imp 3103 89
= 1771 1119
imp 2539 1823
imp 3106 89
imp 3107 89
imp 3105 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3104 3122
imp 3123 89
imp 3100 3124
imp 3125 89
imp 3099 191
imp 2539 1848
imp 3128 89
imp 3129 89
imp 3105 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3104 3144
imp 3145 89
imp 3127 3146
imp 3147 89
imp 3148 104
imp 3126 3149
all 3150
all 3151
spec 1874 583 2141
spec 3152 435 3153
spec 3095 1 3154
spec 3067 17 3155
mp 2067 3156 2141
mp 3040 3157 2141
refl 1
law 3159
subst 3008 1 17 3158 3160
refl 419
law 3162
subst 3007 17 1 3161 3163
subst 2918 112 5 3005 3164
subst 2916 59 419 3165 2141
intro 3166
mp 2068 2141 2141
intro 3168
intro 3169
mp 2070 2141 3170
intro 3171
dne 3172
mp 2068 3167 3173
intro 3174
mp 2067 2141 2141
intro 3176
intro 3177
mp 2070 2141 3178
intro 3179
dne 3180
mp 2067 3175 3181
intro 3182
mp 2071 2141 2141
intro 3184
intro 3185
mp 2073 2141 3186
intro 3187
dne 3188
mp 2071 3183 3189
intro 3190
mp 1094 2141 2141
intro 3192
intro 3193
mp 2073 2141 3194
intro 3195
dne 3196
mp 1094 3191 3197
intro 3198
mp 2074 3199 2141
mp 2915 2141 3200
intro 3201
gen 3202
mp 2076 2141 3203
intro 3204
dne 3205
mp 2914 2141 3206
intro 3207
gen 3208
mp 2079 2141 3209
intro 3210
dne 3211
intro 3212
intro 3213
intro 3214
gen 3215
gen 3216
gen 3217
gen 3218
gen 3219
mp 2138 2913 3220
intro 3221
s 369
+ 3223 1
= 3224 17
imp 3225 89
all 3226
imp 3227 89
imp 3228 191
= 25 369
imp 3230 89
all 3231
imp 3232 89
= 1033 844
= 902 1923
imp 3235 89
all 3236
imp 3237 89
+ 1928 435
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3238 3244
imp 3245 89
imp 3246 89
imp 1920 3247
imp 3248 89
imp 3249 89
imp 247 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 1735
imp 3259 89
imp 3260 89
imp 3234 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3233 3275
imp 3276 89
imp 3229 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
all 3282
imp 2041 3283
all 3284
imp 311 191
= 25 0
imp 3287 89
all 3288
imp 3289 89
= 1033 0
= 902 234
imp 3292 89
all 3293
imp 3294 89
+ 239 435
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 289 3304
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
imp 3315 1735
imp 3316 89
imp 3317 89
imp 3291 3318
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
imp 3290 3332
imp 3333 89
imp 3286 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
all 3339
ind 2041
imp 315 890
imp 216 89
all 3343
imp 3344 89
= 892 0
imp 3315 1008
imp 3347 89
imp 3348 89
imp 3346 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3345 3363
imp 3364 89
imp 3342 3365
imp 3366 89
spec 3337 0 2141
imp 315 3367
spec 1031 0 2141
spec 3369 1 3370
= 0 1
imp 3372 89
imp 3373 315
imp 97 3374
spec 210 0 2141
spec 3375 1 3376
spec 97 1 2141
mp 97 3377 3378
refl 0
law 3380
subst 191 0 1 2141 3381
mp 191 2141 3382
intro 3383
mp 3373 3379 3384
mp 315 3371 3385
mp 3367 3368 3386
intro 3387
mp 3339 2141 3388
intro 3389
imp 315 1231
imp 3315 1880
imp 3392 89
imp 3393 89
imp 3346 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3345 3408
imp 3409 89
imp 3391 3410
imp 3411 89
spec 3337 51 2141
subst 3008 1 0 2141 3160
spec 1312 0 2141
subst 3412 0 1 3414 3415
mp 3412 3413 3416
intro 3417
mp 3339 2141 3418
intro 3419
mp 192 3390 3420
intro 3421
dne 3422
gen 3423
mp 3340 3341 3424
spec 198 1 2141
mp 192 3426 2141
= 1973 112
imp 3428 89
all 3429
imp 3430 89
imp 3431 191
= 113 632
imp 3433 89
all 3434
imp 3435 89
= 1771 938
imp 2007 1848
imp 3438 89
imp 3439 89
imp 3437 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3436 3454
imp 3455 89
imp 3432 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
= 633 17
imp 3462 89
all 3463
imp 3464 89
imp 3465 191
= 25 127
imp 3467 89
all 3468
imp 3469 89
= 1033 590
imp 1796 1735
imp 3472 89
imp 3473 89
imp 3471 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3470 3488
imp 3489 89
imp 3466 3490
imp 3491 89
imp 3492 89
all 3493
= 902 17
imp 3495 89
all 3496
imp 3497 89
imp 3498 191
= 25 435
imp 3500 89
all 3501
imp 3502 89
= 1033 761
imp 1503 1735
imp 3505 89
imp 3506 89
imp 3504 3507
imp 3508 89
imp 3509 89
all 3510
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
imp 3503 3521
imp 3522 89
imp 3499 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
spec 3528 1 2141
= 1644 127
imp 3530 89
all 3531
imp 3532 89
imp 3533 191
= 128 634
imp 3535 89
all 3536
imp 3537 89
= 1467 903
imp 1685 2108
imp 3540 89
imp 3541 89
imp 3539 3542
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
imp 3538 3556
imp 3557 89
imp 3534 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 902 369
imp 3564 89
all 3565
imp 3566 89
imp 3567 191
= 736 435
imp 3569 89
all 3570
imp 3571 89
= 1912 761
imp 1503 1951
imp 3574 89
imp 3575 89
imp 3573 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3572 3590
imp 3591 89
imp 3568 3592
imp 3593 89
imp 3594 89
all 3595
= 2143 17
imp 3597 89
all 3598
imp 3599 89
imp 3600 191
= 25 583
imp 3602 89
all 3603
imp 3604 89
= 1033 794
imp 2179 1735
imp 3607 89
imp 3608 89
imp 3606 3609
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
imp 3620 89
all 3621
imp 3622 89
imp 3605 3623
imp 3624 89
imp 3601 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
spec 3630 6 2141
s 844
+ 3632 1
= 3633 435
imp 3634 89
all 3635
imp 3636 89
imp 3637 191
= 2149 844
imp 3639 89
all 3640
imp 3641 89
= 2154 1043
= 169 2290
imp 3644 89
all 3645
imp 3646 89
imp 3647 286
all 3648
all 3649
s 1157
* 3651 5
s 3652
= 902 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 435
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
imp 3678 2206
imp 3679 89
imp 3680 89
imp 3643 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3642 3695
imp 3696 89
imp 3638 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3533 216
imp 1538 1692
imp 3704 89
imp 3705 89
imp 1685 3706
imp 3707 89
imp 3708 89
imp 3539 3709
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
imp 3538 3723
imp 3724 89
imp 3703 3725
imp 3726 89
spec 3700 8 2141
= 3633 5
imp 3729 89
all 3730
imp 3731 89
= 18 0
imp 3732 3733
= 8 844
imp 3735 89
all 3736
imp 3737 89
= 892 1043
+ 583 435
* 59 3740
= 3741 17
imp 3742 89
imp 999 3743
imp 3744 89
imp 3745 89
imp 965 3746
imp 3747 89
imp 3748 89
imp 3678 3749
imp 3750 89
imp 3751 89
imp 3739 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3738 3766
imp 3767 89
imp 3734 3768
imp 3769 89
= 1 127
refl 112
law 3772
subst 3771 112 168 2141 3773
= 902 112
imp 3775 89
all 3776
imp 3777 89
imp 3778 1461
= 113 435
imp 3780 89
all 3781
imp 3782 89
= 1771 761
imp 1503 1823
imp 3785 89
imp 3786 89
imp 3784 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3783 3801
imp 3802 89
imp 3779 3803
imp 3804 89
= 2143 127
imp 3806 89
all 3807
imp 3808 89
imp 3809 3009
= 128 583
imp 3811 89
all 3812
imp 3813 89
= 1467 794
imp 1538 3016
imp 3816 89
imp 3817 89
imp 2179 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3814 3835
imp 3836 89
imp 3810 3837
imp 3838 89
= 2143 632
imp 3840 89
all 3841
imp 3842 89
imp 3843 191
= 633 583
imp 3845 89
all 3846
imp 3847 89
= 1578 794
imp 2179 1621
imp 3850 89
imp 3851 89
imp 3849 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3848 3866
imp 3867 89
imp 3844 3868
imp 3869 89
= 3633 632
imp 3871 89
all 3872
imp 3873 89
imp 3874 3287
= 633 844
imp 3876 89
all 3877
imp 3878 89
= 1578 1043
+ 583 127
* 59 3881
= 3882 17
imp 3883 89
imp 999 3884
imp 3885 89
imp 3886 89
imp 1614 3887
imp 3888 89
imp 3889 89
imp 3678 3890
imp 3891 89
imp 3892 89
imp 3880 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3879 3907
imp 3908 89
imp 3875 3909
imp 3910 89
imp 3870 3911
imp 3839 3912
= 1097 435
imp 3914 89
all 3915
imp 3916 89
imp 3917 1461
= 2149 590
imp 3919 89
all 3920
imp 3921 89
= 2154 894
imp 2203 1544
imp 3924 89
imp 3925 89
imp 1147 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3922 3943
imp 3944 89
imp 3918 3945
imp 3946 89
= 1097 634
imp 3948 89
all 3949
imp 3950 89
imp 3951 191
= 902 590
imp 3953 89
all 3954
imp 3955 89
+ 903 112
= 3957 894
= 633 1660
imp 3959 89
all 3960
imp 3961 89
+ 1665 127
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
imp 1657 3971
imp 3972 89
imp 3973 89
imp 247 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 1618
imp 3983 89
imp 3984 89
imp 1147 3985
imp 3986 89
imp 3987 89
imp 3958 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 3956 4002
imp 4003 89
imp 3952 4004
imp 4005 89
s 938
+ 4007 1
= 4008 634
imp 4009 89
all 4010
imp 4011 89
imp 4012 216
= 902 938
imp 4014 89
all 4015
imp 4016 89
= 3957 1511
= 169 2398
imp 4019 89
all 4020
imp 4021 89
imp 4022 286
all 4023
all 4024
s 1120
* 4026 5
s 4027
= 902 4028
imp 4029 89
all 4030
imp 4031 89
* 1 4028
+ 4033 435
= 17 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4032 4039
imp 4040 89
imp 4041 89
imp 4025 4042
imp 4043 89
imp 4044 89
imp 247 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 3982 1692
imp 4054 89
imp 4055 89
imp 4053 4056
imp 4057 89
imp 4058 89
imp 4018 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4017 4073
imp 4074 89
imp 4013 4075
imp 4076 89
imp 4006 4077
imp 3947 4078
all 4079
= 2269 112
imp 4081 89
all 4082
imp 4083 89
imp 4084 1461
= 113 761
imp 4086 89
all 4087
imp 4088 89
= 1771 1035
imp 2317 1823
imp 4091 89
imp 4092 89
imp 4090 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4089 4107
imp 4108 89
imp 4085 4109
imp 4110 89
= 2269 369
imp 4112 89
all 4113
imp 4114 89
imp 4115 191
= 736 761
imp 4117 89
all 4118
imp 4119 89
= 1912 1035
imp 2317 1951
imp 4122 89
imp 4123 89
imp 4121 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4120 4138
imp 4139 89
imp 4116 4140
imp 4141 89
s 903
+ 4143 1
= 4144 369
imp 4145 89
all 4146
imp 4147 89
imp 4148 216
= 736 903
imp 4150 89
all 4151
imp 4152 89
= 1912 1476
= 169 2512
imp 4155 89
all 4156
imp 4157 89
imp 4158 286
all 4159
all 4160
s 2290
* 4162 5
s 4163
= 902 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 435
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 89
imp 4161 4178
imp 4179 89
imp 4180 89
imp 247 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 2010
imp 4190 89
imp 4191 89
imp 4154 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4153 4206
imp 4207 89
imp 4149 4208
imp 4209 89
imp 4142 4210
imp 4111 4211
all 4212
all 4213
spec 2036 127 2141
spec 4214 17 4215
spec 4080 5 4216
spec 3913 1 4217
mp 3805 4218 2141
mp 3594 4219 2141
subst 3770 168 112 3774 4220
mp 3727 3728 4221
intro 4222
mp 3702 2141 4223
intro 4224
gen 4225
mp 3596 3631 4226
intro 4227
dne 4228
mp 3563 2141 4229
intro 4230
gen 4231
mp 3494 3529 4232
intro 4233
dne 4234
mp 3461 2141 4235
intro 4236
gen 4237
mp 196 3427 4238
intro 4239
dne 4240
mp 3282 2141 4241
intro 4242
+ 270 1
= 4244 5
imp 4245 89
all 4246
imp 4247 89
imp 4248 1231
= 8 168
imp 4250 89
all 4251
imp 4252 89
= 892 634
= 169 1511
imp 4255 89
all 4256
imp 4257 89
imp 4258 286
all 4259
all 4260
* 4143 5
s 4262
= 902 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 435
= 17 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
imp 4276 89
imp 4261 4277
imp 4278 89
imp 4279 89
imp 247 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 1880
imp 4289 89
imp 4290 89
imp 4254 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4253 4305
imp 4306 89
imp 4249 4307
imp 4308 89
spec 3280 51 2141
= 3224 5
imp 4311 89
all 4312
imp 4313 89
imp 4314 1231
= 8 369
imp 4316 89
all 4317
imp 4318 89
= 892 844
imp 3258 1880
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
spec 1312 6 2141
subst 4341 0 1 3414 4342
mp 4309 4310 4343
intro 4344
mp 3282 2141 4345
intro 4346
mp 192 4243 4347
intro 4348
dne 4349
gen 4350
intro 4351
gen 4352
mp 3285 3425 4353
mp 2042 3222 4354
intro 4355
imp 1765 89
imp 2266 89
= 17 112
imp 4359 89
= 112 1
imp 4361 89
= 633 5
imp 4363 89
all 4364
imp 4365 89
imp 4362 4366
imp 706 4367
spec 210 17 2141
spec 4368 112 4369
= 902 5
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
= 8 435
imp 4376 89
all 4377
imp 4378 89
imp 4375 4379
spec 1316 112 2141
spec 4380 17 4381
mp 4357 4382 2141
mp 1770 4370 4383
subst 2268 17 112 2141 2843
mp 2266 2141 4385
intro 4386
mp 4360 4384 4387
imp 1648 3733
imp 1614 3746
imp 4390 89
imp 4391 89
imp 1685 4392
imp 4393 89
imp 4394 89
imp 1650 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 638 4409
imp 4410 89
imp 4389 4411
imp 4412 89
imp 1572 1461
imp 1614 1544
imp 4415 89
imp 4416 89
imp 1503 4417
imp 4418 89
imp 4419 89
imp 1579 4420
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
imp 4431 89
all 4432
imp 4433 89
imp 1577 4434
imp 4435 89
imp 4414 4436
imp 4437 89
imp 1460 3009
imp 1503 3818
imp 4440 89
imp 4441 89
imp 1468 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 1466 4456
imp 4457 89
imp 4439 4458
imp 4459 89
+ 632 5
= 4461 435
= 112 0
imp 2147 4463
* 59 590
= 4465 17
imp 4466 89
imp 999 4467
imp 4468 89
imp 4469 89
imp 2203 4470
imp 4471 89
imp 4472 89
imp 2179 4473
imp 4474 89
imp 4475 89
imp 2155 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 2153 4490
imp 4491 89
imp 4464 4492
imp 4493 89
= 2143 634
imp 4495 89
all 4496
imp 4497 89
imp 4498 191
= 902 583
imp 4500 89
all 4501
imp 4502 89
= 3957 794
imp 2179 3985
imp 4505 89
imp 4506 89
imp 4504 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4503 4521
imp 4522 89
imp 4499 4523
imp 4524 89
= 3633 634
imp 4526 89
all 4527
imp 4528 89
= 113 0
imp 4529 4530
= 902 844
imp 4532 89
all 4533
imp 4534 89
= 3957 1043
+ 590 127
* 59 4537
= 4538 17
imp 4539 89
imp 999 4540
imp 4541 89
imp 4542 89
imp 3982 4543
imp 4544 89
imp 4545 89
imp 3678 4546
imp 4547 89
imp 4548 89
imp 4536 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4535 4563
imp 4564 89
imp 4531 4565
imp 4566 89
imp 4525 4567
imp 4494 4568
imp 4462 4569
+ 634 17
= 4571 583
imp 1101 1461
imp 1184 1544
imp 4574 89
imp 4575 89
imp 1147 4576
imp 4577 89
imp 4578 89
imp 1110 4579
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
imp 4590 89
all 4591
imp 4592 89
imp 1108 4593
imp 4594 89
imp 4573 4595
imp 4596 89
= 1097 844
imp 4598 89
all 4599
imp 4600 89
imp 4601 191
= 2143 590
imp 4603 89
all 4604
imp 4605 89
+ 1043 112
= 4607 894
= 633 3653
imp 4609 89
all 4610
imp 4611 89
+ 3658 127
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 89
imp 3650 4621
imp 4622 89
imp 4623 89
imp 247 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 1618
imp 4633 89
imp 4634 89
imp 1147 4635
imp 4636 89
imp 4637 89
imp 4608 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4606 4652
imp 4653 89
imp 4602 4654
imp 4655 89
= 4008 844
imp 4657 89
all 4658
imp 4659 89
imp 4660 216
= 2143 938
imp 4662 89
all 4663
imp 4664 89
= 4607 1511
imp 4632 1692
imp 4667 89
imp 4668 89
imp 4053 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4665 4686
imp 4687 89
imp 4661 4688
imp 4689 89
imp 4656 4690
imp 4597 4691
imp 4572 4692
all 4693
+ 844 17
= 4695 590
= 2269 938
imp 4697 89
all 4698
imp 4699 89
imp 4700 191
= 1097 761
imp 4702 89
all 4703
imp 4704 89
+ 1511 112
= 4706 1035
= 633 4028
imp 4708 89
all 4709
imp 4710 89
+ 4033 127
= 17 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 89
imp 4025 4720
imp 4721 89
imp 4722 89
imp 247 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 1618
imp 4732 89
imp 4733 89
imp 2317 4734
imp 4735 89
imp 4736 89
imp 4707 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4705 4751
imp 4752 89
imp 4701 4753
imp 4754 89
= 4144 938
imp 4756 89
all 4757
imp 4758 89
imp 4759 216
= 1097 903
imp 4761 89
all 4762
imp 4763 89
= 4706 1476
imp 4731 1692
imp 4766 89
imp 4767 89
imp 4189 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4764 4785
imp 4786 89
imp 4760 4787
imp 4788 89
imp 4755 4789
imp 3065 4790
imp 4696 4791
all 4792
all 4793
= 1455 761
= 2377 127
imp 4796 89
all 4797
imp 4798 89
imp 4799 1461
= 128 794
imp 4801 89
all 4802
imp 4803 89
= 1467 1156
imp 2425 1547
imp 4806 89
imp 4807 89
imp 4805 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4804 4822
imp 4823 89
imp 4800 4824
imp 4825 89
= 2377 632
imp 4827 89
all 4828
imp 4829 89
imp 4830 191
= 633 794
imp 4832 89
all 4833
imp 4834 89
= 1578 1156
imp 2425 1621
imp 4837 89
imp 4838 89
imp 4836 4839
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
imp 4850 89
all 4851
imp 4852 89
imp 4835 4853
imp 4854 89
imp 4831 4855
imp 4856 89
+ 1921 1
= 4858 632
imp 4859 89
all 4860
imp 4861 89
imp 4862 216
= 633 1043
imp 4864 89
all 4865
imp 4866 89
= 1578 1157
= 169 2626
imp 4869 89
all 4870
imp 4871 89
imp 4872 286
all 4873
all 4874
s 2398
* 4876 5
s 4877
= 902 4878
imp 4879 89
all 4880
imp 4881 89
* 1 4878
+ 4883 435
= 17 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4882 4889
imp 4890 89
imp 4891 89
imp 4875 4892
imp 4893 89
imp 4894 89
imp 247 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 1695
imp 4904 89
imp 4905 89
imp 4868 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4867 4920
imp 4921 89
imp 4863 4922
imp 4923 89
imp 4857 4924
imp 4826 4925
imp 4795 4926
all 4927
all 4928
all 4929
spec 1723 127 2141
spec 4930 112 4931
spec 4794 1 4932
spec 4694 17 4933
spec 4570 5 4934
mp 1908 4935 2141
mp 4460 4936 2141
mp 4438 4937 2141
mp 4413 2141 4938
intro 4939
gen 4940
mp 1910 4388 4941
intro 4942
dne 4943
mp 2031 2141 4944
intro 4945
imp 1648 191
imp 1685 1621
imp 4948 89
imp 4949 89
imp 1650 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 638 4964
imp 4965 89
imp 4947 4966
imp 4967 89
= 1 18
= 13 51
= 736 112
imp 4971 89
all 4972
imp 4973 89
imp 4974 1231
= 113 112
imp 4976 89
all 4977
imp 4978 89
= 1771 583
imp 1820 1288
imp 4981 89
imp 4982 89
imp 1070 4983
imp 4984 89
imp 4985 89
imp 4980 4986
imp 4987 89
imp 4988 89
all 4989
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
imp 4979 5000
imp 5001 89
imp 4975 5002
imp 5003 89
imp 4974 1461
imp 1070 1823
imp 5006 89
imp 5007 89
imp 4980 5008
imp 5009 89
imp 5010 89
all 5011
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
imp 4979 5022
imp 5023 89
imp 5005 5024
imp 5025 89
= 633 127
imp 5027 89
all 5028
imp 5029 89
imp 5030 3009
= 128 127
imp 5032 89
all 5033
imp 5034 89
= 1467 590
imp 1796 3818
imp 5037 89
imp 5038 89
imp 5036 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5035 5053
imp 5054 89
imp 5031 5055
imp 5056 89
imp 5030 191
imp 1796 2108
imp 5059 89
imp 5060 89
imp 5036 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5035 5075
imp 5076 89
imp 5058 5077
imp 5078 89
imp 5079 2968
imp 5057 5080
= 902 435
imp 5082 89
all 5083
imp 5084 89
imp 5085 1461
= 2149 435
imp 5087 89
all 5088
imp 5089 89
= 2154 761
imp 1503 3926
imp 5092 89
imp 5093 89
imp 5091 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5090 5108
imp 5109 89
imp 5086 5110
imp 5111 89
imp 5085 191
imp 1503 2206
imp 5114 89
imp 5115 89
imp 5091 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5090 5130
imp 5131 89
imp 5113 5132
imp 5133 89
imp 5134 104
imp 5112 5135
all 5136
= 2143 112
imp 5138 89
all 5139
imp 5140 89
imp 5141 1461
= 113 583
imp 5143 89
all 5144
imp 5145 89
= 1771 794
imp 2179 1823
imp 5148 89
imp 5149 89
imp 5147 5150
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
imp 5146 5164
imp 5165 89
imp 5142 5166
imp 5167 89
imp 5141 191
imp 2179 1848
imp 5170 89
imp 5171 89
imp 5147 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5146 5186
imp 5187 89
imp 5169 5188
imp 5189 89
imp 5190 104
imp 5168 5191
all 5192
all 5193
spec 1874 17 2141
spec 5194 17 5195
spec 5137 5 5196
spec 5081 51 5197
= 7 127
imp 5199 89
all 5200
imp 5201 89
imp 5202 3009
= 1467 127
imp 1258 3818
imp 5205 89
imp 5206 89
imp 5204 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 706 5221
imp 5222 89
imp 5203 5223
imp 5224 89
subst 5225 112 17 2141 2141
mp 5026 5198 5226
spec 1901 17 2141
mp 5004 5227 5228
subst 2919 5 51 5229 3004
= 302 51
imp 1642 191
imp 1572 5232
imp 3627 191
imp 3600 5234
all 5235
spec 1760 112 2141
spec 5236 168 5237
spec 5233 1 5238
= 7 632
imp 5240 89
all 5241
imp 5242 89
subst 3771 112 17 2141 3773
spec 92 168 2141
subst 5243 17 112 5244 5245
mp 1906 5239 5246
mp 1972 5247 2141
subst 3008 1 0 5248 3160
add0 51
law 5250
subst 5231 0 1 5249 5251
subst 4970 51 5 5230 5252
refl 8
law 5254
subst 4969 8 51 5253 5255
imp 5243 1231
= 1578 127
imp 1614 1288
imp 5259 89
imp 5260 89
imp 1258 5261
imp 5262 89
imp 5263 89
imp 5258 5264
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
imp 5275 89
all 5276
imp 5277 89
imp 4366 5278
imp 5279 89
imp 5257 5280
imp 5281 89
= 369 193
refl 168
law 5284
subst 5283 17 112 5244 5285
spec 1901 168 2141
subst 5282 168 369 5286 5287
subst 4968 51 8 5256 5288
mp 2031 2141 5289
intro 5290
mp 4358 4946 5291
intro 5292
dne 5293
mp 2031 2141 5294
intro 5295
= 13 0
imp 2129 191
imp 1460 5298
spec 5236 17 5237
spec 5299 5 5300
mp 1765 5301 2141
mp 1844 5302 2141
subst 2919 5 0 5303 3004
= 2 0
= 113 369
imp 5306 89
all 5307
imp 5308 89
imp 706 4374
imp 1460 5310
= 2143 5
imp 5312 89
all 5313
imp 5314 89
imp 108 5315
imp 3600 5316
all 5317
spec 125 369 2141
spec 5318 17 5319
spec 5311 168 5320
mp 1765 5321 2141
spec 102 17 2141
mp 5309 5322 5323
mp 1906 5239 5324
mp 1972 5325 2141
subst 3008 1 0 5326 3160
add0 0
law 5328
subst 5305 0 1 5327 5329
subst 5297 0 5 5304 5330
subst 4969 8 0 5331 5255
= 1644 5
imp 5333 89
all 5334
imp 5335 89
imp 5336 890
= 8 634
imp 5338 89
all 5339
imp 5340 89
= 892 903
imp 1685 1008
imp 5343 89
imp 5344 89
imp 5342 5345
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
imp 5356 89
all 5357
imp 5358 89
imp 5341 5359
imp 5360 89
imp 5337 5361
imp 5362 89
imp 5336 5363
spec 1031 369 2141
spec 5364 168 5365
= 1644 6
imp 5367 89
all 5368
imp 5369 89
imp 4374 5370
spec 175 369 2141
spec 5371 17 5372
mp 1765 5373 2141
mp 1977 5366 5374
subst 4968 0 8 5332 5375
mp 2031 2141 5376
intro 5377
mp 4357 5296 5378
intro 5379
dne 5380
intro 5381
intro 5382
gen 5383
gen 5384
gen 5385
gen 5386
mp 2037 4356 5387
intro 5388
spec 888 1 2141
= 169 17
imp 5391 89
all 5392
imp 5393 89
imp 5394 1231
= 25 17
imp 5396 89
all 5397
imp 5398 89
= 1033 435
imp 1094 1288
imp 5401 89
imp 5402 89
imp 930 5403
imp 5404 89
imp 5405 89
imp 5400 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5399 5420
imp 5421 89
imp 5395 5422
imp 5423 89
* 52 51
= 5425 1
+ 5 0
= 5427 5
+ 17 0
= 5429 17
= 1283 5
imp 5431 5004
imp 1341 5432
imp 1437 5433
imp 1437 5434
imp 5430 5435
+ 112 0
= 5437 112
= 902 974
imp 5439 89
all 5440
imp 5441 89
+ 979 435
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 972 5451
imp 5452 89
imp 5453 89
imp 247 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5030 1231
imp 1538 1288
imp 5464 89
imp 5465 89
imp 1796 5466
imp 5467 89
imp 5468 89
imp 5036 5469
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
imp 5480 89
all 5481
imp 5482 89
imp 5035 5483
imp 5484 89
imp 5463 5485
imp 5486 89
imp 1284 5487
imp 1341 5488
imp 2104 5489
imp 5462 5490
imp 5438 5491
all 5492
+ 127 0
= 5494 127
imp 5085 1231
imp 2203 1288
imp 5497 89
imp 5498 89
imp 1503 5499
imp 5500 89
imp 5501 89
imp 5091 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5090 5516
imp 5517 89
imp 5496 5518
imp 5519 89
imp 1284 5520
imp 1341 5521
imp 965 5522
imp 1258 5523
imp 5495 5524
all 5525
all 5526
= 2143 583
imp 5528 89
all 5529
imp 5530 89
imp 5531 1231
= 1104 583
imp 5533 89
all 5534
imp 5535 89
= 1109 794
imp 1184 1288
imp 5538 89
imp 5539 89
imp 2179 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5536 5557
imp 5558 89
imp 5532 5559
imp 5560 89
imp 1284 5561
imp 999 5562
imp 1094 5563
imp 930 5564
imp 5400 5565
all 5566
all 5567
all 5568
= 1097 590
imp 5570 89
all 5571
imp 5572 89
imp 5573 1102
= 2275 590
imp 5575 89
all 5576
imp 5577 89
= 2280 894
imp 2341 1190
imp 5580 89
imp 5581 89
imp 1147 5582
imp 5583 89
imp 5584 89
imp 5579 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5578 5599
imp 5600 89
imp 5574 5601
imp 5602 89
imp 1096 5603
imp 999 5604
imp 1820 5605
imp 1070 5606
imp 4980 5607
all 5608
all 5609
all 5610
all 5611
= 2269 583
imp 5613 89
all 5614
imp 5615 89
imp 5616 1102
= 1104 761
imp 5618 89
all 5619
imp 5620 89
= 1109 1035
imp 2317 1193
imp 5623 89
imp 5624 89
imp 5622 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5621 5639
imp 5640 89
imp 5617 5641
imp 5642 89
imp 1096 5643
imp 999 5644
imp 1094 5645
imp 1796 5646
imp 3471 5647
all 5648
all 5649
all 5650
all 5651
all 5652
spec 1225 5 2141
spec 5653 5 5654
spec 5612 51 5655
spec 5569 0 5656
spec 5527 1 5657
spec 5493 1 5658
spec 5436 51 5659
add0 5
law 5661
mp 5428 5660 5662
mp 843 5663 2141
mp 843 5664 2141
mp 301 5665 2141
* 5 51
* 5667 51
= 5668 1
spec 53 1 2141
= 5668 52
refl 5425
law 5672
subst 5671 52 1 5670 5673
subst 5669 52 1 5670 5674
mp 5426 5666 5675
mp 5424 2141 5676
intro 5677
gen 5678
mp 887 5390 5679
intro 5680
dne 5681
gen 5682
mp 1902 5389 5683
intro 5684
= 736 905
imp 5686 89
all 5687
imp 5688 89
+ 910 112
= 17 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 89
imp 901 5698
imp 5699 89
imp 5700 89
imp 247 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
spec 888 127 2141
= 127 112
= 435 127
= 69 193
imp 5715 89
all 5716
= 59 0
imp 5718 89
spec 198 59 2141
= 0 59
imp 315 3373
spec 189 0 2141
spec 5722 59 5723
= 302 148
imp 5725 89
all 5726
imp 5727 89
imp 315 5728
imp 564 5729
spec 322 5 2141
spec 5730 1 5731
imp 2994 315
spec 1726 583 2141
spec 5733 5 5734
mp 1820 5735 2141
mp 311 5732 5736
= 736 940
imp 5738 89
all 5739
imp 5740 89
+ 945 112
= 17 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 89
imp 937 5750
imp 5751 89
imp 5752 89
imp 247 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 315
spec 1726 112 2141
spec 5762 1 5763
mp 999 5764 2141
mp 315 5737 5765
mp 319 5724 5766
= 1 69
refl 59
law 5769
subst 5768 59 0 2141 5770
mp 5721 5767 5771
intro 5772
mp 5719 5720 5773
= 583 435
* 583 193
* 435 193
= 5776 5777
* 590 193
= 5779 5776
= 590 583
imp 5780 5781
* 761 193
= 5783 221
= 761 5
imp 5784 5785
all 5786
spec 229 583 2141
spec 5787 435 5788
spec 5782 1 5789
* 590 1
* 583 1
= 5791 5792
* 590 419
= 5794 1
* 69 583
* 435 69
* 419 590
= 5798 1
* 69 435
* 419 583
= 5801 1
* 17 435
* 5 5803
* 583 419
= 1 5805
= 5805 1
* 5 17
* 435 5808
* 17 112
* 583 5810
= 5811 1
* 435 17
* 5 5813
* 583 112
* 17 5815
= 5816 70
* 1 583
= 5792 5818
spec 66 435 2141
spec 5819 17 5820
refl 5814
law 5822
subst 5817 5813 5803 5821 5823
* 5 435
* 5825 17
* 17 583
* 5827 1
* 17 5792
= 5828 5829
* 148 1
* 112 59
= 5831 5832
all 5833
spec 86 5 2141
spec 5834 435 5835
spec 5830 17 5836
* 435 5
* 5838 17
* 583 17
* 5840 112
* 1 112
= 5841 5842
spec 5819 5 5820
refl 5839
law 5845
subst 5843 5838 5825 5844 5846
= 1 5841
* 5840 1
* 583 70
= 5849 5850
* 590 5
* 5852 1
* 590 59
= 5853 5854
all 5855
spec 86 435 2141
spec 5856 5 5857
spec 5851 17 5858
subst 5848 5839 5809 5859 5846
subst 5812 5839 5826 5847 5860
subst 5812 5826 5814 5837 5861
subst 5812 5814 5804 5824 5862
= 5805 5792
= 324 5842
spec 66 17 2141
spec 5865 5 5866
refl 5797
law 5868
subst 5864 69 5808 5867 5869
subst 5807 5809 5804 5863 5870
subst 5806 5797 5804 5871 5869
* 5808 435
* 5810 1
* 17 324
= 5874 5875
spec 5834 17 5835
spec 5876 435 5877
= 5801 5818
refl 5800
law 5880
subst 5879 69 5808 5867 5881
subst 5802 5873 5804 5878 5882
subst 5802 5804 5797 5872 5883
= 1 5801
= 2143 1478
imp 5886 89
all 5887
imp 5888 89
+ 1483 583
= 17 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
imp 5897 89
imp 1475 5898
imp 5899 89
imp 5900 89
imp 247 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
= 4537 761
= 435 0
imp 2381 5911
* 59 794
= 5913 17
imp 5914 89
imp 999 5915
imp 5916 89
imp 5917 89
imp 2449 5918
imp 5919 89
imp 5920 89
imp 2425 5921
imp 5922 89
imp 5923 89
imp 2389 5924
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
imp 2387 5938
imp 5939 89
imp 5912 5940
imp 5941 89
= 583 0
imp 2495 5943
* 59 894
= 5945 17
imp 5946 89
imp 999 5947
imp 5948 89
imp 5949 89
imp 2563 5950
imp 5951 89
imp 5952 89
imp 2539 5953
imp 5954 89
imp 5955 89
imp 2503 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 2501 5970
imp 5971 89
imp 5944 5972
imp 5973 89
+ 761 435
= 5975 794
= 1097 1159
imp 5977 89
all 5978
imp 5979 89
+ 1164 590
= 17 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 89
imp 1155 5989
imp 5990 89
imp 5991 89
imp 247 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
* 324 583
= 6001 127
imp 5709 6002
imp 5909 6003
imp 6000 6004
imp 5976 6005
imp 5974 6006
= 590 0
imp 2609 6008
* 59 1035
= 6010 17
imp 6011 89
imp 999 6012
imp 6013 89
imp 6014 89
imp 2677 6015
imp 6016 89
imp 6017 89
imp 2653 6018
imp 6019 89
imp 6020 89
imp 2617 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 2615 6035
imp 6036 89
imp 6009 6037
imp 6038 89
+ 794 583
= 6040 894
= 2269 1122
imp 6042 89
all 6043
imp 6044 89
+ 1127 761
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6045 6051
imp 6052 89
imp 6053 89
imp 1118 6054
imp 6055 89
imp 6056 89
imp 247 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
= 4465 435
imp 2967 6066
imp 1184 6067
imp 6065 6068
imp 6041 6069
imp 6039 6070
all 6071
= 2718 1035
imp 6073 89
all 6074
imp 6075 89
= 761 0
imp 6076 6077
+ 1035 1
= 6079 1156
imp 6080 89
all 6081
imp 6082 89
+ 1148 112
= 6084 1111
= 633 2628
imp 6086 89
all 6087
imp 6088 89
+ 2633 127
= 17 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
imp 6097 89
imp 2625 6098
imp 6099 89
imp 6100 89
imp 247 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
* 59 1156
= 6110 17
imp 6111 89
imp 999 6112
imp 6113 89
imp 6114 89
imp 6109 6115
imp 6116 89
imp 6117 89
imp 2764 6118
imp 6119 89
imp 6120 89
imp 6085 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6083 6135
imp 6136 89
imp 6078 6137
imp 6138 89
+ 894 590
= 6140 1035
imp 2994 1186
imp 2341 6142
imp 2317 6143
imp 6141 6144
imp 6139 6145
all 6146
all 6147
+ 1120 1
= 6149 1156
imp 6150 89
all 6151
imp 6152 89
= 794 0
imp 6153 6154
+ 1156 1
= 6156 1119
imp 6157 89
all 6158
imp 6159 89
+ 1111 112
= 6161 2282
v n21
= 169 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 286
all 6168
all 6169
s 2618
* 6171 5
s 6172
= 902 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 435
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
imp 6186 89
imp 6170 6187
imp 6188 89
imp 6189 89
imp 247 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
= 633 2739
imp 6199 89
all 6200
imp 6201 89
+ 2744 127
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 89
imp 2736 6211
imp 6212 89
imp 6213 89
imp 247 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
* 59 1119
= 6223 17
imp 6224 89
imp 999 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
imp 6230 89
imp 6198 6231
imp 6232 89
imp 6233 89
imp 6162 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6160 6248
imp 6249 89
imp 6155 6250
imp 6251 89
imp 999 5914
imp 2449 6253
imp 2425 6254
imp 2389 6255
imp 6252 6256
all 6257
all 6258
all 6259
+ 2290 1
= 6261 1119
imp 6262 89
all 6263
imp 6264 89
imp 6265 1102
+ 1119 1
= 6267 1148
imp 6268 89
all 6269
imp 6270 89
+ 2282 112
= 6272 2390
v n22
= 169 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 286
all 6279
all 6280
s 2729
* 6282 5
s 6283
= 902 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 435
= 17 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
imp 6297 89
imp 6281 6298
imp 6299 89
imp 6300 89
imp 247 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
= 633 6173
imp 6310 89
all 6311
imp 6312 89
+ 6178 127
= 17 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 89
imp 6170 6322
imp 6323 89
imp 6324 89
imp 247 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 1190
imp 6334 89
imp 6335 89
imp 6309 6336
imp 6337 89
imp 6338 89
imp 6273 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6271 6353
imp 6354 89
imp 6266 6355
imp 6356 89
imp 2563 1443
imp 2539 6358
imp 2503 6359
imp 6357 6360
all 6361
all 6362
all 6363
all 6364
+ 2398 1
= 6366 583
imp 6367 89
all 6368
imp 6369 89
imp 6370 1102
= 1104 1111
imp 6372 89
all 6373
imp 6374 89
= 1109 2504
v n23
= 169 6377
imp 6378 89
all 6379
imp 6380 89
imp 6381 286
all 6382
all 6383
s 6163
* 6385 5
s 6386
= 902 6387
imp 6388 89
all 6389
imp 6390 89
* 1 6387
+ 6392 435
= 17 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6391 6398
imp 6399 89
imp 6400 89
imp 6384 6401
imp 6402 89
imp 6403 89
imp 247 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 1193
imp 6413 89
imp 6414 89
imp 6376 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6375 6429
imp 6430 89
imp 6371 6431
imp 6432 89
= 1033 1148
imp 2653 1444
imp 6434 6435
imp 6433 6436
all 6437
all 6438
all 6439
all 6440
all 6441
spec 1453 761 2141
spec 6442 590 6443
spec 6365 435 6444
spec 6260 127 6445
spec 6148 112 6446
spec 6072 17 6447
spec 6007 5 6448
mp 5942 6449 2141
mp 5910 6450 2141
mp 5909 6451 2141
mp 1796 6452 2141
mp 965 6453 2141
subst 5885 5800 112 6454 5881
subst 2267 5800 5797 5884 6455
imp 2381 5943
imp 2449 5950
imp 6458 89
imp 6459 89
imp 2425 6460
imp 6461 89
imp 6462 89
imp 2389 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 2387 6477
imp 6478 89
imp 6457 6479
imp 6480 89
imp 2495 6008
imp 2563 6015
imp 6483 89
imp 6484 89
imp 2539 6485
imp 6486 89
imp 6487 89
imp 2503 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 2501 6502
imp 6503 89
imp 6482 6504
imp 6505 89
* 324 590
= 6507 127
imp 5709 6508
imp 5909 6509
imp 6000 6510
imp 5976 6511
imp 6506 6512
imp 2609 6077
imp 2677 6115
imp 6515 89
imp 6516 89
imp 2653 6517
imp 6518 89
imp 6519 89
imp 2617 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 2615 6534
imp 6535 89
imp 6514 6536
imp 6537 89
= 1185 435
imp 2967 6539
imp 1184 6540
imp 6065 6541
imp 6041 6542
imp 6538 6543
all 6544
imp 6076 6154
imp 6109 6228
imp 6547 89
imp 6548 89
imp 2764 6549
imp 6550 89
imp 6551 89
imp 6085 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6083 6566
imp 6567 89
imp 6546 6568
imp 6569 89
imp 2994 5914
imp 2341 6571
imp 2317 6572
imp 6141 6573
imp 6570 6574
all 6575
all 6576
= 894 0
imp 6153 6578
* 59 1148
= 6580 17
imp 6581 89
imp 999 6582
imp 6583 89
imp 6584 89
imp 6222 6585
imp 6586 89
imp 6587 89
imp 6198 6588
imp 6589 89
imp 6590 89
imp 6162 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6160 6605
imp 6606 89
imp 6579 6607
imp 6608 89
imp 999 5946
imp 2449 6610
imp 2425 6611
imp 2389 6612
imp 6609 6613
all 6614
all 6615
all 6616
spec 6365 583 6444
spec 6617 127 6618
spec 6577 112 6619
spec 6545 17 6620
spec 6513 5 6621
mp 6481 6622 2141
mp 5910 6623 2141
mp 5909 6624 2141
mp 1796 6625 2141
mp 965 6626 2141
subst 5799 112 5797 6456 6627
* 5 5827
= 1 5798
* 5808 583
spec 5876 583 5877
* 1 590
= 5798 6633
refl 5796
law 6635
subst 6634 69 5808 5867 6636
subst 5799 6631 6629 6632 6637
subst 6630 5796 6629 6638 6636
* 583 5808
* 590 5810
= 6641 1
* 5 5840
* 590 112
* 17 6644
= 6645 70
= 5791 6633
spec 66 583 2141
spec 6647 17 6648
refl 6643
law 6650
subst 6646 5840 5827 6649 6651
* 5 583
* 6653 17
* 17 590
* 6655 1
* 17 5791
= 6656 6657
spec 5834 583 5835
spec 6658 17 6659
* 583 5
* 6661 17
* 590 17
* 6663 112
= 6664 5842
spec 6647 5 6648
refl 6662
law 6667
subst 6665 6661 6653 6666 6668
= 1 6664
* 6663 1
* 590 70
= 6671 6672
* 761 5
* 6674 1
* 761 59
= 6675 6676
all 6677
spec 86 583 2141
spec 6678 5 6679
spec 6673 17 6680
subst 6670 6662 6640 6681 6668
subst 6642 6662 6654 6669 6682
subst 6642 6654 6643 6660 6683
subst 6642 6643 6629 6652 6684
= 5794 5791
* 583 69
refl 6687
law 6688
subst 6686 69 5808 5867 6689
subst 5795 6640 6629 6685 6690
subst 5795 6629 5796 6639 6691
subst 5795 5796 5797 6628 6692
subst 5793 69 193 2141 6693
mp 5778 5790 6694
mp 5775 2141 6695
intro 6696
gen 6697
mp 5717 5774 6698
intro 6699
dne 6700
mp 5714 2141 6701
intro 6702
gen 6703
mp 2140 2142 6704
intro 6705
dne 6706
mp 5713 2141 6707
intro 6708
gen 6709
mp 5711 5712 6710
intro 6711
dne 6712
mp 2266 2141 6713
intro 6714
gen 6715
mp 5711 5712 6716
intro 6717
dne 6718
mp 37 2141 6719
intro 6720
gen 6721
mp 1769 4383 6722
intro 6723
dne 6724
mp 104 2141 6725
intro 6726
spec 5299 1 5300
mp 1765 6728 2141
mp 1869 6729 2141
subst 3008 1 0 6730 3160
subst 2968 0 1 6731 5303
mp 104 2141 6732
intro 6733
mp 4357 6727 6734
intro 6735
dne 6736
intro 6737
intro 6738
gen 6739
gen 6740
gen 6741
gen 6742
mp 1875 5685 6743
intro 6744
mp 1732 2141 2141
intro 6746
intro 6747
mp 1755 2141 6748
intro 6749
dne 6750
mp 1731 6751 2141
intro 6752
intro 6753
gen 6754
gen 6755
gen 6756
mp 1761 6745 6757
intro 6758
imp 1368 315
all 6760
imp 1726 6761
all 6762
imp 1341 315
all 6764
ind 1726
spec 1343 1 2141
mp 1341 6767 2141
subst 3008 1 51 6768 3160
spec 306 0 2141
subst 315 51 1 6769 6770
intro 6771
gen 6772
mp 6765 6766 6773
= 169 938
imp 6775 89
all 6776
imp 6777 89
imp 6778 286
all 6779
all 6780
* 1643 5
s 6782
= 736 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 112
= 17 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
imp 6796 89
imp 6781 6797
imp 6798 89
imp 6799 89
imp 247 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
= 5 374
imp 6809 89
imp 999 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6808 6815
spec 1412 5 2141
spec 6816 1 6817
mp 1368 6818 2141
subst 2919 5 1403 2141 3004
= 302 369
imp 6821 89
all 6822
imp 6823 89
= 302 632
imp 6825 89
all 6826
imp 6827 89
= 302 639
imp 6829 89
all 6830
imp 6831 89
imp 315 6832
imp 6828 6833
spec 322 168 2141
spec 6834 1 6835
spec 306 17 2141
mp 6824 6836 6837
imp 999 315
spec 6839 1 2141
mp 1402 6840 2141
mp 315 6838 6841
subst 315 1403 5 6820 6842
intro 6843
mp 1404 2141 2141
intro 6845
intro 6846
mp 1406 2141 6847
intro 6848
dne 6849
mp 1404 6844 6850
intro 6851
mp 1402 2141 2141
intro 6853
intro 6854
mp 1406 2141 6855
intro 6856
dne 6857
mp 1402 6852 6858
intro 6859
mp 1407 6860 2141
mp 311 2141 6861
intro 6862
gen 6863
mp 1409 6819 6864
intro 6865
dne 6866
intro 6867
gen 6868
intro 6869
gen 6870
mp 6763 6774 6871
mp 1727 6759 6872
intro 6873
imp 4529 3733
imp 3982 3746
imp 6876 89
imp 6877 89
imp 3678 6878
imp 6879 89
imp 6880 89
imp 4536 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 4535 6895
imp 6896 89
imp 6875 6897
imp 6898 89
+ 112 17
= 6900 0
imp 4660 6901
+ 590 583
* 59 6903
= 6904 17
imp 6905 89
imp 999 6906
imp 6907 89
imp 6908 89
imp 4632 6909
imp 6910 89
imp 6911 89
imp 4053 6912
imp 6913 89
imp 6914 89
imp 4666 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 4665 6929
imp 6930 89
imp 6902 6931
imp 6932 89
imp 4759 3346
+ 761 590
* 59 6935
= 6936 17
imp 6937 89
imp 999 6938
imp 6939 89
imp 6940 89
imp 4731 6941
imp 6942 89
imp 6943 89
imp 4189 6944
imp 6945 89
imp 6946 89
imp 4765 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 4764 6961
imp 6962 89
imp 6934 6963
imp 6964 89
* 634 1
* 973 6966
* 6967 892
* 938 17
= 6968 6969
* 903 112
s 6971
+ 6972 1
= 6973 4263
imp 6974 89
all 6975
imp 6976 89
+ 4268 6971
= 17 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6977 6983
imp 6984 89
imp 6985 89
imp 4261 6986
imp 6987 89
imp 6988 89
imp 247 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
* 1043 127
s 6998
+ 6999 1
= 7000 1923
imp 7001 89
all 7002
imp 7003 89
+ 1928 6998
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 1920 7013
imp 7014 89
imp 7015 89
imp 247 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
* 1511 435
s 7025
+ 7026 1
= 7027 1589
imp 7028 89
all 7029
imp 7030 89
+ 1594 7025
= 17 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7031 7037
imp 7038 89
imp 7039 89
imp 1586 7040
imp 7041 89
imp 7042 89
imp 247 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
+ 844 634
= 7052 938
+ 938 844
= 7054 903
* 1476 583
s 7056
+ 7057 1
= 7058 1660
imp 7059 89
all 7060
imp 7061 89
+ 1665 7056
= 17 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7062 7068
imp 7069 89
imp 7070 89
imp 1657 7071
imp 7072 89
imp 7073 89
imp 247 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
= 736 1923
imp 7083 89
all 7084
imp 7085 89
+ 1928 112
= 17 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 89
imp 1920 7095
imp 7096 89
imp 7097 89
imp 247 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
* 6969 1
* 7107 1686
= 7108 6971
= 4858 903
imp 7110 89
all 7111
imp 7112 89
= 1686 0
imp 7113 7114
= 2269 1043
imp 7116 89
all 7117
imp 7118 89
+ 1476 112
= 7120 1157
= 633 4164
imp 7122 89
all 7123
imp 7124 89
+ 4169 127
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 4161 7134
imp 7135 89
imp 7136 89
imp 247 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
+ 794 761
* 59 7146
= 7147 17
imp 7148 89
imp 999 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
imp 7154 89
imp 4903 7155
imp 7156 89
imp 7157 89
imp 7121 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7119 7172
imp 7173 89
imp 7115 7174
imp 7175 89
imp 7109 7176
imp 7106 7177
imp 7051 7178
imp 7082 7179
imp 7055 7180
+ 903 938
= 7182 1043
* 1157 590
s 7184
+ 7185 1
= 7186 3653
imp 7187 89
all 7188
imp 7189 89
+ 3658 7184
= 17 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7190 7196
imp 7197 89
imp 7198 89
imp 3650 7199
imp 7200 89
imp 7201 89
imp 247 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
= 736 1589
imp 7211 89
all 7212
imp 7213 89
+ 1594 112
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7214 7220
imp 7221 89
imp 7222 89
imp 1586 7223
imp 7224 89
imp 7225 89
imp 247 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
= 3741 6998
+ 1587 1
= 7236 1043
imp 7237 89
all 7238
imp 7239 89
= 3740 0
imp 7240 7241
= 2377 1511
imp 7243 89
all 7244
imp 7245 89
+ 1157 112
= 7247 1120
= 169 2737
imp 7249 89
all 7250
imp 7251 89
imp 7252 286
all 7253
all 7254
s 2512
* 7256 5
s 7257
= 902 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 435
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
imp 7271 89
imp 7255 7272
imp 7273 89
imp 7274 89
imp 247 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
= 633 4878
imp 7284 89
all 7285
imp 7286 89
+ 4883 127
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 89
imp 4875 7296
imp 7297 89
imp 7298 89
imp 247 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
+ 894 794
* 59 7308
= 7309 17
imp 7310 89
imp 999 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
imp 7316 89
imp 7283 7317
imp 7318 89
imp 7319 89
imp 7248 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7246 7334
imp 7335 89
imp 7242 7336
imp 7337 89
imp 7235 7338
imp 7234 7339
imp 3982 7340
imp 7210 7341
imp 7183 7342
all 7343
+ 1043 903
= 7345 1511
= 736 1660
imp 7347 89
all 7348
imp 7349 89
+ 1665 112
= 17 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7350 7356
imp 7357 89
imp 7358 89
imp 1657 7359
imp 7360 89
imp 7361 89
imp 247 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
+ 1658 1
= 7371 1511
imp 7372 89
all 7373
imp 7374 89
= 6903 0
imp 7375 7376
= 2491 1476
imp 7378 89
all 7379
imp 7380 89
+ 1120 112
= 7382 2290
= 169 6171
imp 7384 89
all 7385
imp 7386 89
imp 7387 286
all 7388
all 7389
s 2626
* 7391 5
s 7392
= 902 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 435
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
imp 7406 89
imp 7390 7407
imp 7408 89
imp 7409 89
imp 247 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
= 633 7258
imp 7419 89
all 7420
imp 7421 89
+ 7263 127
= 17 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 7422 7428
imp 7429 89
imp 7430 89
imp 7255 7431
imp 7432 89
imp 7433 89
imp 247 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
+ 1035 894
* 59 7443
= 7444 17
imp 7445 89
imp 999 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
imp 7451 89
imp 7418 7452
imp 7453 89
imp 7454 89
imp 7383 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7381 7469
imp 7470 89
imp 7377 7471
imp 7472 89
imp 6905 7473
imp 7370 7474
imp 4632 7475
imp 4053 7476
imp 7346 7477
all 7478
all 7479
+ 3651 1
= 7481 1476
imp 7482 89
all 7483
imp 7484 89
= 6935 0
imp 7485 7486
= 2605 1157
imp 7488 89
all 7489
imp 7490 89
+ 2290 112
= 7492 2398
= 169 6282
imp 7494 89
all 7495
imp 7496 89
imp 7497 286
all 7498
all 7499
s 2737
* 7501 5
s 7502
= 902 7503
imp 7504 89
all 7505
imp 7506 89
* 1 7503
+ 7508 435
= 17 7509
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
imp 7507 7514
imp 7515 89
imp 7516 89
imp 7500 7517
imp 7518 89
imp 7519 89
imp 247 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
= 633 7393
imp 7529 89
all 7530
imp 7531 89
+ 7398 127
= 17 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
imp 7540 89
imp 7390 7541
imp 7542 89
imp 7543 89
imp 247 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
+ 1156 1035
* 59 7553
= 7554 17
imp 7555 89
imp 999 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
imp 7561 89
imp 7528 7562
imp 7563 89
imp 7564 89
imp 7493 7565
imp 7566 89
imp 7567 89
all 7568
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
imp 7491 7579
imp 7580 89
imp 7487 7581
imp 7582 89
imp 6937 7583
imp 999 7584
imp 4731 7585
imp 4189 7586
imp 4765 7587
all 7588
all 7589
all 7590
+ 4026 1
= 7592 1157
imp 7593 89
all 7594
imp 7595 89
imp 7596 1102
= 2718 1120
imp 7598 89
all 7599
imp 7600 89
+ 2398 112
= 7602 2512
= 169 6385
imp 7604 89
all 7605
imp 7606 89
imp 7607 286
all 7608
all 7609
s 6171
* 7611 5
s 7612
= 902 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 435
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
imp 7626 89
imp 7610 7627
imp 7628 89
imp 7629 89
imp 247 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
= 633 7503
imp 7639 89
all 7640
imp 7641 89
+ 7508 127
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 89
imp 7500 7651
imp 7652 89
imp 7653 89
imp 247 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 1190
imp 7663 89
imp 7664 89
imp 7638 7665
imp 7666 89
imp 7667 89
imp 7603 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7601 7682
imp 7683 89
imp 7597 7684
imp 7685 89
imp 1096 7686
imp 999 7687
imp 7145 7688
imp 4903 7689
imp 7121 7690
all 7691
all 7692
all 7693
all 7694
= 1033 1120
+ 4162 1
= 7697 583
imp 7698 89
all 7699
imp 7700 89
imp 7701 1102
= 1104 2290
imp 7703 89
all 7704
imp 7705 89
= 1109 2626
s 6274
= 169 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 286
all 7713
all 7714
s 6282
* 7716 5
s 7717
= 902 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 435
= 17 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
imp 7731 89
imp 7715 7732
imp 7733 89
imp 7734 89
imp 247 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 1193
imp 7744 89
imp 7745 89
imp 7707 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7706 7760
imp 7761 89
imp 7702 7762
imp 7763 89
imp 1096 7764
imp 999 7765
imp 1094 7766
imp 7283 7767
imp 7696 7768
all 7769
all 7770
all 7771
all 7772
all 7773
spec 1225 938 2141
spec 7774 844 7775
spec 7695 892 7776
spec 7591 634 7777
spec 7480 6969 7778
spec 7344 973 7779
spec 7181 6966 7780
= 7054 1
+ 844 435
s 7783
+ 938 583
s 7785
= 7786 193
refl 7784
law 7788
subst 7787 7783 590 2141 7789
+ 435 583
+ 51 7791
+ 51 7792
= 1 7786
= 7786 1
+ 7792 51
+ 583 590
+ 51 7797
+ 7798 51
= 7799 1
+ 7791 51
+ 51 7801
+ 7797 51
+ 51 7803
= 7804 302
= 7803 1
+ 51 583
+ 435 7807
+ 583 302
+ 51 1104
= 7809 7810
+ 590 8
+ 5 2275
= 7812 7813
all 7814
spec 34 435 2141
spec 7815 51 7816
spec 7811 583 7817
+ 583 51
+ 435 7819
+ 590 51
+ 583 7821
= 7822 1104
+ 1 590
= 2275 7824
spec 15 583 2141
spec 7825 51 7826
refl 7820
law 7828
subst 7823 7819 7807 7827 7829
+ 7797 1
+ 583 2275
= 7831 7832
+ 590 5
+ 7834 1
= 7835 7812
all 7836
spec 23 435 2141
spec 7837 583 7838
spec 7833 51 7839
subst 7806 7820 7808 7830 7840
subst 7806 7808 7792 7818 7841
refl 7802
law 7843
subst 7805 7801 7792 7842 7844
+ 7798 1
+ 51 7831
= 7846 7847
+ 51 5
+ 7849 1
+ 51 8
= 7850 7851
all 7852
spec 23 51 2141
spec 7853 7791 7854
spec 7848 51 7855
subst 7800 7802 7793 7845 7856
s 7792
= 1 7799
+ 7792 0
s 7860
+ 7798 0
s 7862
= 7863 193
add0 7792
law 7865
refl 7861
law 7867
subst 7864 7860 7792 7866 7868
addS 7792 0
law 7870
subst 7800 7861 7858 7869 7871
refl 7796
law 7873
subst 7859 7796 7858 7872 7874
= 7785 1
+ 7807 435
+ 51 590
+ 7878 583
= 7879 1
+ 51 3740
+ 51 6903
= 7882 302
spec 7825 435 7826
refl 7881
law 7885
subst 7883 3740 7791 7884 7886
+ 7878 1
+ 51 2275
= 7888 7889
spec 7853 583 7854
spec 7890 435 7891
subst 7880 7881 7792 7887 7892
+ 1 583
= 7785 7894
= 938 1
= 1 7821
= 7821 1
+ 583 0
s 7899
+ 590 0
s 7901
= 7902 193
add0 583
law 7904
refl 7900
law 7906
subst 7903 7899 583 7905 7907
addS 583 0
law 7909
subst 7898 7900 844 7908 7910
refl 7819
law 7912
subst 7897 7819 844 7911 7913
subst 7896 7819 7807 7827 7914
refl 7783
law 7916
subst 7895 844 7807 7915 7917
subst 7876 7877 7792 7893 7918
subst 7787 7783 7792 7919 7789
subst 7795 7858 7796 7875 7920
subst 7795 7796 7793 7857 7921
subst 7794 7784 7793 7922 7789
+ 51 435
+ 7807 7924
+ 7878 7807
= 7926 1
+ 583 7924
+ 51 7928
+ 590 7807
+ 51 7930
= 7931 302
= 7930 1
+ 590 302
= 7934 7889
+ 761 8
+ 5 2383
= 7936 7937
all 7938
spec 34 583 2141
spec 7939 51 7940
spec 7935 435 7941
subst 7933 7881 7792 7887 7942
refl 7929
law 7944
subst 7932 7928 7792 7943 7945
spec 7890 7924 7891
subst 7927 7929 7793 7946 7947
+ 7807 634
+ 7878 844
= 7950 7888
= 844 1
+ 435 51
= 1104 7894
spec 15 435 2141
spec 7954 51 7955
= 1 7819
= 7819 1
+ 435 0
s 7959
= 7900 193
add0 435
law 7962
refl 7960
law 7964
subst 7961 7959 435 7963 7965
addS 435 0
law 7967
subst 7958 7960 634 7966 7968
refl 7953
law 7970
subst 7957 7953 634 7969 7971
subst 7952 7953 7924 7956 7972
refl 7949
law 7974
subst 7951 634 7924 7973 7975
+ 1 844
= 7054 7977
refl 7052
law 7979
subst 7978 844 7807 7915 7980
subst 7782 7949 7925 7976 7981
subst 7782 7925 7793 7948 7982
subst 7782 7793 7784 7923 7983
subst 7782 7784 938 7790 7984
mp 7053 7781 7985
= 736 1478
imp 7987 89
all 7988
imp 7989 89
+ 1483 112
= 17 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
imp 7998 89
imp 1475 7999
imp 8000 89
imp 8001 89
imp 247 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
* 1476 112
s 8011
+ 8012 1
= 8013 1660
imp 8014 89
all 8015
imp 8016 89
+ 1665 8011
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 1657 8026
imp 8027 89
imp 8028 89
imp 247 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8010 8037
spec 884 590 2141
spec 8038 17 8039
mp 1796 8040 2141
mp 7051 7986 8041
* 1511 112
s 8043
+ 8044 1
= 8045 1589
imp 8046 89
all 8047
imp 8048 89
+ 1594 8043
= 17 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8057 89
imp 1586 8058
imp 8059 89
imp 8060 89
imp 247 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 2994 8069
spec 884 583 2141
spec 8070 5 8071
mp 1820 8072 2141
mp 7024 8042 8073
* 1043 112
s 8075
+ 8076 1
= 8077 1923
imp 8078 89
all 8079
imp 8080 89
+ 1928 8075
= 17 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8081 8087
imp 8088 89
imp 8089 89
imp 1920 8090
imp 8091 89
imp 8092 89
imp 247 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 2967 8101
spec 884 435 2141
spec 8102 1 8103
mp 5709 8104 2141
mp 6997 8074 8105
* 6969 973
* 8107 1686
= 8108 1
* 5 6966
* 8110 127
* 844 8111
* 973 1
* 8113 112
* 634 8114
+ 8112 8115
* 17 973
* 8117 435
* 938 8118
* 6969 5
* 8120 127
* 844 8121
+ 8119 8122
= 8123 1
* 844 17
* 634 17
+ 8125 8126
* 938 112
* 844 112
+ 8128 8129
* 193 112
= 8130 8131
= 1 761
= 1 7785
subst 8134 7783 590 2141 7917
refl 590
law 8136
subst 8133 590 7783 8135 8137
= 8130 1
+ 5803 5827
+ 17 8140
+ 17 8141
* 7784 17
* 7786 112
= 1 8144
= 8144 1
* 7793 17
+ 51 7798
* 8148 112
= 8149 1
* 51 17
* 7792 17
+ 8151 8152
* 51 112
* 7798 112
+ 8154 8155
= 8156 1
+ 17 8152
+ 112 8155
= 8159 113
= 8155 1
* 7791 17
+ 8151 8162
* 7797 112
+ 8154 8164
= 8165 1
+ 17 8162
+ 112 8164
= 8168 113
= 8164 1
+ 5813 5840
+ 5815 6644
= 8172 1
+ 5803 5840
* 112 583
+ 8175 6644
+ 8175 1
= 8176 8177
refl 8174
law 8179
subst 8178 5840 5827 6649 8180
+ 1 6644
= 8172 8182
refl 8171
law 8184
subst 8183 5813 5803 5821 8185
subst 8173 8174 8140 8181 8186
* 7797 1
+ 5792 5791
= 8188 8189
* 7834 1
+ 5791 59
= 8191 8192
all 8193
spec 80 435 2141
spec 8194 583 8195
spec 8190 17 8196
subst 8170 8171 8140 8187 8197
refl 8167
law 8199
subst 8169 8162 8140 8198 8200
+ 1 8164
= 8165 8202
spec 56 17 2141
refl 8163
law 8205
subst 8203 8151 17 8204 8206
subst 8166 8167 8141 8201 8207
* 7798 1
+ 55 8188
= 8209 8210
* 7849 1
+ 55 59
= 8212 8213
all 8214
spec 80 51 2141
spec 8215 7791 8216
spec 8211 17 8217
subst 8161 8163 8141 8208 8218
refl 8158
law 8220
subst 8160 8152 8141 8219 8221
+ 1 8155
= 8156 8223
refl 8153
law 8225
subst 8224 8151 17 8204 8226
subst 8157 8158 8142 8222 8227
* 8148 1
+ 55 8209
= 8229 8230
spec 8215 7792 8216
spec 8231 17 8232
subst 8150 8153 8142 8228 8233
= 8144 5842
refl 8143
law 8236
subst 8235 7784 7793 7922 8237
subst 8146 8147 8142 8234 8238
subst 8145 8143 8142 8239 8237
+ 17 5827
+ 17 5803
+ 8241 8242
* 112 590
+ 112 8244
+ 112 8175
+ 8245 8246
= 8247 1
+ 5827 8242
+ 17 8249
+ 8244 8246
+ 112 8251
= 8252 113
= 8251 1
+ 5827 5803
+ 17 8255
+ 8244 8175
+ 112 8257
= 8258 113
+ 8244 1
+ 1 8244
= 8260 8261
spec 15 5827 2141
spec 8262 5803 8263
refl 8256
law 8265
subst 8259 8255 8140 8264 8266
+ 8244 113
+ 112 8260
= 8268 8269
* 127 761
+ 8271 8
+ 8271 1
+ 5 8273
= 8272 8274
all 8275
spec 34 5827 2141
spec 8276 17 8277
spec 8270 5803 8278
subst 8254 8256 8141 8267 8279
refl 8250
law 8281
subst 8253 8249 8141 8280 8282
+ 8245 1
= 8284 8269
+ 127 5
+ 8286 1
+ 127 8
= 8287 8288
all 8289
spec 23 17 2141
spec 8290 5827 8291
spec 8285 8242 8292
subst 8248 8250 8142 8283 8293
+ 8241 8126
+ 8245 8129
= 8296 8284
= 8129 1
* 7924 17
* 7807 112
= 8300 1
+ 8151 5813
+ 8154 5815
= 8303 1
+ 17 5813
+ 112 5815
= 8306 113
refl 8305
law 8308
subst 8307 5813 5803 5821 8309
+ 1 5815
= 8303 8311
refl 8302
law 8313
subst 8312 8151 17 8204 8314
subst 8304 8305 8242 8310 8315
* 7807 1
+ 55 5792
= 8317 8318
spec 8215 435 8216
spec 8319 17 8320
subst 8301 8302 8242 8316 8321
= 8129 5842
refl 8126
law 8324
subst 8323 634 7924 7973 8325
subst 8298 8299 8242 8322 8326
refl 8295
law 8328
subst 8297 8126 8242 8327 8329
+ 1 8129
= 8130 8331
= 8128 1
* 7807 17
* 7878 112
= 8335 1
+ 8151 5840
+ 8154 6644
= 8338 1
+ 17 5840
+ 112 6644
= 8341 113
refl 8340
law 8343
subst 8342 5840 5827 6649 8344
= 8338 8182
refl 8337
law 8347
subst 8346 8151 17 8204 8348
subst 8339 8340 8241 8345 8349
* 7878 1
+ 55 5791
= 8351 8352
spec 8215 583 8216
spec 8353 17 8354
subst 8336 8337 8241 8350 8355
= 8128 5842
refl 8125
law 8358
subst 8357 844 7807 7915 8359
subst 8333 8334 8241 8356 8360
refl 8127
law 8362
subst 8332 8125 8241 8361 8363
subst 8139 8295 8243 8330 8364
subst 8139 8243 8142 8294 8365
subst 8139 8142 8143 8240 8366
subst 8132 7783 590 8138 8367
* 938 1
+ 8369 8122
= 8370 8130
= 1 8118
+ 583 634
= 8373 590
imp 2273 1102
imp 2317 5582
imp 8376 89
imp 8377 89
imp 2281 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 2279 8392
imp 8393 89
imp 8375 8394
imp 8395 89
+ 590 844
= 8397 761
* 70 435
= 8399 112
imp 7106 8400
imp 1796 8401
imp 5909 8402
imp 8398 8403
imp 5942 8404
+ 761 938
= 8406 794
= 3011 127
imp 7234 8408
imp 2203 8409
imp 6000 8410
imp 8407 8411
imp 5974 8412
all 8413
+ 794 903
= 8415 894
imp 7370 4466
imp 1184 8417
imp 1147 8418
imp 8416 8419
imp 6039 8420
all 8421
all 8422
imp 999 1186
imp 2341 8424
imp 2317 8425
imp 2281 8426
imp 6139 8427
all 8428
all 8429
all 8430
imp 6153 1102
imp 6222 1190
imp 8433 89
imp 8434 89
imp 6198 8435
imp 8436 89
imp 8437 89
imp 6162 8438
imp 8439 89
imp 8440 89
all 8441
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
imp 6160 8452
imp 8453 89
imp 8432 8454
imp 8455 89
imp 2449 1443
imp 2425 8457
imp 2389 8458
imp 8456 8459
all 8460
all 8461
all 8462
all 8463
= 6261 583
imp 8465 89
all 8466
imp 8467 89
imp 8468 1102
= 1104 1148
imp 8470 89
all 8471
imp 8472 89
= 1109 2390
imp 6309 1193
imp 8475 89
imp 8476 89
imp 8474 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8473 8491
imp 8492 89
imp 8469 8493
imp 8494 89
= 1033 1119
imp 2539 1444
imp 8496 8497
imp 8495 8498
all 8499
all 8500
all 8501
all 8502
all 8503
spec 1453 590 2141
spec 8504 583 8505
spec 8464 127 8506
spec 8431 634 8507
spec 8423 17 8508
spec 8414 5 8509
spec 8405 6966 8510
mp 8396 8511 2141
= 8397 1
subst 8134 7783 7792 7919 7917
= 8397 2275
refl 8373
law 8516
subst 8515 634 7924 7973 8517
subst 8513 7928 7792 7943 8518
subst 8513 7792 7783 8514 8519
subst 8513 7783 590 2141 8520
mp 8374 8512 8521
mp 1796 8522 2141
mp 1820 8523 2141
mp 6997 8524 8105
refl 8111
law 8526
subst 8372 8111 17 8525 8527
* 844 1
+ 8128 8529
= 8530 8130
= 1 8121
= 7783 590
imp 4700 4463
imp 4731 4470
imp 8535 89
imp 8536 89
imp 2317 8537
imp 8538 89
imp 8539 89
imp 4707 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 4705 8554
imp 8555 89
imp 8534 8556
imp 8557 89
= 2377 903
imp 8559 89
all 8560
imp 8561 89
imp 8562 1102
= 2269 794
imp 8564 89
all 8565
imp 8566 89
= 7120 1156
imp 7145 1190
imp 8569 89
imp 8570 89
imp 2425 8571
imp 8572 89
imp 8573 89
imp 8568 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8567 8588
imp 8589 89
imp 8563 8590
imp 8591 89
= 7785 761
* 7107 127
= 8594 112
imp 2967 8595
imp 7051 8596
imp 5909 8597
imp 8593 8598
imp 8592 8599
= 2491 1043
imp 8601 89
all 8602
imp 8603 89
imp 8604 5911
= 2377 894
imp 8606 89
all 8607
imp 8608 89
= 7247 1119
imp 7307 5918
imp 8611 89
imp 8612 89
imp 2539 8613
imp 8614 89
imp 8615 89
imp 8610 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8609 8630
imp 8631 89
imp 8605 8632
imp 8633 89
+ 903 590
= 8635 794
= 1539 127
imp 2994 8637
imp 3982 8638
imp 6000 8639
imp 8636 8640
imp 8634 8641
all 8642
= 2605 1511
imp 8644 89
all 8645
imp 8646 89
imp 8647 5943
= 2491 1035
imp 8649 89
all 8650
imp 8651 89
= 7382 1148
imp 7442 5950
imp 8654 89
imp 8655 89
imp 2653 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8652 8673
imp 8674 89
imp 8648 8675
imp 8676 89
+ 1043 761
= 8678 894
imp 8010 3012
imp 4632 8680
imp 1147 8681
imp 8679 8682
imp 8677 8683
all 8684
all 8685
= 2718 1476
imp 8687 89
all 8688
imp 8689 89
imp 8690 6008
= 2605 1156
imp 8692 89
all 8693
imp 8694 89
= 7492 1111
imp 7552 6015
imp 8697 89
imp 8698 89
imp 2764 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8695 8716
imp 8717 89
imp 8691 8718
imp 8719 89
imp 999 4466
imp 4731 8721
imp 2317 8722
imp 4707 8723
imp 8720 8724
all 8725
all 8726
all 8727
= 6149 1157
imp 8729 89
all 8730
imp 8731 89
imp 8732 1102
= 2718 1119
imp 8734 89
all 8735
imp 8736 89
= 7602 2282
imp 6198 7665
imp 8739 89
imp 8740 89
imp 8738 8741
imp 8742 89
imp 8743 89
all 8744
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
imp 8737 8755
imp 8756 89
imp 8733 8757
imp 8758 89
imp 7145 1443
imp 2425 8760
imp 8568 8761
imp 8759 8762
all 8763
all 8764
all 8765
all 8766
spec 8504 844 8505
spec 8767 112 8768
spec 8728 435 8769
spec 8686 17 8770
spec 8643 973 8771
spec 8600 1 8772
mp 8558 8773 2141
mp 8533 8774 2141
mp 1796 8775 2141
mp 7024 8776 8073
mp 5709 8777 2141
refl 8114
law 8779
subst 8532 8114 17 8778 8780
subst 8531 17 8114 8781 8363
subst 8371 17 8111 8528 8782
subst 8124 8127 6969 8368 8783
* 5 112
* 1 8785
* 112 435
* 5 8787
* 1 8788
* 435 583
* 112 8790
* 5 8791
* 1 8792
* 5 8175
* 1 8794
* 5 127
* 1 8796
* 127 435
* 5 8798
* 1 8799
* 127 8790
* 5 8801
* 1 8802
* 127 583
* 5 8804
* 1 8805
+ 8803 8806
+ 8800 8807
+ 8797 8808
+ 8795 8809
+ 8793 8810
+ 8789 8811
+ 8786 8812
= 1 8123
+ 8793 8795
+ 8789 8815
+ 8786 8816
+ 8809 8817
* 17 8790
* 5 8819
* 583 590
* 435 8821
* 17 8822
* 5 8823
* 435 590
* 17 8825
* 5 8826
+ 8824 8827
+ 8820 8828
+ 5804 8829
* 17 127
* 5 8831
* 17 8804
* 5 8833
* 127 8821
* 17 8835
* 5 8836
* 127 590
* 17 8838
* 5 8839
+ 8837 8840
+ 8834 8841
+ 8832 8842
+ 8830 8843
= 8844 1
+ 8795 8808
+ 8793 8846
+ 8789 8847
+ 8786 8848
+ 8797 8849
+ 8840 8829
+ 8837 8851
+ 8834 8852
+ 8832 8853
+ 5804 8854
= 8855 1
+ 8797 8848
+ 8786 8857
+ 5804 8853
+ 8832 8859
+ 8832 1
= 8860 8861
= 8859 1
+ 8797 8847
+ 8789 8864
+ 5804 8852
+ 8834 8866
+ 8834 1
= 8867 8868
= 8866 1
+ 8797 8846
+ 8793 8871
+ 5804 8851
+ 8837 8873
+ 8837 1
= 8874 8875
+ 8840 1
+ 5804 8877
+ 5804 1
+ 8840 8879
= 8878 8880
* 17 8175
+ 8882 8
+ 8882 1
+ 5 8884
= 8883 8885
all 8886
spec 34 8797 2141
spec 8887 8795 8888
spec 8881 8808 8889
refl 8872
law 8891
subst 8876 8871 8810 8890 8892
+ 5804 8875
+ 8837 8879
= 8894 8895
spec 8887 8793 8888
spec 8896 8846 8897
subst 8870 8872 8811 8893 8898
refl 8865
law 8900
subst 8869 8864 8811 8899 8901
+ 5804 8868
+ 8834 8879
= 8903 8904
spec 8887 8789 8888
spec 8905 8847 8906
subst 8863 8865 8812 8902 8907
refl 8858
law 8909
subst 8862 8857 8812 8908 8910
+ 5804 8861
+ 8832 8879
= 8912 8913
spec 8887 8786 8888
spec 8914 8848 8915
subst 8856 8858 8813 8911 8916
+ 8808 8817
+ 8797 8918
+ 8829 8843
+ 5804 8920
= 8921 8879
= 8920 1
+ 8795 8807
+ 8793 8924
+ 8789 8925
+ 8786 8926
+ 8800 8927
+ 8840 8828
+ 8837 8929
+ 8834 8930
+ 8832 8931
+ 8820 8932
= 8933 1
+ 8800 8926
+ 8786 8935
+ 8820 8931
+ 8832 8937
= 8938 8861
= 8937 1
+ 8800 8925
+ 8789 8941
+ 8820 8930
+ 8834 8943
= 8944 8868
= 8943 1
+ 8800 8924
+ 8793 8947
+ 8820 8929
+ 8837 8949
= 8950 8875
+ 8820 8877
+ 8820 1
+ 8840 8953
= 8952 8954
* 112 8821
* 17 8956
+ 8957 8
+ 8957 1
+ 5 8959
= 8958 8960
all 8961
spec 34 8800 2141
spec 8962 8795 8963
spec 8955 8807 8964
refl 8948
law 8966
subst 8951 8947 8846 8965 8967
+ 8820 8875
+ 8837 8953
= 8969 8970
spec 8962 8793 8963
spec 8971 8924 8972
subst 8946 8948 8847 8968 8973
refl 8942
law 8975
subst 8945 8941 8847 8974 8976
+ 8820 8868
+ 8834 8953
= 8978 8979
spec 8962 8789 8963
spec 8980 8925 8981
subst 8940 8942 8848 8977 8982
refl 8936
law 8984
subst 8939 8935 8848 8983 8985
+ 8820 8861
+ 8832 8953
= 8987 8988
spec 8962 8786 8963
spec 8989 8926 8990
subst 8934 8936 8849 8986 8991
+ 8807 8817
+ 8800 8993
+ 8828 8843
+ 8820 8995
= 8996 8953
= 8995 1
+ 8795 8806
+ 8793 8999
+ 8789 9000
+ 8786 9001
+ 8803 9002
+ 8840 8827
+ 8837 9004
+ 8834 9005
+ 8832 9006
+ 8824 9007
= 9008 1
+ 8803 9001
+ 8786 9010
+ 8824 9006
+ 8832 9012
= 9013 8861
= 9012 1
+ 8803 9000
+ 8789 9016
+ 8824 9005
+ 8834 9018
= 9019 8868
= 9018 1
+ 8803 8999
+ 8793 9022
+ 8824 9004
+ 8837 9024
= 9025 8875
+ 8824 8877
+ 8824 1
+ 8840 9028
= 9027 9029
* 590 761
* 583 9031
* 112 9032
* 17 9033
+ 9034 8
+ 9034 1
+ 5 9036
= 9035 9037
all 9038
spec 34 8803 2141
spec 9039 8795 9040
spec 9030 8806 9041
refl 9023
law 9043
subst 9026 9022 8924 9042 9044
+ 8824 8875
+ 8837 9028
= 9046 9047
spec 9039 8793 9040
spec 9048 8999 9049
subst 9021 9023 8925 9045 9050
refl 9017
law 9052
subst 9020 9016 8925 9051 9053
+ 8824 8868
+ 8834 9028
= 9055 9056
spec 9039 8789 9040
spec 9057 9000 9058
subst 9015 9017 8926 9054 9059
refl 9011
law 9061
subst 9014 9010 8926 9060 9062
+ 8824 8861
+ 8832 9028
= 9064 9065
spec 9039 8786 9040
spec 9066 9001 9067
subst 9009 9011 8927 9063 9068
+ 8806 8817
+ 8803 9070
+ 8827 8843
+ 8824 9072
= 9073 9028
= 9072 1
+ 8806 8816
+ 8786 9076
+ 8827 8842
+ 8832 9078
= 9079 8861
= 9078 1
+ 8806 8815
+ 8789 9082
+ 8827 8841
+ 8834 9084
= 9085 8868
= 9084 1
+ 8806 8795
+ 8793 9088
+ 8827 8840
+ 8837 9090
= 9091 8875
+ 8827 1
+ 1 8827
= 9093 9094
spec 15 8806 2141
spec 9095 8795 9096
refl 9089
law 9098
subst 9092 9088 8999 9097 9099
+ 8827 8875
+ 8837 9093
= 9101 9102
* 583 761
* 112 9104
* 17 9105
+ 9106 8
+ 9106 1
+ 5 9108
= 9107 9109
all 9110
spec 34 8806 2141
spec 9111 8793 9112
spec 9103 8795 9113
subst 9087 9089 9000 9100 9114
refl 9083
law 9116
subst 9086 9082 9000 9115 9117
+ 8827 8868
+ 8834 9093
= 9119 9120
spec 9111 8789 9112
spec 9121 8815 9122
subst 9081 9083 9001 9118 9123
refl 9077
law 9125
subst 9080 9076 9001 9124 9126
+ 8827 8861
+ 8832 9093
= 9128 9129
spec 9111 8786 9112
spec 9130 8816 9131
subst 9075 9077 9002 9127 9132
refl 9071
law 9134
subst 9074 9070 9002 9133 9135
+ 8828 1
+ 8824 9093
= 9137 9138
+ 9034 5
+ 9140 1
= 9141 9035
all 9142
spec 23 8803 2141
spec 9143 8806 9144
spec 9139 8817 9145
subst 8998 9071 9003 9136 9146
subst 8998 9003 8927 9069 9147
refl 8994
law 9149
subst 8997 8993 8927 9148 9150
+ 8829 1
+ 8820 9137
= 9152 9153
+ 8957 5
+ 9155 1
= 9156 8958
all 9157
spec 23 8800 2141
spec 9158 8807 9159
spec 9154 8817 9160
subst 8923 8994 8928 9151 9161
subst 8923 8928 8849 8992 9162
refl 8919
law 9164
subst 8922 8918 8849 9163 9165
+ 8830 1
+ 5804 9152
= 9167 9168
+ 8882 5
+ 9170 1
= 9171 8883
all 9172
spec 23 8797 2141
spec 9173 8808 9174
spec 9169 8817 9175
subst 8845 8919 8850 9166 9176
subst 8845 8850 8813 8917 9177
+ 8809 8115
+ 8830 8122
= 9180 9167
= 8122 1
+ 8786 8795
* 7924 9183
+ 8832 8840
* 7807 9185
= 9186 1
+ 8789 8793
+ 9183 9188
+ 8834 8837
+ 9185 9190
= 9191 1
+ 8795 9188
+ 8786 9193
+ 8840 9190
+ 8832 9195
= 9196 8861
= 9195 1
+ 8795 8793
+ 8789 9199
+ 8840 8837
+ 8834 9201
= 9202 8868
+ 1 8840
= 8877 9204
spec 15 8795 2141
spec 9205 8793 9206
refl 9200
law 9208
subst 9203 9199 8815 9207 9209
+ 8840 8868
+ 8834 8877
= 9211 9212
* 435 761
* 112 9214
* 17 9215
+ 9216 8
+ 9216 1
+ 5 9218
= 9217 9219
all 9220
spec 34 8795 2141
spec 9221 8789 9222
spec 9213 8793 9223
subst 9198 9200 8816 9210 9224
refl 9194
law 9226
subst 9197 9193 8816 9225 9227
+ 9185 1
+ 8832 8877
= 9229 9230
* 17 8787
+ 9232 5
+ 9233 1
+ 9232 8
= 9234 9235
all 9236
spec 23 8786 2141
spec 9237 8795 9238
spec 9231 9188 9239
subst 9192 9194 8817 9228 9240
* 51 9183
* 435 9183
+ 9242 9243
* 51 9185
* 583 9185
+ 9245 9246
= 9247 1
+ 9183 9243
+ 9185 9246
= 9250 9229
= 9246 1
* 435 8786
* 435 8795
+ 9253 9254
* 583 8832
* 583 8840
+ 9256 9257
= 9258 1
+ 8789 9254
+ 8834 9257
= 9261 8868
= 9257 1
* 435 8794
* 1 9264
* 583 8839
* 5 9266
= 9267 59
= 9266 1
* 435 8175
* 5 9270
* 583 8838
* 17 9272
= 9273 70
= 9272 1
* 8787 583
* 8804 1
* 127 5792
= 9277 9278
* 5838 1
* 435 59
= 9280 9281
all 9282
spec 86 112 2141
spec 9283 435 9284
spec 9279 583 9285
* 435 112
* 9287 583
* 583 127
* 9289 590
= 9290 6633
spec 5819 112 5820
refl 9288
law 9293
subst 9291 9287 8787 9292 9294
= 1 9290
* 9289 1
* 583 3006
= 9297 9298
spec 5856 112 5857
spec 9299 583 9300
subst 9296 9288 9270 9301 9294
subst 9275 9288 9276 9295 9302
subst 9275 9276 8791 9286 9303
refl 9271
law 9305
subst 9274 9270 8791 9304 9306
* 5825 8175
spec 5830 8175 5836
* 5838 8175
* 5840 8838
* 1 8838
= 9311 9312
refl 9310
law 9314
subst 9313 5838 5825 5844 9315
= 1 9311
spec 5851 8175 5858
subst 9317 9310 9264 9318 9315
subst 9269 9310 9308 9316 9319
subst 9269 9308 9271 9309 9320
subst 9269 9271 8792 9307 9321
refl 9265
law 9323
subst 9268 9264 8792 9322 9324
* 1 435
* 9326 8794
* 6653 1
* 5 5792
= 9328 9329
spec 86 1 2141
spec 85 435 9331
spec 9330 8794 9332
* 435 1
* 9334 8794
* 6661 8839
* 1 8839
= 9336 9337
spec 5819 1 5820
refl 9335
law 9340
subst 9338 9334 9326 9339 9341
= 1 9336
* 6661 1
* 583 59
= 9344 9345
spec 5856 1 5857
spec 9346 8794 9347
subst 9343 9335 9254 9348 9341
subst 9263 9335 9327 9342 9349
subst 9263 9327 9265 9333 9350
subst 9263 9265 8793 9325 9351
refl 9260
law 9353
subst 9262 9254 8793 9352 9354
+ 1 9257
= 9258 9356
= 9256 1
* 435 8785
* 1 9359
* 583 8831
* 5 9361
= 9362 59
= 9361 1
* 5 9287
* 17 9289
= 9366 70
refl 9365
law 9368
subst 9367 9287 8787 9292 9369
* 5825 112
spec 5830 112 5836
* 5838 112
* 5840 127
* 1 127
= 9374 9375
refl 9373
law 9377
subst 9376 5838 5825 5844 9378
= 1 9374
spec 5851 112 5858
subst 9380 9373 9359 9381 9378
subst 9364 9373 9371 9379 9382
subst 9364 9371 9365 9372 9383
subst 9364 9365 8788 9370 9384
refl 9360
law 9386
subst 9363 9359 8788 9385 9387
* 9326 8785
spec 9330 8785 9332
* 9334 8785
* 6661 8831
* 1 8831
= 9392 9393
refl 9391
law 9395
subst 9394 9334 9326 9339 9396
= 1 9392
spec 9346 8785 9347
subst 9398 9391 9253 9399 9396
subst 9358 9391 9389 9397 9400
subst 9358 9389 9360 9390 9401
subst 9358 9360 8789 9388 9402
refl 9255
law 9404
subst 9357 9253 8789 9403 9405
subst 9259 9260 9188 9355 9406
* 583 8861
+ 9256 5792
= 9408 9409
* 590 8
+ 5852 5791
= 9411 9412
all 9413
spec 74 435 2141
spec 9414 8786 9415
spec 9410 8795 9416
subst 9252 9255 9188 9407 9417
refl 9249
law 9419
subst 9251 9243 9188 9418 9420
+ 1 9246
= 9247 9422
= 9245 1
* 51 8786
* 51 8795
+ 9425 9426
* 51 8832
* 51 8840
+ 9428 9429
= 9430 1
+ 8786 9426
+ 8832 9429
= 9433 8861
spec 56 8795 2141
refl 9432
law 9436
subst 9434 9426 8795 9435 9437
+ 1 9429
= 9430 9439
spec 56 8786 2141
refl 9427
law 9442
subst 9440 9425 8786 9441 9443
subst 9431 9432 9183 9438 9444
* 51 8861
+ 9428 55
= 9446 9447
* 51 8
+ 233 55
= 9449 9450
all 9451
spec 74 51 2141
spec 9452 8786 9453
spec 9448 8795 9454
subst 9424 9427 9183 9445 9455
refl 9244
law 9457
subst 9423 9242 9183 9456 9458
subst 9248 9249 9189 9421 9459
spec 8319 9183 8320
subst 9187 9244 9189 9460 9461
subst 9187 9189 8817 9241 9462
* 7924 8114
* 7807 8121
= 9465 8317
= 8121 1
* 1 6653
+ 64 9468
* 9469 112
* 5 6655
+ 5808 9471
* 9472 127
= 9473 1
* 64 112
* 9468 112
+ 9475 9476
* 5808 127
* 9471 127
+ 9478 9479
= 9480 1
+ 8786 9476
+ 8832 9479
= 9483 8861
= 9479 1
* 6653 112
* 1 9486
* 6655 127
* 5 9488
= 9489 59
= 9488 1
* 5 5815
* 590 127
* 17 9493
= 9494 70
spec 6647 112 6648
refl 9492
law 9497
subst 9495 5815 8175 9496 9498
spec 6658 112 6659
subst 9491 9492 8794 9499 9500
refl 9487
law 9502
subst 9490 9486 8794 9501 9503
* 9471 1
* 5 6656
= 9505 9506
spec 85 6653 9331
spec 9507 112 9508
subst 9485 9487 8795 9504 9509
refl 9482
law 9511
subst 9484 9476 8795 9510 9512
+ 1 9479
= 9480 9514
* 5808 1
* 5 70
= 9516 9517
spec 85 5 9331
spec 9518 112 9519
refl 9477
law 9521
subst 9515 9475 8786 9520 9522
subst 9481 9482 9183 9513 9523
* 9472 1
+ 9516 9505
= 9525 9526
+ 5810 5
* 9528 1
+ 5874 59
= 9529 9530
all 9531
spec 80 64 2141
spec 9532 9468 9533
spec 9527 112 9534
subst 9474 9477 9183 9524 9535
= 8121 9375
= 8120 1
+ 5 6653
* 9539 1
+ 17 6655
* 9541 5
= 9542 1
+ 59 9328
* 6655 5
+ 69 9545
= 9546 1
+ 64 9328
+ 5808 9545
+ 5808 1
= 9549 9550
= 9545 1
* 5 5818
* 5 590
* 17 9554
= 9555 1
* 64 583
spec 9518 583 9519
* 69 590
= 9559 6633
* 1 17
= 70 9561
spec 66 5 2141
spec 9562 1 9563
refl 3011
law 9565
subst 9560 59 64 9564 9566
= 1 9559
spec 5834 1 5835
spec 84 583 9569
subst 9568 3011 9553 9570 9566
subst 9556 3011 9557 9567 9571
subst 9556 9557 9468 9558 9572
* 17 5852
= 9574 70
spec 6647 1 6648
refl 9329
law 9577
subst 9575 5792 5818 9576 9578
spec 6658 1 6659
subst 9552 9329 9553 9579 9580
subst 9552 9553 9468 9573 9581
refl 9548
law 9583
subst 9551 9328 9468 9582 9584
+ 1 9545
= 9546 9586
refl 9544
law 9588
subst 9587 59 64 9564 9589
subst 9547 9548 9469 9585 9590
* 9541 1
+ 70 6656
= 9592 9593
* 135 1
+ 324 59
= 9595 9596
all 9597
spec 80 5 2141
spec 9598 6653 9599
spec 9594 1 9600
subst 9543 9544 9469 9591 9601
= 8120 64
= 6969 1
* 7807 5
* 7878 17
= 9606 1
+ 233 6661
+ 8151 6663
= 9609 1
+ 5 6661
+ 17 6663
= 9612 25
refl 9611
law 9614
subst 9613 6661 6653 6666 9615
+ 1 6663
= 9609 9617
spec 56 5 2141
refl 9608
law 9620
subst 9618 233 5 9619 9621
subst 9610 9611 9539 9616 9622
spec 8353 5 8354
subst 9607 9608 9539 9623 9624
= 6969 9561
refl 973
law 9627
subst 9626 844 7807 7915 9628
subst 9604 9605 9539 9625 9629
refl 8113
law 9631
subst 9603 973 9539 9630 9632
subst 9538 9540 9469 9602 9633
subst 9537 8113 9469 9634 8780
subst 9467 9470 9183 9536 9635
refl 9464
law 9637
subst 9466 8114 9183 9636 9638
* 1 8121
= 8122 9640
refl 8115
law 9642
subst 9641 634 7924 7973 9643
subst 9182 9464 9184 9639 9644
subst 9182 9184 8817 9463 9645
refl 9179
law 9647
subst 9181 8115 8817 9646 9648
+ 1 8122
= 8123 9650
= 8119 1
+ 8797 8800
* 7807 9653
+ 5804 8820
* 7878 9655
= 9656 1
+ 9653 8807
+ 9655 1
+ 5804 8953
= 9659 9660
spec 9173 8800 9174
spec 9661 8807 9662
* 51 9653
* 583 9653
+ 9664 9665
* 51 9655
* 590 9655
+ 9667 9668
= 9669 1
+ 9653 9665
+ 9655 9668
= 9672 9659
= 9668 1
+ 8806 8803
spec 9095 8803 9096
* 583 8797
* 583 8800
+ 9677 9678
* 590 5804
* 590 8820
+ 9680 9681
= 9682 1
+ 8806 9678
+ 8827 9681
= 9685 9093
= 9681 1
* 583 8799
* 1 9688
* 590 8819
* 5 9690
= 9691 59
= 9690 1
* 583 8798
* 5 9694
* 590 8790
* 17 9696
= 9697 70
= 9696 1
* 583 435
* 127 9700
* 590 583
* 435 9702
= 9703 9334
spec 6647 435 6648
refl 9701
law 9706
subst 9704 9700 8790 9705 9707
* 8804 435
* 8825 1
* 435 5791
= 9710 9711
all 9346
spec 86 127 2141
spec 9713 583 9714
spec 9712 435 9715
* 9289 435
* 590 435
* 9718 583
= 9719 5818
spec 6647 127 6648
refl 9717
law 9722
subst 9720 9289 8804 9721 9723
= 1 9719
* 9718 1
* 590 9334
= 9726 9727
spec 6678 127 6679
spec 9728 435 9729
subst 9725 9717 9694 9730 9723
subst 9699 9717 9709 9724 9731
subst 9699 9709 9701 9716 9732
subst 9699 9701 8801 9708 9733
refl 9695
law 9735
subst 9698 9694 8801 9734 9736
* 6653 8798
spec 6658 8798 6659
* 6661 8798
* 6663 8790
* 1 8790
= 9741 9742
refl 9740
law 9744
subst 9743 6661 6653 6666 9745
= 1 9741
spec 6673 8798 6680
subst 9747 9740 9688 9748 9745
subst 9693 9740 9738 9746 9749
subst 9693 9738 9695 9739 9750
subst 9693 9695 8802 9737 9751
refl 9689
law 9753
subst 9692 9688 8802 9752 9754
* 5818 8799
* 9554 1
* 5 5791
= 9757 9758
spec 85 583 9331
spec 9759 8799 9760
* 5792 8799
* 5852 8819
* 1 8819
= 9763 9764
refl 9762
law 9766
subst 9765 5792 5818 9576 9767
= 1 9763
spec 6678 1 6679
spec 5855 8799 9770
subst 9769 9762 9678 9771 9767
subst 9687 9762 9756 9768 9772
subst 9687 9756 9689 9761 9773
subst 9687 9689 8803 9755 9774
refl 9684
law 9776
subst 9686 9678 8803 9775 9777
+ 1 9681
= 9682 9779
= 9680 1
* 583 8796
* 1 9782
* 590 5803
* 5 9784
= 9785 59
= 9784 1
* 5 9289
* 17 9718
= 9789 70
refl 9788
law 9791
subst 9790 9289 8804 9721 9792
* 6653 127
spec 6658 127 6659
* 6661 127
* 6663 435
= 9797 9326
refl 9796
law 9799
subst 9798 6661 6653 6666 9800
= 1 9797
spec 6673 127 6680
subst 9802 9796 9782 9803 9800
subst 9787 9796 9794 9801 9804
subst 9787 9794 9788 9795 9805
subst 9787 9788 8805 9793 9806
refl 9783
law 9808
subst 9786 9782 8805 9807 9809
* 5818 8796
spec 9759 8796 9760
* 5792 8796
* 5852 5803
* 1 5803
= 9814 9815
refl 9813
law 9817
subst 9816 5792 5818 9576 9818
= 1 9814
spec 5855 8796 9770
subst 9820 9813 9677 9821 9818
subst 9781 9813 9811 9819 9822
subst 9781 9811 9783 9812 9823
subst 9781 9783 8806 9810 9824
refl 9679
law 9826
subst 9780 9677 8806 9825 9827
subst 9683 9684 9675 9778 9828
* 590 8879
+ 9680 5791
= 9830 9831
* 761 8
* 761 1
+ 6674 9834
= 9833 9835
all 9836
spec 74 583 2141
spec 9837 8797 9838
spec 9832 8800 9839
subst 9674 9679 9675 9829 9840
subst 9674 9675 8807 9676 9841
refl 9671
law 9843
subst 9673 9665 8807 9842 9844
+ 1 9668
= 9669 9846
= 9667 1
* 51 8797
* 51 8800
+ 9849 9850
* 51 5804
* 51 8820
+ 9852 9853
= 9854 1
+ 8797 9850
+ 5804 9853
= 9857 8879
spec 56 8800 2141
refl 9856
law 9860
subst 9858 9850 8800 9859 9861
+ 1 9853
= 9854 9863
spec 56 8797 2141
refl 9851
law 9866
subst 9864 9849 8797 9865 9867
subst 9855 9856 9653 9862 9868
* 51 8879
+ 9852 55
= 9870 9871
spec 9452 8797 9453
spec 9872 8800 9873
subst 9848 9851 9653 9869 9874
refl 9666
law 9876
subst 9847 9664 9653 9875 9877
subst 9670 9671 9658 9845 9878
spec 8353 9653 8354
subst 9657 9666 9658 9879 9880
subst 9657 9658 8809 9663 9881
* 7807 8111
* 7878 8118
= 9884 8351
= 8118 1
* 1 5825
+ 64 9887
* 9888 127
+ 5808 6629
* 9890 435
= 9891 1
* 64 127
* 9887 127
+ 9893 9894
* 6629 435
+ 5873 9896
= 9897 1
+ 8797 9894
+ 5804 9896
= 9900 8879
= 9896 1
* 5825 127
* 1 9903
* 5827 435
* 5 9905
= 9906 59
= 9905 1
* 435 127
* 5 9909
* 17 9700
= 9911 70
spec 5819 127 5820
refl 9910
law 9914
subst 9912 9909 8798 9913 9915
spec 5830 127 5836
subst 9908 9910 8799 9916 9917
refl 9904
law 9919
subst 9907 9903 8799 9918 9920
* 6629 1
* 5 5828
= 9922 9923
spec 85 5825 9331
spec 9924 127 9925
subst 9902 9904 8800 9921 9926
refl 9899
law 9928
subst 9901 9894 8800 9927 9929
+ 1 9896
= 9897 9931
spec 9518 127 9519
refl 9895
law 9934
subst 9932 9893 8797 9933 9935
subst 9898 9899 9653 9930 9936
* 9890 1
+ 9516 9922
= 9938 9939
spec 9532 9887 9533
spec 9940 127 9941
subst 9892 9895 9653 9937 9942
= 8118 9326
= 8117 1
+ 1 9326
* 5 9946
* 17 9539
= 9948 1
* 5 9326
+ 59 9950
* 17 6653
+ 69 9952
= 9953 1
+ 64 9950
+ 5808 9952
= 9956 9550
= 9952 1
* 64 435
spec 9518 435 9519
= 5796 5818
refl 1539
law 9962
subst 9961 59 64 9564 9963
= 1 5796
spec 84 435 9569
subst 9965 1539 9950 9966 9963
subst 9958 1539 9959 9964 9967
subst 9958 9959 9887 9960 9968
refl 9955
law 9970
subst 9957 9950 9887 9969 9971
+ 1 9952
= 9953 9973
refl 9951
law 9975
subst 9974 59 64 9564 9976
subst 9954 9955 9888 9972 9977
* 112 8
+ 148 324
= 9979 9980
all 9981
spec 74 5 2141
spec 9982 1 9983
spec 72 9326 9984
subst 9949 9951 9888 9978 9985
= 8117 70
= 973 1
* 7924 1
= 9605 1
+ 55 9334
= 9608 1
+ 1 9334
= 9611 8
refl 9993
law 9995
subst 9994 9334 9326 9339 9996
+ 1 6661
= 9608 9998
spec 56 1 2141
refl 9991
law 10001
subst 9999 55 1 10000 10002
subst 9992 9993 9946 9997 10003
spec 8319 1 8320
subst 9990 9991 9946 10004 10005
= 973 64
refl 6966
law 10008
subst 10007 634 7924 7973 10009
subst 9988 9989 9946 10006 10010
refl 8110
law 10012
subst 9987 6966 9946 10011 10013
subst 9945 9947 9888 9986 10014
subst 9944 8110 9888 10015 8527
subst 9886 9889 9653 9943 10016
refl 9883
law 10018
subst 9885 8111 9653 10017 10019
* 1 8118
= 8119 10021
refl 8112
law 10023
subst 10022 844 7807 7915 10024
subst 9652 9883 9654 10020 10025
subst 9652 9654 8809 9882 10026
refl 8116
law 10028
subst 9651 8112 8809 10027 10029
subst 8124 9179 8818 9649 10030
subst 8124 8818 8813 9178 10031
subst 8814 8116 8813 10032 10029
* 5 8790
* 1 10034
+ 10035 9468
+ 9887 10036
+ 64 10037
+ 112 127
* 10038 10039
* 17 8821
* 5 10041
+ 10042 9471
+ 6629 10043
+ 5808 10044
+ 127 435
* 10045 10046
= 10047 1
+ 8786 8797
+ 10049 8848
+ 8832 5804
+ 10051 8853
= 10052 1
+ 10051 1
= 10054 8913
spec 9237 8797 9238
spec 10055 8848 10056
subst 10053 8858 8813 8911 10057
* 64 10039
* 10037 10039
+ 10059 10060
* 5808 10046
* 10044 10046
+ 10062 10063
= 10064 1
+ 10049 10060
+ 10051 10063
= 10067 10054
= 10063 1
+ 8789 8800
+ 10070 8925
+ 8834 8820
+ 10072 8930
= 10073 1
+ 10072 1
= 10075 8979
* 112 8825
* 17 10077
+ 10078 5
+ 10079 1
+ 10078 8
= 10080 10081
all 10082
spec 23 8789 2141
spec 10083 8800 10084
spec 10076 8925 10085
subst 10074 8942 8848 8977 10086
* 9887 10039
* 10036 10039
+ 10088 10089
* 6629 10046
* 10043 10046
+ 10091 10092
= 10093 1
+ 10070 10089
+ 10072 10092
= 10096 10075
= 10092 1
+ 8793 8803
+ 10099 8999
+ 8837 8824
+ 10101 9004
= 10102 1
+ 10101 1
= 10104 9047
* 435 9031
* 112 10106
* 17 10107
+ 10108 5
+ 10109 1
+ 10108 8
= 10110 10111
all 10112
spec 23 8793 2141
spec 10113 8803 10114
spec 10105 8999 10115
subst 10103 9023 8925 9045 10116
* 10035 10039
* 9468 10039
+ 10118 10119
* 10042 10046
* 9471 10046
+ 10121 10122
= 10123 1
+ 10099 10119
+ 10101 10122
= 10126 10104
= 10122 1
* 9468 127
+ 9476 10129
* 9471 435
+ 9479 10131
= 10132 1
+ 8795 10129
+ 8840 10131
= 10135 8877
= 10131 1
* 1 9794
* 6655 435
* 5 10139
= 10140 59
= 10139 1
subst 10142 9788 8805 9793 9795
refl 10138
law 10144
subst 10141 9794 8805 10143 10145
spec 9507 127 9508
subst 10137 10138 8806 10146 10147
refl 10134
law 10149
subst 10136 10129 8806 10148 10150
+ 1 10131
= 10132 10152
refl 10130
law 10154
subst 10153 9476 8795 9510 10155
subst 10133 10134 8999 10151 10156
* 9471 128
+ 9479 9505
= 10158 10159
* 112 761
* 17 10161
* 10162 8
* 10162 5
* 10162 1
+ 10164 10165
= 10163 10166
all 10167
spec 74 9468 2141
spec 10168 112 10169
spec 10160 127 10170
subst 10128 10130 8999 10157 10171
refl 10125
law 10173
subst 10127 10119 8999 10172 10174
+ 1 10122
= 10123 10176
= 10121 1
* 10035 112
* 10035 127
+ 10179 10180
* 10042 127
* 10042 435
+ 10182 10183
= 10184 1
+ 8793 10180
+ 8837 10183
= 10187 8875
= 10183 1
* 10034 127
* 1 10190
* 10041 435
* 5 10192
= 10193 59
= 10192 1
* 8790 127
* 5 10196
* 8821 435
* 17 10198
= 10199 70
= 10198 1
* 435 8804
* 583 8825
= 10203 1
* 8798 583
* 8790 1
* 435 5792
= 10206 10207
spec 9713 435 9714
spec 10208 583 10209
* 9909 583
* 9700 590
= 10212 6633
refl 10211
law 10214
subst 10213 9909 8798 9913 10215
= 1 10212
* 9700 1
* 583 9334
= 10218 10219
spec 5856 127 5857
spec 10220 583 10221
subst 10217 10211 10202 10222 10215
subst 10204 10211 10205 10216 10223
subst 10204 10205 8801 10210 10224
* 435 9289
* 583 9718
= 10227 5792
refl 10226
law 10229
subst 10228 9289 8804 9721 10230
* 8821 1
* 583 5791
= 10232 10233
spec 5856 583 5857
spec 10234 127 10235
subst 10201 10226 10202 10231 10236
subst 10201 10202 8801 10225 10237
refl 10197
law 10239
subst 10200 10196 8801 10238 10240
* 10041 1
* 17 10232
= 10242 10243
spec 5834 8790 5835
spec 10244 127 10245
subst 10195 10197 8802 10241 10246
refl 10191
law 10248
subst 10194 10190 8802 10247 10249
* 10042 1
* 5 10242
= 10251 10252
spec 85 10034 9331
spec 10253 127 10254
subst 10189 10191 8803 10250 10255
refl 10186
law 10257
subst 10188 10180 8803 10256 10258
+ 1 10183
= 10184 10260
= 10182 1
* 10034 112
* 1 10263
* 10041 127
* 5 10265
= 10266 59
= 10265 1
* 8790 112
* 5 10269
* 8821 127
* 17 10271
= 10272 70
= 10271 1
* 435 5815
* 583 9493
= 10276 5792
refl 10275
law 10278
subst 10277 5815 8175 9496 10279
spec 10234 112 10235
subst 10274 10275 9270 10280 10281
subst 10274 9270 8791 9304 10282
refl 10270
law 10284
subst 10273 10269 8791 10283 10285
spec 10244 112 10245
subst 10268 10270 8792 10286 10287
refl 10264
law 10289
subst 10267 10263 8792 10288 10290
spec 10253 112 10254
subst 10262 10264 8793 10291 10292
refl 10181
law 10294
subst 10261 10179 8793 10293 10295
subst 10185 10186 10099 10259 10296
* 10042 128
+ 10182 10251
= 10298 10299
* 112 9031
* 17 10301
* 10302 8
* 10302 5
* 10302 1
+ 10304 10305
= 10303 10306
all 10307
spec 74 10035 2141
spec 10308 112 10309
spec 10300 127 10310
subst 10178 10181 10099 10297 10311
refl 10120
law 10313
subst 10177 10118 10099 10312 10314
subst 10124 10125 10100 10175 10315
* 10043 1
+ 10251 9505
= 10317 10318
+ 10302 5
* 10320 1
+ 10305 59
= 10321 10322
all 10323
spec 80 10035 2141
spec 10324 9468 10325
spec 10319 10039 10326
subst 10098 10120 10100 10316 10327
subst 10098 10100 8925 10117 10328
refl 10095
law 10330
subst 10097 10089 8925 10329 10331
+ 1 10092
= 10093 10333
= 10091 1
* 9887 112
+ 10336 9894
* 6629 127
+ 10338 9896
= 10339 1
+ 8789 9894
+ 8834 9896
= 10342 8868
refl 10341
law 10344
subst 10343 9894 8800 9927 10345
= 10339 9931
= 10338 1
* 1 9371
* 5827 127
* 5 10350
= 10351 59
= 10350 1
subst 10353 9365 8788 9370 9372
refl 10349
law 10355
subst 10352 9371 8788 10354 10356
spec 9924 112 9925
subst 10348 10349 8789 10357 10358
refl 10337
law 10360
subst 10347 10336 8789 10359 10361
subst 10340 10341 10070 10346 10362
* 6629 128
+ 10338 9922
= 10364 10365
* 17 8244
* 10367 8
* 10367 5
* 10367 1
+ 10369 10370
= 10368 10371
all 10372
spec 74 9887 2141
spec 10373 112 10374
spec 10366 127 10375
subst 10335 10337 10070 10363 10376
refl 10090
law 10378
subst 10334 10088 10070 10377 10379
subst 10094 10095 10071 10332 10380
* 10044 1
+ 9922 10317
= 10382 10383
+ 10367 5
* 10385 1
+ 10370 59
= 10386 10387
all 10388
spec 80 9887 2141
spec 10389 10036 10390
spec 10384 10039 10391
subst 10069 10090 10071 10381 10392
subst 10069 10071 8848 10087 10393
refl 10066
law 10395
subst 10068 10060 8848 10394 10396
+ 1 10063
= 10064 10398
= 10062 1
+ 9475 9893
+ 9478 5873
= 10402 1
+ 8786 9893
+ 8832 5873
= 10405 8861
refl 10404
law 10407
subst 10406 9893 8797 9933 10408
+ 1 5873
= 10402 10410
refl 10401
law 10412
subst 10411 9475 8786 9520 10413
subst 10403 10404 10049 10409 10414
* 5808 128
+ 9478 9516
= 10416 10417
* 5810 8
* 5810 5
+ 10420 5874
= 10419 10421
all 10422
spec 74 64 2141
spec 10423 112 10424
spec 10418 127 10425
subst 10400 10401 10049 10415 10426
refl 10061
law 10428
subst 10399 10059 10049 10427 10429
subst 10065 10066 10050 10397 10430
* 10045 1
+ 9516 10382
= 10432 10433
spec 9532 10037 9533
spec 10434 10039 10435
subst 10048 10061 10050 10431 10436
subst 10048 10050 8813 10058 10437
* 10038 892
* 10045 1686
= 10440 10432
+ 1 435
= 2149 10442
spec 15 127 2141
spec 10443 112 10444
refl 10439
law 10446
subst 10441 892 10039 10445 10447
* 1 1686
= 8108 10449
= 8107 1
* 9539 9946
* 9541 9539
= 10453 1
+ 9888 10036
+ 9890 1
+ 6629 1
+ 5808 10457
= 10456 10458
+ 9528 1
+ 5810 8
= 10460 10461
all 10462
spec 23 64 2141
spec 10463 9887 10464
spec 10459 10036 10465
* 6653 9946
+ 9947 10467
* 6655 9539
+ 9948 10469
= 10470 1
+ 9888 10467
+ 9890 10469
= 10473 10456
= 10469 1
+ 9468 10035
+ 9471 1
+ 1 9471
= 10477 10478
spec 15 9468 2141
spec 10479 10035 10480
* 6653 9326
+ 9328 10482
* 6655 6653
+ 9545 10484
= 10485 1
+ 9468 10482
+ 9471 10484
= 10488 10477
= 10484 1
* 5 9742
* 5 8821
* 17 10492
= 10493 1
* 64 8790
spec 9518 8790 9519
* 59 8790
* 69 8821
* 1 8821
= 10498 10499
refl 10497
law 10501
subst 10500 59 64 9564 10502
= 1 10498
spec 84 8790 9569
subst 10504 10497 10491 10505 10502
subst 10494 10497 10495 10503 10506
subst 10494 10495 10035 10496 10507
* 583 9326
* 5 10509
* 590 6653
* 17 10511
= 10512 70
= 10511 1
* 1 9700
* 5 9702
= 10516 59
refl 10515
law 10518
subst 10517 9700 8790 9705 10519
* 5818 435
spec 9759 435 9760
* 5792 435
* 5852 583
= 10524 5818
refl 10523
law 10526
subst 10525 5792 5818 9576 10527
= 1 10524
spec 5855 435 9770
subst 10529 10523 10509 10530 10527
subst 10514 10523 10521 10528 10531
subst 10514 10521 10515 10522 10532
subst 10514 10515 9742 10520 10533
refl 10510
law 10535
subst 10513 10509 9742 10534 10536
spec 6658 9326 6659
subst 10490 10510 10491 10537 10538
subst 10490 10491 10035 10508 10539
refl 10487
law 10541
subst 10489 10482 10035 10540 10542
+ 1 10484
= 10485 10544
refl 10483
law 10546
subst 10545 9328 9468 9582 10547
subst 10486 10487 10476 10543 10548
* 6655 8
+ 9545 6656
= 10550 10551
* 10161 8
* 10161 5
* 10161 1
+ 10554 10555
= 10553 10556
all 10557
spec 74 6653 2141
spec 10558 1 10559
spec 10552 9326 10560
subst 10475 10483 10476 10549 10561
subst 10475 10476 10036 10481 10562
refl 10472
law 10564
subst 10474 10467 10036 10563 10565
+ 1 10469
= 10470 10567
refl 10468
law 10569
subst 10568 9947 9888 9986 10570
subst 10471 10472 10455 10566 10571
spec 9594 9946 9600
subst 10454 10468 10455 10572 10573
subst 10454 10455 10038 10466 10574
* 9539 6966
* 9541 973
= 10577 9592
refl 10576
law 10579
subst 10578 6966 9946 10011 10580
* 1 973
= 8107 10582
refl 6967
law 10584
subst 10583 973 9539 9630 10585
subst 10451 10576 10452 10581 10586
subst 10451 10452 10038 10575 10587
refl 6968
law 10589
subst 10450 6967 10038 10588 10590
subst 8109 10439 10040 10448 10591
subst 8109 10040 8813 10438 10592
subst 8109 8813 8116 10033 10593
subst 8109 8116 6969 8784 10594
mp 6970 8106 10595
mp 6965 2141 10596
intro 10597
gen 10598
mp 5711 5712 10599
intro 10600
dne 10601
mp 6933 2141 10602
intro 10603
gen 10604
mp 5711 5712 10605
intro 10606
dne 10607
mp 6899 2141 10608
intro 10609
gen 10610
mp 5711 5712 10611
intro 10612
dne 10613
intro 10614
intro 10615
intro 10616
gen 10617
gen 10618
gen 10619
gen 10620
gen 10621
mp 1724 6874 10622
intro 10623
mp 1211 2141 2141
intro 10625
intro 10626
mp 1213 2141 10627
intro 10628
dne 10629
spec 1106 112 2141
mp 1034 10631 2141
intro 10632
mp 1108 10630 10633
= 5800 112
= 5801 127
* 2917 590
= 10637 435
* 9909 761
= 10639 583
* 9700 794
= 10641 1
= 1 590
= 2377 1122
imp 10644 89
all 10645
imp 10646 89
+ 1127 794
= 17 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 89
imp 1118 10656
imp 10657 89
imp 10658 89
imp 247 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
= 2491 2292
imp 10668 89
all 10669
imp 10670 89
+ 2297 894
= 17 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
imp 10671 10677
imp 10678 89
imp 10679 89
imp 2289 10680
imp 10681 89
imp 10682 89
imp 247 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
= 736 2292
imp 10692 89
all 10693
imp 10694 89
+ 2297 112
= 17 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10703 89
imp 2289 10704
imp 10705 89
imp 10706 89
imp 247 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
= 590 1
imp 10715 10716
imp 10691 10717
= 736 2400
imp 10719 89
all 10720
imp 10721 89
+ 2405 112
= 17 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 10722 10728
imp 10729 89
imp 10730 89
imp 2397 10731
imp 10732 89
imp 10733 89
imp 247 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 104
imp 2563 10743
all 10744
spec 1441 894 2141
spec 10745 583 10746
spec 10718 17 10747
mp 10667 10748 2141
mp 1147 10749 2141
refl 583
law 10751
subst 10643 583 17 10750 10752
* 9326 794
= 10754 112
= 1 583
= 2269 1159
imp 10757 89
all 10758
imp 10759 89
+ 1164 761
= 17 10761
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 10760 10766
imp 10767 89
imp 10768 89
imp 1155 10769
imp 10770 89
imp 10771 89
imp 247 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
= 736 1122
imp 10781 89
all 10782
imp 10783 89
+ 1127 112
= 17 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10784 10790
imp 10791 89
imp 10792 89
imp 1118 10793
imp 10794 89
imp 10795 89
imp 247 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
= 583 1
imp 10804 10805
imp 10667 10806
imp 10715 104
imp 2449 10808
all 10809
spec 1441 794 2141
spec 10810 435 10811
spec 10807 5 10812
mp 10780 10813 2141
mp 1184 10814 2141
refl 435
law 10816
subst 10756 435 5 10815 10817
* 70 794
= 10819 112
= 1 435
= 1097 1513
imp 10822 89
all 10823
imp 10824 89
+ 1518 590
= 17 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 10825 10831
imp 10832 89
imp 10833 89
imp 1510 10834
imp 10835 89
imp 10836 89
imp 247 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
= 2269 1478
imp 10846 89
all 10847
imp 10848 89
+ 1483 761
= 17 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10849 10855
imp 10856 89
imp 10857 89
imp 1475 10858
imp 10859 89
imp 10860 89
imp 247 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 8010 2916
imp 10869 10870
= 736 1159
imp 10872 89
all 10873
imp 10874 89
+ 1164 112
= 17 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10875 10881
imp 10882 89
imp 10883 89
imp 1155 10884
imp 10885 89
imp 10886 89
imp 247 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 104
imp 1184 10896
all 10897
spec 1441 590 2141
spec 10898 127 10899
spec 10871 1 10900
mp 10845 10901 2141
imp 582 286
all 10903
all 10904
* 369 5
s 10906
= 633 10907
imp 10908 89
all 10909
imp 10910 89
* 1 10907
+ 10912 127
= 17 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10911 10918
imp 10919 89
imp 10920 89
imp 10905 10921
imp 10922 89
imp 10923 89
imp 247 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
+ 794 590
= 1109 10933
+ 1 127
+ 1 761
= 10935 10936
= 127 761
imp 10937 10938
= 10442 13
= 435 5
imp 10940 10941
all 10942
spec 46 112 2141
spec 10943 590 10944
spec 10939 794 10945
+ 894 127
= 10947 1
+ 894 761
= 1 10949
refl 10933
law 10951
subst 10950 10933 894 2141 10952
subst 10948 894 10933 10953 2141
mp 10934 10946 10954
subst 10932 112 590 10955 2141
mp 2994 10902 10956
refl 127
law 10958
subst 10821 127 1 10957 10959
subst 10820 1 127 10960 2141
subst 10755 5 435 10818 10961
subst 10642 17 583 10753 10962
intro 10963
mp 1186 2141 2141
intro 10965
intro 10966
mp 1188 2141 10967
intro 10968
dne 10969
mp 1186 10964 10970
intro 10971
mp 999 2141 2141
intro 10973
intro 10974
mp 1188 2141 10975
intro 10976
dne 10977
mp 999 10972 10978
intro 10979
mp 1189 2141 2141
intro 10981
intro 10982
mp 1191 2141 10983
intro 10984
dne 10985
mp 1189 10980 10986
intro 10987
mp 1184 2141 2141
intro 10989
intro 10990
mp 1191 2141 10991
intro 10992
dne 10993
mp 1184 10988 10994
intro 10995
mp 1192 2141 2141
intro 10997
intro 10998
mp 1194 2141 10999
intro 11000
dne 11001
mp 1192 10996 11002
intro 11003
mp 1147 2141 2141
intro 11005
intro 11006
mp 1194 2141 11007
intro 11008
dne 11009
mp 1147 11004 11010
intro 11011
mp 1195 2141 2141
intro 11013
intro 11014
mp 1197 2141 11015
intro 11016
dne 11017
mp 1195 11012 11018
intro 11019
mp 1110 2141 2141
intro 11021
intro 11022
mp 1197 2141 11023
intro 11024
dne 11025
mp 1110 11020 11026
intro 11027
mp 1198 11028 2141
mp 10640 2141 11029
intro 11030
gen 11031
mp 1200 2141 11032
intro 11033
dne 11034
mp 10638 2141 11035
intro 11036
gen 11037
mp 1203 2141 11038
intro 11039
dne 11040
mp 10636 2141 11041
intro 11042
gen 11043
mp 1206 2141 11044
intro 11045
dne 11046
mp 10635 2141 11047
intro 11048
gen 11049
mp 1209 10634 11050
intro 11051
dne 11052
intro 11053
intro 11054
intro 11055
intro 11056
intro 11057
gen 11058
gen 11059
gen 11060
gen 11061
gen 11062
gen 11063
gen 11064
mp 1454 10624 11065
intro 11066
= 633 6783
imp 11068 89
all 11069
imp 11070 89
+ 6788 127
= 17 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
imp 11079 89
imp 6781 11080
imp 11081 89
imp 11082 89
imp 247 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 6808 104
imp 11091 11092
all 11093
all 11094
imp 1441 11095
all 11096
imp 1341 104
imp 1282 11098
all 11099
all 11100
ind 1441
spec 1343 5 2141
mp 1282 11103 2141
subst 2968 51 1 6769 11104
intro 11105
intro 11106
gen 11107
gen 11108
mp 11101 11102 11109
= 17 374
imp 11111 89
imp 999 11112
imp 11113 89
imp 11114 89
all 11115
= 169 903
imp 11117 89
all 11118
imp 11119 89
imp 11120 286
all 11121
all 11122
* 3632 5
s 11124
= 736 11125
imp 11126 89
all 11127
imp 11128 89
* 1 11125
+ 11130 112
= 17 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11129 11136
imp 11137 89
imp 11138 89
imp 11123 11139
imp 11140 89
imp 11141 89
imp 247 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
= 5 642
imp 11151 89
imp 5761 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11150 11157
spec 1412 17 2141
spec 11158 5 11159
mp 11091 11160 2141
= 17 642
imp 11162 89
imp 5761 11163
imp 11164 89
imp 11165 89
all 11166
= 633 11125
imp 11168 89
all 11169
imp 11170 89
+ 11130 127
= 17 11172
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
imp 11171 11177
imp 11178 89
imp 11179 89
imp 11123 11180
imp 11181 89
imp 11182 89
imp 247 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
= 169 1043
imp 11192 89
all 11193
imp 11194 89
imp 11195 286
all 11196
all 11197
* 4007 5
s 11199
= 736 11200
imp 11201 89
all 11202
imp 11203 89
* 1 11200
+ 11205 112
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11204 11211
imp 11212 89
imp 11213 89
imp 11198 11214
imp 11215 89
imp 11216 89
imp 247 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
= 5 6966
imp 11226 89
imp 5709 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11225 11232
spec 1412 112 2141
spec 11233 5 11234
mp 11191 11235 2141
= 8126 1
mp 11162 2141 2141
intro 11238
intro 11239
mp 11164 2141 11240
intro 11241
dne 11242
subst 2268 17 642 11243 2843
= 8126 6966
imp 5709 2968
imp 930 11246
imp 2967 104
imp 1820 11248
all 11249
spec 11250 5 2141
spec 11247 1 11251
= 112 639
imp 11253 89
imp 965 11254
mp 965 2141 2141
intro 11256
intro 11257
mp 11255 2141 11258
intro 11259
dne 11260
mp 965 11252 11261
mp 5761 2141 2141
intro 11263
intro 11264
mp 11164 2141 11265
intro 11266
dne 11267
mp 5761 11262 11268
refl 639
law 11270
subst 11245 5 1 11269 11271
subst 11237 642 17 11244 11272
mp 11253 2141 2141
intro 11274
intro 11275
mp 11255 2141 11276
intro 11277
dne 11278
subst 2267 639 17 11273 11279
mp 2266 2141 11280
intro 11281
gen 11282
mp 11167 11236 11283
intro 11284
dne 11285
mp 37 2141 11286
intro 11287
gen 11288
mp 11116 11161 11289
intro 11290
dne 11291
intro 11292
intro 11293
gen 11294
gen 11295
intro 11296
gen 11297
mp 11097 11110 11298
mp 1442 11067 11299
intro 11300
imp 11116 89
= 112 642
imp 11303 89
imp 5761 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
s 8126
= 7 11310
imp 11311 89
all 11312
imp 11313 89
* 1 11310
+ 11315 5
= 112 11316
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11314 11321
imp 11322 89
imp 11323 89
all 11324
= 435 259
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 257 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
all 11335
spec 406 5 2141
spec 11336 1 11337
spec 404 112 11338
= 127 6966
imp 11340 89
imp 5709 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
spec 11344 1 2141
= 127 240
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 238 11352
imp 11353 89
= 583 259
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 257 11359
imp 11360 89
= 583 278
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 276 11366
imp 11367 89
imp 11361 11368
imp 969 11369
all 11370
all 11371
= 169 974
imp 11373 89
all 11374
imp 11375 89
+ 979 17
= 127 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
imp 11372 11385
imp 11386 89
imp 11387 89
imp 11354 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
spec 5759 17 2141
s 8151
= 232 11395
imp 11396 89
all 11397
imp 11398 89
* 1 11395
+ 11400 51
= 112 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11399 11406
imp 11407 89
* 270 127
s 11409
= 269 11410
imp 11411 89
all 11412
imp 11413 89
* 1 11410
+ 11415 267
= 435 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11414 11421
imp 11422 89
imp 818 11423
imp 1372 11424
all 11425
all 11426
imp 11427 11324
imp 11428 89
imp 11429 89
imp 11408 11430
imp 11431 89
spec 11391 5 2141
mp 11408 2141 2141
= 7 455
imp 11435 89
all 11436
imp 11437 89
* 1 455
+ 11439 5
= 583 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
+ 10907 1
* 3223 435
s 11449
= 11448 11450
imp 11451 89
all 11452
imp 11453 89
* 1 11450
+ 11455 10906
= 583 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
imp 11447 11463
imp 4153 11464
* 270 583
s 11466
= 269 11467
imp 11468 89
all 11469
imp 11470 89
* 1 11467
+ 11472 267
= 590 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11471 11478
imp 11479 89
imp 599 11480
imp 11195 11481
all 11482
spec 11483 5 2141
spec 11465 1 11484
= 2275 938
imp 11486 89
all 11487
imp 11488 89
= 2383 5
imp 11490 89
all 11491
imp 11492 89
= 736 5
imp 11494 89
all 11495
imp 11496 89
imp 11493 11497
imp 4120 11498
imp 108 4366
imp 3465 11500
all 11501
spec 125 6 2141
spec 11502 583 11503
spec 11499 844 11504
mp 1372 11505 2141
spec 102 583 2141
mp 11489 11506 11507
mp 6778 11485 11508
mp 818 11509 2141
intro 11510
intro 11511
gen 11512
gen 11513
mp 11427 2141 11514
mp 11323 11515 2141
intro 11516
mp 11429 11434 11517
intro 11518
mp 11432 11433 11519
intro 11520
mp 11393 11394 11521
intro 11522
mp 5761 2141 11523
+ 1377 1
* 1643 17
s 11526
= 11525 11527
imp 11528 89
all 11529
imp 11530 89
* 1 11527
+ 11532 1376
= 112 11533
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
imp 11531 11538
imp 11539 89
= 633 11527
imp 11541 89
all 11542
imp 11543 89
+ 11532 127
= 112 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11544 11550
imp 11551 89
* 3632 112
s 11553
= 902 11554
imp 11555 89
all 11556
imp 11557 89
* 1 11554
+ 11559 435
= 127 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11558 11565
imp 11566 89
= 7 11554
imp 11568 89
all 11569
imp 11570 89
+ 11559 5
= 127 11572
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11571 11577
imp 11578 89
imp 11579 2267
imp 11567 11580
* 4007 127
s 11582
= 169 11583
imp 11584 89
all 11585
imp 11586 89
* 1 11583
+ 11588 17
= 435 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11587 11594
imp 11595 89
= 7 11583
imp 11597 89
all 11598
imp 11599 89
+ 11588 5
= 435 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11600 11606
imp 11607 89
imp 11608 104
imp 11596 11609
all 11610
= 169 455
imp 11612 89
all 11613
imp 11614 89
+ 11439 17
= 583 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11615 11621
imp 11622 89
imp 11447 104
imp 11623 11624
all 11625
all 11626
= 590 533
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 531 11632
imp 11633 89
= 590 688
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
imp 687 11639
imp 11640 89
imp 11641 104
imp 11634 11642
all 11643
all 11644
all 11645
spec 701 17 2141
spec 11646 5 11647
spec 11627 632 11648
spec 11611 112 11649
spec 11581 642 11650
mp 11552 11651 2141
= 902 634
imp 11653 89
all 11654
imp 11655 89
= 2143 844
imp 11657 89
all 11658
imp 11659 89
s 8129
= 7 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 5
= 127 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
+ 974 1
= 11675 11554
imp 11676 89
all 11677
imp 11678 89
+ 11559 973
= 127 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11679 11685
imp 11686 89
imp 11674 11687
imp 11660 11688
imp 6778 11424
all 11690
spec 11691 127 2141
spec 11689 1 11692
spec 92 632 2141
mp 11656 11693 11694
mp 11323 11695 2141
mp 11540 11652 11696
mp 11303 11524 11697
intro 11698
mp 11306 11347 11699
intro 11700
mp 11346 2141 11701
intro 11702
gen 11703
mp 11325 11339 11704
intro 11705
dne 11706
intro 11707
mp 1356 2141 2141
intro 11709
intro 11710
mp 1358 2141 11711
intro 11712
dne 11713
mp 1356 11708 11714
intro 11715
mp 851 2141 2141
intro 11717
intro 11718
mp 1358 2141 11719
intro 11720
dne 11721
mp 851 11716 11722
intro 11723
mp 1359 2141 2141
intro 11725
intro 11726
mp 1361 2141 11727
intro 11728
dne 11729
mp 1359 11724 11730
intro 11731
mp 247 2141 2141
intro 11733
intro 11734
mp 1361 2141 11735
intro 11736
dne 11737
mp 247 11732 11738
intro 11739
mp 1362 11740 2141
mp 11309 2141 11741
intro 11742
gen 11743
mp 1364 2141 11744
intro 11745
dne 11746
mp 11302 2141 11747
intro 11748
gen 11749
mp 1367 2141 11750
intro 11751
dne 11752
intro 11753
gen 11754
gen 11755
mp 1413 11301 11756
intro 11757
= 5 51
= 17 51
= 633 11395
imp 11761 89
all 11762
imp 11763 89
+ 11400 127
= 112 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11764 11770
imp 11771 89
= 7 11395
imp 11773 89
all 11774
imp 11775 89
+ 11400 5
= 112 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
imp 11784 4361
imp 11772 11785
s 8154
= 169 11787
imp 11788 89
all 11789
imp 11790 89
* 1 11787
+ 11792 17
= 127 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11791 11798
imp 11799 89
= 7 11787
imp 11801 89
all 11802
imp 11803 89
+ 11792 5
= 127 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 11804 11810
imp 11811 89
imp 11812 104
imp 11800 11813
all 11814
= 583 533
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
imp 531 11820
imp 11821 89
= 583 688
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 687 11827
imp 11828 89
imp 11829 104
imp 11822 11830
all 11831
all 11832
all 11833
spec 701 5 2141
spec 11834 1 11835
spec 699 0 11836
spec 11815 17 11837
spec 11786 51 11838
mp 1329 11839 2141
mp 247 11840 2141
intro 11841
mp 1329 2141 2141
intro 11843
intro 11844
mp 1331 2141 11845
intro 11846
dne 11847
mp 1329 11842 11848
intro 11849
mp 289 2141 2141
intro 11851
intro 11852
mp 1331 2141 11853
intro 11854
dne 11855
mp 289 11850 11856
intro 11857
mp 1332 2141 2141
intro 11859
intro 11860
mp 1334 2141 11861
intro 11862
dne 11863
mp 1332 11858 11864
intro 11865
mp 1334 2141 11735
intro 11867
dne 11868
mp 247 11866 11869
intro 11870
mp 1335 11871 2141
mp 11760 2141 11872
intro 11873
gen 11874
mp 1337 2141 11875
intro 11876
dne 11877
mp 11759 2141 11878
intro 11879
gen 11880
mp 1340 2141 11881
intro 11882
dne 11883
intro 11884
gen 11885
mp 1344 11758 11886
intro 11887
imp 204 89
spec 630 1 2141
spec 629 5 11890
mp 11889 11891 2141
mp 186 2141 11892
intro 11893
dne 11894
intro 11895
gen 11896
gen 11897
mp 1317 11888 11898
intro 11899
imp 251 1231
= 2 17
imp 11902 89
all 11903
imp 11904 89
= 1233 435
imp 930 1291
imp 11907 89
imp 11908 89
imp 11906 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11905 11923
imp 11924 89
imp 11901 11925
imp 11926 89
* 55 51
= 11928 1
+ 0 5
= 11930 5
+ 0 17
= 11932 17
= 11928 5
= 736 0
imp 11935 89
all 11936
imp 11937 89
imp 11938 1231
= 2 112
imp 11940 89
all 11941
imp 11942 89
= 1233 583
imp 1070 1291
imp 11945 89
imp 11946 89
imp 11944 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11943 11961
imp 11962 89
imp 11939 11963
imp 11964 89
imp 11934 11965
imp 1402 11966
imp 301 11967
imp 1437 11968
imp 11933 11969
= 1233 112
= 633 0
imp 11972 89
all 11973
imp 11974 89
imp 11975 1231
= 2 127
imp 11977 89
all 11978
imp 11979 89
= 1233 590
imp 1796 1291
imp 11982 89
imp 11983 89
imp 11981 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11980 11998
imp 11999 89
imp 11976 12000
imp 12001 89
imp 1284 12002
imp 999 12003
imp 1282 12004
imp 5462 12005
imp 11971 12006
all 12007
+ 0 127
= 12009 127
= 902 0
imp 12011 89
all 12012
imp 12013 89
imp 12014 1231
= 2 435
imp 12016 89
all 12017
imp 12018 89
= 1233 761
imp 1503 1291
imp 12021 89
imp 12022 89
imp 12020 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
imp 12019 12037
imp 12038 89
imp 12015 12039
imp 12040 89
imp 1284 12041
imp 5761 12042
imp 1282 12043
imp 1258 12044
imp 12010 12045
all 12046
all 12047
= 2143 0
imp 12049 89
all 12050
imp 12051 89
imp 12052 1231
= 2 583
imp 12054 89
all 12055
imp 12056 89
= 1233 794
imp 2179 1291
imp 12059 89
imp 12060 89
imp 12058 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12057 12075
imp 12076 89
imp 12053 12077
imp 12078 89
imp 1284 12079
imp 999 12080
imp 1282 12081
imp 930 12082
imp 11906 12083
all 12084
all 12085
all 12086
= 1097 0
imp 12088 89
all 12089
imp 12090 89
imp 12091 1102
= 2 590
imp 12093 89
all 12094
imp 12095 89
= 1233 894
imp 1282 1190
imp 12098 89
imp 12099 89
imp 1147 12100
imp 12101 89
imp 12102 89
imp 12097 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12096 12117
imp 12118 89
imp 12092 12119
imp 12120 89
imp 1096 12121
imp 999 12122
imp 1282 12123
imp 1070 12124
imp 11944 12125
all 12126
all 12127
all 12128
all 12129
spec 5653 0 5654
spec 12130 51 12131
spec 12087 5 12132
spec 12048 1 12133
spec 12008 51 12134
spec 11970 1 12135
spec 3 5 2141
mp 11931 12136 12137
mp 843 12138 2141
mp 301 12139 2141
mp 843 12140 2141
* 233 51
= 12142 1
= 12142 52
refl 11928
law 12145
subst 12144 55 1 10000 12146
subst 12143 52 1 5670 12147
mp 11929 12141 12148
mp 11927 2141 12149
intro 12150
gen 12151
mp 887 5390 12152
intro 12153
dne 12154
gen 12155
mp 1313 11900 12156
intro 12157
spec 181 583 2141
= 2275 5
imp 12160 89
all 12161
imp 12162 89
= 2269 5
imp 12164 89
all 12165
imp 12166 89
imp 12163 12167
imp 2273 12168
= 2377 17
imp 12170 89
all 12171
imp 12172 89
= 2377 5
imp 12174 89
all 12175
imp 12176 89
imp 108 12177
imp 12173 12178
all 12179
spec 125 844 2141
spec 12180 435 12181
spec 12169 583 12182
mp 1101 12183 2141
mp 1108 12184 10633
mp 5573 12159 12185
intro 12186
dne 12187
intro 12188
mp 1103 2141 12189
+ 761 583
= 12191 794
imp 2967 4467
imp 12193 89
imp 12194 89
imp 2203 12195
imp 12196 89
imp 12197 89
imp 2179 12198
imp 12199 89
imp 12200 89
imp 12192 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
spec 1208 112 2141
+ 590 435
= 12214 761
= 1097 1478
imp 12216 89
all 12217
imp 12218 89
+ 1483 590
= 17 12220
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 12219 12225
imp 12226 89
imp 12227 89
imp 1475 12228
imp 12229 89
imp 12230 89
imp 247 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 8408 89
imp 5709 12240
imp 12241 89
imp 12242 89
imp 1538 12243
imp 12244 89
imp 12245 89
imp 12239 12246
imp 12247 89
imp 12248 89
imp 12215 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
spec 12210 17 2141
= 3881 590
= 2143 1513
imp 12260 89
all 12261
imp 12262 89
+ 1518 583
= 17 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12263 12269
imp 12270 89
imp 12271 89
imp 1510 12272
imp 12273 89
imp 12274 89
imp 247 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 8400 89
imp 5761 12284
imp 12285 89
imp 12286 89
imp 1070 12287
imp 12288 89
imp 12289 89
imp 12283 12290
imp 12291 89
imp 12292 89
imp 12259 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
spec 12255 5 2141
spec 12296 1 2141
mp 1034 2141 2141
mp 1070 2141 2141
mp 1096 10973 2141
intro 12303
mp 1617 3192 12304
intro 12305
mp 1734 12302 12306
intro 12307
mp 1737 12301 12308
intro 12309
mp 1740 12300 12310
intro 12311
mp 12298 12299 12312
intro 12313
mp 12257 12258 12314
intro 12315
mp 12212 12213 12316
intro 12317
intro 12318
mp 1211 12190 12319
intro 12320
intro 12321
intro 12322
intro 12323
intro 12324
intro 12325
gen 12326
gen 12327
gen 12328
gen 12329
gen 12330
gen 12331
gen 12332
mp 1226 12158 12333
intro 12334
intro 3381
mp 891 2141 12336
spec 181 5 2141
imp 108 11497
imp 1731 12339
spec 11502 1 11503
spec 12340 5 12341
mp 186 12342 2141
mp 204 12343 2141
mp 5394 12338 12344
intro 12345
dne 12346
intro 12347
mp 1026 12337 12348
intro 12349
intro 12350
gen 12351
gen 12352
mp 1032 12335 12353
intro 12354
imp 1368 89
all 12356
imp 12357 89
imp 888 12358
all 12359
imp 1341 89
all 12361
imp 12362 89
ind 888
spec 12361 51 2141
mp 301 12365 2141
intro 12366
mp 12363 12364 12367
imp 6808 89
all 12369
imp 12370 89
spec 12369 58 2141
* 634 112
s 12373
+ 12374 1
= 12375 6783
imp 12376 89
all 12377
imp 12378 89
+ 6788 12373
= 17 12380
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
imp 12379 12385
imp 12386 89
imp 12387 89
imp 6781 12388
imp 12389 89
imp 12390 89
imp 247 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 1402 12399
spec 884 5 2141
spec 12400 1 12401
mp 843 12402 2141
mp 882 12372 12403
intro 12404
mp 12371 2141 12405
intro 12406
gen 12407
mp 887 2141 12408
intro 12409
dne 12410
intro 12411
gen 12412
mp 12360 12368 12413
mp 889 12355 12414
intro 12415
* 634 127
s 12417
+ 12418 1
= 12419 6783
imp 12420 89
all 12421
imp 12422 89
+ 6788 12417
= 17 12424
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
imp 12423 12429
imp 12430 89
imp 12431 89
imp 6781 12432
imp 12433 89
imp 12434 89
imp 247 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
* 844 435
s 12444
+ 12445 1
= 12446 11125
imp 12447 89
all 12448
imp 12449 89
+ 11130 12444
= 17 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12450 12456
imp 12457 89
imp 12458 89
imp 11123 12459
imp 12460 89
imp 12461 89
imp 247 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
all 12468
imp 12469 89
= 7 452
imp 12471 89
all 12472
imp 12473 89
* 1 452
+ 12475 5
= 583 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12474 12481
imp 12482 89
imp 12483 266
imp 11120 12484
all 12485
all 12486
imp 12487 89
imp 12458 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 599 266
imp 11195 12496
all 12497
all 12498
imp 12499 89
imp 11213 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
* 369 17
= 794 763
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 760 12514
imp 12515 89
imp 12516 266
imp 754 12517
all 12518
all 12519
imp 12520 89
imp 750 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
all 12529
all 12530
spec 786 5 2141
spec 12531 1 12532
spec 784 369 12533
spec 12508 12509 12534
* 938 583
s 12536
+ 12537 1
= 12538 11200
imp 12539 89
all 12540
imp 12541 89
+ 11205 12536
= 17 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 12542 12548
imp 12549 89
imp 12550 89
imp 11198 12551
imp 12552 89
imp 12553 89
imp 247 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
* 903 590
s 12563
+ 12564 1
= 12565 4263
imp 12566 89
all 12567
imp 12568 89
+ 4268 12563
= 17 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 12569 12575
imp 12576 89
imp 12577 89
imp 4261 12578
imp 12579 89
imp 12580 89
imp 247 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
= 112 240
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 238 12594
imp 12595 89
= 435 278
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 276 12601
imp 12602 89
imp 11332 12603
imp 11195 12604
all 12605
all 12606
= 112 12543
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12542 12612
imp 12613 89
imp 12614 89
imp 12607 12615
imp 12616 89
imp 12617 89
imp 12596 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
spec 12587 5 2141
spec 12621 1 2141
= 232 11787
imp 12626 89
all 12627
imp 12628 89
+ 11792 51
= 127 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
= 302 844
imp 12638 89
all 12639
imp 12640 89
= 302 938
imp 12642 89
all 12643
imp 12644 89
* 51 127
s 12646
= 7 12647
imp 12648 89
all 12649
imp 12650 89
* 1 12647
+ 12652 5
= 435 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12651 12658
imp 12659 89
imp 12660 11784
imp 12645 12661
spec 12486 0 2141
spec 12662 51 12663
spec 306 435 2141
mp 12641 12664 12665
mp 12637 12666 2141
mp 247 2141 12667
= 5 590
imp 12669 89
* 270 435
s 12671
= 269 12672
imp 12673 89
all 12674
imp 12675 89
* 1 12672
+ 12677 267
= 583 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
= 4244 903
imp 12686 89
all 12687
imp 12688 89
= 3224 1043
imp 12690 89
all 12691
imp 12692 89
* 3223 583
s 12694
= 7 12695
imp 12696 89
all 12697
imp 12698 89
* 1 12695
+ 12700 5
= 590 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 12699 12706
imp 12707 89
* 3223 127
s 12709
= 7 12710
imp 12711 89
all 12712
imp 12713 89
* 1 12710
+ 12715 5
= 435 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12714 12721
imp 12722 89
imp 12708 12723
imp 12693 12724
imp 770 12483
imp 4258 12726
all 12727
spec 12728 6 2141
spec 12725 58 12729
= 3224 6
imp 12731 89
all 12732
imp 12733 89
imp 11497 12734
spec 175 6 2141
spec 12735 590 12736
mp 969 12737 2141
mp 12689 12730 12738
= 736 794
imp 12740 89
all 12741
imp 12742 89
* 369 583
s 12744
= 7 12745
imp 12746 89
all 12747
imp 12748 89
* 1 12745
+ 12750 5
= 590 12751
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
imp 12749 12756
imp 12757 89
= 11448 12695
imp 12759 89
all 12760
imp 12761 89
+ 12700 10906
= 590 12763
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12762 12768
imp 12769 89
imp 12758 12770
imp 12743 12771
* 270 590
s 12773
= 269 12774
imp 12775 89
all 12776
imp 12777 89
* 1 12774
+ 12779 267
= 761 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12778 12785
imp 12786 89
imp 770 12787
imp 898 12788
all 12789
spec 12790 5 2141
spec 12772 1 12791
mp 969 12792 2141
all 12728
imp 1917 804
all 12795
all 12796
= 736 1043
imp 12798 89
all 12799
imp 12800 89
imp 695 12758
imp 12801 12802
imp 12797 12803
* 168 794
s 12805
= 7 12806
imp 12807 89
all 12808
imp 12809 89
* 1 12806
+ 12811 5
= 894 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12810 12817
imp 12818 89
imp 12819 770
imp 1583 12820
all 12821
all 12822
imp 12483 770
imp 4258 12824
imp 12823 12825
all 12826
* 168 894
s 12828
= 7 12829
imp 12830 89
all 12831
imp 12832 89
* 1 12829
+ 12834 5
= 1035 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12833 12840
imp 12841 89
imp 12842 803
imp 582 12843
all 12844
all 12845
imp 599 803
imp 811 12847
imp 12846 12848
all 12849
all 12850
* 168 1035
s 12852
= 7 12853
imp 12854 89
all 12855
imp 12856 89
* 1 12853
+ 12858 5
= 1156 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12857 12864
imp 12865 89
= 894 592
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 589 12871
imp 12872 89
imp 12866 12873
imp 582 12874
all 12875
all 12876
= 761 714
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 712 12882
imp 12883 89
imp 12884 12819
imp 811 12885
imp 12877 12886
all 12887
all 12888
all 12889
* 168 1156
s 12891
= 7 12892
imp 12893 89
all 12894
imp 12895 89
* 1 12892
+ 12897 5
= 1119 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12896 12903
imp 12904 89
imp 12905 599
imp 582 12906
all 12907
all 12908
imp 818 12842
imp 811 12910
imp 12909 12911
all 12912
all 12913
all 12914
all 12915
= 1148 796
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 793 12921
imp 12922 89
imp 12923 599
imp 582 12924
all 12925
all 12926
= 1156 592
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 589 12932
imp 12933 89
imp 818 12934
imp 811 12935
imp 12927 12936
all 12937
all 12938
all 12939
all 12940
all 12941
spec 827 435 2141
spec 12942 127 12943
spec 12916 112 12944
spec 12890 17 12945
spec 12851 938 12946
spec 12827 5 12947
spec 12804 1 12948
mp 12794 12949 2141
mp 11120 12950 2141
mp 266 12951 2141
mp 12483 12793 12952
mp 12685 12739 12953
intro 12954
= 25 761
imp 12956 89
all 12957
imp 12958 89
imp 2968 89
imp 12960 11497
imp 121 12961
spec 210 5 2141
spec 12962 590 12963
= 736 6
imp 12965 89
all 12966
imp 12967 89
imp 12968 121
spec 338 5 2141
spec 12969 590 12970
mp 11120 12971 2141
mp 12959 12964 12972
mp 12670 12973 2141
mp 969 12955 12974
mp 285 2141 12975
intro 12976
* 6 17
s 12978
+ 12979 1
s 6
* 12981 127
s 12982
= 12980 12983
imp 12984 89
all 12985
imp 12986 89
* 1 12983
+ 12988 12978
= 435 12989
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 12987 12994
imp 12995 89
subst 2919 5 590 2141 3004
+ 1045 1
* 1921 127
s 12999
= 12998 13000
imp 13001 89
all 13002
imp 13003 89
* 1 13000
+ 13005 1044
= 435 13006
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
imp 13004 13011
imp 13012 89
= 7 6972
imp 13014 89
all 13015
imp 13016 89
* 1 6972
+ 13018 5
= 127 13019
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
imp 13017 13024
imp 13025 89
= 1097 6972
imp 13027 89
all 13028
imp 13029 89
+ 13018 590
= 127 13031
imp 13032 89
all 13033
imp 13034 89
imp 13035 89
imp 13030 13036
imp 13037 89
= 2269 6999
imp 13039 89
all 13040
imp 13041 89
* 1 6999
+ 13043 761
= 435 13044
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 13042 13049
imp 13050 89
= 7 6999
imp 13052 89
all 13053
imp 13054 89
+ 13043 5
= 435 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13055 13061
imp 13062 89
imp 13063 10716
imp 13051 13064
= 169 7026
imp 13066 89
all 13067
imp 13068 89
* 1 7026
+ 13070 17
= 583 13071
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 13069 13076
imp 13077 89
= 7 7026
imp 13079 89
all 13080
imp 13081 89
+ 13070 5
= 583 13083
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 13082 13088
imp 13089 89
imp 13090 104
imp 13078 13091
all 13092
= 169 12745
imp 13094 89
all 13095
imp 13096 89
+ 12750 17
= 590 13098
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 13097 13103
imp 13104 89
imp 12758 104
imp 13105 13106
all 13107
all 13108
= 761 533
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 531 13114
imp 13115 89
= 761 688
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 687 13121
imp 13122 89
imp 13123 104
imp 13116 13124
all 13125
all 13126
all 13127
spec 701 112 2141
spec 13128 17 13129
spec 13109 590 13130
spec 13093 583 13131
spec 13065 1 13132
* 903 435
s 13134
= 1097 13135
imp 13136 89
all 13137
imp 13138 89
* 1 13135
+ 13140 590
= 583 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13139 13146
imp 13147 89
= 2269 903
imp 13149 89
all 13150
imp 13151 89
= 2377 1043
imp 13153 89
all 13154
imp 13155 89
* 1043 583
s 13157
= 7 13158
imp 13159 89
all 13160
imp 13161 89
* 1 13158
+ 13163 5
= 590 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
imp 13171 13063
imp 13156 13172
spec 12728 590 2141
spec 13173 583 13174
spec 92 938 2141
mp 13152 13175 13176
mp 13148 13177 2141
mp 13038 13133 13178
= 169 496
imp 13180 89
all 13181
imp 13182 89
* 1 496
+ 13184 17
= 435 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 13183 13190
imp 13191 89
subst 13192 5 590 2141 2141
mp 13026 13179 13193
subst 13013 583 1 13194 2141
subst 12996 590 5 12997 13195
mp 285 2141 13196
intro 13197
mp 12670 12977 13198
intro 13199
dne 13200
intro 13201
intro 13202
gen 13203
gen 13204
mp 11123 2141 13205
mp 12458 13206 2141
intro 13207
mp 12461 12668 13208
intro 13209
mp 12464 12625 13210
intro 13211
mp 12623 12624 13212
intro 13213
intro 13214
mp 12487 2141 2141
intro 13216
intro 13217
mp 12489 2141 13218
intro 13219
dne 13220
mp 12487 13215 13221
intro 13222
mp 12458 2141 2141
intro 13224
intro 13225
mp 12489 2141 13226
intro 13227
dne 13228
mp 12458 13223 13229
intro 13230
mp 12490 13231 2141
mp 12589 2141 13232
intro 13233
gen 13234
mp 12492 2141 13235
intro 13236
dne 13237
mp 12562 2141 13238
intro 13239
gen 13240
mp 12495 12535 13241
intro 13242
dne 13243
intro 13244
mp 750 2141 2141
intro 13246
intro 13247
mp 833 2141 13248
intro 13249
dne 13250
mp 750 13245 13251
intro 13252
mp 831 2141 2141
intro 13254
intro 13255
mp 833 2141 13256
intro 13257
dne 13258
mp 831 13253 13259
intro 13260
mp 834 2141 2141
intro 13262
intro 13263
mp 836 2141 13264
intro 13265
dne 13266
mp 834 13261 13267
intro 13268
mp 836 2141 11735
intro 13270
dne 13271
mp 247 13269 13272
intro 13273
mp 837 13274 2141
mp 12470 2141 13275
intro 13276
gen 13277
mp 839 2141 13278
intro 13279
dne 13280
mp 12443 2141 13281
intro 13282
gen 13283
mp 842 2141 13284
intro 13285
dne 13286
intro 13287
gen 13288
gen 13289
mp 885 12416 13290
intro 13291
* 369 590
s 13293
= 7 13294
imp 13295 89
all 13296
imp 13297 89
* 1 13294
+ 13299 5
= 761 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13298 13305
imp 13306 89
imp 13307 89
all 13308
imp 803 89
all 13310
imp 13311 89
= 894 259
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 257 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
all 13322
spec 406 583 2141
spec 13323 435 13324
spec 13312 5 13325
= 169 13294
imp 13327 89
all 13328
imp 13329 89
+ 13299 17
= 761 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13330 13336
imp 13337 89
* 632 761
s 13339
= 7 13340
imp 13341 89
all 13342
imp 13343 89
* 1 13340
+ 13345 5
= 794 13346
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 13344 13351
imp 13352 89
* 632 583
s 13354
= 169 13355
imp 13356 89
all 13357
imp 13358 89
* 1 13355
+ 13360 17
= 590 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13359 13366
imp 13367 89
= 7 13355
imp 13369 89
all 13370
imp 13371 89
+ 13360 5
= 590 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13372 13378
imp 13379 89
imp 13380 104
imp 13368 13381
* 634 590
s 13383
= 169 13384
imp 13385 89
all 13386
imp 13387 89
* 1 13384
+ 13389 17
= 761 13390
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13388 13395
imp 13396 89
= 7 13384
imp 13398 89
all 13399
imp 13400 89
+ 13389 5
= 761 13402
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 13401 13407
imp 13408 89
imp 13409 104
imp 13397 13410
all 13411
* 369 761
s 13413
= 169 13414
imp 13415 89
all 13416
imp 13417 89
* 1 13414
+ 13419 17
= 794 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 13418 13425
imp 13426 89
= 7 13414
imp 13428 89
all 13429
imp 13430 89
+ 13419 5
= 794 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
imp 13439 104
imp 13427 13440
all 13441
all 13442
= 894 533
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 531 13448
imp 13449 89
= 894 688
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 687 13455
imp 13456 89
imp 13457 104
imp 13450 13458
all 13459
all 13460
all 13461
spec 701 435 2141
spec 13462 127 13463
spec 13443 17 13464
spec 13412 1 13465
spec 13382 5 13466
imp 13353 13380
imp 1577 13468
imp 754 12820
all 13470
spec 13471 17 2141
spec 13469 1 13472
mp 1911 13473 2141
mp 13307 13474 2141
mp 11447 13467 13475
mp 11623 13476 2141
subst 13353 1 5 13477 2141
mp 13338 2141 13478
intro 13479
gen 13480
mp 13309 13326 13481
intro 13482
dne 13483
intro 13484
intro 13485
intro 13486
gen 13487
gen 13488
gen 13489
gen 13490
gen 13491
gen 13492
gen 13493
mp 828 13292 13494
intro 13495
imp 434 354
imp 315 13497
all 13498
+ 435 17
+ 13500 1
= 13501 5
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 13499 13506
imp 13507 89
imp 13508 89
imp 315 13509
imp 13510 89
imp 13511 89
all 13512
+ 1771 1
= 13514 5
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 357 13519
imp 13520 89
imp 13521 89
imp 315 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
spec 367 113 2141
spec 13527 5 13528
imp 803 266
imp 1372 13530
all 13531
all 13532
imp 13533 89
imp 1425 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 770 721
imp 754 13543
all 13544
all 13545
imp 13546 89
all 13547
= 2149 5
imp 13549 89
all 13550
imp 13551 89
imp 4379 354
imp 315 13553
all 13554
= 1104 5
imp 13556 89
all 13557
imp 13558 89
imp 803 721
imp 1372 13560
all 13561
all 13562
imp 13563 89
all 13564
imp 13565 89
imp 13559 13566
imp 13555 13567
imp 315 13568
imp 12819 721
imp 582 13570
all 13571
all 13572
imp 13573 89
all 13574
imp 13575 89
imp 12163 13576
imp 357 13577
imp 315 13578
all 13579
= 1035 592
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 589 13585
imp 13586 89
imp 13587 721
imp 582 13588
all 13589
all 13590
imp 13591 89
all 13592
imp 13593 89
imp 11493 13594
imp 357 13595
imp 315 13596
all 13597
all 13598
spec 734 127 2141
spec 13599 112 13600
spec 13580 17 13601
spec 13569 1 13602
mp 315 13603 2141
mp 13499 13604 2141
= 2149 13500
imp 13606 89
all 13607
imp 13608 89
= 1104 1771
imp 13610 89
all 13611
imp 13612 89
imp 13518 13559
imp 13613 13614
= 2275 17
imp 13616 89
all 13617
imp 13618 89
imp 108 12163
imp 13619 13620
all 13621
spec 125 127 2141
spec 13622 8286 13623
spec 13615 1 13624
= 8286 8286
spec 13607 5 2141
refl 8286
law 13628
mp 13626 13627 13629
intro 13630
mp 13609 13625 13631
mp 13505 13632 2141
mp 13552 13605 13633
imp 12819 266
imp 969 13635
all 13636
all 13637
imp 13638 89
imp 5450 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
= 633 12374
imp 13648 89
all 13649
imp 13650 89
* 1 12374
+ 13652 127
= 5 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13651 13658
imp 13659 89
= 127 12476
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 12474 13665
imp 13666 89
= 112 12476
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 12474 13672
imp 13673 89
imp 13667 13674
imp 1372 13675
all 13676
all 13677
imp 13678 89
imp 13660 13679
imp 13680 89
imp 13681 89
all 13682
imp 4379 487
imp 315 13684
all 13685
= 8 583
imp 13687 89
all 13688
imp 13689 89
imp 13690 568
imp 315 13691
all 13692
* 844 127
s 13694
= 169 13695
imp 13696 89
all 13697
imp 13698 89
* 1 13695
+ 13700 17
= 5 13701
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13699 13706
imp 13707 89
= 435 592
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 589 13713
imp 13714 89
imp 13715 606
imp 969 13716
all 13717
all 13718
imp 13719 89
imp 13708 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 350 13725
imp 13693 13726
imp 564 13727
imp 350 439
imp 315 13729
all 13730
= 5 11616
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 11615 13736
imp 13737 89
= 583 763
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 760 13743
imp 13744 89
= 112 763
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 760 13750
imp 13751 89
imp 13745 13752
imp 582 13753
all 13754
all 13755
imp 13756 89
imp 13738 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 434 13762
imp 13731 13763
imp 430 13764
all 13765
spec 622 1 2141
spec 621 5 13767
spec 13766 112 13768
spec 13728 17 13769
mp 311 13770 2141
mp 13686 13771 2141
= 13514 17
imp 13773 89
all 13774
imp 13775 89
= 113 1771
imp 13777 89
all 13778
imp 13779 89
= 128 4537
imp 13781 89
all 13782
imp 13783 89
+ 4537 1
= 13785 5
imp 13786 89
all 13787
imp 13788 89
imp 13789 706
imp 13784 13790
= 2149 17
imp 13792 89
all 13793
imp 13794 89
imp 108 13552
imp 13795 13796
all 13797
spec 125 17 2141
spec 13798 13500 13799
spec 13791 5 13800
+ 17 435
= 13802 13500
spec 13778 435 2141
+ 1 112
= 113 13805
spec 15 17 2141
spec 13806 435 13807
mp 13803 13804 13808
intro 13809
mp 13780 13801 13810
mp 13776 13811 2141
mp 117 13772 13812
= 2143 940
imp 13814 89
all 13815
imp 13816 89
+ 945 583
= 17 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13817 13823
imp 13824 89
imp 12842 266
imp 934 13826
all 13827
all 13828
imp 13829 89
imp 13825 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
spec 13836 1 2141
imp 803 13674
imp 1372 13840
all 13841
all 13842
imp 13843 89
imp 13660 13844
imp 13845 89
spec 13642 17 2141
mp 13660 2141 2141
= 435 12751
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 12749 13853
imp 13854 89
= 127 12751
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 12749 13860
imp 13861 89
imp 13855 13862
imp 4120 13863
= 435 763
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
imp 760 13869
imp 13870 89
imp 13745 13871
imp 934 13872
all 13873
spec 13874 5 2141
spec 13864 1 13875
mp 1372 13876 2141
* 369 794
s 13878
= 7 13879
imp 13880 89
all 13881
imp 13882 89
* 1 13879
+ 13884 5
= 894 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13883 13890
imp 13891 89
imp 13892 13855
imp 4120 13893
imp 12842 13745
imp 934 13895
all 13896
spec 13897 5 2141
spec 13894 1 13898
mp 1372 13899 2141
mp 803 13900 2141
mp 13667 13877 13901
intro 13902
intro 13903
gen 13904
gen 13905
mp 13843 13848 13906
intro 13907
mp 13846 13847 13908
intro 13909
mp 13644 13839 13910
intro 13911
intro 13912
mp 13678 2141 2141
intro 13914
intro 13915
mp 13680 2141 13916
intro 13917
dne 13918
mp 13678 13913 13919
intro 13920
intro 13848
intro 13922
mp 13680 2141 13923
intro 13924
dne 13925
mp 13660 13921 13926
intro 13927
mp 13681 13928 2141
mp 13838 2141 13929
intro 13930
gen 13931
mp 13683 13813 13932
intro 13933
dne 13934
mp 13647 2141 13935
intro 13936
gen 13937
mp 13548 13634 13938
intro 13939
dne 13940
intro 13941
mp 13505 2141 2141
intro 13943
intro 13944
mp 13507 2141 13945
intro 13946
dne 13947
mp 13505 13942 13948
intro 13949
mp 13499 2141 2141
intro 13951
intro 13952
mp 13507 2141 13953
intro 13954
dne 13955
mp 13499 13950 13956
intro 13957
mp 13508 2141 2141
intro 13959
intro 13960
mp 13510 2141 13961
intro 13962
dne 13963
mp 13508 13958 13964
intro 13965
mp 315 2141 2141
intro 13967
intro 13968
mp 13510 2141 13969
intro 13970
dne 13971
mp 315 13966 13972
intro 13973
mp 13511 13974 2141
mp 13542 2141 13975
intro 13976
gen 13977
mp 13513 13529 13978
intro 13979
dne 13980
gen 13981
gen 13982
gen 13983
gen 13984
mp 787 13496 13985
intro 13986
= 169 127
imp 13988 89
all 13989
imp 13990 89
imp 770 13674
imp 13991 13992
all 13993
all 13994
imp 13995 89
all 13996
imp 13997 89
imp 350 13998
all 13999
spec 13999 5 2141
spec 92 5 2141
mp 5399 14001 14002
intro 14003
= 169 632
imp 14005 89
all 14006
imp 14007 89
imp 14008 13992
all 14009
all 14010
imp 14011 89
all 14012
imp 14013 89
imp 494 14014
imp 13999 14015
all 14016
imp 251 722
all 14018
all 14019
imp 14020 89
all 14021
imp 14022 89
imp 11905 14023
ind 13999
= 0 259
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 257 14030
imp 14031 89
imp 12483 14032
imp 251 14033
all 14034
all 14035
spec 14021 0 2141
imp 97 11497
imp 11938 14038
spec 11502 0 11503
spec 14039 5 14040
mp 251 14041 2141
spec 97 5 2141
mp 11905 14042 14043
mp 5394 12338 14044
intro 14045
dne 14046
intro 14047
intro 14048
gen 14049
gen 14050
mp 14036 14037 14051
intro 14052
intro 14053
mp 14024 14025 14054
mp 350 2141 2141
= 169 634
imp 14057 89
all 14058
imp 14059 89
imp 803 606
imp 14060 14061
all 14062
all 14063
imp 14064 89
all 14065
imp 14066 89
imp 12758 89
all 14068
imp 770 89
all 14070
imp 14071 89
= 794 259
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 257 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
all 14082
spec 406 435 2141
spec 14083 127 14084
spec 14072 5 14085
imp 12819 13752
imp 848 14087
all 14088
all 14089
imp 14090 89
all 14091
imp 14092 89
* 632 435
s 14094
= 169 14095
imp 14096 89
all 14097
imp 14098 89
* 1 14095
+ 14100 17
= 5 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14099 14106
imp 14107 89
imp 13871 13752
imp 754 14109
all 14110
all 14111
imp 14112 89
imp 14108 14113
imp 14114 89
imp 14115 89
all 14116
= 302 435
imp 14118 89
all 14119
imp 14120 89
= 59 583
imp 14122 89
all 14123
imp 14124 89
imp 4379 14125
imp 315 14126
all 14127
* 634 583
s 14129
= 169 14130
imp 14131 89
all 14132
imp 14133 89
* 1 14130
+ 14135 17
= 5 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14134 14141
imp 14142 89
= 583 796
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 793 14148
imp 14149 89
= 112 796
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 793 14155
imp 14156 89
imp 14150 14157
imp 1372 14158
all 14159
all 14160
imp 14161 89
imp 14143 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 4379 14167
imp 14128 14168
imp 14121 14169
= 302 583
imp 14171 89
all 14172
imp 14173 89
= 59 590
imp 14175 89
all 14176
imp 14177 89
imp 350 14178
imp 315 14179
all 14180
= 5 13331
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 13330 14186
imp 14187 89
= 590 12812
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 12810 14193
imp 14194 89
= 112 12812
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 12810 14200
imp 14201 89
imp 14195 14202
imp 582 14203
all 14204
all 14205
imp 14206 89
imp 14188 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 13690 14212
imp 14181 14213
imp 14174 14214
all 14215
= 761 592
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 589 14221
imp 14222 89
imp 14223 606
imp 582 14224
all 14225
all 14226
imp 14227 89
imp 578 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 350 14233
imp 571 14234
imp 564 14235
all 14236
all 14237
spec 622 5 2141
spec 14238 112 14239
spec 14216 17 14240
spec 14170 1 14241
mp 430 14242 2141
= 8 590
imp 14244 89
all 14245
imp 14246 89
imp 14247 14125
imp 315 14248
spec 14249 1 2141
mp 315 14250 2141
imp 13552 108
imp 3503 14252
spec 125 1 2141
spec 124 112 14254
spec 14253 435 14255
mp 434 14256 2141
mp 3814 14257 2141
mp 13690 14251 14258
intro 14259
intro 14260
gen 14261
mp 442 14243 14262
= 2275 127
imp 14264 89
all 14265
imp 14266 89
imp 11493 108
imp 12959 14268
spec 124 583 14254
spec 14269 112 14270
* 632 590
s 14272
= 7 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 5
= 761 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
= 8 761
imp 14287 89
all 14288
imp 14289 89
imp 14286 14290
= 8 794
imp 14292 89
all 14293
imp 14294 89
imp 803 14295
all 14296
= 8 894
imp 14298 89
all 14299
imp 14300 89
imp 13319 14301
all 14302
all 14303
spec 627 583 2141
spec 14304 435 14305
spec 14297 17 14306
spec 14291 1 14307
mp 12758 14308 2141
mp 14247 14271 14309
mp 14267 14310 2141
mp 434 14263 14311
imp 12842 14157
imp 6778 14313
all 14314
all 14315
imp 14316 89
all 14317
imp 14318 89
spec 14317 1 2141
= 5 435
imp 14321 89
= 736 590
imp 14323 89
all 14324
imp 14325 89
= 583 13432
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 13431 14331
imp 14332 89
= 127 13432
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
imp 13431 14338
imp 14339 89
imp 14333 14340
imp 14326 14341
= 435 12812
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 12810 14347
imp 14348 89
imp 14195 14349
imp 969 14350
all 14351
spec 14352 5 2141
spec 14342 1 14353
mp 754 14354 2141
* 369 894
s 14356
= 7 14357
imp 14358 89
all 14359
imp 14360 89
* 1 14357
+ 14362 5
= 1035 14363
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 14361 14368
imp 14369 89
imp 14370 14333
imp 14326 14371
imp 12866 14195
imp 969 14373
all 14374
spec 14375 5 2141
spec 14372 1 14376
mp 754 14377 2141
mp 12819 14378 2141
mp 13871 14355 14379
intro 14380
spec 12962 435 12963
spec 12969 435 12970
mp 848 14383 2141
mp 3605 14382 14384
mp 14322 14385 2141
mp 754 14381 14386
mp 13752 2141 14387
intro 14388
* 6 761
s 14390
= 169 14391
imp 14392 89
all 14393
imp 14394 89
* 1 14391
+ 14396 17
= 127 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 14395 14402
imp 14403 89
subst 2919 5 435 2141 3004
* 844 794
s 14406
= 7 14407
imp 14408 89
all 14409
imp 14410 89
* 1 14407
+ 14412 5
= 894 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 14411 14418
imp 14419 89
* 938 761
s 14421
= 7 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 5
= 127 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
= 633 14407
imp 14436 89
all 14437
imp 14438 89
+ 14412 127
= 894 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14439 14445
imp 14446 89
* 938 894
s 14448
= 902 14449
imp 14450 89
all 14451
imp 14452 89
* 1 14449
+ 14454 435
= 1035 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14453 14460
imp 14461 89
= 7 14449
imp 14463 89
all 14464
imp 14465 89
+ 14454 5
= 1035 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
imp 14466 14472
imp 14473 89
imp 14474 2267
imp 14462 14475
* 903 1035
s 14477
= 169 14478
imp 14479 89
all 14480
imp 14481 89
* 1 14478
+ 14483 17
= 1156 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14482 14489
imp 14490 89
= 7 14478
imp 14492 89
all 14493
imp 14494 89
+ 14483 5
= 1156 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 14495 14501
imp 14502 89
imp 14503 104
imp 14491 14504
all 14505
* 369 1156
s 14507
= 169 14508
imp 14509 89
all 14510
imp 14511 89
* 1 14508
+ 14513 17
= 1119 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14512 14519
imp 14520 89
= 7 14508
imp 14522 89
all 14523
imp 14524 89
+ 14513 5
= 1119 14526
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14525 14531
imp 14532 89
imp 14533 104
imp 14521 14534
all 14535
all 14536
= 1148 533
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 531 14542
imp 14543 89
= 1148 688
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 687 14549
imp 14550 89
imp 14551 104
imp 14544 14552
all 14553
all 14554
all 14555
spec 701 794 2141
spec 14556 761 14557
spec 14537 435 14558
spec 14506 112 14559
spec 14476 1 14560
mp 14447 14561 2141
mp 14420 14562 2141
subst 14435 112 1 14563 2141
intro 14564
* 6 894
s 14566
= 169 14567
imp 14568 89
all 14569
imp 14570 89
* 1 14567
+ 14572 17
= 1035 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 14571 14578
imp 14579 89
subst 10756 435 5 14405 10817
subst 14580 5 435 14581 2141
mp 14420 14565 14582
subst 14404 435 5 14405 14583
mp 13752 2141 14584
intro 14585
mp 14322 14389 14586
intro 14587
dne 14588
intro 14589
intro 14590
gen 14591
gen 14592
mp 14090 14320 14593
intro 14594
intro 14595
mp 14112 2141 2141
intro 14597
intro 14598
mp 14114 2141 14599
intro 14600
dne 14601
mp 14112 14596 14602
intro 14603
mp 14108 2141 2141
intro 14605
intro 14606
mp 14114 2141 14607
intro 14608
dne 14609
mp 14108 14604 14610
intro 14611
mp 14115 14612 2141
mp 14319 2141 14613
intro 14614
gen 14615
mp 14117 14312 14616
intro 14617
dne 14618
mp 14093 2141 14619
intro 14620
gen 14621
mp 14069 14086 14622
intro 14623
dne 14624
mp 14067 2141 14625
intro 14626
gen 14627
mp 13997 14056 14628
intro 14629
dne 14630
intro 14631
= 25 168
imp 14633 89
all 14634
imp 14635 89
imp 186 108
imp 14636 14637
spec 124 193 14254
spec 14638 17 14639
spec 102 1 2141
mp 102 14640 14641
mp 494 14642 2141
mp 350 14632 14643
intro 14644
intro 14645
gen 14646
mp 14017 14055 14647
mp 14000 14004 14648
intro 14649
intro 14650
intro 14651
gen 14652
gen 14653
gen 14654
gen 14655
mp 735 13987 14656
intro 14657
+ 541 5
= 14659 435
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 687 14664
imp 14665 89
+ 541 17
= 14667 435
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 531 14672
imp 14673 89
= 736 14095
imp 14675 89
all 14676
imp 14677 89
* 14095 1
+ 14679 112
= 14680 583
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14678 14685
imp 14686 89
= 7 14095
imp 14688 89
all 14689
imp 14690 89
+ 14679 5
= 14692 583
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14691 14697
imp 14698 89
imp 14699 2968
imp 14687 14700
* 14130 1
+ 14702 17
= 14703 590
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14134 14708
imp 14709 89
= 7 14130
imp 14711 89
all 14712
imp 14713 89
+ 14702 5
= 14715 590
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 14714 14720
imp 14721 89
imp 14722 104
imp 14710 14723
all 14724
= 658 761
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 657 14730
imp 14731 89
= 375 761
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 373 14737
imp 14738 89
imp 14739 104
imp 14732 14740
all 14741
all 14742
spec 677 127 2141
spec 14743 252 14744
spec 14725 5 14745
spec 14701 1 14746
+ 14100 5
= 583 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14691 14753
imp 14754 89
imp 14755 14699
* 585 1
+ 14757 5
= 14758 590
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 589 14763
imp 14764 89
imp 599 14765
all 14766
= 761 259
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 257 14772
imp 14773 89
= 389 761
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 257 14779
imp 14780 89
imp 14774 14781
all 14782
all 14783
spec 682 127 2141
spec 14784 112 14785
spec 14767 17 14786
spec 14756 5 14787
mp 540 14788 2141
mp 14674 14747 14789
spec 14756 1 14787
mp 695 14791 2141
mp 14666 14790 14792
intro 14793
intro 14794
gen 14795
gen 14796
gen 14797
gen 14798
gen 14799
mp 702 14658 14800
intro 14801
mp 257 2141 2141
intro 14803
intro 14804
mp 265 2141 14805
intro 14806
dne 14807
mp 257 2141 14808
mp 263 2141 2141
intro 14810
intro 14811
mp 265 2141 14812
intro 14813
dne 14814
spec 14669 1 2141
* 499 5
+ 14817 17
= 14818 1
subst 10821 127 259 2141 10959
= 14818 42
= 541 532
spec 66 253 2141
spec 14822 1 14823
refl 389
law 14825
subst 14821 388 258 14824 14826
subst 14819 259 127 14820 14827
mp 390 14816 14828
intro 14829
mp 14671 2141 14830
intro 14831
gen 14832
mp 262 14815 14833
intro 14834
dne 14835
mp 393 14809 14836
intro 14837
intro 14838
gen 14839
gen 14840
gen 14841
gen 14842
mp 683 14802 14843
intro 14844
imp 644 89
all 14846
+ 639 17
= 640 14848
= 10935 13805
imp 14850 5713
spec 10943 17 10944
spec 14851 639 14852
+ 8126 127
= 14854 1
+ 6966 112
+ 8126 112
= 14856 14857
imp 350 2968
imp 121 14859
spec 214 5 2141
spec 14860 1 14861
= 736 634
imp 14863 89
all 14864
imp 14865 89
+ 1376 112
= 14867 583
+ 6966 127
= 14869 583
imp 14870 204
imp 14868 14871
imp 3879 14872
+ 973 127
= 14874 590
+ 8529 435
= 14876 590
imp 14877 204
imp 14875 14878
imp 4017 14879
all 14880
= 2143 903
imp 14882 89
all 14883
imp 14884 89
+ 939 435
= 14886 761
+ 8369 17
= 14888 761
imp 14889 204
imp 14887 14890
imp 14885 14891
all 14892
all 14893
+ 904 112
= 14895 794
* 903 1
+ 14897 17
= 14898 794
imp 14899 204
imp 14896 14900
imp 4867 14901
all 14902
all 14903
all 14904
= 640 894
= 643 894
imp 14907 204
imp 14906 14908
imp 638 14909
all 14910
all 14911
all 14912
all 14913
spec 652 435 2141
spec 14914 127 14915
spec 14905 17 14916
spec 14894 112 14917
spec 14881 1 14918
spec 14873 5 14919
mp 14866 14920 2141
mp 644 14921 2141
mp 641 14922 2141
mp 108 14862 14923
= 14854 583
= 14856 583
imp 14926 350
imp 14925 14927
imp 4535 14928
+ 973 435
= 14930 590
+ 8529 127
= 14932 590
imp 14933 204
imp 14931 14934
imp 4665 14935
all 14936
+ 939 583
= 14938 761
imp 14939 14890
imp 4764 14940
all 14941
all 14942
spec 14905 112 14916
spec 14943 17 14944
spec 14937 5 14945
spec 14929 1 14946
mp 638 14947 2141
mp 641 14948 2141
mp 644 14949 2141
mp 204 14924 14950
subst 2919 5 1 14951 3004
subst 3008 1 5 14952 3160
refl 14848
law 14954
subst 14858 5 1 14953 14955
= 1 14867
refl 643
law 14958
subst 14957 643 435 2141 14959
subst 10805 643 14848 14956 14960
subst 14855 435 14848 14961 2141
mp 14849 14853 14962
mp 2266 2141 14963
intro 14964
gen 14965
mp 14847 2141 14966
intro 14967
dne 14968
mp 37 2141 14969
intro 14970
gen 14971
mp 661 2141 14972
intro 14973
dne 14974
intro 14975
mp 669 2141 2141
intro 14977
intro 14978
mp 671 2141 14979
intro 14980
dne 14981
mp 669 14976 14982
intro 14983
mp 373 2141 2141
intro 14985
intro 14986
mp 671 2141 14987
intro 14988
dne 14989
mp 373 14984 14990
intro 14991
mp 672 14992 2141
intro 14993
mp 662 2141 2141
intro 14995
intro 14996
mp 664 2141 14997
intro 14998
dne 14999
mp 662 14994 15000
intro 15001
mp 657 2141 2141
intro 15003
intro 15004
mp 664 2141 15005
intro 15006
dne 15007
mp 657 15002 15008
intro 15009
mp 665 15010 2141
intro 15011
intro 15012
gen 15013
gen 15014
gen 15015
gen 15016
mp 678 14845 15017
intro 15018
s 14854
+ 15020 1
= 15021 14854
imp 15022 89
all 15023
imp 15024 89
spec 181 640 2141
+ 14867 1
= 15027 14854
imp 15028 89
all 15029
imp 15030 89
= 15021 14867
imp 15032 89
all 15033
imp 15034 89
+ 8129 435
s 15036
+ 15037 1
+ 8125 127
= 15038 15039
imp 15040 89
all 15041
imp 15042 89
+ 15039 1
= 15044 5
imp 15045 89
all 15046
imp 15047 89
= 15038 5
imp 15049 89
all 15050
imp 15051 89
imp 15048 15052
imp 15043 15053
* 938 127
+ 15055 583
s 15056
+ 15057 1
= 15058 17
imp 15059 89
all 15060
imp 15061 89
= 15058 5
imp 15063 89
all 15064
imp 15065 89
imp 108 15066
imp 15062 15067
all 15068
s 640
spec 125 15070 2141
spec 15069 643 15071
spec 15054 640 15072
+ 8126 634
+ 15074 1
= 15075 14867
imp 15076 89
all 15077
imp 15078 89
= 15021 15074
imp 15080 89
all 15081
imp 15082 89
+ 8129 844
= 15038 15084
imp 15085 89
all 15086
imp 15087 89
+ 15084 1
= 15089 5
imp 15090 89
all 15091
imp 15092 89
imp 15093 15052
imp 15088 15094
+ 639 632
spec 15069 15096 15071
spec 15095 643 15097
+ 8126 632
+ 15099 1
= 15100 15074
imp 15101 89
all 15102
imp 15103 89
= 15021 15099
imp 15105 89
all 15106
imp 15107 89
+ 8129 634
= 15038 15109
imp 15110 89
all 15111
imp 15112 89
+ 15109 1
= 15114 5
imp 15115 89
all 15116
imp 15117 89
imp 15118 15052
imp 15113 15119
+ 639 369
spec 15069 15121 15071
spec 15120 15096 15122
= 15070 15121
= 15020 1
imp 15125 15052
spec 110 15070 2141
spec 15126 15121 15127
= 1 15099
addS 639 112
law 15130
refl 15121
law 15132
subst 15129 15121 15070 15131 15133
mp 15124 15128 15134
mp 15108 15123 15135
+ 8126 1
= 15137 8126
imp 15138 89
all 15139
imp 15140 89
+ 8129 1
= 15142 8129
imp 15143 89
all 15144
imp 15145 89
+ 8129 5
= 15114 15147
imp 15148 89
all 15149
imp 15150 89
imp 4374 15151
imp 15146 15152
+ 15055 1
= 15154 15055
imp 15155 89
all 15156
imp 15157 89
+ 15055 17
+ 15159 1
+ 15055 5
= 15160 15161
imp 15162 89
all 15163
imp 15164 89
imp 108 15165
imp 15158 15166
all 15167
+ 13134 1
= 15169 112
imp 15170 89
all 15171
imp 15172 89
+ 13134 17
+ 15174 1
= 15175 135
imp 15176 89
all 15177
imp 15178 89
imp 108 15179
imp 15173 15180
all 15181
all 15182
spec 144 639 2141
spec 15183 639 15184
spec 15168 369 15185
spec 15153 632 15186
spec 92 639 2141
mp 15141 15187 15188
mp 638 15189 2141
mp 15104 15136 15190
mp 15083 15098 15191
+ 1376 1
= 15193 14867
imp 15194 89
all 15195
imp 15196 89
= 15075 1376
imp 15198 89
all 15199
imp 15200 89
= 15089 8125
imp 15202 89
all 15203
imp 15204 89
+ 8125 1
= 15206 5
imp 15207 89
all 15208
imp 15209 89
imp 15210 15093
imp 15205 15211
+ 15055 938
+ 15213 1
= 15214 17
imp 15215 89
all 15216
imp 15217 89
= 15214 5
imp 15219 89
all 15220
imp 15221 89
imp 108 15222
imp 15218 15223
all 15224
spec 125 15096 2141
spec 15225 642 15226
spec 15212 643 15227
* 634 168
+ 15229 1
= 15230 1376
imp 15231 89
all 15232
imp 15233 89
= 15075 15229
imp 15235 89
all 15236
imp 15237 89
* 844 369
= 15089 15239
imp 15240 89
all 15241
imp 15242 89
+ 15239 1
= 15244 5
imp 15245 89
all 15246
imp 15247 89
imp 15248 15093
imp 15243 15249
* 632 6
spec 15225 15251 15226
spec 15250 642 15252
= 15096 15251
= 15074 1
imp 15255 15093
spec 110 15096 2141
spec 15256 15251 15257
= 1 15229
mulS 632 5
law 15260
refl 15251
law 15262
subst 15259 15251 15096 15261 15263
mp 15254 15258 15264
mp 15238 15253 15265
= 15244 973
imp 15267 89
all 15268
imp 15269 89
imp 11497 15270
imp 11660 15271
= 1097 938
imp 15273 89
all 15274
imp 15275 89
+ 6969 1
= 15277 939
imp 15278 89
all 15279
imp 15280 89
imp 108 15281
imp 15276 15282
all 15283
* 903 17
+ 15285 1
= 15286 148
imp 15287 89
all 15288
imp 15289 89
imp 108 15290
imp 4084 15291
all 15292
all 15293
spec 157 632 2141
spec 15294 632 15295
spec 15284 6 15296
spec 15272 1 15297
mp 11656 15298 11694
mp 186 15299 2141
mp 15234 15266 15300
mp 15201 15228 15301
= 643 643
spec 15195 17 2141
mp 15303 15304 14959
intro 15305
mp 15197 15302 15306
mp 15079 15192 15307
mp 15035 15073 15308
= 643 640
= 14867 1
imp 15311 15048
spec 110 643 2141
spec 15312 640 15313
= 1 14854
refl 640
law 15316
subst 15315 640 435 2141 15317
subst 15311 435 640 15318 2141
mp 15310 15314 15319
mp 15031 15309 15320
mp 15025 15026 15321
intro 15322
mp 186 15323 11892
intro 15324
dne 15325
intro 15326
intro 15327
intro 15328
gen 15329
gen 15330
gen 15331
gen 15332
gen 15333
gen 15334
mp 653 15019 15335
intro 15336
imp 3008 89
spec 210 1 2141
spec 209 5 15339
imp 358 350
spec 206 5 2141
spec 15341 1 15342
mp 200 15343 2141
mp 204 15340 15344
imp 2968 121
spec 110 5 2141
spec 15346 1 15347
subst 3008 1 5 2141 3160
mp 104 15348 15349
mp 108 2141 15350
intro 15351
mp 15338 15345 15352
intro 15353
gen 15354
gen 15355
mp 631 15337 15356
intro 15357
+ 5 258
= 15359 127
spec 3501 258 2141
* 5 499
+ 17 15362
= 15363 1
= 25 42
spec 15 5 2141
spec 15365 258 15366
subst 15364 259 127 14820 15367
mp 15360 15361 15368
intro 15369
mp 3503 2141 15370
intro 15371
gen 15372
mp 262 14815 15373
intro 15374
dne 15375
intro 15376
gen 15377
gen 15378
gen 15379
gen 15380
mp 628 15358 15381
intro 15382
* 6 435
s 15384
* 15385 1
* 14095 17
s 15387
= 15386 15388
imp 15389 89
all 15390
imp 15391 89
imp 5202 15392
all 15393
imp 15394 89
all 15395
imp 204 439
imp 315 15397
all 15398
* 6 583
s 15400
* 15401 1
* 12745 17
s 15403
= 15402 15404
imp 15405 89
all 15406
imp 15407 89
imp 494 15408
all 15409
imp 15410 89
all 15411
imp 15412 89
imp 15399 15413
imp 430 15414
spec 513 17 2141
spec 15415 5 15416
mp 564 15417 2141
mp 571 15418 2141
+ 14100 112
= 5 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 14678 15425
imp 15426 89
imp 770 13752
imp 754 15428
all 15429
all 15430
imp 15431 89
imp 15427 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
s 14817
* 498 435
+ 15439 17
* 15438 15440
+ 435 15441
= 15442 533
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 531 15447
imp 15448 89
* 14130 112
s 15450
* 14129 590
+ 15452 127
* 15451 15453
+ 590 15454
= 15455 592
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
imp 589 15460
imp 15461 89
imp 599 15462
imp 582 15463
all 15464
all 15465
imp 15466 89
imp 15449 15467
imp 15468 89
s 388
* 252 127
+ 15471 5
* 15470 15472
+ 127 15473
spec 15435 15474 2141
= 25 498
imp 15476 89
all 15477
imp 15478 89
imp 121 12968
spec 175 5 2141
spec 15480 252 15481
= 128 498
imp 15483 89
all 15484
imp 15485 89
imp 13552 121
imp 3783 15487
= 128 17
imp 15489 89
all 15490
imp 15491 89
imp 108 706
imp 15492 15493
all 15494
spec 125 5 2141
spec 15495 112 15496
spec 15488 252 15497
mp 3470 15498 2141
+ 12646 1
= 15500 498
imp 15501 89
all 15502
imp 15503 89
= 128 12646
imp 15505 89
all 15506
imp 15507 89
* 51 435
= 2149 15509
imp 15510 89
all 15511
imp 15512 89
+ 15509 1
= 15514 5
imp 15515 89
all 15516
imp 15517 89
imp 15518 13552
imp 15513 15519
= 1104 17
imp 15521 89
all 15522
imp 15523 89
imp 108 13559
imp 15524 15525
all 15526
spec 125 112 2141
spec 15527 8154 15528
spec 15520 252 15529
= 112 8154
imp 2267 13552
spec 110 112 2141
spec 15532 8154 15533
= 1 12646
spec 56 112 2141
refl 8154
law 15537
subst 15535 8154 112 15536 15538
mp 15531 15534 15539
mp 15508 15530 15540
= 15514 639
imp 15542 89
all 15543
imp 15544 89
imp 13552 15545
imp 6828 15546
= 302 634
imp 15548 89
all 15549
imp 15550 89
+ 8151 1
= 15552 1376
imp 15553 89
all 15554
imp 15555 89
imp 108 15556
imp 15551 15557
all 15558
= 15552 148
imp 15560 89
all 15561
imp 15562 89
imp 108 15563
imp 564 15564
all 15565
all 15566
spec 157 51 2141
spec 15567 168 15568
spec 15559 112 15569
spec 15547 112 15570
mp 6824 15571 6837
spec 92 112 2141
mp 5035 15572 15573
mp 15504 15541 15574
mp 15486 15499 15575
mp 15479 15482 15576
mp 531 2141 15577
* 1 15472
+ 15579 127
* 15580 253
+ 15581 5
= 15474 15582
spec 15444 15580 2141
s 541
* 15585 15440
+ 435 15586
* 1 15440
+ 15588 435
* 15589 499
+ 15590 17
= 15587 15591
s 14679
* 14094 583
+ 15594 5
* 15593 15595
+ 583 15596
* 1 15595
+ 15598 583
* 15599 14095
+ 15600 5
= 15597 15601
all 15602
s 14702
* 14129 17
+ 15605 5
* 15604 15606
+ 17 15607
* 1 15606
+ 15609 17
* 15610 14130
+ 15611 5
= 15608 15612
all 15613
all 15614
spec 526 252 2141
spec 15615 127 15616
spec 15603 5 15617
spec 15592 1 15618
mp 15583 15584 15619
intro 15620
mp 15446 15578 15621
intro 15622
mp 15449 2141 15623
= 14757 15454
imp 15625 89
all 15626
imp 15627 89
* 13294 1
= 15629 5
imp 15630 89
all 15631
imp 15632 89
+ 761 5
= 15634 13331
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 13330 15639
imp 15640 89
imp 15633 15641
imp 13338 15642
+ 15594 112
* 15388 15644
= 169 13340
imp 15646 89
all 15647
imp 15648 89
+ 13345 17
= 794 15650
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 15649 15655
imp 15656 89
* 13340 1
= 15658 5
imp 15659 89
all 15660
imp 15661 89
+ 794 5
= 15663 15650
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15649 15668
imp 15669 89
imp 15662 15670
imp 15657 15671
all 15672
= 169 13879
imp 15674 89
all 15675
imp 15676 89
+ 13884 17
= 894 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15677 15683
imp 15684 89
* 13879 1
= 15686 5
imp 15687 89
all 15688
imp 15689 89
+ 894 5
= 15691 15678
imp 15692 89
all 15693
imp 15694 89
imp 15695 89
imp 15677 15696
imp 15697 89
imp 15690 15698
imp 15685 15699
all 15700
all 15701
= 1035 533
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 531 15707
imp 15708 89
+ 1035 5
= 15710 533
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 531 15715
imp 15716 89
imp 545 15717
imp 15709 15718
all 15719
all 15720
all 15721
spec 559 583 2141
spec 15722 435 15723
spec 15702 5 15724
spec 15673 1 15725
spec 15643 15645 15726
mp 599 15727 2141
= 14757 15451
imp 15729 89
all 15730
imp 15731 89
* 844 590
s 15733
* 15734 127
s 15735
= 15629 15736
imp 15737 89
all 15738
imp 15739 89
* 15736 5
= 15629 15741
imp 15742 89
all 15743
imp 15744 89
imp 15740 15745
= 15658 17
imp 15747 89
all 15748
imp 15749 89
= 15658 69
imp 15751 89
all 15752
imp 15753 89
imp 15750 15754
all 15755
spec 335 15385 2141
spec 15756 15388 15757
spec 15746 15644 15758
= 7 583
imp 15760 89
all 15761
imp 15762 89
* 6 590
s 15764
* 15765 1
= 15766 15736
imp 15767 89
all 15768
imp 15769 89
imp 15763 15770
spec 15771 5 2141
mp 582 15772 2141
mp 15732 15759 15773
mp 15628 15728 15774
intro 15775
intro 15776
gen 15777
gen 15778
mp 15466 15624 15779
intro 15780
mp 15469 15475 15781
intro 15782
mp 15437 2141 15783
intro 15784
gen 15785
mp 15396 15419 15786
intro 15787
dne 15788
intro 15789
intro 15790
intro 15791
gen 15792
gen 15793
gen 15794
gen 15795
mp 623 15383 15796
intro 15797
mp 531 2141 2141
intro 15799
intro 15800
mp 539 2141 15801
intro 15802
dne 15803
mp 531 2141 15804
mp 537 2141 2141
intro 15806
intro 15807
mp 539 2141 15808
intro 15809
dne 15810
+ 583 17
= 15812 15420
imp 15813 89
all 15814
imp 15815 89
= 14679 17
imp 15817 89
all 15818
+ 14135 127
= 1467 15820
imp 15821 89
all 15822
imp 15823 89
* 8 14095
+ 15825 112
= 15812 15826
spec 15822 8 2141
* 18 14130
+ 15829 127
= 13805 15830
* 5 14095
+ 15832 112
subst 10643 583 15833 2141 10752
* 17 14130
+ 15835 127
+ 15836 1
= 15837 15830
* 14130 5
= 1 15839
refl 14679
law 15841
subst 15840 14679 17 2141 15842
subst 2268 17 14679 15843 2843
+ 15836 15839
= 15845 1
* 1 8798
+ 5825 112
+ 8799 15848
+ 5 15849
+ 9326 15850
+ 15847 15851
+ 1 15852
= 1 15830
= 15830 1
+ 8799 5825
+ 5 15856
+ 9326 15857
+ 15847 15858
+ 1 15859
+ 15860 112
+ 8819 5827
+ 17 15862
+ 6653 15863
+ 10034 15864
+ 5 15865
+ 15866 127
= 15867 1
+ 15859 112
+ 1 15869
+ 15865 127
+ 5 15871
= 15872 8
= 15871 1
+ 15858 112
+ 15847 15875
+ 15864 127
+ 10034 15877
+ 10034 1
= 15878 15879
= 15877 1
+ 15857 112
+ 9326 15882
+ 15863 127
+ 6653 15884
+ 6653 1
= 15885 15886
= 15884 1
+ 15856 112
+ 5 15889
+ 15862 127
+ 17 15891
= 15892 25
+ 15862 1
+ 5827 1
+ 8819 15895
= 15894 15896
+ 8956 5
+ 15898 1
+ 8956 8
= 15899 15900
all 15901
spec 23 8799 2141
spec 15902 5825 15903
spec 15897 112 15904
refl 15890
law 15906
subst 15893 15889 15849 15905 15907
+ 15863 1
+ 17 15894
= 15909 15910
+ 112 8
= 159 15912
all 15913
spec 23 5 2141
spec 15914 15856 15915
spec 15911 112 15916
subst 15888 15890 15850 15908 15917
refl 15883
law 15919
subst 15887 15882 15850 15918 15920
+ 15864 1
+ 6653 15909
= 15922 15923
+ 6655 5
+ 15925 1
+ 6655 8
= 15926 15927
all 15928
spec 23 9326 2141
spec 15929 15857 15930
spec 15924 112 15931
subst 15881 15883 15851 15921 15932
refl 15876
law 15934
subst 15880 15875 15851 15933 15935
+ 15865 1
+ 10034 15922
= 15937 15938
+ 10041 5
+ 15940 1
+ 10041 8
= 15941 15942
all 15943
spec 23 15847 2141
spec 15944 15858 15945
spec 15939 112 15946
subst 15874 15876 15852 15936 15947
refl 15870
law 15949
subst 15873 15869 15852 15948 15950
+ 15866 1
+ 5 15937
= 15952 15953
spec 23 1 2141
spec 22 15859 15955
spec 15954 112 15956
subst 15868 15870 15853 15951 15957
= 15830 10935
= 15829 1
+ 8798 435
+ 51 15961
* 13 15962
+ 5 17
+ 8790 583
+ 51 15965
* 15964 15966
= 15967 1
+ 15847 9326
+ 1 15969
+ 15970 15857
+ 10034 6653
+ 5 15972
+ 15973 15863
= 15974 1
+ 15969 15857
+ 1 15976
+ 15972 15863
+ 5 15978
= 15979 8
+ 15972 1
+ 10034 15886
= 15981 15982
spec 15944 9326 15945
spec 15983 15857 15984
refl 15977
law 15986
subst 15980 15976 15859 15985 15987
+ 15973 1
+ 5 15981
= 15989 15990
spec 22 15969 15955
spec 15991 15857 15992
subst 15975 15977 15860 15988 15993
* 1 15962
* 5 15962
+ 15995 15996
* 5 15966
* 17 15966
+ 15998 15999
= 16000 1
+ 15970 15996
+ 15973 15999
= 16003 15989
= 15999 1
* 5 15961
+ 5667 16006
* 17 51
* 17 15965
+ 16008 16009
= 16010 1
+ 5 16006
+ 17 16009
= 16013 25
+ 8790 1
* 17 16015
+ 8819 70
= 16016 16017
spec 9982 8798 9983
spec 16018 435 16019
refl 16012
law 16021
subst 16014 16006 15856 16020 16022
+ 1 16009
= 16010 16024
spec 53 5 2141
refl 16007
law 16027
subst 16025 5667 5 16026 16028
subst 16011 16012 15857 16023 16029
* 17 302
+ 16008 70
= 16031 16032
spec 9982 51 9983
spec 16033 15961 16034
subst 16005 16007 15857 16030 16035
refl 16002
law 16037
subst 16004 15996 15857 16036 16038
+ 1 15999
= 16000 16040
= 15998 1
* 1 15961
+ 52 16043
* 5 15965
+ 5667 16045
= 16046 1
+ 1 16043
+ 5 16045
= 16049 8
* 5 16015
+ 10034 59
= 16051 16052
spec 74 1 2141
spec 73 8798 16054
spec 16053 435 16055
refl 16048
law 16057
subst 16050 16043 15969 16056 16058
+ 1 16045
= 16046 16060
refl 16044
law 16062
subst 16061 52 1 5670 16063
subst 16047 16048 15970 16059 16064
* 5 302
+ 5667 59
= 16066 16067
spec 73 51 16054
spec 16068 15961 16069
subst 16042 16044 15970 16065 16070
refl 15997
law 16072
subst 16041 15995 15970 16071 16073
subst 16001 16002 15971 16039 16074
* 15964 1
+ 59 70
= 16076 16077
spec 80 1 2141
spec 79 5 16079
spec 16078 15962 16080
subst 15968 15997 15971 16075 16081
subst 15968 15971 15860 15994 16082
* 13 14095
* 15964 14130
= 16085 16076
= 14130 1
+ 15961 51
+ 15965 51
= 16089 1
+ 8798 7924
+ 8790 302
+ 51 16015
= 16092 16093
+ 8821 8
+ 8821 1
+ 5 16096
= 16095 16097
all 16098
spec 34 8798 2141
spec 16099 51 16100
spec 16094 435 16101
+ 8798 7953
+ 8790 7819
= 16104 16015
refl 16103
law 16106
subst 16105 7953 7924 7956 16107
+ 15965 1
+ 8790 1104
= 16109 16110
+ 8821 5
+ 16112 1
= 16113 16095
all 16114
spec 23 8798 2141
spec 16115 435 16116
spec 16111 51 16117
subst 16090 16103 16091 16108 16118
subst 16090 16091 15962 16102 16119
s 15961
= 1 16089
+ 15961 0
s 16123
+ 15965 0
s 16125
= 16126 193
add0 15961
law 16128
refl 16124
law 16130
subst 16127 16123 15961 16129 16131
addS 15961 0
law 16133
subst 16090 16124 16121 16132 16134
refl 16088
law 16136
subst 16122 16088 16121 16135 16137
= 14130 193
= 14129 1
+ 51 127
* 16141 435
* 7924 583
= 16143 1
+ 435 8798
spec 7954 8798 7955
+ 15509 8798
* 51 583
+ 16148 8790
+ 1 8790
= 16149 16150
spec 56 435 2141
refl 16147
law 16153
subst 16151 15509 435 16152 16154
= 9989 9991
spec 8215 127 8216
spec 16156 435 16157
subst 16144 16147 16145 16155 16158
subst 16144 16145 15961 16146 16159
= 14129 5818
= 634 1
+ 127 51
spec 10443 51 10444
= 1 7953
= 7953 1
s 5494
= 7960 193
add0 127
law 16169
refl 16167
law 16171
subst 16168 5494 127 16170 16172
addS 127 0
law 16174
subst 16166 16167 632 16173 16175
refl 16163
law 16177
subst 16165 16163 632 16176 16178
subst 16162 16163 16141 16164 16179
refl 14094
law 16181
subst 16161 632 16141 16180 16182
subst 16140 16142 15961 16160 16183
refl 14095
law 16185
subst 16139 14094 15961 16184 16186
subst 16087 16121 16088 16138 16187
subst 16087 16088 15962 16120 16188
refl 16084
law 16190
subst 16086 14095 15962 16189 16191
= 15829 14135
spec 15365 1 15366
refl 15825
law 16195
subst 16193 8 13 16194 16196
subst 15960 16084 15963 16192 16197
subst 15960 15963 15860 16083 16198
refl 15826
law 16200
subst 15959 15825 15860 16199 16201
subst 15855 15861 15853 15958 16202
subst 15854 15826 15853 16203 16201
+ 15850 15970
+ 5827 127
+ 8819 16206
+ 17 16207
+ 16208 15973
= 16209 1
+ 9326 15849
+ 15847 16211
+ 1 16212
+ 5 16213
+ 6653 16207
+ 10034 16215
+ 5 16216
+ 17 16217
= 16218 1
+ 5 16212
+ 1 16220
+ 17 16216
+ 5 16222
= 16223 8
= 16222 1
+ 5 16211
+ 15847 16226
+ 17 16215
+ 10034 16228
= 16229 15879
+ 17 15886
+ 6653 25
= 16231 16232
+ 5 113
= 15912 16234
all 16235
spec 34 5 2141
spec 16236 9326 16237
spec 16233 15849 16238
refl 16227
law 16240
subst 16230 16226 15851 16239 16241
+ 17 15879
+ 10034 25
= 16243 16244
spec 16236 15847 16237
spec 16245 16211 16246
subst 16225 16227 15852 16242 16247
refl 16221
law 16249
subst 16224 16220 15852 16248 16250
spec 16236 1 16237
spec 32 16212 16252
subst 16219 16221 15853 16251 16253
+ 15849 15970
+ 5 16255
+ 16207 15973
+ 17 16257
= 16258 25
= 16257 1
+ 9326 15848
+ 15847 16261
+ 1 16262
+ 8799 16263
+ 6653 16206
+ 10034 16265
+ 5 16266
+ 8819 16267
= 16268 1
+ 8799 16262
+ 1 16270
+ 8819 16266
+ 5 16272
= 16273 8
= 16272 1
+ 8799 16261
+ 15847 16276
+ 8819 16265
+ 10034 16278
= 16279 15879
+ 8819 15886
+ 8819 1
+ 6653 16282
= 16281 16283
+ 8956 1
+ 5 16285
= 15900 16286
all 16287
spec 34 8799 2141
spec 16288 9326 16289
spec 16284 15848 16290
refl 16277
law 16292
subst 16280 16276 16211 16291 16293
+ 8819 15879
+ 10034 16282
= 16295 16296
spec 16288 15847 16289
spec 16297 16261 16298
subst 16275 16277 16212 16294 16299
refl 16271
law 16301
subst 16274 16270 16212 16300 16302
+ 8819 8
+ 5 16282
= 16304 16305
spec 16288 1 16289
spec 16306 16262 16307
subst 16269 16271 16213 16303 16308
+ 15848 15970
+ 8799 16310
+ 16206 15973
+ 8819 16312
= 16313 16282
= 16312 1
+ 9326 112
+ 15847 16316
+ 1 16317
+ 5825 16318
+ 6653 127
+ 10034 16320
+ 5 16321
+ 5827 16322
= 16323 1
+ 5825 16317
+ 1 16325
+ 5827 16321
+ 5 16327
= 16328 8
= 16327 1
+ 5825 16316
+ 15847 16331
+ 5827 16320
+ 10034 16333
= 16334 15879
+ 5827 15886
+ 6653 15895
= 16336 16337
+ 8244 8
+ 5 8260
= 16339 16340
all 16341
spec 34 5825 2141
spec 16342 9326 16343
spec 16338 112 16344
refl 16332
law 16346
subst 16335 16331 16261 16345 16347
+ 5827 15879
+ 10034 15895
= 16349 16350
spec 16342 15847 16343
spec 16351 16316 16352
subst 16330 16332 16262 16348 16353
refl 16326
law 16355
subst 16329 16325 16262 16354 16356
+ 5827 8
+ 5 15895
= 16358 16359
spec 16342 1 16343
spec 16360 16317 16361
subst 16324 16326 16263 16357 16362
+ 112 15970
+ 5825 16364
+ 127 15973
+ 5827 16366
= 16367 15895
= 16366 1
+ 112 15969
+ 1 16370
+ 127 15972
+ 5 16372
= 16373 8
= 16372 1
+ 112 9326
+ 15847 16376
+ 127 6653
+ 10034 16378
= 16379 15879
= 128 10935
spec 15 112 2141
spec 16381 9326 16382
refl 16377
law 16384
subst 16380 16376 16316 16383 16385
+ 127 15879
+ 10034 128
= 16387 16388
+ 435 8
+ 5 2149
= 16390 16391
all 16392
spec 34 112 2141
spec 16393 15847 16394
spec 16389 9326 16395
subst 16375 16377 16317 16386 16396
refl 16371
law 16398
subst 16374 16370 16317 16397 16399
+ 5 128
= 8288 16401
spec 16393 1 16394
spec 16402 15969 16403
subst 16369 16371 16318 16400 16404
refl 16365
law 16406
subst 16368 16364 16318 16405 16407
+ 16206 1
+ 5827 128
= 16409 16410
+ 8244 5
+ 16412 1
= 16413 16339
all 16414
spec 23 5825 2141
spec 16415 112 16416
spec 16411 15970 16417
subst 16315 16365 16319 16408 16418
subst 16315 16319 16263 16363 16419
refl 16311
law 16421
subst 16314 16310 16263 16420 16422
+ 16207 1
+ 8819 16409
= 16424 16425
spec 15902 15848 15903
spec 16426 15970 16427
subst 16260 16311 16264 16423 16428
subst 16260 16264 16213 16309 16429
refl 16256
law 16431
subst 16259 16255 16213 16430 16432
+ 16208 1
+ 17 16424
= 16434 16435
spec 15914 15849 15915
spec 16436 15970 16437
subst 16210 16256 16214 16433 16438
subst 16210 16214 15853 16254 16439
+ 15850 14679
+ 16208 15839
= 16442 16434
= 15839 1
* 15962 1
* 15966 5
= 16446 1
* 15961 1
+ 55 16448
* 15965 5
+ 233 16450
= 16451 1
+ 1 16448
+ 5 16450
= 16454 8
= 16450 1
* 8798 1
+ 16457 9334
* 8790 5
+ 16459 6661
= 16460 1
+ 15847 9334
+ 10034 6661
= 16463 15879
refl 16462
law 16465
subst 16464 9334 9326 9339 16466
= 16460 9998
= 16459 1
* 127 9326
* 435 6653
= 16471 1
* 9375 435
* 5825 1
* 5 9334
= 16474 16475
spec 85 127 9331
spec 16476 435 16477
* 3006 435
* 5838 583
= 16480 5818
= 9334 9326
spec 66 127 2141
spec 16482 1 16483
refl 16479
law 16485
subst 16481 3006 9375 16484 16486
= 1 16480
spec 9713 1 9714
spec 9282 435 16489
subst 16488 16479 16470 16490 16486
subst 16472 16479 16473 16487 16491
subst 16472 16473 15847 16478 16492
* 127 9334
* 435 6661
= 16495 9334
refl 16494
law 16497
subst 16496 9334 9326 9339 16498
spec 10208 1 10209
subst 16469 16494 16470 16499 16500
subst 16469 16470 15847 16493 16501
refl 16458
law 16503
subst 16468 16457 15847 16502 16504
subst 16461 16462 15969 16467 16505
* 15965 1
+ 10206 5792
= 16507 16508
* 16112 1
+ 10232 59
= 16510 16511
all 16512
spec 80 8798 2141
spec 16513 435 16514
spec 16509 1 16515
subst 16456 16458 15969 16506 16516
refl 16453
law 16518
subst 16455 16448 15969 16517 16519
+ 1 16450
= 16451 16521
refl 16449
law 16523
subst 16522 55 1 10000 16524
subst 16452 16453 15970 16520 16525
* 15966 1
+ 55 16507
= 16527 16528
spec 8215 15961 8216
spec 16529 1 16530
subst 16447 16449 15970 16526 16531
= 15839 64
subst 16533 14095 15962 16189 15842
subst 16444 16445 15970 16532 16534
refl 16441
law 16536
subst 16443 14679 15970 16535 16537
+ 1 15839
= 15845 16539
= 15836 1
= 15836 10935
= 15835 1
= 15835 70
refl 15832
law 16545
subst 16544 14095 15962 16189 16546
subst 16543 15996 15857 16036 16547
refl 15833
law 16549
subst 16542 15832 15857 16548 16550
subst 16541 15882 15850 15918 16551
+ 15833 14679
refl 16553
law 16554
subst 16540 15833 15850 16552 16555
subst 15846 16441 16205 16538 16556
subst 15846 16205 15853 16440 16557
subst 15846 15853 15826 16204 16558
subst 15838 14679 17 15844 16559
subst 15831 15833 583 15834 16560
mp 15827 15828 16561
intro 16562
mp 15824 2141 16563
intro 16564
gen 16565
mp 15819 2141 16566
intro 16567
dne 16568
mp 15816 2141 16569
intro 16570
gen 16571
mp 536 15811 16572
intro 16573
dne 16574
mp 550 15805 16575
intro 16576
intro 16577
intro 16578
gen 16579
gen 16580
gen 16581
gen 16582
gen 16583
mp 560 15798 16584
intro 16585
+ 2917 17
* 737 16587
+ 112 16588
= 16589 1
* 1 5810
* 112 112
* 17 16592
* 1 16593
+ 17 5810
+ 5 16595
+ 16594 16596
+ 16591 16597
+ 8786 16598
+ 64 16599
* 5 16587
+ 16601 112
* 16602 632
+ 16603 17
= 1 16604
= 16604 1
+ 16594 16595
+ 16591 16607
+ 8786 16608
+ 64 16609
+ 16610 5
* 112 127
* 5 16612
* 127 127
* 112 16614
* 5 16615
+ 112 16612
+ 16616 16617
+ 16613 16618
+ 8832 16619
+ 5808 16620
+ 16621 17
= 16622 1
+ 16609 5
+ 64 16624
+ 16620 17
+ 5808 16626
= 16627 9550
= 16626 1
+ 16608 5
+ 8786 16630
+ 16619 17
+ 8832 16632
= 16633 8861
= 16632 1
+ 16607 5
+ 16591 16636
+ 16618 17
+ 16613 16638
+ 16613 1
= 16639 16640
= 16638 1
+ 16595 5
+ 16594 16643
+ 16617 17
+ 16616 16645
+ 16616 1
= 16646 16647
= 16645 1
+ 5 5810
+ 17 16650
+ 112 25
+ 17 113
= 16652 16653
all 16402
spec 34 17 2141
spec 16655 5 16656
spec 16654 5810 16657
+ 17 9528
+ 16612 17
+ 112 16660
= 16661 113
+ 16612 1
+ 1 16612
= 16663 16664
spec 15 5810 2141
spec 16665 5 16666
refl 16659
law 16668
subst 16662 9528 16650 16667 16669
+ 16617 1
+ 112 16663
= 16671 16672
spec 8290 5810 8291
spec 16673 5 16674
subst 16649 16659 16651 16670 16675
subst 16649 16651 16596 16658 16676
refl 16644
law 16678
subst 16648 16643 16596 16677 16679
+ 16618 1
+ 16616 16671
= 16681 16682
* 435 435
* 127 16684
* 17 16685
+ 16686 5
+ 16687 1
+ 16686 8
= 16688 16689
all 16690
spec 23 16594 2141
spec 16691 16595 16692
spec 16683 5 16693
subst 16642 16644 16597 16680 16694
refl 16637
law 16696
subst 16641 16636 16597 16695 16697
+ 16619 1
+ 16613 16681
= 16699 16700
* 17 8798
+ 16702 5
+ 16703 1
+ 16702 8
= 16704 16705
all 16706
spec 23 16591 2141
spec 16707 16607 16708
spec 16701 5 16709
subst 16635 16637 16598 16698 16710
refl 16631
law 16712
subst 16634 16630 16598 16711 16713
+ 16620 1
+ 8832 16699
= 16715 16716
spec 9237 16608 9238
spec 16717 5 16718
subst 16629 16631 16599 16714 16719
refl 16625
law 16721
subst 16628 16624 16599 16720 16722
+ 16621 1
+ 5808 16715
= 16724 16725
spec 10463 16609 10464
spec 16726 5 16727
subst 16623 16625 16600 16723 16728
= 16604 42
= 16603 1
+ 16591 17
+ 64 16732
+ 51 112
* 16733 16734
+ 16613 112
+ 5808 16736
* 16737 16141
= 16738 1
+ 64 8786
+ 16740 16608
+ 5808 8832
+ 16742 1
+ 5808 8861
= 16743 16744
spec 10463 8786 10464
spec 16745 16608 16746
* 64 16734
* 16732 16734
+ 16748 16749
* 5808 16141
* 16736 16141
+ 16751 16752
= 16753 1
+ 16740 16749
+ 16742 16752
= 16756 16743
= 16752 1
+ 16591 16594
+ 16759 16595
+ 16613 16616
+ 16761 1
+ 16613 16647
= 16762 16763
spec 16707 16594 16708
spec 16764 16595 16765
* 16591 16734
* 17 16734
+ 16767 16768
* 16613 16141
* 112 16141
+ 16770 16771
= 16772 1
+ 16759 16768
+ 16761 16771
= 16775 16762
= 16771 1
+ 16008 5810
* 112 51
+ 16779 16612
= 16780 16664
spec 53 17 2141
refl 16778
law 16783
subst 16781 16008 17 16782 16784
* 112 302
+ 16779 324
= 16786 16787
* 127 8
* 127 5
+ 16790 3006
= 16789 16791
all 16792
spec 74 17 2141
spec 16793 51 16794
spec 16788 112 16795
subst 16777 16778 16595 16785 16796
refl 16774
law 16798
subst 16776 16768 16595 16797 16799
+ 1 16771
= 16772 16801
= 16770 1
* 16591 51
* 16591 112
+ 16804 16805
* 16613 51
* 16613 127
+ 16807 16808
= 16809 1
+ 16591 16805
+ 16613 16808
= 16812 16640
= 16808 1
* 5810 112
* 1 16815
* 16612 127
* 5 16817
= 16818 59
* 16612 1
* 112 3006
= 16820 16821
* 16790 1
* 127 59
= 16823 16824
all 16825
spec 86 17 2141
spec 16826 112 16827
spec 16822 112 16828
refl 16816
law 16830
subst 16819 16815 16593 16829 16831
* 16613 1
* 5 16820
= 16833 16834
spec 85 5810 9331
spec 16835 112 16836
subst 16814 16816 16594 16832 16837
refl 16811
law 16839
subst 16813 16805 16594 16838 16840
+ 1 16808
= 16809 16842
spec 53 16591 2141
refl 16806
law 16845
subst 16843 16804 16591 16844 16846
subst 16810 16811 16759 16841 16847
* 16613 302
+ 16807 16833
= 16849 16850
* 16702 8
* 16702 5
* 16702 1
+ 16853 16854
= 16852 16855
all 16856
spec 74 16591 2141
spec 16857 51 16858
spec 16851 112 16859
subst 16803 16806 16759 16848 16860
refl 16769
law 16862
subst 16802 16767 16759 16861 16863
subst 16773 16774 16760 16800 16864
* 16736 1
+ 16833 324
= 16866 16867
* 16703 1
+ 16854 59
= 16869 16870
all 16871
spec 80 16591 2141
spec 16872 17 16873
spec 16868 16734 16874
subst 16758 16769 16760 16865 16875
subst 16758 16760 16608 16766 16876
refl 16755
law 16878
subst 16757 16749 16608 16877 16879
+ 1 16752
= 16753 16881
= 16751 1
* 64 51
+ 16884 9475
* 5808 51
+ 16886 9478
= 16887 1
+ 64 9475
+ 5808 9478
= 16890 9550
refl 16889
law 16892
subst 16891 9475 8786 9520 16893
+ 1 9478
= 16887 16895
spec 53 64 2141
refl 16885
law 16898
subst 16896 16884 64 16897 16899
subst 16888 16889 16740 16894 16900
* 5808 302
+ 16886 9516
= 16902 16903
spec 10423 51 10424
spec 16904 112 16905
subst 16883 16885 16740 16901 16906
refl 16750
law 16908
subst 16882 16748 16740 16907 16909
subst 16754 16755 16741 16880 16910
* 16737 1
+ 9516 16866
= 16912 16913
spec 9532 16732 9533
spec 16914 16734 16915
subst 16739 16750 16741 16911 16916
subst 16739 16741 16610 16747 16917
* 16733 369
* 16737 632
= 16920 16912
= 632 1
+ 112 51
spec 16381 51 16382
= 1 16163
= 16163 1
s 5437
= 16167 193
add0 112
law 16929
refl 16927
law 16931
subst 16928 5437 112 16930 16932
addS 112 0
law 16934
subst 16926 16927 369 16933 16935
refl 16923
law 16937
subst 16925 16923 369 16936 16938
subst 16922 16923 16734 16924 16939
refl 16919
law 16941
subst 16921 369 16734 16940 16942
* 1 632
= 16603 16944
= 16602 1
+ 64 16591
+ 16947 17
+ 5808 16613
+ 16949 1
+ 5808 16640
= 16950 16951
spec 10463 16591 10464
spec 16952 17 16953
= 16602 13805
= 16601 1
* 1 16650
* 5 25
+ 5808 59
= 16958 16959
spec 73 5 16054
spec 16960 5810 16961
= 16601 59
= 16587 1
= 16587 42
= 3006 9375
spec 66 112 2141
spec 16966 17 16967
refl 516
law 16969
subst 16965 419 5810 16968 16970
subst 16964 9528 16650 16667 16971
refl 519
law 16973
subst 16963 516 16650 16972 16974
subst 16956 16957 16947 16962 16975
refl 520
law 16977
subst 16955 519 16947 16976 16978
subst 16946 16948 16733 16954 16979
refl 521
law 16981
subst 16945 520 16733 16980 16982
subst 16731 16919 16735 16943 16983
subst 16731 16735 16610 16918 16984
refl 522
law 16986
subst 16730 521 16610 16985 16987
subst 16606 16611 16600 16729 16988
subst 16605 522 16600 16989 16987
+ 16594 16650
+ 16591 16991
+ 8786 16992
+ 64 16993
+ 17 16994
+ 17 16612
+ 16616 16996
+ 16613 16997
+ 8832 16998
+ 5808 16999
+ 112 17000
= 17001 1
+ 17 16993
+ 64 17003
+ 112 16999
+ 5808 17005
= 17006 9550
= 17005 1
+ 17 16992
+ 8786 17009
+ 112 16998
+ 8832 17011
= 17012 8861
= 17011 1
+ 17 16991
+ 16591 17015
+ 112 16997
+ 16613 17017
= 17018 16640
= 17017 1
+ 16594 16651
+ 112 16996
+ 16616 17022
= 17023 16647
refl 17021
law 17025
subst 17024 16651 16596 16658 17026
+ 112 16647
+ 16616 113
= 17028 17029
spec 16655 16594 16656
spec 17030 16650 17031
subst 17020 17021 16597 17027 17032
refl 17016
law 17034
subst 17019 17015 16597 17033 17035
+ 112 16640
+ 16613 113
= 17037 17038
spec 16655 16591 16656
spec 17039 16991 17040
subst 17014 17016 16598 17036 17041
refl 17010
law 17043
subst 17013 17009 16598 17042 17044
+ 112 8861
+ 8832 113
= 17046 17047
spec 16655 8786 16656
spec 17048 16992 17049
subst 17008 17010 16599 17045 17050
refl 17004
law 17052
subst 17007 17003 16599 17051 17053
+ 112 9550
+ 5808 113
= 17055 17056
spec 16655 64 16656
spec 17057 16993 17058
subst 17002 17004 16600 17054 17059
= 16589 113
= 16588 1
+ 1 5842
+ 51 17063
* 17064 16650
+ 5 8796
+ 51 17066
* 17067 16996
= 17068 1
+ 8786 16759
+ 64 17070
+ 16650 17071
+ 8832 16761
+ 5808 17073
+ 16996 17074
= 17075 1
+ 16594 5810
+ 16591 17077
+ 8786 17078
+ 64 17079
+ 5 17080
+ 16616 16612
+ 16613 17082
+ 8832 17083
+ 5808 17084
+ 17 17085
= 17086 1
+ 5 17079
+ 64 17088
+ 17 17084
+ 5808 17090
= 17091 9550
= 17090 1
+ 5 17078
+ 8786 17094
+ 17 17083
+ 8832 17096
= 17097 8861
= 17096 1
+ 5 17077
+ 16591 17100
+ 17 17082
+ 16613 17102
= 17103 16640
+ 17 16647
+ 16616 25
= 17105 17106
spec 16236 16594 16237
spec 17107 5810 17108
refl 17101
law 17110
subst 17104 17100 16991 17109 17111
+ 17 16640
+ 16613 25
= 17113 17114
spec 16236 16591 16237
spec 17115 17077 17116
subst 17099 17101 16992 17112 17117
refl 17095
law 17119
subst 17098 17094 16992 17118 17120
+ 17 8861
+ 8832 25
= 17122 17123
spec 16236 8786 16237
spec 17124 17078 17125
subst 17093 17095 16993 17121 17126
refl 17089
law 17128
subst 17092 17088 16993 17127 17129
+ 17 9550
+ 5808 25
= 17131 17132
spec 16236 64 16237
spec 17133 17079 17134
subst 17087 17089 16994 17130 17135
+ 5810 17071
+ 5 17137
+ 16612 17074
+ 17 17139
= 17140 25
= 17139 1
+ 5810 17070
+ 64 17143
+ 16612 17073
+ 5808 17145
= 17146 9550
= 17145 1
+ 5810 16759
+ 8786 17149
+ 16612 16761
+ 8832 17151
= 17152 8861
= 17151 1
+ 5810 16594
+ 16591 17155
+ 16612 16616
+ 16613 17157
= 17158 16640
spec 16665 16594 16666
refl 17156
law 17161
subst 17159 17155 17077 17160 17162
+ 16612 16640
+ 16613 16663
= 17164 17165
+ 8798 8
+ 8798 1
+ 5 17168
= 17167 17169
all 17170
spec 34 5810 2141
spec 17171 16591 17172
spec 17166 16594 17173
subst 17154 17156 17078 17163 17174
refl 17150
law 17176
subst 17153 17149 17078 17175 17177
+ 16612 8861
+ 8832 16663
= 17179 17180
spec 17171 8786 17172
spec 17181 16759 17182
subst 17148 17150 17079 17178 17183
refl 17144
law 17185
subst 17147 17143 17079 17184 17186
+ 16612 9550
+ 5808 16663
= 17188 17189
spec 17171 64 17172
spec 17190 17070 17191
subst 17142 17144 17080 17187 17192
refl 17138
law 17194
subst 17141 17137 17080 17193 17195
+ 16996 1
+ 17 16663
= 17197 17198
spec 15914 5810 15915
spec 17199 17071 17200
subst 17076 17138 17081 17196 17201
subst 17076 17081 16994 17136 17202
* 51 16650
* 17063 16650
+ 17204 17205
* 51 16996
* 17066 16996
+ 17207 17208
= 17209 1
+ 16650 17205
+ 16996 17208
= 17212 17197
= 17208 1
+ 8786 16594
+ 16947 17215
+ 8832 16616
+ 16949 17217
= 17218 1
+ 16591 17215
+ 64 17220
+ 16613 17217
+ 5808 17222
= 17223 9550
+ 16613 8861
+ 8832 16640
= 17225 17226
+ 16702 1
+ 5 17228
= 16705 17229
all 17230
spec 34 16591 2141
spec 17231 8786 17232
spec 17227 16594 17233
refl 17221
law 17235
subst 17224 17220 17070 17234 17236
spec 16952 17215 16953
subst 17219 17221 17071 17237 17238
* 5842 16650
+ 16957 17240
* 5 16996
* 8796 16996
+ 17242 17243
= 17244 1
+ 16947 17240
+ 16949 17243
= 17247 16950
= 17243 1
* 5842 5
* 5842 5810
+ 17250 17251
* 8796 17
* 8796 16612
+ 17253 17254
= 17255 1
+ 8786 17251
+ 8832 17254
= 17258 8861
= 17254 1
* 112 5810
* 1 17261
* 127 16612
* 5 17263
= 17264 59
= 17263 1
* 419 112
* 2917 127
= 17268 9375
refl 17267
law 17270
subst 17269 419 5810 16968 17271
= 1 17268
* 2917 1
* 127 324
= 17274 17275
spec 9283 17 9284
spec 17276 112 17277
subst 17273 17267 17261 17278 17271
subst 17266 17267 16815 17272 17279
subst 17266 16815 16593 16829 17280
refl 17262
law 17282
subst 17265 17261 16593 17281 17283
* 8796 1
* 5 3006
= 17285 17286
spec 85 112 9331
spec 17287 5810 17288
subst 17260 17262 16594 17284 17289
refl 17257
law 17291
subst 17259 17251 16594 17290 17292
+ 1 17254
= 17255 17294
= 17253 1
* 1 148
* 5 146
= 17298 59
spec 16966 5 16967
refl 17297
law 17301
subst 17299 148 8785 17300 17302
spec 17287 5 17288
subst 17296 17297 8786 17303 17304
refl 17252
law 17306
subst 17295 17250 8786 17305 17307
subst 17256 17257 17215 17293 17308
* 8796 25
+ 17253 17285
= 17310 17311
* 5803 8
* 5803 5
* 5803 1
+ 17314 17315
= 17313 17316
all 17317
spec 74 5842 2141
spec 17318 5 17319
spec 17312 5810 17320
subst 17249 17252 17215 17309 17321
refl 17246
law 17323
subst 17248 17240 17215 17322 17324
+ 1 17243
= 17244 17326
refl 17241
law 17328
subst 17327 16957 16947 16962 17329
subst 17245 17246 17216 17325 17330
* 17066 1
+ 59 17285
= 17332 17333
spec 79 5842 16079
spec 17334 16650 17335
subst 17214 17241 17216 17331 17336
subst 17214 17216 17071 17239 17337
refl 17211
law 17339
subst 17213 17205 17071 17338 17340
+ 1 17208
= 17209 17342
= 17207 1
* 51 5810
+ 233 17345
* 51 16612
+ 8151 17347
= 17348 1
+ 5 17345
+ 17 17347
= 17351 25
spec 56 5810 2141
refl 17350
law 17354
subst 17352 17345 5810 17353 17355
+ 1 17347
= 17348 17357
refl 17346
law 17359
subst 17358 233 5 9619 17360
subst 17349 17350 16650 17356 17361
* 51 25
+ 8151 55
= 17363 17364
spec 9452 5 9453
spec 17365 5810 17366
subst 17344 17346 16650 17362 17367
refl 17206
law 17369
subst 17343 17204 16650 17368 17370
subst 17210 17211 17072 17341 17371
* 17067 1
+ 55 17332
= 17373 17374
spec 8215 17063 8216
spec 17375 16650 17376
subst 17069 17206 17072 17372 17377
subst 17069 17072 16994 17203 17378
* 17064 516
* 17067 16587
= 17381 17373
refl 17380
law 17383
subst 17382 516 16650 16972 17384
* 1 16587
= 16588 17386
= 737 1
+ 17063 51
+ 17066 51
= 17390 1
+ 51 5842
+ 1 17392
+ 5 302
= 17394 7851
spec 34 1 2141
spec 33 51 17396
spec 17395 5842 17397
+ 5842 51
+ 1 17399
+ 8796 51
+ 5 17401
= 17402 8
+ 8796 1
+ 1 8796
= 17404 17405
spec 15 5842 2141
spec 17406 51 17407
refl 17400
law 17409
subst 17403 17399 17392 17408 17410
+ 17066 1
+ 5 17404
= 17412 17413
spec 22 5842 15955
spec 17414 51 17415
subst 17391 17400 17393 17411 17416
subst 17391 17393 17064 17398 17417
s 17063
= 1 17390
+ 17063 0
s 17421
+ 17066 0
s 17423
= 17424 193
add0 17063
law 17426
refl 17422
law 17428
subst 17425 17421 17063 17427 17429
addS 17063 0
law 17431
subst 17391 17422 17419 17430 17432
refl 17389
law 17434
subst 17420 17389 17419 17433 17435
= 737 193
= 639 1
* 16734 1
* 16141 5
= 17440 1
+ 55 324
+ 233 16790
= 17443 1
+ 1 324
+ 5 16790
= 17446 8
spec 16966 1 16967
refl 17445
law 17449
subst 17447 324 5842 17448 17450
+ 1 16790
= 17443 17452
refl 17442
law 17454
subst 17453 55 1 10000 17455
subst 17444 17445 17063 17451 17456
* 16141 1
+ 55 3006
= 17458 17459
spec 8215 112 8216
spec 17460 1 17461
subst 17441 17442 17063 17457 17462
= 639 64
refl 374
law 17465
subst 17464 369 16734 16940 17466
subst 17438 17439 17063 17463 17467
refl 515
law 17469
subst 17437 374 17063 17468 17470
subst 17388 17419 17389 17436 17471
subst 17388 17389 17064 17418 17472
refl 517
law 17474
subst 17387 515 17064 17473 17475
subst 17062 17380 17065 17385 17476
subst 17062 17065 16994 17379 17477
refl 518
law 17479
subst 17061 517 16994 17478 17480
subst 16590 16995 16600 17060 17481
subst 16590 16600 522 16990 17482
gen 17483
gen 17484
gen 17485
gen 17486
mp 527 16586 17487
intro 17488
imp 494 15392
all 17490
imp 17491 89
all 17492
imp 17493 89
imp 204 17494
all 17495
spec 17495 1 2141
spec 92 1 2141
mp 92 17497 17498
intro 17499
imp 373 15392
all 17501
imp 17502 89
all 17503
imp 17504 89
imp 450 17505
imp 17495 17506
all 17507
imp 1230 505
all 17509
imp 17510 89
all 17511
imp 17512 89
imp 97 17513
ind 17495
* 6 112
s 17516
* 17517 1
* 253 0
s 17519
= 17518 17520
imp 17521 89
all 17522
imp 17523 89
imp 1230 17524
all 17525
spec 17511 0 2141
spec 181 1 2141
imp 97 186
imp 251 17529
all 12340
spec 125 193 2141
spec 17531 0 17532
spec 17530 1 17533
mp 1230 17534 2141
mp 97 17535 3378
mp 180 17528 17536
intro 17537
dne 17538
intro 17539
gen 17540
mp 17526 17527 17541
intro 17542
intro 17543
mp 17514 17515 17544
spec 14638 5 14639
mp 102 17546 14641
mp 450 17547 2141
mp 204 2141 17548
* 14130 17
s 17550
= 15402 17551
imp 17552 89
all 17553
imp 17554 89
imp 5243 17555
all 17556
imp 17557 89
all 17558
imp 17559 89
* 455 5
= 17561 15593
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
* 585 5
= 17568 15604
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 5202 17575
imp 5035 17576
imp 14128 17577
imp 14121 17578
imp 13690 14178
imp 315 17580
all 17581
* 756 5
s 15629
= 17583 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 450 17591
imp 3503 17592
imp 17582 17593
imp 14174 17594
all 17595
= 302 590
imp 17597 89
all 17598
imp 17599 89
= 59 761
imp 17601 89
all 17602
imp 17603 89
imp 434 17604
imp 315 17605
all 17606
* 789 5
* 13414 1
s 17609
= 17608 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
all 17615
imp 17616 89
imp 450 17617
imp 446 17618
imp 17607 17619
imp 17600 17620
all 17621
all 17622
spec 471 112 2141
spec 17623 17 17624
spec 17596 17 17625
spec 17579 5 17626
mp 430 17627 2141
mp 442 17628 2141
spec 92 17 2141
mp 4979 17629 17630
mp 811 17631 2141
= 7 634
imp 17633 89
all 17634
imp 17635 89
* 15734 17
s 17637
= 15766 17638
imp 17639 89
all 17640
imp 17641 89
imp 17636 17642
all 17643
imp 17644 89
all 17645
imp 17646 89
= 7 844
imp 17648 89
all 17649
imp 17650 89
* 14391 1
* 14422 17
s 17653
= 17652 17654
imp 17655 89
all 17656
imp 17657 89
imp 17651 17658
all 17659
imp 17660 89
all 17661
imp 17662 89
* 127 17638
+ 17664 17
* 15734 17665
s 17666
= 15766 17667
imp 17668 89
all 17669
imp 17670 89
imp 17636 17671
all 17672
* 17 15593
+ 17674 1
spec 17661 17675 2141
* 789 1
= 17677 5
imp 17678 89
all 17679
imp 17680 89
s 15839
* 15451 17682
* 112 17682
+ 17684 5
* 14130 17685
s 17686
= 1 17667
* 15734 1
s 17689
* 127 17690
+ 17691 1
* 15734 17692
s 17693
* 15736 17690
= 17694 17695
* 14422 1
s 17697
* 5 17698
+ 17699 1
* 14422 17700
s 17701
* 14422 5
s 17703
* 17704 17698
= 17702 17705
all 17706
spec 482 14130 2141
spec 17707 112 17708
spec 17696 5 17709
refl 17687
law 17711
subst 17688 17687 17683 17710 17712
imp 3771 89
* 15736 17638
= 15766 17715
imp 17716 89
all 17717
imp 17718 89
* 14422 435
s 17720
= 17677 17721
imp 17722 89
all 17723
imp 17724 89
* 17721 5
= 17677 17726
imp 17727 89
all 17728
imp 17729 89
imp 17725 17730
= 15686 17
imp 17732 89
all 17733
imp 17734 89
= 15686 69
imp 17736 89
all 17737
imp 17738 89
imp 17735 17739
all 17740
* 193 583
s 17742
spec 335 17743 2141
spec 17741 15451 17744
spec 17731 17682 17745
= 7 435
imp 17747 89
all 17748
imp 17749 89
= 17652 17721
imp 17751 89
all 17752
imp 17753 89
imp 15763 17754
spec 17755 1 2141
spec 209 127 15339
spec 338 1 2141
spec 337 127 17758
mp 17636 17759 2141
mp 4379 17757 17760
mp 17714 17761 2141
mp 17750 17756 17762
mp 15770 17746 17763
mp 17719 2141 17764
intro 17765
* 14422 112
s 17767
* 17721 17768
= 17652 17769
imp 17770 89
all 17771
imp 17772 89
subst 3008 1 127 2141 3160
* 844 761
s 17775
* 17776 1
= 17777 5
imp 17778 89
all 17779
imp 17780 89
* 17682 15451
= 1 17715
* 15736 1
* 1 15736
= 17784 17785
spec 66 15451 2141
spec 17786 17682 17787
refl 17683
law 17789
subst 17783 17683 17782 17788 17790
* 13384 1
= 17792 17638
imp 17793 89
all 17794
imp 17795 89
= 17777 17768
imp 17797 89
all 17798
imp 17799 89
* 17768 5
= 17777 17801
imp 17802 89
all 17803
imp 17804 89
imp 17800 17805
* 938 794
s 17807
* 17808 1
= 17809 17
imp 17810 89
all 17811
imp 17812 89
= 17809 69
imp 17814 89
all 17815
imp 17816 89
imp 17813 17817
all 17818
spec 335 13355 2141
spec 17819 17682 17820
spec 17806 15451 17821
* 13355 17
= 17823 17682
spec 17794 17 2141
mp 17824 17825 2141
intro 17826
mp 17796 17822 17827
subst 17781 17782 17683 17791 17828
subst 17773 127 1 17774 17829
mp 17719 2141 17830
intro 17831
mp 17714 17766 17832
intro 17833
dne 17834
subst 17681 17683 17687 17713 17835
intro 17836
gen 17837
mp 17673 17676 17838
intro 17839
mp 17663 2141 17840
intro 17841
gen 17842
mp 17564 2141 17843
intro 17844
dne 17845
mp 17647 2141 17846
intro 17847
gen 17848
mp 17567 17632 17849
intro 17850
dne 17851
mp 17560 2141 17852
intro 17853
gen 17854
mp 17493 17549 17855
intro 17856
dne 17857
intro 17858
intro 17859
gen 17860
mp 17508 17545 17861
mp 17496 17500 17862
intro 17863
intro 17864
gen 17865
gen 17866
mp 514 17489 17867
intro 17868
s 148
* 17 17870
+ 17871 5
* 112 17872
s 17873
= 17874 1
* 17 17
* 5 17876
* 1 17877
+ 9561 5808
+ 17878 17879
+ 51 17880
s 419
* 17882 17870
= 1 17883
= 17883 1
+ 51 5808
+ 51 9561
* 17886 17887
+ 51 5810
+ 51 8785
* 17889 17890
= 17891 1
+ 17878 5808
+ 17887 17893
* 5 16593
+ 17895 5810
+ 17890 17896
= 17897 1
+ 9561 17893
+ 51 17899
+ 8785 17896
+ 51 17901
= 17902 302
+ 17895 1
+ 8785 17904
+ 8785 1
+ 17895 17906
= 17905 17907
+ 8831 8
+ 8831 1
+ 5 17910
= 17909 17911
all 17912
spec 34 9561 2141
spec 17913 17878 17914
spec 17908 5808 17915
refl 17900
law 17917
subst 17903 17899 17880 17916 17918
+ 17890 1
+ 51 17906
= 17920 17921
spec 7853 9561 7854
spec 17922 17893 17923
subst 17898 17900 17881 17919 17924
* 51 17887
* 5808 17887
+ 17926 17927
* 51 17890
* 5810 17890
+ 17929 17930
= 17931 1
+ 17887 17927
+ 17890 17930
= 17934 17920
= 17930 1
+ 5808 17878
+ 5810 1
+ 1 5810
= 17938 17939
spec 15 5808 2141
spec 17940 17878 17941
* 5808 9561
+ 16886 17943
* 5810 51
* 5810 8785
+ 17945 17946
= 17947 1
+ 5808 17943
+ 5810 17946
= 17950 17938
= 17946 1
* 1 17876
* 5 17953
* 5 16592
* 17 17955
= 17956 1
* 64 17876
spec 9518 17876 9519
* 59 17876
* 69 16592
* 1 16592
= 17961 17962
refl 17960
law 17964
subst 17963 59 64 9564 17965
= 1 17961
spec 84 17876 9569
subst 17967 17960 17954 17968 17965
subst 17957 17960 17958 17966 17969
subst 17957 17958 17878 17959 17970
* 17 9561
* 5 17972
* 112 8785
* 17 17974
= 17975 70
= 17974 1
* 9561 17
* 8785 1
* 5 324
= 17979 17980
spec 85 17 9331
spec 17981 17 17982
* 70 17
* 148 112
= 17985 5842
spec 5865 1 5866
refl 17984
law 17988
subst 17986 70 9561 17987 17989
= 1 17985
spec 16826 1 16827
spec 5833 17 17992
subst 17991 17984 17972 17993 17989
subst 17977 17984 17978 17990 17994
subst 17977 17978 17953 17983 17995
refl 17973
law 17997
subst 17976 17972 17953 17996 17998
spec 5876 9561 5877
subst 17952 17973 17954 17999 18000
subst 17952 17954 17878 17971 18001
refl 17949
law 18003
subst 17951 17943 17878 18002 18004
+ 1 17946
= 17947 18006
spec 53 5808 2141
refl 17944
law 18009
subst 18007 16886 5808 18008 18010
subst 17948 17949 17937 18005 18011
* 5810 302
+ 17945 5874
= 18013 18014
* 16612 8
* 16612 5
+ 18017 16820
= 18016 18018
all 18019
spec 74 5808 2141
spec 18020 51 18021
spec 18015 9561 18022
subst 17936 17944 17937 18012 18023
subst 17936 17937 17893 17942 18024
refl 17933
law 18026
subst 17935 17927 17893 18025 18027
+ 1 17930
= 17931 18029
= 17929 1
* 51 51
* 51 9561
+ 18032 18033
* 51 8785
+ 18032 18035
= 18036 1
+ 51 18033
+ 51 18035
= 18039 302
spec 56 9561 2141
refl 18038
law 18042
subst 18040 18033 9561 18041 18043
+ 1 18035
= 18036 18045
spec 56 51 2141
refl 18034
law 18048
subst 18046 18032 51 18047 18049
subst 18037 18038 17887 18044 18050
* 51 302
+ 18032 55
= 18052 18053
spec 9452 51 9453
spec 18054 9561 18055
subst 18031 18034 17887 18051 18056
refl 17928
law 18058
subst 18030 17926 17887 18057 18059
subst 17932 17933 17894 18028 18060
* 17889 1
+ 55 5874
= 18062 18063
spec 8215 5808 8216
spec 18064 17887 18065
subst 17892 17928 17894 18061 18066
subst 17892 17894 17881 17925 18067
* 17886 473
* 17889 17870
= 18070 18062
= 17870 1
+ 9561 51
+ 1 8785
= 17906 18074
spec 15 9561 2141
spec 18075 51 18076
s 9561
+ 8785 51
= 1 18079
= 18079 1
+ 9561 0
s 18082
+ 8785 0
s 18084
= 18085 193
add0 9561
law 18087
refl 18083
law 18089
subst 18086 18082 9561 18088 18090
addS 9561 0
law 18092
subst 18081 18083 18078 18091 18093
refl 18073
law 18095
subst 18080 18073 18078 18094 18096
= 17870 193
refl 473
law 18099
subst 18098 70 9561 17987 18100
subst 18072 18078 18073 18097 18101
subst 18072 18073 17887 18077 18102
refl 18069
law 18104
subst 18071 473 17887 18103 18105
* 1 17870
= 17883 18107
= 17882 1
+ 5808 51
spec 17940 51 17941
s 5808
+ 5810 51
= 1 18113
= 18113 1
+ 5808 0
s 18116
+ 5810 0
s 18118
= 18119 193
add0 5808
law 18121
refl 18117
law 18123
subst 18120 18116 5808 18122 18124
addS 5808 0
law 18126
subst 18115 18117 18112 18125 18127
refl 18110
law 18129
subst 18114 18110 18112 18128 18130
= 17882 193
refl 478
law 18133
subst 18132 69 5808 5867 18134
subst 18109 18112 18110 18131 18135
subst 18109 18110 17886 18111 18136
refl 479
law 18138
subst 18108 478 17886 18137 18139
subst 17885 18069 17888 18106 18140
subst 17885 17888 17881 18068 18141
subst 17884 479 17881 18142 18139
+ 17880 51
+ 8785 5810
+ 17895 18145
+ 18146 51
= 18147 1
+ 51 17879
+ 17878 18149
+ 17895 302
+ 51 17904
= 18151 18152
* 17 16615
+ 18154 8
+ 18154 1
+ 5 18156
= 18155 18157
all 18158
spec 34 17878 2141
spec 18159 51 18160
spec 18153 17879 18161
+ 17879 51
+ 17878 18163
+ 18145 51
+ 17895 18165
= 18166 17904
= 18165 1
+ 9561 17886
+ 8785 302
= 18170 17921
spec 17913 51 17914
spec 18171 5808 18172
+ 9561 18110
+ 8785 18113
= 18175 17906
refl 18174
law 18177
subst 18176 18110 17886 18111 18178
+ 18145 1
+ 8785 17938
= 18180 18181
+ 8831 5
+ 18183 1
= 18184 17909
all 18185
spec 23 9561 2141
spec 18186 5808 18187
spec 18182 51 18188
subst 18168 18174 18169 18179 18189
subst 18168 18169 18149 18173 18190
refl 18164
law 18192
subst 18167 18163 18149 18191 18193
+ 18146 1
+ 17895 18180
= 18195 18196
+ 18154 5
+ 18198 1
= 18199 18155
all 18200
spec 23 17878 2141
spec 18201 17879 18202
spec 18197 51 18203
subst 18148 18164 18150 18194 18204
subst 18148 18150 17881 18162 18205
s 17880
= 1 18147
+ 17880 0
s 18209
+ 18146 0
s 18211
= 18212 193
add0 17880
law 18214
refl 18210
law 18216
subst 18213 18209 17880 18215 18217
addS 17880 0
law 18219
subst 18148 18210 18207 18218 18220
refl 18144
law 18222
subst 18208 18144 18207 18221 18223
= 17874 193
= 17873 1
* 1 5808
+ 18227 5
+ 1 18228
* 17 18229
* 5 5810
+ 18231 17
+ 5 18232
* 112 18233
= 18234 1
* 17 18228
+ 70 18236
* 112 18232
+ 148 18238
= 18239 1
+ 9561 18236
+ 8785 18238
= 18242 17906
= 18238 1
* 17 18227
+ 18245 69
* 112 18231
+ 18247 419
= 18248 1
+ 17878 69
+ 17895 419
= 18251 17904
refl 18250
law 18253
subst 18252 69 5808 5867 18254
+ 1 419
= 18248 18256
= 18247 1
* 17 5808
* 1 18259
* 5 17261
= 18261 59
= 17261 1
* 5808 17
spec 5876 17 5877
* 69 17
= 17267 5842
refl 18266
law 18268
subst 18267 69 5808 5867 18269
= 1 17267
* 419 1
* 112 70
= 18272 18273
spec 16826 5 16827
spec 18274 17 18275
subst 18271 18266 18259 18276 18269
subst 18263 18266 18264 18270 18277
subst 18263 18264 17877 18265 18278
refl 18260
law 18280
subst 18262 18259 17877 18279 18281
* 9561 5808
spec 17981 5808 17982
* 70 5808
* 148 5810
= 18286 16591
refl 18285
law 18288
subst 18287 70 9561 17987 18289
= 1 18286
spec 5833 5808 17992
subst 18291 18285 18245 18292 18289
subst 18258 18285 18283 18290 18293
subst 18258 18283 18260 18284 18294
subst 18258 18260 17878 18282 18295
refl 18246
law 18297
subst 18257 18245 17878 18296 18298
subst 18249 18250 17893 18255 18299
+ 18231 1
* 112 18301
+ 18247 324
= 18302 18303
spec 16793 18227 16794
spec 18304 5 18305
subst 18244 18246 17893 18300 18306
refl 18241
law 18308
subst 18243 18236 17893 18307 18309
+ 1 18238
= 18239 18311
refl 18237
law 18313
subst 18312 70 9561 17987 18314
subst 18240 18241 17899 18310 18315
spec 16793 1 16794
spec 9981 18228 18317
subst 18235 18237 17899 18316 18318
subst 18235 17899 17880 17916 18319
= 17873 324
= 17872 1
+ 18228 1
+ 18232 5
= 18324 1
+ 18227 13
+ 18231 8
+ 5 18301
= 18327 18328
* 17 16612
+ 18330 8
+ 18330 1
+ 5 18332
= 18331 18333
all 18334
spec 34 18227 2141
spec 18335 1 18336
spec 18329 5 18337
+ 18227 8
+ 18231 18
= 18340 18301
refl 18339
law 18342
subst 18341 8 13 16194 18343
+ 18232 1
+ 18231 25
= 18345 18346
+ 18330 5
+ 18348 1
= 18349 18331
all 18350
spec 23 18227 2141
spec 18351 5 18352
spec 18347 1 18353
subst 18325 18339 18326 18344 18354
subst 18325 18326 18229 18338 18355
= 17872 13
= 17871 1
* 5 17887
* 17 17890
= 18360 1
+ 5 18227
spec 15365 18227 15366
* 5 9561
+ 5667 18364
* 17 8785
+ 16008 18366
= 18367 1
+ 5 18364
+ 17 18366
= 18370 25
= 18366 1
* 64 17
spec 9518 17 9519
* 59 17
* 69 112
= 18376 5842
refl 18375
law 18378
subst 18377 59 64 9564 18379
= 1 18376
spec 84 17 9569
subst 18381 18375 18364 18382 18379
subst 18372 18375 18373 18380 18383
subst 18372 18373 18227 18374 18384
refl 18369
law 18386
subst 18371 18364 18227 18385 18387
+ 1 18366
= 18367 18389
refl 18365
law 18391
subst 18390 5667 5 16026 18392
subst 18368 18369 18362 18388 18393
spec 16033 9561 16034
subst 18361 18365 18362 18394 18395
subst 18361 18362 18228 18363 18396
= 17871 70
refl 474
law 18399
subst 18398 473 17887 18103 18400
subst 18358 18359 18228 18397 18401
refl 475
law 18403
subst 18357 474 18228 18402 18404
subst 18322 18323 18229 18356 18405
refl 476
law 18407
subst 18321 475 18229 18406 18408
subst 18226 18230 17880 18320 18409
refl 477
law 18411
subst 18225 476 17880 18410 18412
subst 17875 18207 18144 18224 18413
subst 17875 18144 17881 18206 18414
subst 17875 17881 479 18143 18415
gen 18416
gen 18417
gen 18418
mp 483 17869 18419
intro 18420
* 12745 5
* 13355 1
s 18423
= 18422 18424
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
all 18429
imp 18430 89
= 58 435
imp 18432 89
all 18433
spec 14127 193 2141
spec 306 1 2141
mp 306 18435 18436
imp 706 186
imp 13991 18438
spec 17531 17 17532
spec 18439 112 18440
+ 193 5
= 18442 17
spec 492 5 2141
+ 6 17
= 18445 1
+ 51 13
+ 168 5
= 1 18448
= 18448 1
+ 51 17
+ 18451 5
= 18452 1
+ 51 18
= 18454 302
refl 7851
law 18456
subst 18455 8 13 16194 18457
+ 18451 1
+ 51 25
= 18459 18460
spec 7853 5 7854
spec 18461 1 18462
subst 18453 7851 18447 18458 18463
= 18448 13
= 168 1
+ 5 51
spec 15365 51 15366
+ 17 51
= 1 18469
= 18469 1
s 5427
s 5429
= 18473 193
refl 18472
law 18475
subst 18474 5427 5 5662 18476
addS 5 0
law 18478
subst 18471 18472 6 18477 18479
refl 18467
law 18481
subst 18470 18467 6 18480 18482
subst 18466 18467 7849 18468 18483
refl 7
law 18485
subst 18465 6 7849 18484 18486
subst 18450 7850 18447 18464 18487
subst 18449 7 18447 18488 18486
+ 302 5
spec 7853 1 7854
spec 7852 5 18491
= 18445 42
= 6 1
+ 1 51
spec 15 1 2141
spec 14 51 18496
= 1 18467
= 18467 1
+ 1 0
s 18500
= 18472 193
add0 1
law 18503
refl 18501
law 18505
subst 18502 18500 1 18504 18506
addS 1 0
law 18508
subst 18499 18501 193 18507 18509
refl 18495
law 18511
subst 18498 18495 193 18510 18512
subst 18494 18495 302 18497 18513
refl 18442
law 18515
subst 18493 193 302 18514 18516
subst 18446 18490 18447 18492 18517
subst 18446 18447 7 18489 18518
subst 18446 7 17 2141 18519
mp 18443 18444 18520
intro 18521
mp 494 18441 18522
mp 1770 18523 2141
mp 5202 18437 18524
* 14273 5
s 17792
= 18526 18527
imp 18528 89
all 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
* 12745 1
* 12744 12744
* 12744 18536
s 18537
= 18535 18538
imp 18539 89
all 18540
= 302 12744
imp 18542 89
all 18543
imp 18544 89
spec 417 451 2141
spec 6834 435 6835
mp 6824 18547 6837
mp 14174 18548 2141
mp 18545 18546 18549
* 634 761
s 18551
* 18552 5
s 17777
= 18553 18554
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
* 632 17
* 632 14272
* 18562 18563
+ 18564 5
* 14273 18565
= 18566 18527
imp 18567 89
all 18568
imp 18569 89
* 369 12744
* 10906 18571
+ 18572 1
spec 18559 18573 2141
* 12745 18573
* 13355 18572
s 18576
= 18575 18577
spec 18568 18572 2141
= 18566 1
* 12745 18572
+ 18581 18535
* 14273 18564
+ 18583 18526
= 18584 1
+ 18581 18538
* 14272 14272
* 14272 18587
s 18588
+ 18583 18589
= 18590 1
* 584 18572
s 18592
+ 18581 18593
* 13293 18564
s 18595
+ 18583 18596
= 18597 1
+ 12745 584
* 18599 18572
s 18600
+ 14273 13293
* 18602 18564
s 18603
* 1 18564
s 18605
= 18604 18606
= 1 13384
= 13384 1
+ 369 168
* 18610 583
s 18611
+ 632 369
* 18613 590
s 18614
= 18615 1
+ 12744 584
s 18617
= 1 18602
+ 14273 1
+ 14272 1
s 18621
= 18620 18622
spec 11 12744 2141
spec 18623 584 18624
refl 18599
law 18626
subst 18619 18599 18618 18625 18627
= 18615 193
* 18613 1
+ 642 374
= 18630 18631
+ 634 5
* 18633 1
+ 6966 59
= 18634 18635
all 18636
spec 80 369 2141
spec 18637 168 18638
spec 18632 583 18639
refl 18612
law 18641
subst 18629 18611 18617 18640 18642
subst 18616 18618 18599 18628 18643
s 6633
= 13384 18645
s 1455
= 1 18613
addS 369 17
law 18649
refl 18610
law 18651
subst 18648 18610 18647 18650 18652
= 634 193
+ 632 112
= 1 18655
refl 1455
law 18657
subst 18656 1455 127 2141 18658
refl 632
law 18660
subst 18654 127 1455 18659 18661
subst 16162 18647 18610 18653 18662
refl 13355
law 18664
subst 18646 632 18610 18663 18665
subst 18609 18612 18599 18644 18666
subst 18608 13355 18599 18667 18665
refl 18601
law 18669
subst 18607 18599 13355 18668 18670
+ 18581 18592
s 18672
+ 18583 18595
s 18674
= 18675 193
= 1 18603
* 18602 1
* 14273 1
* 13293 1
+ 18679 18680
= 18678 18681
+ 18552 5
* 18683 1
* 18552 1
+ 18685 59
= 18684 18686
all 18687
spec 80 12745 2141
spec 18688 584 18689
spec 18682 18572 18690
refl 18600
law 18692
subst 18677 18600 18672 18691 18693
refl 18673
law 18695
subst 18676 18672 18600 18694 18696
addS 18581 18592
law 18698
subst 18598 18673 18601 18697 18699
subst 18598 18601 18577 18671 18700
+ 18583 193
= 18590 18702
= 1 18595
= 18595 1
* 168 10906
* 583 18571
* 18706 18707
* 590 18563
* 1 18709
= 18710 18588
* 369 18562
= 1 18712
= 18712 1
* 369 267
* 632 12509
= 18716 642
refl 18715
law 18718
subst 18717 267 583 2141 18719
+ 18231 8785
+ 5808 18721
+ 5 18722
= 1 18716
= 18716 1
+ 5 5808
* 16734 18726
* 16141 16595
= 18728 1
+ 18726 18721
+ 16595 1
+ 17 17938
= 18731 18732
spec 15914 5808 15915
spec 18733 18721 18734
* 51 18726
* 112 18726
+ 18736 18737
* 51 16595
* 127 16595
+ 18739 18740
= 18741 1
+ 18726 18737
+ 16595 18740
= 18744 18731
= 18740 1
+ 8785 18231
+ 1 8831
= 17910 18748
spec 15 8785 2141
spec 18749 18231 18750
* 112 5808
+ 148 18752
* 127 5810
+ 146 18754
= 18755 1
+ 8785 18752
+ 8831 18754
= 18758 17910
= 18754 1
* 5 419
* 17 2917
= 18762 70
refl 18761
law 18764
subst 18763 419 5810 16968 18765
* 8785 17
* 8831 1
* 17 3006
= 18768 18769
spec 5834 112 5835
spec 18770 17 18771
* 148 17
* 146 112
= 18774 5842
refl 18773
law 18776
subst 18775 148 8785 17300 18777
= 1 18774
* 146 1
* 127 70
= 18780 18781
spec 9283 5 9284
spec 18782 17 18783
subst 18779 18773 18752 18784 18777
subst 18760 18773 18767 18778 18785
subst 18760 18767 18761 18772 18786
subst 18760 18761 18231 18766 18787
refl 18757
law 18789
subst 18759 18752 18231 18788 18790
+ 1 18754
= 18755 18792
refl 18753
law 18794
subst 18793 148 8785 17300 18795
subst 18756 18757 18747 18791 18796
* 127 25
+ 146 3006
= 18798 18799
* 435 8
+ 5838 9334
= 18801 18802
all 18803
spec 74 112 2141
spec 18804 5 18805
spec 18800 5808 18806
subst 18746 18753 18747 18797 18807
subst 18746 18747 18721 18751 18808
refl 18743
law 18810
subst 18745 18737 18721 18809 18811
+ 1 18740
= 18741 18813
= 18739 1
* 51 5808
+ 233 18816
+ 8151 17345
= 18818 1
+ 5 18816
+ 17 17345
= 18821 25
spec 56 5808 2141
refl 18820
law 18824
subst 18822 18816 5808 18823 18825
+ 1 17345
= 18818 18827
refl 18817
law 18829
subst 18828 233 5 9619 18830
subst 18819 18820 18726 18826 18831
spec 17365 5808 17366
subst 18815 18817 18726 18832 18833
refl 18738
law 18835
subst 18814 18736 18726 18834 18836
subst 18742 18743 18730 18812 18837
spec 17460 18726 17461
subst 18729 18738 18730 18838 18839
subst 18729 18730 18723 18735 18840
* 16734 267
* 16141 12509
= 18843 17458
= 12509 1
* 18451 5
* 16734 17
= 18847 1
+ 233 69
+ 8151 419
= 18850 1
+ 5 69
+ 17 419
= 18853 25
refl 18852
law 18855
subst 18854 69 5808 5867 18856
= 18850 18256
refl 18849
law 18859
subst 18858 233 5 9619 18860
subst 18851 18852 18726 18857 18861
= 17439 17442
spec 8215 17 8216
spec 18863 5 18864
subst 18848 18849 18726 18862 18865
= 12509 9561
= 369 1
spec 13806 51 13807
= 1 16923
= 16923 1
= 16927 193
add0 17
law 18873
refl 18473
law 18875
subst 18872 5429 17 18874 18876
addS 17 0
law 18878
subst 18871 18473 168 18877 18879
refl 18469
law 18881
subst 18870 18469 168 18880 18882
subst 18868 18469 18451 18869 18883
refl 267
law 18885
subst 18867 168 18451 18884 18886
subst 18845 18846 18726 18866 18887
refl 18842
law 18889
subst 18844 267 18726 18888 18890
* 1 12509
= 18716 18892
subst 18893 369 16734 16940 18719
subst 18725 18842 18727 18891 18894
subst 18725 18727 18723 18841 18895
subst 18724 18715 18723 18896 18719
+ 5 8785
* 18451 18898
+ 17 8831
* 16734 18900
= 18901 1
+ 5808 18231
+ 18898 18903
+ 5810 18330
+ 18900 18905
= 18906 1
+ 8785 18903
+ 5 18908
+ 8831 18905
+ 17 18910
= 18911 25
= 18910 1
+ 5808 18747
+ 8831 18330
+ 5810 18915
= 18916 17938
refl 18914
law 18918
subst 18917 18747 18721 18751 18919
+ 8831 17938
+ 5810 17910
= 18921 18922
+ 8787 8
+ 8787 1
+ 5 18925
= 18924 18926
all 18927
spec 34 8785 2141
spec 18928 5808 18929
spec 18923 18231 18930
subst 18913 18914 18722 18920 18931
refl 18909
law 18933
subst 18912 18908 18722 18932 18934
+ 18900 1
+ 17 17910
= 18936 18937
spec 15914 8785 15915
spec 18938 18903 18939
subst 18907 18909 18723 18935 18940
* 51 18898
* 17 18898
+ 18942 18943
* 51 18900
* 112 18900
+ 18945 18946
= 18947 1
+ 18898 18943
+ 18900 18946
= 18950 18936
= 18946 1
+ 69 18366
* 112 8831
+ 419 18954
= 18955 1
+ 5808 18366
+ 5810 18954
= 18958 17938
= 18954 1
* 5808 112
spec 5876 112 5877
* 419 127
= 18963 9375
refl 18376
law 18965
subst 18964 69 5808 5867 18966
= 1 18963
spec 18274 112 18275
subst 18968 18376 18366 18969 18966
subst 18960 18376 18961 18967 18970
subst 18960 18961 18231 18962 18971
refl 18957
law 18973
subst 18959 18366 18231 18972 18974
+ 1 18954
= 18955 18976
refl 18953
law 18978
subst 18977 69 5808 5867 18979
subst 18956 18957 18903 18975 18980
* 112 25
+ 419 324
= 18982 18983
spec 16793 5 16794
spec 18984 8785 18985
subst 18952 18953 18903 18981 18986
refl 18949
law 18988
subst 18951 18943 18903 18987 18989
+ 1 18946
= 18947 18991
= 18945 1
+ 233 18035
* 51 8831
+ 8151 18995
= 18996 1
+ 5 18035
+ 17 18995
= 18999 25
spec 56 8785 2141
refl 18998
law 19002
subst 19000 18035 8785 19001 19003
+ 1 18995
= 18996 19005
refl 18994
law 19007
subst 19006 233 5 9619 19008
subst 18997 18998 18898 19004 19009
spec 17365 8785 17366
subst 18993 18994 18898 19010 19011
refl 18944
law 19013
subst 18992 18942 18898 19012 19014
subst 18948 18949 18904 18990 19015
spec 18863 18898 18864
subst 18902 18944 18904 19016 19017
subst 18902 18904 18723 18941 19018
* 18451 10906
* 16734 18562
= 19021 17439
= 18562 1
* 16734 5
* 16141 17
= 19025 1
+ 233 148
+ 8151 146
= 19028 1
+ 5 148
+ 17 146
= 19031 25
refl 19030
law 19033
subst 19032 148 8785 17300 19034
+ 1 146
= 19028 19036
refl 19027
law 19038
subst 19037 233 5 9619 19039
subst 19029 19030 18898 19035 19040
spec 17460 5 17461
subst 19026 19027 18898 19041 19042
= 18562 9561
refl 10906
law 19045
subst 19044 369 16734 16940 19046
subst 19023 19024 18898 19043 19047
refl 19020
law 19049
subst 19022 10906 18898 19048 19050
* 1 18562
= 18712 19052
refl 18706
law 19054
subst 19053 168 18451 18884 19055
subst 18714 19020 18899 19051 19056
subst 18714 18899 18723 19019 19057
subst 18714 18723 18715 18897 19058
subst 18714 18715 12744 18720 19059
subst 18713 18706 12744 19060 19055
* 14272 1
= 19062 18588
= 1 18709
= 18709 1
* 583 369
* 19066 12744
* 590 632
* 19068 14272
* 1 14272
= 19069 19070
spec 6647 369 6648
refl 19067
law 19073
subst 19071 19066 12744 19072 19074
= 1 19069
* 19068 1
* 590 642
= 19077 19078
spec 6678 369 6679
spec 19079 12744 19080
subst 19076 19067 18707 19081 19074
subst 19065 19067 18536 19075 19082
refl 18707
law 19084
subst 19064 18707 18536 19083 19085
refl 18537
law 19087
subst 19063 18536 18707 19086 19088
subst 18711 12744 18706 19061 19089
* 18562 1
* 13293 19091
* 18712 5791
= 19092 19093
* 13339 59
* 639 9834
= 19095 19096
all 19097
* 8126 59
* 1376 70
= 19099 19100
all 19101
all 19102
spec 425 168 2141
spec 19103 583 19104
spec 19098 10906 19105
spec 19094 18571 19106
subst 18705 18708 18537 19090 19107
refl 18592
law 19109
subst 18704 18592 18537 19108 19110
refl 18586
law 19112
subst 18703 18537 18592 19111 19113
subst 18591 18594 18577 18701 19114
+ 18583 1
= 18584 19116
refl 18582
law 19118
subst 19117 18535 18538 2141 19119
subst 18585 18586 18577 19115 19120
+ 18564 1
* 14273 19122
+ 18583 18679
= 19123 19124
* 18552 8
+ 18553 18685
= 19126 19127
all 19128
spec 74 12745 2141
spec 19129 18572 19130
spec 19125 1 19131
subst 18580 18582 18577 19121 19132
mp 18578 18579 19133
intro 19134
mp 18570 18574 19135
intro 19136
mp 18561 2141 19137
intro 19138
gen 19139
mp 18541 18550 19140
intro 19141
dne 19142
mp 18534 2141 19143
intro 19144
gen 19145
mp 18434 18525 19146
intro 19147
dne 19148
mp 18431 2141 19149
intro 19150
gen 19151
mp 449 2141 19152
intro 19153
dne 19154
intro 19155
intro 19156
intro 19157
intro 19158
gen 19159
gen 19160
gen 19161
gen 19162
mp 472 18421 19163
intro 19164
* 2917 69
= 19166 1
* 112 83
* 112 69
* 127 19169
= 19170 1
* 112 9517
* 146 148
= 1 19173
spec 18782 70 18783
refl 421
law 19176
subst 19174 421 19172 19175 19177
= 19170 3006
= 19169 1
* 17 148
= 1 19181
= 19181 1
= 19181 70
refl 9517
law 19185
subst 19184 70 9561 17987 19186
subst 19183 18364 18227 18385 19187
subst 19182 9517 18227 19188 19186
* 17 64
= 18752 1
* 1 69
= 18761 59
refl 19192
law 19194
subst 19193 69 5808 5867 19195
* 9561 5
spec 17981 5 17982
* 70 5
= 18773 9561
refl 19199
law 19201
subst 19200 70 9561 17987 19202
= 1 18773
spec 5833 5 17992
subst 19204 19199 19190 19205 19202
subst 19191 19199 19197 19203 19206
subst 19191 19197 19192 19198 19207
subst 19191 19192 18227 19196 19208
= 19169 324
refl 83
law 19211
subst 19210 59 64 9564 19212
subst 19180 19190 18227 19209 19213
subst 19180 18227 9517 19189 19214
refl 19168
law 19216
subst 19179 83 9517 19215 19217
subst 19171 19172 421 19178 19218
spec 17276 59 17277
subst 19167 19168 421 19219 19220
gen 19221
gen 19222
gen 19223
gen 19224
mp 426 19165 19225
intro 19226
spec 408 1 2141
mp 315 19228 2141
* 17 17876
s 19230
= 1403 19231
imp 19232 89
all 19233
imp 19234 89
s 59
* 6 19236
= 19237 412
spec 19233 19236 2141
s 64
* 193 19240
* 1 1
* 1 19242
s 19243
= 19241 19244
subst 2919 5 193 2141 3004
* 6 5
s 19247
* 12981 19248
= 19249 1
+ 19242 19243
+ 19242 19251
+ 19242 19252
+ 1 19253
+ 1 19254
+ 1 19255
+ 51 19256
+ 51 19257
* 193 193
* 193 19259
s 19260
* 6 6
* 6 19262
s 19263
= 1 19264
= 19264 1
+ 19257 51
+ 410 411
+ 410 19268
+ 410 19269
+ 5 19270
+ 5 19271
+ 5 19272
+ 51 19273
+ 19274 51
= 19275 1
+ 19256 51
+ 51 19277
+ 19273 51
+ 51 19279
= 19280 302
= 19279 1
+ 51 19255
+ 1 19283
spec 17395 19255 17397
+ 19255 51
+ 1 19286
+ 19272 51
+ 5 19288
= 19289 8
= 19288 1
+ 51 19254
+ 1 19292
spec 17395 19254 17397
+ 19254 51
+ 1 19295
+ 19271 51
+ 5 19297
= 19298 8
= 19297 1
+ 51 19253
+ 1 19301
spec 17395 19253 17397
+ 19253 51
+ 1 19304
+ 19270 51
+ 5 19306
= 19307 8
= 19306 1
+ 51 19252
+ 19242 19310
+ 410 302
+ 410 1
+ 51 19313
= 19312 19314
+ 17876 8
+ 17876 1
+ 5 19317
= 19316 19318
all 19319
spec 34 19242 2141
spec 19320 51 19321
spec 19315 19252 19322
+ 19252 51
+ 19242 19324
+ 19269 51
+ 410 19326
= 19327 19313
= 19326 1
+ 51 19251
+ 19242 19330
spec 19315 19251 19322
+ 19251 51
+ 19242 19333
+ 19268 51
+ 410 19335
= 19336 19313
= 19335 1
+ 51 19243
+ 19242 19339
spec 19315 19243 19322
+ 19243 51
+ 19242 19342
+ 411 51
+ 410 19344
= 19345 19313
+ 411 1
+ 1 411
= 19347 19348
spec 15 19243 2141
spec 19349 51 19350
refl 19343
law 19352
subst 19346 19342 19339 19351 19353
+ 19268 1
+ 410 19347
= 19355 19356
+ 17876 5
+ 19358 1
= 19359 19316
all 19360
spec 23 19242 2141
spec 19361 19243 19362
spec 19357 51 19363
subst 19338 19343 19340 19354 19364
subst 19338 19340 19330 19341 19365
refl 19334
law 19367
subst 19337 19333 19330 19366 19368
+ 19269 1
+ 410 19355
= 19370 19371
spec 19361 19251 19362
spec 19372 51 19373
subst 19329 19334 19331 19369 19374
subst 19329 19331 19310 19332 19375
refl 19325
law 19377
subst 19328 19324 19310 19376 19378
+ 19270 1
+ 410 19370
= 19380 19381
spec 19361 19252 19362
spec 19382 51 19383
subst 19309 19325 19311 19379 19384
subst 19309 19311 19301 19323 19385
refl 19305
law 19387
subst 19308 19304 19301 19386 19388
+ 19271 1
+ 5 19380
= 19390 19391
spec 22 19253 15955
spec 19392 51 19393
subst 19300 19305 19302 19389 19394
subst 19300 19302 19292 19303 19395
refl 19296
law 19397
subst 19299 19295 19292 19396 19398
+ 19272 1
+ 5 19390
= 19400 19401
spec 22 19254 15955
spec 19402 51 19403
subst 19291 19296 19293 19399 19404
subst 19291 19293 19283 19294 19405
refl 19287
law 19407
subst 19290 19286 19283 19406 19408
+ 19273 1
+ 5 19400
= 19410 19411
spec 22 19255 15955
spec 19412 51 19413
subst 19282 19287 19284 19409 19414
subst 19282 19284 19257 19285 19415
refl 19278
law 19417
subst 19281 19277 19257 19416 19418
+ 19274 1
+ 51 19410
= 19420 19421
spec 7853 19256 7854
spec 19422 51 19423
subst 19276 19278 19258 19419 19424
s 19257
= 1 19275
+ 19257 0
s 19428
+ 19274 0
s 19430
= 19431 193
add0 19257
law 19433
refl 19429
law 19435
subst 19432 19428 19257 19434 19436
addS 19257 0
law 19438
subst 19276 19429 19426 19437 19439
refl 19267
law 19441
subst 19427 19267 19426 19440 19442
= 19264 193
= 19263 1
+ 1 19242
+ 1 19446
+ 51 19447
* 302 19448
+ 5 410
+ 5 19450
+ 51 19451
* 7849 19452
= 19453 1
+ 1 19252
+ 19448 19455
+ 5 19269
+ 19452 19457
= 19458 1
+ 19447 19455
+ 51 19460
+ 19451 19457
+ 51 19462
= 19463 302
= 19462 1
+ 19446 19455
+ 1 19466
+ 19450 19457
+ 5 19468
= 19469 8
= 19468 1
+ 19242 19455
+ 1 19472
+ 410 19457
+ 5 19474
= 19475 8
+ 410 8
+ 5 19313
= 19477 19478
spec 19320 1 19321
spec 19479 19252 19480
refl 19473
law 19482
subst 19476 19472 19254 19481 19483
+ 19450 1
= 19485 19478
spec 22 19242 15955
spec 19486 19455 19487
subst 19471 19473 19255 19484 19488
refl 19467
law 19490
subst 19470 19466 19255 19489 19491
+ 19451 1
+ 5 19485
= 19493 19494
spec 22 19446 15955
spec 19495 19455 19496
subst 19465 19467 19256 19492 19497
refl 19461
law 19499
subst 19464 19460 19256 19498 19500
+ 19452 1
+ 51 19493
= 19502 19503
spec 7853 19447 7854
spec 19504 19455 19505
subst 19459 19461 19257 19501 19506
* 51 19448
* 1 19448
+ 19508 19509
* 51 19452
* 5 19452
+ 19511 19512
= 19513 1
+ 19448 19509
+ 19452 19512
= 19516 19502
= 19512 1
* 1 19447
+ 52 19519
* 5 19451
+ 5667 19521
= 19522 1
+ 1 19519
+ 5 19521
= 19525 8
= 19521 1
* 1 19446
+ 19242 19528
* 5 19450
+ 410 19530
= 19531 19313
* 5 8
+ 410 59
= 19533 19534
spec 73 1 16054
spec 19535 19242 19536
refl 19529
law 19538
subst 19532 19528 19251 19537 19539
spec 19535 19446 19536
subst 19527 19529 19252 19540 19541
refl 19524
law 19543
subst 19526 19519 19252 19542 19544
+ 1 19521
= 19522 19546
refl 19520
law 19548
subst 19547 52 1 5670 19549
subst 19523 19524 19455 19545 19550
spec 16068 19447 16069
subst 19518 19520 19455 19551 19552
refl 19515
law 19554
subst 19517 19509 19455 19553 19555
+ 1 19512
= 19513 19557
= 19511 1
* 51 19447
+ 18032 19560
* 51 19451
+ 18032 19562
= 19563 1
+ 51 19560
+ 51 19562
= 19566 302
= 19562 1
* 51 19446
+ 55 19569
* 51 19450
+ 233 19571
= 19572 1
+ 1 19569
+ 5 19571
= 19575 8
= 19571 1
* 51 19242
+ 55 19578
* 51 410
+ 233 19580
= 19581 1
+ 1 19578
+ 5 19580
= 19584 8
spec 56 19242 2141
refl 19583
law 19587
subst 19585 19578 19242 19586 19588
+ 1 19580
= 19581 19590
refl 19579
law 19592
subst 19591 55 1 10000 19593
subst 19582 19583 19446 19589 19594
spec 9452 1 9453
spec 9451 19242 19596
subst 19577 19579 19446 19595 19597
refl 19574
law 19599
subst 19576 19569 19446 19598 19600
+ 1 19571
= 19572 19602
refl 19570
law 19604
subst 19603 55 1 10000 19605
subst 19573 19574 19447 19601 19606
spec 9451 19446 19596
subst 19568 19570 19447 19607 19608
refl 19565
law 19610
subst 19567 19560 19447 19609 19611
+ 1 19562
= 19563 19613
refl 19561
law 19615
subst 19614 18032 51 18047 19616
subst 19564 19565 19448 19612 19617
spec 18054 19447 18055
subst 19559 19561 19448 19618 19619
refl 19510
law 19621
subst 19558 19508 19448 19620 19622
subst 19514 19515 19456 19556 19623
spec 8215 1 8216
spec 8214 19448 19625
subst 19454 19510 19456 19624 19626
subst 19454 19456 19257 19507 19627
* 302 19259
* 7849 19262
= 19630 8212
= 19262 1
* 302 302
* 7849 7849
= 19634 1
+ 302 19446
spec 7852 19446 18491
* 1 302
+ 18052 19638
* 51 7849
* 5 7849
+ 19640 19641
= 19642 1
+ 302 19638
+ 7849 19641
= 19645 7850
= 19641 1
+ 52 19242
+ 5667 410
+ 1 410
= 19649 19650
refl 19648
law 19652
subst 19651 52 1 5670 19653
spec 16068 1 16069
subst 19647 19648 19446 19654 19655
refl 19644
law 19657
subst 19646 19638 19446 19656 19658
+ 1 19641
= 19642 19660
= 19640 1
+ 18032 233
= 19663 1
+ 51 55
+ 51 233
= 19666 302
refl 19665
law 19668
subst 19667 55 1 10000 19669
+ 1 233
= 19663 19671
refl 18053
law 19673
subst 19672 18032 51 18047 19674
subst 19664 19665 302 19670 19675
spec 18054 1 18055
subst 19662 18053 302 19676 19677
refl 19639
law 19679
subst 19661 18052 302 19678 19680
subst 19643 19644 19636 19659 19681
spec 8214 302 19625
subst 19635 19639 19636 19682 19683
subst 19635 19636 19448 19637 19684
* 302 193
* 7849 6
= 19687 8212
refl 19686
law 19689
subst 19688 193 302 18514 19690
* 1 6
= 19262 19692
refl 19259
law 19694
subst 19693 193 302 18514 19695
subst 19632 19686 19633 19691 19696
subst 19632 19633 19448 19685 19697
refl 19629
law 19699
subst 19631 19259 19448 19698 19700
* 1 19262
= 19263 19702
refl 19260
law 19704
subst 19703 193 302 18514 19705
subst 19445 19629 19449 19701 19706
subst 19445 19449 19257 19628 19707
refl 19261
law 19709
subst 19444 19260 19257 19708 19710
subst 19266 19426 19267 19443 19711
subst 19266 19267 19258 19425 19712
subst 19265 19261 19258 19713 19710
+ 51 302
+ 51 19446
* 19715 19716
+ 51 7849
+ 51 19450
* 19718 19719
= 19720 1
+ 1 19455
+ 51 19722
+ 19716 19723
+ 5 19457
+ 51 19725
+ 19719 19726
= 19727 1
+ 19446 19723
+ 51 19729
+ 19450 19726
+ 51 19731
= 19732 302
= 19731 1
+ 19242 19723
+ 1 19735
+ 410 19726
+ 5 19737
= 19738 8
= 19737 1
+ 19242 19722
+ 51 19741
+ 410 19725
+ 51 19743
= 19744 302
= 19743 1
spec 19479 19455 19480
subst 19746 19473 19255 19484 19747
refl 19742
law 19749
subst 19745 19741 19255 19748 19750
spec 19315 19722 19322
subst 19740 19742 19283 19751 19752
refl 19736
law 19754
subst 19739 19735 19283 19753 19755
spec 19486 19723 19487
subst 19734 19736 19284 19756 19757
subst 19734 19284 19257 19285 19758
refl 19730
law 19760
subst 19733 19729 19257 19759 19761
+ 19719 1
+ 51 19485
= 19763 19764
spec 7853 19446 7854
spec 19765 19723 19766
subst 19728 19730 19258 19762 19767
* 51 19716
* 302 19716
+ 19769 19770
* 51 19719
* 7849 19719
+ 19772 19773
= 19774 1
+ 19716 19770
+ 19719 19773
= 19777 19763
= 19773 1
+ 1 19251
+ 19716 19780
+ 5 19268
+ 19719 19782
= 19783 1
+ 19446 19780
+ 51 19785
+ 19450 19782
+ 51 19787
= 19788 302
= 19787 1
+ 19242 19780
+ 1 19791
+ 410 19782
+ 5 19793
= 19794 8
spec 19479 19251 19480
refl 19792
law 19797
subst 19795 19791 19455 19796 19798
spec 19486 19780 19487
subst 19790 19792 19722 19799 19800
refl 19786
law 19802
subst 19789 19785 19722 19801 19803
spec 19765 19780 19766
subst 19784 19786 19723 19804 19805
* 1 19716
+ 19769 19807
* 5 19719
+ 19772 19809
= 19810 1
+ 19716 19807
+ 19719 19809
= 19813 19763
= 19809 1
+ 52 19528
+ 5667 19530
= 19817 1
+ 1 19528
+ 5 19530
= 19820 8
refl 19819
law 19822
subst 19821 19528 19251 19537 19823
+ 1 19530
= 19817 19825
refl 19816
law 19827
subst 19826 52 1 5670 19828
subst 19818 19819 19780 19824 19829
spec 16068 19446 16069
subst 19815 19816 19780 19830 19831
refl 19812
law 19833
subst 19814 19807 19780 19832 19834
+ 1 19809
= 19810 19836
= 19772 1
+ 18032 19569
+ 18032 19571
= 19840 1
+ 51 19569
+ 51 19571
= 19843 302
refl 19842
law 19845
subst 19844 19569 19446 19598 19846
= 19840 19602
refl 19839
law 19849
subst 19848 18032 51 18047 19850
subst 19841 19842 19716 19847 19851
spec 18054 19446 18055
subst 19838 19839 19716 19852 19853
refl 19808
law 19855
subst 19837 19769 19716 19854 19856
subst 19811 19812 19781 19835 19857
spec 8214 19716 19625
subst 19779 19808 19781 19858 19859
subst 19779 19781 19723 19806 19860
refl 19776
law 19862
subst 19778 19770 19723 19861 19863
+ 1 19773
= 19774 19865
refl 19771
law 19867
subst 19866 19769 19716 19854 19868
subst 19775 19776 19724 19864 19869
* 19718 1
+ 55 8212
= 19871 19872
spec 8215 302 8216
spec 19873 19716 19874
subst 19721 19771 19724 19870 19875
subst 19721 19724 19258 19768 19876
* 193 1
s 19878
* 19715 19879
* 19718 19248
= 19881 19871
= 19248 1
+ 19446 51
+ 19450 51
= 19885 1
+ 51 19242
+ 1 19887
spec 17395 19242 17397
+ 19242 51
+ 1 19890
+ 410 51
+ 5 19892
= 19893 8
= 19313 19650
spec 15 19242 2141
spec 19895 51 19896
refl 19891
law 19898
subst 19894 19890 19887 19897 19899
spec 19486 51 19487
subst 19886 19891 19888 19900 19901
subst 19886 19888 19716 19889 19902
s 19446
= 1 19885
+ 19446 0
s 19906
+ 19450 0
s 19908
= 19909 193
add0 19446
law 19911
refl 19907
law 19913
subst 19910 19906 19446 19912 19914
addS 19446 0
law 19916
subst 19886 19907 19904 19915 19917
refl 19884
law 19919
subst 19905 19884 19904 19918 19920
= 19248 193
= 19247 1
* 302 1
* 7849 5
= 19925 1
+ 55 19242
+ 233 410
= 19928 19650
refl 19927
law 19930
subst 19929 55 1 10000 19931
spec 8214 1 19625
subst 19926 19927 19446 19932 19933
= 19247 64
refl 19878
law 19936
subst 19935 193 302 18514 19937
subst 19923 19924 19446 19934 19938
refl 19879
law 19940
subst 19922 19878 19446 19939 19941
subst 19883 19904 19884 19921 19942
subst 19883 19884 19716 19903 19943
refl 19880
law 19945
subst 19882 19879 19716 19944 19946
* 1 19248
= 19249 19948
s 193
= 12981 1
+ 302 51
+ 7849 51
= 19953 1
+ 51 18495
+ 51 18467
= 19956 302
refl 19955
law 19958
subst 19957 18495 302 18497 19959
spec 7852 51 18491
subst 19954 19955 19715 19960 19961
s 302
= 1 19953
+ 302 0
s 19965
+ 7849 0
s 19967
= 19968 193
add0 302
law 19970
refl 19966
law 19972
subst 19969 19965 302 19971 19973
addS 302 0
law 19975
subst 19954 19966 19963 19974 19976
refl 19952
law 19978
subst 19964 19952 19963 19977 19979
= 12981 193
refl 19950
law 19982
subst 19981 193 302 18514 19983
subst 19951 19963 19952 19980 19984
subst 19951 19952 19715 19962 19985
* 19950 19879
refl 19987
law 19988
subst 19949 19950 19715 19986 19989
subst 19250 19880 19717 19947 19990
subst 19250 19717 19258 19877 19991
subst 19250 19258 19261 19714 19992
subst 19245 193 5 19246 19993
mp 19238 19239 19994
intro 19995
mp 19235 2141 19996
intro 19997
gen 19998
mp 196 19229 19999
intro 20000
dne 20001
intro 20002
gen 20003
mp 418 19227 20004
intro 20005
spec 5722 1 5723
mp 315 20007 2141
mp 3372 20008 3414
intro 20009
mp 192 3426 20010
intro 20011
gen 20012
mp 409 20006 20013
intro 20014
imp 396 89
all 20016
= 14659 17
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
imp 687 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
* 193 5
spec 386 20028 2141
spec 20027 17 20029
imp 695 89
all 20031
imp 20032 89
spec 20031 1 2141
imp 14666 695
* 452 1
+ 20036 5
= 20037 583
imp 20038 89
all 20039
imp 20040 89
imp 20041 89
imp 12474 20042
imp 20043 89
imp 20044 12483
all 20045
= 389 590
imp 20047 89
all 20048
imp 20049 89
imp 20050 89
imp 257 20051
imp 20052 89
= 590 259
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 257 20058
imp 20059 89
imp 20053 20060
all 20061
all 20062
spec 400 112 2141
spec 20063 17 20064
spec 20046 5 20065
spec 20035 1 20066
mp 396 20067 2141
mp 266 20034 20068
intro 20069
mp 20033 2141 20070
intro 20071
gen 20072
mp 20017 20030 20073
intro 20074
dne 20075
gen 20076
gen 20077
gen 20078
mp 407 20015 20079
intro 20080
mp 395 2141 14805
intro 20082
dne 20083
mp 257 2141 20084
mp 393 2141 2141
intro 20086
intro 20087
mp 395 2141 20088
intro 20089
dne 20090
spec 535 1 2141
= 1 14818
subst 20093 389 127 2141 14826
subst 2916 389 259 14827 20094
mp 260 20092 20095
intro 20096
mp 537 2141 20097
intro 20098
gen 20099
mp 392 20091 20100
intro 20101
dne 20102
mp 263 20085 20103
intro 20104
intro 20105
gen 20106
gen 20107
gen 20108
gen 20109
mp 401 20081 20110
intro 20111
= 375 168
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
imp 373 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 385 20122
all 20123
= 7 168
imp 20125 89
all 20126
imp 20127 89
+ 1403 5
= 20129 0
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20128 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
ind 385
+ 58 0
= 20141 0
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 306 20146
imp 20147 89
spec 20137 0 2141
mp 306 2141 18436
* 193 0
+ 20151 0
= 20152 0
spec 20143 0 2141
* 6 0
+ 20155 0
= 20156 1
mul0 193
law 20158
add0 20151
law 20160
subst 20157 20151 0 20159 20161
mp 20153 20154 20162
intro 20163
mp 20145 20150 20164
intro 20165
mp 20148 20149 20166
intro 20167
mp 20139 20140 20168
+ 642 5
= 20170 369
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
imp 5243 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
mp 379 2141 2141
intro 20181
intro 20182
mp 381 2141 20183
intro 20184
dne 20185
+ 6966 5
= 20187 632
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 17636 20192
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
= 6 369
imp 20198 89
= 4244 632
imp 20200 89
all 20201
imp 20202 89
+ 642 168
= 20204 369
imp 20205 89
all 20206
imp 20207 89
imp 20208 89
imp 20203 20209
imp 20210 89
spec 20195 6 2141
imp 18466 89
imp 20213 4314
imp 11497 20214
spec 210 6 2141
spec 20215 369 20216
mp 14008 20217 2141
mp 20199 20218 2141
mp 20203 2141 20219
+ 374 6
= 20221 168
spec 20206 1 2141
+ 639 168
= 20224 1
s 375
s 14848
= 20227 193
refl 20226
law 20229
subst 20228 375 17 2141 20230
addS 374 5
law 20232
subst 20225 20226 168 20231 20233
mp 20222 20223 20234
intro 20235
mp 20208 20220 20236
intro 20237
mp 20211 20212 20238
intro 20239
mp 20197 2141 20240
intro 20241
+ 642 0
= 20243 369
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 6828 20248
imp 20249 89
spec 20195 0 2141
spec 306 112 2141
mp 6828 2141 20252
* 369 193
+ 20254 0
= 20255 168
spec 20245 193 2141
+ 15251 0
= 20258 1
+ 374 369
= 15096 1
+ 64 1
+ 64 168
= 20262 20263
= 1 632
= 1 168
refl 6
law 20267
subst 20266 6 369 2141 20268
refl 369
law 20270
subst 20265 369 6 20269 20271
+ 58 6
refl 20273
law 20274
subst 20264 6 369 20272 20275
subst 20261 20221 168 20234 20276
mulS 369 1
law 20278
add0 20254
law 20280
subst 20259 20254 20260 20279 20281
subst 20259 20260 168 20277 20282
mp 20256 20257 20283
intro 20284
mp 20247 20253 20285
intro 20286
mp 20250 20251 20287
intro 20288
mp 20197 2141 20289
intro 20290
mp 20199 20242 20291
intro 20292
dne 20293
mp 20197 2141 20294
intro 20295
gen 20296
mp 378 20186 20297
intro 20298
dne 20299
intro 20300
mp 381 2141 14987
intro 20302
dne 20303
mp 373 20301 20304
mp 20180 2141 20305
intro 20306
gen 20307
mp 384 2141 20308
intro 20309
dne 20310
intro 20311
gen 20312
mp 20124 20169 20313
gen 20314
mp 387 20112 20315
intro 20316
imp 4319 354
imp 315 20318
all 20319
imp 20320 358
imp 20321 89
imp 20322 89
imp 315 20323
imp 20324 89
imp 20325 89
all 20326
imp 20327 89
imp 366 20328
all 20329
imp 3345 354
imp 315 20331
all 20332
imp 20333 200
imp 20334 89
imp 20335 89
imp 315 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
ind 366
= 59 168
imp 20343 89
all 20344
imp 20345 89
imp 3345 20346
imp 315 20347
all 20348
imp 102 89
imp 20349 20350
imp 20351 89
imp 20352 89
imp 306 20353
imp 20354 89
spec 20339 193 2141
= 302 0
imp 20357 89
all 20358
imp 20359 89
spec 181 0 2141
imp 108 315
imp 311 20362
all 20363
spec 125 51 2141
spec 20364 1 20365
spec 20363 0 20366
mp 315 20367 2141
mp 3345 20368 2141
mp 20360 20361 20369
intro 20370
dne 20371
intro 20372
intro 20373
gen 20374
mp 20349 2141 20375
mp 102 20376 14641
intro 20377
mp 20352 20150 20378
intro 20379
mp 20355 20356 20380
intro 20381
mp 20341 20342 20382
= 8 632
imp 20384 89
all 20385
imp 20386 89
imp 20387 354
imp 315 20388
all 20389
imp 706 89
imp 20390 20391
imp 20392 89
imp 20393 89
imp 315 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
* 5 168
= 302 20400
imp 20401 89
all 20402
imp 20403 89
* 17 369
= 59 20405
imp 20406 89
all 20407
imp 20408 89
imp 4319 20409
imp 315 20410
all 20411
= 113 20400
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
imp 20412 20417
imp 20418 89
imp 20419 89
imp 20404 20420
imp 20421 89
spec 20397 19692 2141
= 302 168
imp 20424 89
all 20425
imp 20426 89
spec 322 1 2141
spec 321 6 20428
mp 315 20429 2141
spec 306 5 2141
mp 20427 20430 20431
mp 20404 2141 20432
imp 20266 89
= 70 112
imp 20435 89
all 20436
imp 20437 89
= 70 148
imp 20439 89
all 20440
imp 20441 89
imp 20438 20442
spec 335 1 2141
spec 334 5 20444
spec 20443 168 20445
imp 434 487
imp 315 20447
spec 20448 1 2141
mp 315 20449 2141
spec 337 17 17758
spec 209 168 15339
mp 4319 20452 2141
mp 20434 20453 2141
mp 373 20451 20454
mp 350 20450 20455
mp 354 20446 20456
mp 20409 2141 20457
intro 20458
= 64 20400
spec 20407 5 2141
= 9561 20405
subst 3008 1 168 2141 3160
* 1 369
= 374 20464
spec 66 168 2141
spec 20465 5 20466
subst 20462 168 1 20463 20467
mp 20460 20461 20468
intro 20469
mp 20409 2141 20470
intro 20471
mp 20434 20459 20472
intro 20473
dne 20474
intro 20475
intro 20476
gen 20477
mp 20412 2141 20478
= 8 20400
imp 20480 89
all 20481
imp 20482 89
spec 13798 1 13799
spec 15494 19692 20484
mp 121 20485 2141
spec 345 1 2141
spec 344 6 20487
mp 20427 20488 20431
mp 20483 20486 20489
mp 20416 20479 20490
intro 20491
mp 20419 20433 20492
intro 20493
mp 20422 20423 20494
intro 20495
intro 20496
mp 121 2141 2141
intro 20498
intro 20499
mp 359 2141 20500
intro 20501
dne 20502
mp 121 20497 20503
intro 20504
mp 357 2141 2141
intro 20506
intro 20507
mp 359 2141 20508
intro 20509
dne 20510
mp 357 20505 20511
intro 20512
mp 360 2141 2141
intro 20514
intro 20515
mp 362 2141 20516
intro 20517
dne 20518
mp 360 20513 20519
intro 20520
mp 362 2141 13969
intro 20522
dne 20523
mp 315 20521 20524
intro 20525
mp 363 20526 2141
mp 20399 2141 20527
intro 20528
gen 20529
mp 365 2141 20530
intro 20531
dne 20532
intro 20533
gen 20534
mp 20330 20383 20535
gen 20536
mp 368 20317 20537
intro 20538
+ 16008 1
= 20540 69
imp 20541 89
all 20542
imp 20543 89
= 25 16008
imp 20545 89
all 20546
imp 20547 89
= 113 16779
imp 20549 89
all 20550
imp 20551 89
+ 16779 1
= 20553 5
imp 20554 89
all 20555
imp 20556 89
imp 20557 121
imp 20552 20558
spec 15495 5667 15496
spec 20559 59 20560
= 5 5667
spec 15346 5667 15347
= 1 16008
refl 5667
law 20565
subst 20564 5667 5 16026 20566
mp 20562 20563 20567
mp 20548 20561 20568
= 20553 148
imp 20570 89
all 20571
imp 20572 89
imp 315 20573
imp 4979 20574
= 147 16790
imp 20576 89
all 20577
imp 20578 89
imp 108 20579
imp 5035 20580
all 20581
= 2149 112
imp 20583 89
all 20584
imp 20585 89
+ 5813 1
= 20587 148
imp 20588 89
all 20589
imp 20590 89
imp 108 20591
imp 20586 20592
all 20593
all 20594
spec 157 5 2141
spec 20595 5 20596
spec 20582 51 20597
spec 20575 1 20598
mp 5399 20599 14002
mp 315 20600 2141
mp 20544 20569 20601
intro 20602
gen 20603
gen 20604
mp 346 20539 20605
intro 20606
+ 18469 1
= 20608 18467
imp 20609 89
all 20610
imp 20611 89
= 8287 18
imp 20613 89
all 20614
imp 20615 89
imp 20616 15492
all 20617
spec 166 5 2141
spec 20618 1 20619
spec 164 51 20620
= 169 18467
imp 20622 89
all 20623
imp 20624 89
= 20608 168
imp 20626 89
all 20627
imp 20628 89
+ 16923 1
= 20630 369
imp 20631 89
all 20632
imp 20633 89
= 20630 5
imp 20635 89
all 20636
imp 20637 89
imp 11497 20638
imp 20634 20639
+ 16163 1
= 20641 17
imp 20642 89
all 20643
imp 20644 89
= 20641 5
imp 20646 89
all 20647
imp 20648 89
imp 108 20649
imp 20645 20650
all 20651
spec 125 18467 2141
spec 20652 6 20653
spec 20640 18495 20654
= 18467 6
imp 18471 20638
spec 110 18467 2141
spec 20657 6 20658
subst 20266 6 7849 18484 20268
subst 18471 7849 6 20660 18468
mp 20656 20659 20661
mp 20629 20655 20662
= 7 18467
imp 20664 89
all 20665
imp 20666 89
= 736 168
imp 20668 89
all 20669
imp 20670 89
imp 186 11497
imp 20671 20672
spec 11502 193 11503
spec 20673 18495 20674
mp 173 20675 2141
= 193 18495
imp 18494 186
spec 110 193 2141
spec 20678 18495 20679
subst 18498 18495 302 18497 18512
subst 18494 302 18495 20681 18514
mp 20677 20680 20682
mp 20667 20676 20683
mp 20625 20663 20684
mp 20612 20621 20685
intro 20686
gen 20687
gen 20688
mp 339 20607 20689
intro 20690
= 3006 419
imp 20692 89
all 20693
imp 20694 89
* 112 64
= 20696 69
spec 20693 64 2141
* 127 5808
= 20699 1
* 324 5
* 16790 17
= 20702 9561
refl 20701
law 20704
subst 20703 324 17 2141 20705
= 1 20702
spec 9283 1 9284
spec 16825 5 20708
subst 20707 20701 20696 20709 20705
subst 20700 20701 69 20706 20710
mp 20697 20698 20711
intro 20712
mp 20695 2141 20713
intro 20714
gen 20715
mp 327 2141 20716
intro 20717
dne 20718
intro 20719
gen 20720
gen 20721
gen 20722
mp 336 20691 20723
intro 20724
+ 18032 1
= 20726 69
imp 20727 89
all 20728
imp 20729 89
= 302 18032
imp 20731 89
all 20732
imp 20733 89
= 20726 5
imp 20735 89
all 20736
imp 20737 89
imp 20738 315
imp 20734 20739
spec 20364 18032 20365
spec 20740 59 20741
= 51 18032
= 51 1
imp 20744 315
spec 110 51 2141
spec 20745 18032 20746
= 1 18032
refl 18032
law 20749
subst 20748 18032 51 18047 20750
mp 20743 20747 20751
mp 20734 20742 20752
= 20726 148
imp 20754 89
all 20755
imp 20756 89
imp 315 20757
imp 564 20758
= 15552 16790
imp 20760 89
all 20761
imp 20762 89
imp 108 20763
imp 430 20764
all 20765
spec 15567 5 15568
spec 20766 51 20767
spec 20759 1 20768
mp 311 20769 2141
mp 315 20770 2141
mp 20730 20753 20771
intro 20772
intro 20773
gen 20774
gen 20775
mp 323 20725 20776
intro 20777
imp 97 306
spec 175 0 2141
spec 20779 1 20780
mp 97 20781 3378
gen 20782
mp 307 20778 20783
intro 20784
= 51 240
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 238 20790
imp 20791 89
= 51 259
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
imp 257 20797
imp 20798 89
= 51 278
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 276 20804
imp 20805 89
imp 20799 20806
imp 251 20807
all 20808
all 20809
imp 20792 89
imp 20810 20811
imp 20812 89
imp 20813 89
imp 20792 20814
imp 20815 89
imp 20816 89
all 20817
imp 20818 89
spec 299 51 2141
s 18032
= 232 20821
imp 20822 89
all 20823
imp 20824 89
* 1 20821
+ 20826 51
= 51 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 20825 20832
imp 20833 89
* 168 51
s 20835
= 7 20836
imp 20837 89
all 20838
imp 20839 89
* 1 20836
+ 20841 5
= 51 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20840 20847
imp 20848 89
* 270 51
s 20850
= 269 20851
imp 20852 89
all 20853
imp 20854 89
* 1 20851
+ 20856 267
= 51 20857
imp 20858 89
all 20859
imp 20860 89
imp 20861 89
imp 20855 20862
imp 20863 89
imp 20849 20864
imp 251 20865
all 20866
all 20867
imp 20834 89
imp 20868 20869
imp 20870 89
imp 20871 89
imp 20834 20872
imp 20873 89
spec 20817 51 2141
+ 231 0
= 20876 20821
spec 20823 0 2141
= 20876 1
+ 51 51
= 1 20821
= 20821 1
= 1 20880
= 20880 1
+ 51 0
s 20885
= 20886 193
refl 20886
law 20888
subst 20887 20885 51 5251 20889
addS 51 0
law 20891
subst 20884 20886 231 20890 20892
refl 20880
law 20894
subst 20883 20880 231 20893 20895
= 20821 193
refl 20821
law 20898
subst 20897 18032 51 18047 20899
subst 20882 231 20880 20896 20900
subst 20881 20821 20880 20901 20899
+ 20880 0
add0 20880
law 20904
= 20876 18500
refl 20876
law 20907
subst 20906 231 20880 20896 20908
subst 20879 20903 20880 20905 20909
subst 20879 20880 20821 20902 20910
mp 20877 20878 20911
intro 20912
mp 20825 2141 20913
* 0 20821
+ 20915 51
= 51 20916
spec 20829 0 2141
= 1 20916
= 20916 1
+ 0 51
spec 3 51 2141
= 20916 18495
= 20915 1
* 0 20880
spec 49 20880 2141
= 20915 48
refl 20915
law 20928
subst 20927 20821 20880 20901 20929
subst 20924 20925 0 20926 20930
refl 20916
law 20932
subst 20923 20915 0 20931 20933
subst 20920 20921 51 20922 20934
subst 20919 20916 51 20935 20933
mp 20917 20918 20936
intro 20937
mp 20831 20914 20938
intro 20939
mp 20834 2141 20940
mp 20868 2141 14051
mp 20834 20942 20940
intro 20943
mp 20871 20941 20944
intro 20945
mp 20874 20875 20946
intro 20947
mp 20819 20820 20948
intro 20949
mp 301 20785 20950
intro 20951
imp 117 89
= 221 220
* 112 193
= 220 20955
imp 20956 4359
imp 1770 20957
= 20955 221
= 112 5
imp 20959 20960
imp 15492 20961
all 20962
spec 226 5 2141
spec 20963 17 20964
spec 20958 1 20965
imp 20391 434
spec 206 17 2141
spec 20967 5 20968
mp 20953 20969 2141
mp 446 20966 20970
* 112 6
= 1 20972
refl 220
law 20974
subst 20973 220 221 2141 20975
mp 20954 20971 20976
subst 2919 5 17 20977 3004
mp 37 2141 20978
intro 20979
= 20955 220
imp 20981 2266
imp 132 20982
* 127 193
= 20984 221
= 127 5
imp 20985 20986
imp 13795 20987
all 20988
spec 226 17 2141
spec 20989 5 20990
spec 20983 1 20991
mp 117 20992 2141
mp 222 20993 2141
mp 37 2141 20994
intro 20995
mp 20953 20980 20996
intro 20997
dne 20998
intro 20999
gen 21000
gen 21001
gen 21002
mp 230 20952 21003
intro 21004
= 19692 0
= 127 128
= 1 5494
refl 5437
law 21009
subst 21008 5437 112 16930 21010
subst 21007 0 1 3414 21011
subst 2267 113 17 2141 21012
intro 21013
= 20262 0
= 9550 0
imp 21016 191
spec 218 64 2141
spec 21017 1 21018
+ 5808 5
= 21020 1
= 1 20400
mulS 1 5
law 21023
refl 19692
law 21025
subst 21022 19692 20262 21024 21026
subst 21021 19692 0 2141 21027
mp 21015 21019 21028
mp 191 21014 21029
intro 21030
+ 20972 19692
+ 20972 0
= 21032 21033
+ 1 20400
= 21035 18500
= 20400 0
imp 21036 21037
+ 1 20405
= 21039 13
= 20405 5
imp 21040 21041
all 21042
spec 46 19692 2141
spec 21043 0 21044
spec 21038 20972 21045
* 127 168
+ 21047 20400
= 21048 1
* 113 6
* 8286 168
= 21051 1
* 17 6
* 112 168
= 21054 1
+ 21047 0
= 1 21056
add0 20972
law 21058
refl 21033
law 21060
subst 21057 21033 20972 21059 21061
= 1 21047
refl 20972
law 21064
subst 21063 20972 21053 2141 21065
subst 21055 20972 21033 21062 21066
* 1 168
= 21051 21068
refl 21050
law 21070
subst 21069 113 17 2141 21071
subst 21052 21053 21033 21067 21072
+ 8785 112
+ 64 21074
+ 1 21075
= 1 21051
* 13805 7849
+ 5 127
* 21079 18451
= 21080 1
+ 1 64
+ 21082 21074
+ 18726 1
+ 5 9550
= 21084 21085
spec 22 64 15955
spec 21086 21074 21087
* 1 7849
* 112 7849
+ 21089 21090
* 5 18451
* 127 18451
+ 21092 21093
= 21094 1
+ 21082 21090
+ 18726 21093
= 21097 21084
= 21093 1
+ 112 8785
spec 16381 8785 16382
+ 16779 148
* 127 51
+ 21103 146
= 21104 1
+ 112 148
+ 127 146
= 21107 128
refl 21106
law 21109
subst 21108 148 8785 17300 21110
= 21104 19036
spec 53 112 2141
refl 21102
law 21114
subst 21112 16779 112 21113 21115
subst 21105 21106 21100 21111 21116
* 127 302
+ 21103 3006
= 21118 21119
spec 18804 51 18805
spec 21120 5 21121
subst 21099 21102 21100 21117 21122
subst 21099 21100 21074 21101 21123
refl 21096
law 21125
subst 21098 21090 21074 21124 21126
+ 1 21093
= 21094 21128
= 21092 1
+ 52 64
+ 5667 5808
+ 1 5808
= 21132 21133
refl 21131
law 21135
subst 21134 52 1 5670 21136
spec 16068 5 16069
subst 21130 21131 21082 21137 21138
refl 21091
law 21140
subst 21129 21089 21082 21139 21141
subst 21095 21096 21083 21127 21142
* 21079 1
+ 59 3006
= 21144 21145
spec 79 112 16079
spec 21146 7849 21147
subst 21081 21091 21083 21143 21148
subst 21081 21083 21076 21088 21149
* 13805 6
* 21079 168
= 21152 21144
refl 21151
law 21154
subst 21153 6 7849 18484 21155
spec 16381 1 16382
subst 21069 113 13805 21157 21071
subst 21052 21151 21078 21156 21158
subst 21052 21078 21076 21150 21159
subst 21077 21050 21076 21160 21071
+ 21074 21082
+ 8831 127
+ 21163 18726
= 21164 1
+ 64 112
+ 1 21166
+ 8785 21167
+ 5808 127
+ 5 21169
+ 8831 21170
= 21171 1
+ 8785 21166
+ 1 21173
+ 8831 21169
+ 5 21175
= 21176 8
+ 8831 9550
+ 5808 17910
= 21178 21179
spec 18928 64 18929
spec 21180 112 21181
refl 21174
law 21183
subst 21177 21173 21075 21182 21184
spec 18928 1 18929
spec 17912 21166 21186
subst 21172 21174 21076 21185 21187
+ 112 21082
+ 8785 21189
+ 127 18726
+ 8831 21191
= 21192 17910
= 21191 1
+ 112 64
+ 1 21195
+ 127 5808
+ 5 21197
= 21198 8
spec 16381 64 16382
refl 21196
law 21201
subst 21199 21195 21166 21200 21202
spec 16402 64 16403
subst 21194 21196 21167 21203 21204
refl 21190
law 21206
subst 21193 21189 21167 21205 21207
+ 21163 1
+ 8831 128
= 21209 21210
+ 8787 5
+ 21212 1
= 21213 18924
all 21214
spec 23 8785 2141
spec 21215 112 21216
spec 21211 21082 21217
subst 21165 21190 21168 21208 21218
subst 21165 21168 21076 21188 21219
+ 21074 19692
+ 21163 20400
= 21222 21209
= 20400 1
= 20400 59
subst 21225 6 7849 18484 21026
subst 21224 21089 21082 21139 21226
refl 21221
law 21228
subst 21223 19692 21082 21227 21229
= 21048 21035
= 21047 1
= 21047 3006
subst 21233 6 7849 18484 21065
subst 21232 21090 21074 21124 21234
refl 21032
law 21236
subst 21231 20972 21074 21235 21237
subst 21049 21221 21162 21230 21238
subst 21049 21162 21076 21220 21239
subst 21049 21076 21050 21161 21240
subst 21049 21050 21033 21073 21241
mp 21034 21046 21242
mp 21006 21031 21243
mp 2266 2141 21244
intro 21245
gen 21246
mp 116 2141 21247
intro 21248
dne 21249
intro 21250
intro 21251
gen 21252
gen 21253
gen 21254
mp 227 21005 21255
intro 21256
+ 5 193
= 21258 0
= 193 0
imp 21259 21260
imp 217 21261
all 21262
= 18500 0
imp 21264 890
ind 217
mp 21265 21266 12336
= 9 0
nz 8
law 21269
s 18
= 21271 1
+ 17 6
= 1 21273
addS 5 1
law 21275
refl 21258
law 21277
subst 21274 21258 9 21276 21278
subst 21272 21258 0 2141 21279
mp 21268 21270 21280
intro 21281
dne 21282
intro 21283
intro 21284
gen 21285
mp 21263 21267 21286
gen 21287
mp 219 21257 21288
intro 21289
spec 12962 1 12963
mp 108 21291 2141
mp 187 21292 2141
mp 186 12342 21293
mp 204 21294 2141
mp 5394 12338 21295
intro 21296
dne 21297
intro 21298
intro 21299
gen 21300
gen 21301
mp 215 21290 21302
intro 21303
spec 1763 1 2141
= 4461 1
= 1 133
refl 135
law 21308
subst 21307 135 17 2141 21309
subst 2268 17 135 21310 2843
= 4461 128
+ 51 13805
+ 112 193
+ 127 6
= 1 21315
= 21315 1
+ 112 302
+ 127 7849
= 21319 1
+ 51 113
+ 51 8286
= 21322 302
refl 21321
law 21324
subst 21323 113 13805 21157 21325
+ 127 302
+ 51 128
= 21327 21328
spec 16393 51 16394
spec 21329 1 21330
subst 21320 21321 21313 21326 21331
= 21315 128
refl 21314
law 21334
subst 21333 193 302 18514 21335
subst 21317 21318 21313 21332 21336
subst 21316 21314 21313 21337 21335
+ 16734 1
+ 16141 5
= 21340 1
+ 16141 1
= 21342 21328
spec 7853 112 7854
spec 21343 1 21344
subst 21341 21321 21313 21326 21345
= 4461 13
refl 736
law 21348
subst 21347 369 16734 16940 21349
subst 21306 21339 21313 21346 21350
subst 21306 21313 21314 21338 21351
subst 21312 193 5 19246 21352
subst 21306 135 17 21311 21353
mp 1728 21305 21354
intro 21355
mp 1765 2141 21356
intro 21357
gen 21358
mp 196 3427 21359
intro 21360
dne 21361
mp 1731 2141 21362
intro 21363
= 112 113
= 1 5437
refl 5429
law 21367
subst 21366 5429 17 18874 21368
subst 21365 0 1 3414 21369
subst 4361 25 5 2141 21370
mp 37 2141 21371
intro 21372
dne 21373
mp 1731 2141 21374
intro 21375
mp 192 21364 21376
intro 21377
dne 21378
mp 1731 2141 21379
intro 21380
gen 21381
mp 107 2141 21382
intro 21383
dne 21384
intro 21385
intro 21386
gen 21387
gen 21388
mp 211 21304 21389
intro 21390
imp 1314 4253
all 21392
imp 206 21393
all 21394
imp 97 89
imp 21396 3345
all 21397
ind 206
mp 97 2141 3378
intro 21400
dne 21401
intro 21402
gen 21403
mp 21398 21399 21404
spec 175 1 2141
spec 174 17 21406
spec 20967 1 2141
= 633 6
imp 21409 89
all 21410
imp 21411 89
imp 706 21412
spec 175 17 2141
spec 21413 1 21414
mp 121 21415 2141
subst 4366 193 5 19246 21416
mp 1731 2141 21417
intro 21418
mp 358 21408 21419
mp 350 21407 21420
subst 20387 193 5 19246 21421
mp 3233 2141 21422
intro 21423
gen 21424
mp 196 3427 21425
intro 21426
dne 21427
mp 4253 2141 21428
intro 21429
spec 97 6 2141
subst 4319 0 1 3414 21431
mp 4253 2141 21432
intro 21433
mp 192 21430 21434
intro 21435
dne 21436
intro 21437
gen 21438
intro 21439
gen 21440
mp 21395 21405 21441
mp 207 21391 21442
intro 21443
imp 21260 89
= 6 193
imp 21446 89
all 21447
imp 21448 89
imp 21445 21449
imp 198 21450
all 21451
imp 890 89
= 0 193
imp 21454 89
all 21455
imp 21456 89
imp 21453 21457
ind 198
mp 890 2141 3381
intro 21460
dne 21461
intro 21462
mp 21458 21459 21463
= 193 193
spec 21447 1 2141
refl 193
law 21467
mp 21465 21466 21468
intro 21469
intro 21470
intro 21471
gen 21472
mp 21452 21464 21473
mp 199 21444 21474
intro 21475
spec 110 1 2141
spec 109 5 21477
subst 2919 5 1 2141 3004
mp 3008 21478 21479
mp 204 12343 21480
mp 5394 12338 21481
intro 21482
intro 21483
gen 21484
gen 21485
mp 190 21476 21486
intro 21487
nz 1
law 21489
= 21258 5427
+ 1 6
= 21492 18500
= 6 0
imp 21493 21494
+ 1 168
= 21496 13
= 168 5
imp 21497 21498
all 21499
spec 46 193 2141
spec 21500 0 21501
spec 21495 5 21502
= 21273 1
= 1 5429
refl 5427
law 21506
subst 21505 5427 5 5662 21507
subst 18450 5 5427 21508 2141
+ 17 7849
= 21510 1
+ 17 302
= 21512 18460
spec 16236 51 16237
spec 21513 1 21514
subst 21511 7851 18447 18458 21515
= 21273 25
subst 21517 193 302 18514 21278
subst 21504 17394 18447 21516 21518
subst 21504 18447 7 18489 21519
subst 21504 7 5427 21509 21520
mp 21491 21503 21521
mp 21260 21490 21522
mp 89 2141 21523
intro 21524
gen 21525
mp 179 2141 21526
intro 21527
dne 21528
intro 21529
gen 21530
mp 182 21488 21531
intro 21532
spec 20669 1 2141
+ 369 5
= 21535 193
= 1 135
refl 25
law 21538
subst 21537 25 5 2141 21539
subst 2919 5 25 21540 3004
= 21535 1
+ 51 42
s 25
s 135
= 1 21545
= 21545 1
+ 42 51
+ 5 112
+ 21549 51
= 21550 1
+ 1 18451
spec 17395 17 17397
+ 1 18469
+ 5 16923
= 21555 8
refl 21554
law 21557
subst 21556 18469 18451 18869 21558
+ 21549 1
= 21560 16234
spec 22 17 15955
spec 21561 51 21562
subst 21551 21554 21552 21559 21563
subst 21551 21552 21543 21553 21564
s 42
= 1 21550
+ 42 0
s 21568
+ 21549 0
s 21570
= 21571 193
add0 42
law 21573
refl 21569
law 21575
subst 21572 21568 42 21574 21576
addS 42 0
law 21578
subst 21551 21569 21566 21577 21579
refl 21548
law 21581
subst 21567 21548 21566 21580 21582
= 21545 193
spec 13806 1 13807
refl 21544
law 21586
subst 21584 25 42 21585 21587
subst 21547 21566 21548 21583 21588
subst 21547 21548 21543 21565 21589
subst 21546 21544 21543 21590 21587
+ 16734 5
= 21592 1
+ 51 135
= 21594 302
refl 18460
law 21596
subst 21595 25 42 21585 21597
= 21339 21321
spec 7853 17 7854
spec 21599 1 21600
subst 21593 18460 21543 21598 21601
= 21535 13
refl 169
law 21604
subst 21603 168 18451 18884 21605
subst 21542 18459 21543 21602 21606
subst 21542 21543 21544 21591 21607
subst 21536 25 5 21541 21608
mp 170 21534 21609
intro 21610
mp 20671 2141 21611
intro 21612
gen 21613
mp 107 2141 21614
intro 21615
dne 21616
intro 21617
gen 21618
gen 21619
mp 176 21533 21620
intro 21621
spec 130 1 2141
+ 113 5
= 21624 18
= 8287 113
= 8286 112
imp 21626 21627
= 13501 8
= 13500 5
imp 21629 21630
all 21631
spec 40 113 2141
spec 21632 17 21633
spec 21628 5 21634
+ 8286 17
= 21636 1
+ 1 21549
+ 133 5
= 1 21639
= 21639 1
+ 17 127
+ 21642 5
= 21643 1
+ 5 13805
spec 32 112 16252
+ 17 8286
= 21647 25
refl 16234
law 21649
subst 21648 113 13805 21157 21650
+ 21642 1
+ 17 128
= 21652 21653
spec 15914 112 15915
spec 21654 1 21655
subst 21644 16234 21645 21651 21656
subst 21644 21645 21638 21646 21657
= 21639 13
spec 16381 5 16382
refl 159
law 21661
subst 21659 135 21549 21660 21662
subst 21641 21560 21638 21658 21663
subst 21640 159 21638 21664 21662
+ 13805 5
+ 21079 17
= 21667 1
+ 1 135
+ 5 133
= 21670 8
refl 21669
law 21672
subst 21671 135 21549 21660 21673
+ 21079 1
= 21675 16401
spec 22 112 15955
spec 21676 5 21677
subst 21668 21669 21638 21674 21678
= 21636 42
refl 21624
law 21681
subst 21680 113 13805 21157 21682
subst 21637 21666 21638 21679 21683
subst 21637 21638 159 21665 21684
subst 21637 159 18 2141 21685
mp 21625 21635 21686
mp 114 21623 21687
intro 21688
mp 132 2141 21689
intro 21690
gen 21691
mp 162 2141 21692
intro 21693
dne 21694
intro 21695
gen 21696
gen 21697
gen 21698
mp 167 21622 21699
intro 21700
+ 9287 1
= 21702 146
imp 21703 89
all 21704
imp 21705 89
+ 9289 1
= 21707 9287
imp 21708 89
all 21709
imp 21710 89
+ 8785 3006
+ 9287 21712
= 21713 146
spec 21709 21712 2141
+ 8831 64
+ 9289 21716
= 21717 5842
= 1 15812
refl 546
law 21720
subst 21719 546 127 2141 21721
subst 10821 127 546 21722 10959
* 15812 5
+ 8831 21724
+ 9289 21725
* 15812 1
= 21726 21727
= 1 8286
refl 113
law 21730
subst 21729 113 17 2141 21731
subst 2268 17 113 21732 2843
= 21726 1
+ 8785 8787
+ 9326 21735
+ 64 21736
* 546 113
* 15812 8286
= 1 21739
= 21739 1
+ 5 435
* 21742 13805
+ 17 583
* 21744 21079
= 21745 1
+ 64 8785
+ 9326 8787
+ 21747 21748
+ 5808 8831
+ 6653 8804
+ 21750 21751
= 21752 1
+ 8785 21748
+ 64 21754
+ 8831 21751
+ 5808 21756
= 21757 9550
+ 8831 15886
+ 6653 17910
= 21759 21760
spec 18928 9326 18929
spec 21761 8787 21762
refl 21755
law 21764
subst 21758 21754 21736 21763 21765
+ 21750 1
= 21767 21179
spec 10463 8785 10464
spec 21768 21748 21769
subst 21753 21755 21737 21766 21770
* 5 13805
* 435 13805
+ 21772 21773
* 17 21079
* 583 21079
+ 21775 21776
= 21777 1
+ 21747 21773
+ 21750 21776
= 21780 21767
= 21776 1
+ 9334 9287
+ 6661 9289
= 21784 1
+ 9326 9287
+ 6653 9289
= 21787 15886
refl 21786
law 21789
subst 21788 9287 8787 9292 21790
+ 1 9289
= 21784 21792
refl 21783
law 21794
subst 21793 9334 9326 9339 21795
subst 21785 21786 21748 21791 21796
* 583 8
+ 6661 5792
= 21798 21799
spec 9414 1 9415
spec 21800 112 21801
subst 21782 21783 21748 21797 21802
refl 21779
law 21804
subst 21781 21773 21748 21803 21805
+ 1 21776
= 21777 21807
= 21775 1
+ 59 8785
+ 69 8831
= 21811 18748
refl 21810
law 21813
subst 21812 59 64 9564 21814
spec 72 112 9984
subst 21809 21810 21747 21815 21816
refl 21774
law 21818
subst 21808 21772 21747 21817 21819
subst 21778 21779 21749 21806 21820
* 21744 1
+ 70 5792
= 21822 21823
spec 9598 435 9599
spec 21824 13805 21825
subst 21746 21774 21749 21821 21826
subst 21746 21749 21737 21771 21827
* 21742 113
* 21744 8286
= 21830 21822
refl 21829
law 21832
subst 21831 113 13805 21157 21833
* 1 8286
= 21739 21835
spec 7954 5 7955
refl 21738
law 21838
subst 21836 546 21742 21837 21839
subst 21741 21829 21743 21834 21840
subst 21741 21743 21737 21828 21841
subst 21740 21738 21737 21842 21839
+ 9326 8785
+ 64 21844
+ 8787 21845
+ 6653 8831
+ 5808 21847
+ 8804 21848
= 21849 1
+ 8787 21844
+ 64 21851
+ 8804 21847
+ 5808 21853
= 21854 9550
= 21853 1
+ 8787 8785
+ 9326 21857
+ 8804 8831
+ 6653 21859
= 21860 15886
+ 8804 1
+ 1 8804
= 21862 21863
spec 15 8787 2141
spec 21864 8785 21865
refl 21858
law 21867
subst 21861 21857 21735 21866 21868
+ 8804 15886
+ 6653 21862
= 21870 21871
+ 8825 8
+ 8825 1
+ 5 21874
= 21873 21875
all 21876
spec 34 8787 2141
spec 21877 9326 21878
spec 21872 8785 21879
subst 21856 21858 21736 21869 21880
refl 21852
law 21882
subst 21855 21851 21736 21881 21883
+ 8804 9550
+ 5808 21862
= 21885 21886
spec 21877 64 21878
spec 21887 21844 21888
subst 21850 21852 21737 21884 21889
* 546 1
+ 8785 21891
+ 8787 21892
+ 8804 21725
= 21894 21862
= 21725 1
+ 64 9326
+ 8785 21897
+ 5808 6653
+ 8831 21899
= 21900 1
+ 8785 9326
+ 64 21902
+ 8831 6653
+ 5808 21904
= 21905 9550
spec 18749 9326 18750
refl 21903
law 21908
subst 21906 21902 21844 21907 21909
spec 21180 9326 21181
subst 21901 21903 21845 21910 21911
= 21725 17910
= 21724 1
* 21742 1
* 21744 5
= 21916 1
+ 59 9334
+ 69 6661
= 21919 1
+ 64 9334
+ 5808 6661
= 21922 9550
refl 21921
law 21924
subst 21923 9334 9326 9339 21925
= 21919 9998
refl 21918
law 21928
subst 21927 59 64 9564 21929
subst 21920 21921 21897 21926 21930
spec 21824 1 21825
subst 21917 21918 21897 21931 21932
= 21724 64
refl 21891
law 21935
subst 21934 546 21742 21837 21936
subst 21914 21915 21897 21933 21937
refl 21892
law 21939
subst 21913 21891 21897 21938 21940
subst 21896 21898 21845 21912 21941
refl 21893
law 21943
subst 21895 21892 21845 21942 21944
+ 1 21725
= 21726 21946
+ 9287 21892
refl 21948
law 21949
subst 21947 9287 8787 9292 21950
subst 21734 21893 21846 21945 21951
subst 21734 21846 21737 21890 21952
subst 21734 21737 21738 21843 21953
subst 21728 113 17 21733 21954
subst 21718 546 127 21723 21955
mp 21714 21715 21956
intro 21957
mp 21711 2141 21958
intro 21959
gen 21960
mp 116 2141 21961
intro 21962
dne 21963
mp 21706 2141 21964
intro 21965
gen 21966
mp 131 2141 21967
intro 21968
dne 21969
intro 21970
intro 21971
gen 21972
gen 21973
gen 21974
gen 21975
mp 158 21701 21976
intro 21977
+ 1033 1
= 21979 133
imp 21980 89
all 21981
imp 21982 89
+ 3881 1
= 21984 1033
imp 21985 89
all 21986
imp 21987 89
+ 1033 8
= 21989 133
spec 21986 8 2141
+ 3881 18
= 21992 13805
+ 15812 1
= 21992 21994
= 21992 1
+ 112 435
+ 5 21997
+ 1 21998
+ 546 113
+ 15812 8286
= 1 22001
= 22001 1
+ 21742 13805
+ 21744 21079
= 22005 1
+ 1 21997
+ 5 22007
spec 32 21997 16252
+ 435 13805
+ 5 22010
+ 583 21079
+ 17 22012
= 22013 25
= 22012 1
+ 1 1033
+ 5 3881
= 22017 8
spec 7954 112 7955
refl 22016
law 22020
subst 22018 1033 21997 22019 22021
+ 583 8
+ 5 1104
= 22023 22024
spec 7815 1 7816
spec 22025 112 22026
subst 22015 22016 22007 22022 22027
refl 22011
law 22029
subst 22014 22010 22007 22028 22030
+ 21744 1
+ 17 1104
= 22032 22033
spec 15914 435 15915
spec 22034 13805 22035
subst 22006 22011 22008 22031 22036
subst 22006 22008 21999 22009 22037
+ 21742 113
+ 21744 8286
= 22040 22032
refl 22039
law 22042
subst 22041 113 13805 21157 22043
+ 1 8286
= 22001 22045
refl 22000
law 22047
subst 22046 546 21742 21837 22048
subst 22003 22039 22004 22044 22049
subst 22003 22004 21999 22038 22050
subst 22002 22000 21999 22051 22048
+ 21997 13
+ 127 583
+ 22054 15964
= 22055 1
+ 1 21742
+ 112 22057
+ 5 21744
+ 127 22059
= 22060 1
+ 112 21742
+ 1 22062
+ 127 21744
+ 5 22064
= 22065 8
+ 127 25
= 22067 21653
spec 16393 5 16394
spec 22068 435 22069
refl 22063
law 22071
subst 22066 22062 21998 22070 22072
spec 16402 21742 16403
subst 22061 22063 21999 22073 22074
+ 435 13
+ 112 22076
+ 583 15964
+ 127 22078
= 22079 128
= 22078 1
+ 1 546
+ 5 15812
= 22083 8
refl 22082
law 22085
subst 22084 546 21742 21837 22086
spec 22025 5 22026
subst 22081 22082 22057 22087 22088
refl 22077
law 22090
subst 22080 22076 22057 22089 22091
+ 22054 1
+ 127 1104
= 22093 22094
+ 546 1
= 22096 16390
all 22097
spec 23 112 2141
spec 22098 435 22099
spec 22095 13 22100
subst 22056 22077 22058 22092 22101
subst 22056 22058 21999 22075 22102
+ 21997 8
+ 22054 18
= 22105 22093
refl 22104
law 22107
subst 22106 8 13 16194 22108
+ 1 18
= 21992 22110
refl 21989
law 22112
subst 22111 1033 21997 22019 22113
subst 21996 22104 22053 22109 22114
subst 21996 22053 21999 22103 22115
subst 21996 21999 22000 22052 22116
subst 21995 113 17 21733 22117
subst 21993 546 127 21723 22118
mp 21990 21991 22119
intro 22120
mp 21988 2141 22121
intro 22122
gen 22123
mp 116 2141 22124
intro 22125
dne 22126
mp 21983 2141 22127
intro 22128
gen 22129
mp 131 2141 22130
intro 22131
dne 22132
intro 22133
intro 22134
gen 22135
gen 22136
gen 22137
gen 22138
mp 145 21978 22139
intro 22140
= 8288 17
spec 20584 8 2141
+ 435 18
= 22144 1
= 22144 13
= 1 13500
subst 22147 8286 112 2141 13629
subst 3771 112 8286 22148 3773
+ 1 21079
+ 13500 5
= 1 22151
= 22151 1
+ 13802 5
= 22154 1
+ 5 10935
spec 32 127 16252
+ 17 546
= 22158 25
spec 10443 1 10444
refl 16401
law 22161
subst 22159 128 10935 22160 22162
+ 13802 1
+ 17 2149
= 22164 22165
spec 15914 127 15915
spec 22166 1 22167
subst 22155 16401 22156 22163 22168
subst 22155 22156 22150 22157 22169
= 22151 13
spec 10443 5 10444
refl 8287
law 22173
subst 22171 8286 21079 22172 22174
subst 22153 21675 22150 22170 22175
subst 22152 8287 22150 22176 22174
+ 127 13
+ 435 15964
= 22179 1
+ 5 13500
= 22181 8
refl 22045
law 22183
subst 22182 8286 21079 22172 22184
all 22025
spec 34 127 2141
spec 22186 1 22187
spec 16392 5 22188
subst 22180 22045 22150 22185 22189
= 22144 2149
refl 8288
law 22192
subst 22191 8 13 16194 22193
subst 22145 22178 22150 22190 22194
subst 22145 22150 8287 22177 22195
subst 22146 8286 112 22149 22196
subst 22145 113 17 21733 22197
mp 22142 22143 22198
intro 22199
mp 20586 2141 22200
intro 22201
gen 22202
mp 116 2141 22203
intro 22204
dne 22205
mp 15492 2141 22206
intro 22207
gen 22208
mp 116 2141 22209
intro 22210
dne 22211
intro 22212
intro 22213
gen 22214
gen 22215
gen 22216
mp 126 22141 22217
intro 22218
= 5427 1
spec 106 0 2141
= 5429 1
subst 22222 5 1 2141 5662
mp 22220 22221 22223
intro 22224
intro 22225
gen 22226
gen 22227
mp 111 22219 22228
intro 22229
= 18495 193
spec 100 51 2141
= 1 6
subst 22233 193 302 18514 21468
subst 18499 302 193 22234 18497
mp 22231 22232 22235
intro 22236
gen 22237
mp 103 22230 22238
intro 22239
spec 95 1 2141
spec 3 1 2141
mp 3 22241 22242
intro 22243
gen 22244
mp 98 22240 22245
intro 22246
= 18500 1
spec 90 0 2141
mp 22248 22249 18504
intro 22250
gen 22251
mp 93 22247 22252
intro 22253
* 69 193
* 17 221
= 22255 22256
imp 84 22257
all 22258
* 1 0
* 5 22260
= 1000 22261
ind 84
* 69 0
= 22264 1
* 5 0
* 17 0
= 22267 70
= 1 22266
mul0 1
law 22270
refl 22260
law 22272
subst 22269 22260 0 22271 22273
refl 22266
law 22275
subst 22268 0 22260 22274 22276
= 1 22267
mul0 5
law 22279
subst 22278 22266 0 22280 22276
subst 3372 22266 22261 22277 22281
mul0 59
law 22283
subst 22265 0 22261 22282 22284
mp 22262 22263 22285
* 419 6
= 22287 1
+ 82 69
* 419 5
+ 22290 419
= 22291 1
+ 83 69
+ 19169 419
= 22294 1
+ 59 5
* 17 22296
+ 69 17
* 112 22298
= 22299 324
= 1 21053
mulS 5 1
law 22302
refl 221
law 22304
subst 22301 221 22296 22303 22305
refl 22297
law 22307
subst 22300 22296 221 22306 22308
= 1 22299
+ 69 1
* 112 22311
+ 19169 324
= 22312 22313
spec 16793 59 16794
spec 22314 5 22315
subst 22310 22297 22293 22316 22308
subst 22295 22297 22256 22309 22317
= 22291 18256
refl 22289
law 22320
subst 22319 82 83 2141 22321
subst 22292 22293 22256 22318 22322
mulS 69 1
law 22324
subst 22288 22289 22256 22323 22325
intro 22326
gen 22327
mp 22259 22286 22328
gen 22329
gen 22330
mp 87 22254 22331
intro 22332
* 6900 5
= 22334 1
* 1 18
* 5 6900
= 22337 1
+ 9561 64
+ 8785 5808
= 22340 1
+ 70 64
+ 148 5808
+ 148 1
= 22343 22344
spec 66 1 2141
spec 65 5 22346
refl 22342
law 22348
subst 22345 64 59 22347 22349
= 22340 21133
spec 65 17 22346
refl 22339
law 22353
subst 22351 9561 70 22352 22354
subst 22341 22342 77 22350 22355
* 5 113
+ 8785 59
= 22357 22358
spec 73 17 16054
spec 22359 5 22360
subst 22338 22339 77 22356 22361
* 6900 1
* 1 6900
= 22363 22364
spec 66 18 2141
spec 22365 1 22366
subst 22335 22336 77 22362 22367
gen 22368
gen 22369
gen 22370
mp 81 22333 22371
intro 22372
* 17 21258
+ 69 220
= 22374 22375
imp 72 22376
all 22377
* 5 18500
+ 59 22266
= 22379 22380
ind 72
* 17 5427
= 22383 1
= 69 1
+ 59 0
+ 69 0
= 22387 22311
refl 22386
law 22389
subst 22388 0 22266 22281 22390
= 1 22387
add0 59
law 22393
subst 22392 22386 59 22394 22390
subst 22385 22386 22380 22391 22395
= 22383 70
refl 22379
law 22398
subst 22397 18500 1 18504 22399
subst 22384 59 22380 22396 22400
mp 22381 22382 22401
* 112 21273
= 22403 1
* 17 9
* 112 21271
= 22406 1
+ 68 17
* 112 18
+ 22409 112
= 22410 1
+ 71 17
+ 419 148
+ 22413 112
= 22414 1
+ 70 17
+ 69 22416
+ 148 112
+ 419 22418
+ 419 1
= 22419 22420
mulS 17 1
law 22422
subst 20973 220 22416 22423 20975
refl 22417
law 22425
subst 22421 22416 220 22424 22426
+ 22413 1
+ 419 22344
= 22428 22429
+ 2917 5
+ 22431 1
+ 2917 8
= 22432 22433
all 22434
spec 23 69 2141
spec 22435 70 22436
spec 22430 17 22437
subst 22415 22417 22375 22427 22438
= 22410 13805
refl 22408
law 22441
subst 22440 68 71 2141 22442
subst 22411 22412 22375 22439 22443
mulS 17 8
law 22445
subst 22407 22408 22375 22444 22446
= 22403 324
refl 22374
law 22449
subst 22448 21258 9 21276 22450
subst 22404 22405 22375 22447 22451
intro 22452
gen 22453
mp 22378 22402 22454
gen 22455
gen 22456
mp 75 22373 22457
intro 22458
= 221 20028
imp 65 22460
all 22461
= 22260 48
ind 65
= 22266 1
* 0 5
= 1 22466
spec 49 1 2141
refl 48
law 22469
subst 22467 48 0 22468 22470
subst 22465 0 48 22471 22271
mp 22463 22464 22472
= 21053 1
= 22298 1
+ 64 5
= 1 12978
spec 62 1 2141
spec 61 5 22478
refl 20028
law 22480
subst 22477 20028 22476 22479 22481
= 22298 42
refl 22296
law 22484
subst 22483 59 64 2141 22485
subst 22475 22476 20028 22482 22486
subst 22474 22296 20028 22487 22303
intro 22488
gen 22489
mp 22462 22473 22490
gen 22491
mp 67 22459 22492
intro 22493
* 6 193
+ 221 193
= 22495 22496
imp 61 22497
all 22498
+ 22260 0
= 20151 22500
ind 61
= 20155 1
+ 22266 0
= 1 22504
add0 22260
law 22506
refl 22500
law 22508
subst 22505 22500 22260 22507 22509
subst 3372 22260 22500 22510 22274
subst 22503 0 22500 22511 20159
mp 22501 22502 22512
* 168 6
= 22514 1
+ 267 168
= 22516 1
+ 60 6
+ 69 5
+ 22519 168
= 22520 1
+ 60 5
s 22522
+ 22519 17
s 22524
= 22525 1
+ 22296 1
s 22527
+ 22298 5
s 22529
= 22530 1
+ 22296 193
+ 22298 6
= 22533 21492
refl 22532
law 22535
subst 22534 22296 221 22306 22536
= 1 22533
addS 22296 1
law 22539
subst 22538 22532 22528 22540 22536
subst 22531 22532 22496 22537 22541
= 22525 193
+ 22519 1
+ 22311 5
= 22544 22545
+ 516 1
+ 22420 5
= 22547 22548
all 22549
spec 29 59 2141
spec 22550 1 22551
spec 22546 5 22552
refl 22523
law 22554
subst 22543 22522 22527 22553 22555
subst 22526 22528 22496 22542 22556
addS 60 5
law 22558
subst 22521 22523 22496 22557 22559
= 22516 21496
subst 22561 58 60 2141 20275
subst 22517 22518 22496 22560 22562
mulS 6 1
law 22564
subst 22515 20273 22496 22563 22565
intro 22566
gen 22567
mp 22499 22513 22568
gen 22569
mp 63 22494 22570
intro 22571
* 51 193
= 22573 193
imp 56 22574
all 22575
* 51 0
= 22577 0
ind 56
mul0 51
law 22580
mp 22578 22579 22581
* 51 6
= 22583 1
+ 55 51
+ 233 51
= 22586 1
+ 55 0
s 22588
+ 233 0
s 22590
= 22591 1
s 55
= 234 193
refl 22593
law 22595
subst 22594 55 1 2141 22596
= 22591 193
add0 55
law 22599
refl 22589
law 22601
subst 22598 22588 55 22600 22602
subst 22592 22593 193 22597 22603
addS 55 0
law 22605
subst 22587 22589 193 22604 22606
mulS 51 1
law 22608
subst 22584 22585 193 22607 22609
intro 22610
gen 22611
mp 22576 22582 22612
mp 57 22572 22613
intro 22614
= 5667 1
+ 22260 1
+ 22266 5
= 22618 1
= 22618 13
refl 22617
law 22621
subst 22620 22260 0 22271 22622
subst 22619 2 1 22242 22623
mulS 1 0
law 22625
subst 22616 22617 1 22624 22626
gen 22627
mp 54 22615 22628
intro 22629
* 0 193
= 22631 0
imp 49 22632
all 22633
* 0 0
= 22635 0
ind 49
mul0 0
law 22638
mp 22636 22637 22639
* 0 6
= 22641 1
+ 48 0
+ 22466 0
= 22644 1
add0 48
law 22646
subst 22645 48 0 2141 22647
mulS 0 1
law 22649
subst 22642 22643 0 22648 22650
intro 22651
gen 22652
mp 22634 22640 22653
mp 50 22630 22654
intro 22655
= 113 25
imp 22657 2266
= 128 8
imp 22659 20986
all 22660
spec 40 17 2141
spec 22661 5 22662
spec 22658 1 22663
= 135 1
= 21549 1
spec 14 5 18496
subst 22666 13 8 22667 2141
subst 22665 42 8 22668 21585
mp 36 22664 22669
intro 22670
gen 22671
gen 22672
gen 22673
mp 47 22656 22674
intro 22675
+ 17 193
= 22677 21258
imp 22678 37
imp 38 22679
all 22680
= 5427 18500
imp 22682 104
ind 38
subst 22222 18500 1 18504 2141
subst 2968 5427 1 22685 21508
intro 22686
mp 22683 22684 22687
= 21544 9
inj 25 8
law 22690
+ 112 6
= 22692 1
subst 22693 21258 9 21276 2141
= 1 22692
addS 17 1
law 22696
refl 22677
law 22698
subst 22695 22677 21544 22697 22699
subst 21547 22677 9 22694 22700
mp 22689 22691 22701
mp 36 2141 22702
intro 22703
intro 22704
gen 22705
mp 22681 22688 22706
gen 22707
gen 22708
mp 41 22676 22709
intro 22710
+ 112 18
= 22712 1
+ 6900 5
= 22714 1
+ 15964 1
+ 17 112
+ 22717 1
= 22718 16653
spec 15914 17 15915
spec 22719 1 22720
= 22714 13
spec 13806 5 13807
refl 19
law 22724
subst 22722 18 15964 22723 22725
subst 22715 22716 31 22721 22726
= 1 22714
+ 6900 1
= 22729 16652
spec 8290 5 8291
spec 22730 1 22731
subst 22728 19 20 22732 22725
subst 22713 19 31 22727 22733
gen 22734
gen 22735
gen 22736
mp 35 22711 22737
intro 22738
+ 17 13
+ 135 17
= 1 22741
spec 8290 1 8291
spec 15913 5 22743
refl 26
law 22745
subst 22742 26 22740 22744 22746
= 22712 113
refl 20
law 22749
subst 22748 8 13 16194 22750
subst 22713 22740 26 22747 22751
subst 22715 20 26 22752 22732
gen 22753
gen 22754
gen 22755
mp 30 22739 22756
intro 22757
+ 18 193
+ 17 21258
= 22759 22760
imp 21 22761
all 22762
+ 8 0
+ 5 18500
= 22764 22765
ind 21
+ 18 0
= 22768 1
= 18 25
= 1 5427
refl 18500
law 22772
subst 22771 18500 1 18504 22773
subst 22770 1 18500 22774 5255
add0 8
law 22776
subst 22769 8 22765 22775 22777
mp 22766 22767 22778
+ 6900 6
= 22780 1
s 19
s 22714
= 22783 1
s 20
s 22712
= 22786 1
+ 17 9
+ 112 21271
= 22789 113
refl 22788
law 22791
subst 22790 9 21258 21279 22792
= 1 22789
addS 17 8
law 22795
subst 22794 22788 22785 22796 22792
subst 22787 22788 22760 22793 22797
= 22783 193
refl 22782
law 22800
subst 22799 19 20 2141 22801
subst 22784 22785 22760 22798 22802
addS 18 1
law 22804
subst 22781 22782 22760 22803 22805
intro 22806
gen 22807
mp 22763 22779 22808
gen 22809
gen 22810
mp 24 22758 22811
intro 22812
= 21258 18442
imp 14 22814
all 22815
= 18500 2
ind 14
= 1 11930
refl 2
law 22820
subst 22819 2 1 22242 22821
subst 22220 1 2 22822 18504
mp 22817 22818 22823
s 13
= 1 18445
spec 11 1 2141
spec 10 5 22827
subst 22826 18442 22825 22828 18516
= 21271 193
refl 9
law 22831
subst 22830 8 13 2141 22832
subst 21272 22825 18442 22829 22833
subst 21504 9 18442 22834 21276
intro 22835
gen 22836
mp 22816 22824 22837
gen 22838
mp 16 22813 22839
intro 22840
+ 6 193
s 21258
= 22842 22843
imp 10 22844
all 22845
+ 193 0
= 22847 18501
ind 10
+ 6 0
= 22850 1
subst 21446 1 18500 22774 21468
add0 193
law 22853
subst 22851 193 18501 22852 22854
mp 22848 22849 22855
+ 168 6
= 22857 1
s 7
s 18448
= 22860 1
s 9
s 21271
= 22863 193
refl 22862
law 22865
subst 22864 9 21258 21279 22866
= 22860 193
refl 22859
law 22869
subst 22868 7 9 2141 22870
subst 22861 22862 22843 22867 22871
addS 6 1
law 22873
subst 22858 22859 22843 22872 22874
intro 22875
gen 22876
mp 22846 22856 22877
gen 22878
mp 12 22841 22879
intro 22880
+ 0 193
= 22882 193
imp 3 22883
all 22884
+ 0 0
= 22886 0
ind 3
mp 22887 22888 5329
+ 0 6
= 22890 1
s 2
s 11930
= 22893 193
refl 22892
law 22895
subst 22894 2 1 2141 22896
addS 0 1
law 22898
subst 22891 22892 193 22897 22899
intro 22900
gen 22901
mp 22885 22889 22902
mp 4 22881 22903"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (n2 = n3))))))) :=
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
