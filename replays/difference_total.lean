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
s 0
v n0
+ 1 2
v n4
s 4
v n6
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n7
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n1
s 24
+ 25 2
v n5
s 27
* 28 6
s 29
= 26 30
imp 31 10
all 32
imp 33 10
* 2 30
+ 35 24
= 14 36
imp 37 10
all 38
imp 39 10
imp 40 10
imp 34 41
imp 42 10
+ 24 0
= 44 2
imp 45 10
+ 2 0
= 47 24
imp 46 48
imp 49 10
imp 43 50
imp 51 10
imp 52 10
imp 23 53
imp 54 10
imp 55 10
all 56
imp 57 10
imp 58 10
all 59
imp 60 10
imp 61 10
all 62
imp 63 10
all 64
all 65
all 66
all 67"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
imp 85 77
= 8 17
imp 105 77
all 106
imp 107 77
imp 104 108
all 109
all 110
= 5 1
imp 112 77
= 87 5
imp 114 77
all 115
imp 116 77
imp 113 117
imp 85 118
all 119
all 120
+ 39 1
= 122 6
imp 123 77
all 124
imp 125 77
all 126
v n3
s 128
= 7 129
imp 130 77
all 131
imp 132 77
* 129 1
+ 134 5
= 135 17
imp 136 77
all 137
imp 138 77
imp 139 77
imp 133 140
imp 141 77
imp 142 77
all 143
imp 144 77
all 145
all 146
* 86 128
s 148
= 7 149
imp 150 77
all 151
imp 152 77
* 149 1
+ 154 5
v n4
= 155 156
imp 157 77
all 158
imp 159 77
imp 160 77
imp 153 161
imp 162 77
* 1 149
+ 164 5
= 156 165
imp 166 77
all 167
imp 168 77
imp 169 77
imp 153 170
imp 171 77
imp 163 172
all 173
all 174
all 175
all 176
imp 172 77
all 178
imp 179 77
all 180
all 181
all 182
imp 83 105
imp 184 77
all 185
imp 186 77
all 187
all 188
* 86 156
s 190
= 7 191
imp 192 77
all 193
imp 194 77
v n5
* 1 191
+ 197 5
= 196 198
imp 199 77
all 200
imp 201 77
imp 202 77
imp 195 203
imp 204 77
imp 205 77
all 206
* 86 196
s 208
= 7 209
imp 210 77
all 211
imp 212 77
v n6
* 1 209
+ 215 5
= 214 216
imp 217 77
all 218
imp 219 77
imp 220 77
imp 213 221
imp 222 77
imp 223 77
all 224
imp 225 77
v n7
= 227 165
imp 228 77
all 229
imp 230 77
imp 231 77
imp 153 232
imp 233 77
imp 234 77
all 235
imp 236 77
all 237
hyp
spec 182 128 239
spec 238 17 240
spec 226 1 241
s 196
* 243 227
s 244
= 87 245
imp 246 77
all 247
imp 248 77
v n8
* 1 245
+ 251 17
= 250 252
imp 253 77
all 254
imp 255 77
imp 256 77
imp 249 257
imp 258 77
s 214
* 260 227
s 261
= 7 262
imp 263 77
all 264
imp 265 77
* 1 262
+ 267 5
= 250 268
imp 269 77
all 270
imp 271 77
imp 272 77
imp 266 273
imp 274 77
+ 5 17
= 276 1
imp 277 77
+ 1 17
= 279 5
imp 278 280
imp 281 77
imp 275 282
imp 283 77
imp 284 77
imp 259 285
imp 286 77
imp 287 77
all 288
imp 289 77
imp 290 77
all 291
imp 292 77
imp 293 77
all 294
imp 295 77
s 156
* 297 196
s 298
= 7 299
imp 300 77
all 301
imp 302 77
* 1 299
+ 304 5
= 214 305
imp 306 77
all 307
imp 308 77
imp 309 77
imp 303 310
imp 311 77
imp 312 77
all 313
* 86 214
s 315
= 7 316
imp 317 77
all 318
imp 319 77
* 1 316
+ 321 5
= 227 322
imp 323 77
all 324
imp 325 77
imp 326 77
imp 320 327
imp 328 77
imp 329 77
all 330
imp 331 77
= 250 165
imp 333 77
all 334
imp 335 77
imp 336 77
imp 153 337
imp 338 77
imp 339 77
all 340
imp 341 77
all 342
spec 182 156 239
spec 343 128 344
spec 332 17 345
* 260 250
s 347
= 87 348
imp 349 77
all 350
imp 351 77
v n9
* 1 348
+ 354 17
= 353 355
imp 356 77
all 357
imp 358 77
imp 359 77
imp 352 360
imp 361 77
s 227
* 363 250
s 364
= 7 365
imp 366 77
all 367
imp 368 77
* 1 365
+ 370 5
= 353 371
imp 372 77
all 373
imp 374 77
imp 375 77
imp 369 376
imp 377 77
imp 378 282
imp 379 77
imp 380 77
imp 362 381
imp 382 77
imp 383 77
all 384
imp 385 77
imp 386 77
all 387
imp 388 77
imp 389 77
all 390
imp 391 77
+ 128 1
= 393 5
imp 394 77
= 8 128
imp 395 396
imp 397 77
all 398
imp 399 77
spec 188 5 239
spec 400 1 401
* 363 353
s 403
= 87 404
imp 405 77
all 406
imp 407 77
v n10
* 1 404
+ 410 17
= 409 411
imp 412 77
all 413
imp 414 77
imp 415 77
imp 408 416
imp 417 77
s 250
* 419 353
s 420
= 7 421
imp 422 77
all 423
imp 424 77
* 1 421
+ 426 5
= 409 427
imp 428 77
all 429
imp 430 77
imp 431 77
imp 425 432
imp 433 77
imp 434 282
imp 435 77
imp 436 77
imp 418 437
imp 438 77
imp 439 77
all 440
imp 441 77
imp 442 77
all 443
imp 444 77
imp 445 77
all 446
imp 447 77
spec 446 1 239
+ 297 1
= 450 245
imp 451 77
all 452
imp 453 77
+ 251 156
= 250 455
imp 456 77
all 457
imp 458 77
imp 459 77
imp 454 460
imp 461 77
+ 128 5
= 463 1
imp 464 77
= 13 128
imp 465 466
imp 467 77
imp 275 468
imp 469 77
imp 470 77
imp 462 471
imp 472 77
imp 473 77
all 474
imp 475 77
spec 387 17 239
+ 129 1
* 297 214
s 479
= 478 480
imp 481 77
all 482
imp 483 77
* 1 480
+ 485 128
= 227 486
imp 487 77
all 488
imp 489 77
imp 490 77
imp 484 491
imp 492 77
* 243 214
s 494
= 87 495
imp 496 77
all 497
imp 498 77
* 1 495
+ 500 17
= 227 501
imp 502 77
all 503
imp 504 77
imp 505 77
imp 499 506
imp 507 77
imp 508 185
imp 509 77
imp 510 77
imp 493 511
imp 512 77
spec 474 5 239
mp 493 239 239
mp 508 239 239
mp 184 516 239
intro 517
mp 510 515 518
intro 519
mp 513 514 520
intro 521
mp 476 477 522
intro 523
mp 389 449 524
intro 525
mp 448 239 526
intro 527
gen 528
mp 186 402 529
intro 530
dne 531
mp 392 239 532
intro 533
gen 534
mp 314 346 535
intro 536
dne 537
mp 296 239 538
intro 539
gen 540
mp 207 242 541
intro 542
dne 543
gen 544
gen 545
gen 546
gen 547
intro 548
all 395
imp 550 77
imp 551 77
imp 396 77
all 553
imp 554 77
imp 552 555
spec 110 5 239
spec 556 1 557
mp 104 558 239
= 393 17
imp 560 77
= 25 128
imp 561 562
imp 563 77
all 564
imp 565 77
spec 564 1 239
intro 239
mp 184 567 568
intro 569
mp 566 239 570
intro 571
gen 572
mp 107 559 573
intro 574
dne 575
mp 187 239 576
intro 577
mp 82 239 239
intro 579
dne 580
intro 581
mp 184 567 582
intro 583
mp 566 239 584
intro 585
gen 586
mp 84 239 587
intro 588
dne 589
mp 187 239 590
intro 591
mp 104 578 592
intro 593
dne 594
gen 595
gen 596
mp 189 549 597
intro 598
imp 163 77
all 600
* 129 156
s 602
= 7 603
imp 604 77
all 605
imp 606 77
* 603 1
+ 608 5
= 609 17
imp 610 77
all 611
imp 612 77
imp 613 77
imp 607 614
imp 615 77
imp 616 77
all 617
imp 618 77
* 97 5
spec 146 620 239
spec 619 17 621
* 1 603
+ 623 5
= 196 624
imp 625 77
all 626
imp 627 77
imp 628 77
imp 607 629
imp 630 77
imp 631 77
all 632
imp 633 77
spec 632 1 239
= 609 196
imp 636 77
all 637
imp 638 77
imp 639 77
imp 607 640
imp 641 77
imp 642 631
* 209 1
+ 644 5
= 645 214
imp 646 77
all 647
imp 648 77
imp 649 77
imp 213 650
imp 651 77
imp 652 223
all 653
= 155 227
imp 655 77
all 656
imp 657 77
imp 658 77
imp 153 659
imp 660 77
imp 661 234
all 662
all 663
spec 176 128 239
spec 664 17 665
spec 654 5 666
spec 643 1 667
mp 163 668 239
mp 172 635 669
intro 670
mp 634 239 671
intro 672
gen 673
mp 601 622 674
intro 675
dne 676
gen 677
gen 678
gen 679
mp 183 599 680
intro 681
mp 153 239 239
intro 683
intro 684
mp 162 239 685
intro 686
dne 687
mp 153 239 688
mp 160 239 239
intro 690
intro 691
mp 162 239 692
intro 693
dne 694
+ 623 17
= 196 696
imp 697 77
all 698
imp 699 77
spec 698 1 239
= 196 1
* 603 5
+ 703 17
= 704 279
= 608 623
spec 54 149 239
spec 706 1 707
refl 155
law 709
subst 705 154 164 708 710
= 1 704
subst 712 155 156 239 710
subst 702 155 165 711 713
mp 166 701 714
intro 715
mp 700 239 716
intro 717
gen 718
mp 159 695 719
intro 720
dne 721
mp 169 689 722
intro 723
intro 724
gen 725
gen 726
gen 727
gen 728
mp 177 682 729
intro 730
= 135 86
imp 732 77
all 733
imp 734 77
imp 735 77
imp 133 736
imp 737 77
imp 738 77
all 739
imp 740 77
imp 145 741
all 742
= 7 86
imp 744 77
all 745
imp 746 77
* 86 1
+ 748 5
= 749 0
imp 750 77
all 751
imp 752 77
imp 753 77
imp 747 754
imp 755 77
imp 756 77
all 757
imp 758 77
ind 145
+ 46 0
= 761 0
imp 762 77
all 763
imp 764 77
imp 765 77
imp 126 766
imp 767 77
spec 757 0 239
spec 126 1 239
mp 126 239 770
* 97 0
+ 772 0
= 773 0
spec 763 0 239
* 6 0
+ 776 0
= 777 1
mul0 97
law 779
add0 772
law 781
subst 778 772 0 780 782
mp 774 775 783
intro 784
mp 765 771 785
intro 786
mp 768 769 787
intro 788
mp 759 760 789
= 7 297
imp 791 77
all 792
imp 793 77
* 297 1
+ 795 5
= 796 129
imp 797 77
all 798
imp 799 77
imp 800 77
imp 794 801
imp 802 77
imp 803 77
all 804
imp 805 77
mp 139 239 239
intro 807
intro 808
mp 141 239 809
intro 810
dne 811
= 7 243
imp 813 77
all 814
imp 815 77
* 243 1
+ 817 5
= 818 297
imp 819 77
all 820
imp 821 77
imp 822 77
imp 816 823
imp 824 77
imp 825 77
all 826
imp 827 77
= 6 129
imp 829 77
s 86
+ 831 1
= 832 297
imp 833 77
all 834
imp 835 77
+ 795 86
= 837 129
imp 838 77
all 839
imp 840 77
imp 841 77
imp 836 842
imp 843 77
spec 826 6 239
= 87 297
imp 846 77
all 847
imp 848 77
= 478 5
imp 850 77
all 851
imp 852 77
= 86 1
imp 854 77
s 129
+ 856 1
= 857 5
imp 858 77
all 859
imp 860 77
imp 855 861
imp 853 862
spec 120 6 239
spec 863 129 864
mp 849 865 239
mp 830 866 239
mp 836 239 867
+ 134 6
= 869 86
spec 839 1 239
* 297 5
+ 872 86
= 873 1
s 135
+ 872 17
s 876
= 877 97
refl 875
law 879
subst 878 135 17 239 880
addS 134 5
law 882
subst 874 875 86 881 883
mp 870 871 884
intro 885
mp 841 868 886
intro 887
mp 844 845 888
intro 889
mp 828 239 890
intro 891
= 122 297
imp 893 77
all 894
imp 895 77
+ 795 0
= 897 129
imp 898 77
all 899
imp 900 77
imp 901 77
imp 896 902
imp 903 77
spec 826 0 239
spec 126 128 239
mp 896 239 906
* 129 97
+ 908 0
= 909 86
spec 899 97 239
* 297 6
+ 912 0
= 913 1
+ 134 129
+ 872 297
= 916 1
+ 52 1
+ 52 86
= 918 919
= 1 297
= 1 86
refl 6
law 923
subst 922 6 129 239 924
refl 129
law 926
subst 921 129 6 925 927
+ 46 6
refl 929
law 930
subst 920 6 129 928 931
subst 917 869 86 884 932
mulS 129 1
law 934
add0 908
law 936
subst 914 908 915 935 937
subst 914 915 86 933 938
mp 910 911 939
intro 940
mp 901 907 941
intro 942
mp 904 905 943
intro 944
mp 828 239 945
intro 946
mp 830 892 947
intro 948
dne 949
mp 828 239 950
intro 951
gen 952
mp 138 812 953
intro 954
dne 955
intro 956
mp 133 239 239
intro 958
intro 959
mp 141 239 960
intro 961
dne 962
mp 133 957 963
mp 806 239 964
intro 965
gen 966
mp 144 239 967
intro 968
dne 969
intro 970
gen 971
mp 743 790 972
gen 973
mp 147 731 974
intro 975
imp 80 126
spec 93 0 239
spec 977 1 978
spec 80 1 239
mp 80 979 980
gen 981
mp 127 976 982
intro 983
= 478 17
imp 985 77
all 986
imp 987 77
spec 102 1 239
mp 96 989 239
= 450 128
imp 991 77
all 992
imp 993 77
spec 992 1 239
+ 297 5
= 996 1
= 1 128
+ 156 17
= 1 999
refl 463
law 1001
subst 1000 463 17 239 1002
refl 17
law 1004
subst 998 17 463 1003 1005
+ 156 1
= 996 1007
= 1 17
refl 5
law 1010
subst 1009 5 97 239 1011
+ 1 128
+ 39 1013
+ 128 97
+ 156 6
= 1 1016
= 1016 1
+ 128 122
+ 39 5
+ 156 1020
= 1021 1
+ 39 393
+ 156 5
+ 39 1024
= 1025 122
+ 1 156
= 1007 1027
spec 15 128 239
spec 1028 1 1029
refl 1023
law 1031
subst 1026 393 1013 1030 1032
+ 156 122
+ 39 1007
= 1034 1035
+ 196 8
+ 196 1
+ 5 1038
= 1037 1039
all 1040
spec 34 128 239
spec 1041 39 1042
spec 1036 1 1043
subst 1022 1023 1014 1033 1044
= 1016 1007
= 6 1
+ 1 39
spec 15 1 239
spec 14 39 1049
+ 5 39
= 1 1051
= 1051 1
+ 1 0
s 1054
+ 5 0
s 1056
= 1057 97
add0 1
law 1059
refl 1055
law 1061
subst 1058 1054 1 1060 1062
addS 1 0
law 1064
subst 1053 1055 97 1063 1065
refl 1048
law 1067
subst 1052 1048 97 1066 1068
subst 1047 1048 122 1050 1069
refl 1015
law 1071
subst 1046 97 122 1070 1072
subst 1018 1019 1014 1045 1073
subst 1017 1015 1014 1074 1072
+ 39 128
+ 1076 1
+ 39 156
+ 1078 5
= 1079 1
+ 1078 1
= 1081 1035
+ 1020 1
+ 39 8
= 1083 1084
all 1085
spec 23 39 239
spec 1086 128 1087
spec 1082 1 1088
subst 1080 1023 1014 1033 1089
= 996 13
= 297 1
+ 128 39
spec 1028 39 1029
+ 156 39
= 1 1095
= 1095 1
+ 128 0
s 1098
+ 156 0
s 1100
= 1101 97
add0 128
law 1103
refl 1099
law 1105
subst 1102 1098 128 1104 1106
addS 128 0
law 1108
subst 1097 1099 129 1107 1109
refl 1093
law 1111
subst 1096 1093 129 1110 1112
subst 1092 1093 1076 1094 1113
refl 478
law 1115
subst 1091 129 1076 1114 1116
subst 997 1077 1014 1090 1117
subst 997 1014 1015 1075 1118
subst 1008 97 5 1012 1119
subst 997 463 17 1006 1120
mp 985 995 1121
intro 1122
mp 994 239 1123
intro 1124
gen 1125
mp 100 990 1126
intro 1127
dne 1128
mp 988 239 1129
intro 1130
= 17 5
= 128 1
= 128 393
= 1 5
refl 1
law 1136
subst 1135 1 0 239 1137
= 1 1098
+ 17 0
add0 17
law 1141
refl 1140
law 1143
subst 1139 1140 17 1142 1144
subst 1134 0 1 1138 1145
subst 1133 25 5 239 1146
mp 1132 239 1147
intro 1148
dne 1149
mp 988 239 1150
intro 1151
mp 96 1131 1152
intro 1153
dne 1154
mp 988 239 1155
intro 1156
gen 1157
mp 84 239 1158
intro 1159
dne 1160
intro 1161
intro 1162
gen 1163
gen 1164
mp 121 984 1165
intro 1166
imp 117 77
= 8 86
imp 1169 77
all 1170
imp 1171 77
imp 1168 1172
all 1173
imp 110 1174
all 1175
imp 80 77
= 8 0
imp 1178 77
all 1179
imp 1180 77
imp 1177 1181
all 1182
ind 110
mp 80 239 980
intro 1185
dne 1186
intro 1187
gen 1188
mp 1183 1184 1189
= 25 129
imp 1191 77
all 1192
imp 1193 77
= 8 297
imp 1195 77
all 1196
imp 1197 77
spec 93 1 239
spec 92 17 1199
= 1007 5
imp 1201 77
all 1202
imp 1203 77
imp 1204 77
= 8 156
imp 1206 77
all 1207
imp 1208 77
imp 1205 1209
spec 1210 1 239
= 450 5
imp 1212 77
all 1213
imp 1214 77
= 450 6
imp 1216 77
all 1217
imp 1218 77
imp 1204 1219
spec 93 17 239
spec 1220 1 1221
mp 551 1222 239
subst 1215 97 5 1012 1223
mp 988 239 1224
intro 1225
mp 552 1211 1226
mp 555 1200 1227
subst 1198 97 5 1012 1228
mp 1194 239 1229
intro 1230
gen 1231
mp 100 990 1232
intro 1233
dne 1234
mp 1172 239 1235
intro 1236
= 8 129
imp 1238 77
all 1239
imp 1240 77
spec 80 6 239
subst 1241 0 1 1138 1242
mp 1172 239 1243
intro 1244
mp 96 1237 1245
intro 1246
dne 1247
intro 1248
gen 1249
intro 1250
gen 1251
mp 1176 1190 1252
mp 111 1167 1253
intro 1254
= 97 0
imp 1256 77
= 6 97
imp 1258 77
all 1259
imp 1260 77
imp 1257 1261
imp 102 1262
all 1263
= 0 0
imp 1265 77
= 0 97
imp 1267 77
all 1268
imp 1269 77
imp 1266 1270
ind 102
refl 0
law 1273
mp 1265 239 1274
intro 1275
dne 1276
intro 1277
mp 1271 1272 1278
= 97 97
spec 1259 1 239
refl 97
law 1282
mp 1280 1281 1283
intro 1284
intro 1285
intro 1286
gen 1287
mp 1264 1279 1288
mp 103 1255 1289
intro 1290
= 478 86
imp 1292 77
all 1293
imp 1294 77
spec 1293 1 239
+ 129 5
= 1297 97
= 1 463
refl 25
law 1300
subst 1299 25 5 239 1301
subst 1009 5 25 1302 1011
= 1297 1
+ 39 279
s 25
s 463
= 1 1307
= 1307 1
+ 279 39
+ 5 128
+ 1311 39
= 1312 1
+ 39 17
+ 1 1314
+ 5 122
= 1316 1084
spec 34 1 239
spec 33 39 1318
spec 1317 17 1319
+ 17 39
+ 1 1321
+ 5 1093
= 1323 8
= 393 1013
spec 15 17 239
spec 1325 39 1326
refl 1322
law 1328
subst 1324 1321 1314 1327 1329
+ 1311 1
+ 5 393
= 1331 1332
spec 23 1 239
spec 22 17 1334
spec 1333 39 1335
subst 1313 1322 1315 1330 1336
subst 1313 1315 1305 1320 1337
s 279
= 1 1312
+ 279 0
s 1341
+ 1311 0
s 1343
= 1344 97
add0 279
law 1346
refl 1342
law 1348
subst 1345 1341 279 1347 1349
addS 279 0
law 1351
subst 1313 1342 1339 1350 1352
refl 1310
law 1354
subst 1340 1310 1339 1353 1355
= 1307 97
spec 1325 1 1326
refl 1306
law 1359
subst 1357 25 279 1358 1360
subst 1309 1339 1310 1356 1361
subst 1309 1310 1305 1338 1362
subst 1308 1306 1305 1363 1360
+ 1314 1
+ 1076 5
= 1366 1
+ 39 25
+ 39 463
= 1369 122
refl 1368
law 1371
subst 1370 25 279 1358 1372
= 1077 1023
spec 1086 17 1087
spec 1374 1 1375
subst 1367 1368 1305 1373 1376
= 1297 13
= 129 1
= 1 1093
= 1093 1
s 1140
= 1099 97
refl 1382
law 1384
subst 1383 1140 17 1142 1385
addS 17 0
law 1387
subst 1381 1382 86 1386 1388
refl 1321
law 1390
subst 1380 1321 86 1389 1391
subst 1379 1321 1314 1327 1392
refl 87
law 1394
subst 1378 86 1314 1393 1395
subst 1304 1365 1305 1377 1396
subst 1304 1305 1306 1364 1397
subst 1298 25 5 1303 1398
mp 88 1296 1399
intro 1400
mp 1295 239 1401
intro 1402
gen 1403
mp 84 239 1404
intro 1405
dne 1406
intro 1407
gen 1408
gen 1409
mp 94 1291 1410
intro 1411
spec 78 1 239
spec 3 1 239
mp 3 1413 1414
intro 1415
gen 1416
mp 81 1412 1417
intro 1418
* 57 97
* 5 97
* 17 1421
= 1420 1422
imp 72 1423
all 1424
* 47 0
* 1 0
* 5 1427
= 1426 1428
ind 72
* 57 0
= 1431 1
= 0 1
* 5 0
* 17 0
= 1435 58
= 1 1434
mul0 1
law 1438
refl 1427
law 1440
subst 1437 1427 0 1439 1441
refl 1434
law 1443
subst 1436 0 1427 1442 1444
= 1 1435
mul0 5
law 1447
subst 1446 1434 0 1448 1444
subst 1433 1434 1428 1445 1449
mul0 47
law 1451
subst 1432 0 1428 1450 1452
mp 1429 1430 1453
* 128 17
* 1455 6
= 1456 1
+ 70 57
* 1455 5
+ 1459 1455
= 1460 1
+ 71 57
* 128 57
+ 1463 1455
= 1464 1
+ 47 5
* 17 1466
+ 57 17
* 128 1468
* 128 1
= 1469 1470
* 17 6
= 1 1472
mulS 5 1
law 1474
refl 1421
law 1476
subst 1473 1421 1466 1475 1477
refl 1467
law 1479
subst 1471 1466 1421 1478 1480
= 1 1469
+ 57 1
* 128 1483
+ 1463 1470
= 1484 1485
* 156 8
* 156 5
* 156 1
+ 1488 1489
= 1487 1490
all 1491
spec 62 17 239
spec 1492 47 1493
spec 1486 5 1494
subst 1482 1467 1462 1495 1480
subst 1465 1467 1422 1481 1496
+ 1 1455
= 1460 1498
refl 1458
law 1500
subst 1499 70 71 239 1501
subst 1461 1462 1422 1497 1502
mulS 57 1
law 1504
subst 1457 1458 1422 1503 1505
intro 1506
gen 1507
mp 1425 1454 1508
gen 1509
gen 1510
mp 75 1419 1511
intro 1512
+ 128 17
* 1514 5
= 1515 1
* 1 18
* 5 1514
= 1518 1
* 1 17
+ 1520 52
* 5 128
* 5 17
+ 1522 1523
= 1524 1
+ 58 52
* 128 5
+ 1527 1523
+ 1527 1
= 1528 1529
spec 54 1 239
spec 53 5 1531
refl 1526
law 1533
subst 1530 52 47 1532 1534
+ 1 1523
= 1524 1536
spec 53 17 1531
refl 1521
law 1539
subst 1537 1520 58 1538 1540
subst 1525 1526 65 1535 1541
* 5 393
+ 1522 47
= 1543 1544
spec 62 1 239
spec 61 17 1546
spec 1545 5 1547
subst 1519 1521 65 1542 1548
* 1514 1
* 1 1514
= 1550 1551
spec 54 18 239
spec 1552 1 1553
subst 1516 1517 65 1549 1554
gen 1555
gen 1556
gen 1557
mp 69 1513 1558
intro 1559
+ 5 97
* 17 1561
* 17 97
+ 57 1563
= 1562 1564
imp 60 1565
all 1566
* 5 1054
+ 47 1434
= 1568 1569
ind 60
* 17 1056
= 1572 1
= 57 1
+ 47 0
+ 57 0
= 1576 1483
refl 1575
law 1578
subst 1577 0 1434 1449 1579
= 1 1576
add0 47
law 1582
subst 1581 1575 47 1583 1579
subst 1574 1575 1569 1580 1584
= 1572 58
refl 1568
law 1587
subst 1586 1054 1 1060 1588
subst 1573 47 1569 1585 1589
mp 1570 1571 1590
+ 17 6
* 128 1592
= 1593 1
* 17 9
s 18
* 128 1596
= 1597 1
+ 56 17
* 128 18
+ 1600 128
= 1601 1
+ 59 17
+ 1455 1527
+ 1604 128
= 1605 1
+ 58 17
+ 57 1607
+ 1527 128
+ 1455 1609
+ 1455 1
= 1610 1611
* 128 6
= 1 1613
mulS 17 1
law 1615
refl 1563
law 1617
subst 1614 1563 1607 1616 1618
refl 1608
law 1620
subst 1612 1607 1563 1619 1621
+ 1604 1
+ 1455 1529
= 1623 1624
* 156 128
+ 1626 5
+ 1627 1
+ 1626 8
= 1628 1629
all 1630
spec 23 57 239
spec 1631 58 1632
spec 1625 17 1633
subst 1606 1608 1564 1622 1634
= 1601 1013
refl 1599
law 1637
subst 1636 56 59 239 1638
subst 1602 1603 1564 1635 1639
mulS 17 8
law 1641
subst 1598 1599 1564 1640 1642
= 1593 1470
addS 5 1
law 1645
refl 1562
law 1647
subst 1644 1561 9 1646 1648
subst 1594 1595 1564 1643 1649
intro 1650
gen 1651
mp 1567 1591 1652
gen 1653
gen 1654
mp 63 1560 1655
intro 1656
= 1421 620
imp 53 1658
all 1659
= 1427 36
ind 53
= 1434 1
* 0 5
= 1 1664
spec 37 1 239
refl 36
law 1667
subst 1665 36 0 1666 1668
subst 1663 0 36 1669 1439
mp 1661 1662 1670
= 1472 1
= 1468 1
+ 52 5
* 6 17
= 1 1675
spec 50 1 239
spec 49 5 1677
refl 620
law 1679
subst 1676 620 1674 1678 1680
= 1468 279
refl 1466
law 1683
subst 1682 47 52 239 1684
subst 1673 1674 620 1681 1685
subst 1672 1466 620 1686 1475
intro 1687
gen 1688
mp 1660 1671 1689
gen 1690
mp 55 1657 1691
intro 1692
* 6 97
+ 1421 97
= 1694 1695
imp 49 1696
all 1697
+ 1427 0
= 772 1699
ind 49
= 776 1
+ 1434 0
= 1 1703
add0 1427
law 1705
refl 1699
law 1707
subst 1704 1699 1427 1706 1708
subst 1433 1427 1699 1709 1442
subst 1702 0 1699 1710 780
mp 1700 1701 1711
* 86 6
= 1713 1
* 86 5
+ 1715 86
= 1716 1
+ 48 6
+ 57 5
+ 1719 86
= 1720 1
+ 48 5
s 1722
+ 1719 17
s 1724
= 1725 1
+ 1466 1
s 1727
+ 1468 5
s 1729
= 1730 1
+ 1466 97
+ 1468 6
+ 1 6
= 1733 1734
refl 1732
law 1736
subst 1735 1466 1421 1478 1737
= 1 1733
addS 1466 1
law 1740
subst 1739 1732 1728 1741 1737
subst 1731 1732 1695 1738 1742
= 1725 97
+ 1719 1
+ 1483 5
= 1745 1746
+ 1455 5
+ 1748 1
+ 1611 5
= 1749 1750
all 1751
spec 29 47 239
spec 1752 1 1753
spec 1747 5 1754
refl 1723
law 1756
subst 1744 1722 1727 1755 1757
subst 1726 1728 1695 1743 1758
addS 48 5
law 1760
subst 1721 1723 1695 1759 1761
+ 1 86
= 1716 1763
subst 1764 46 48 239 931
subst 1717 1718 1695 1762 1765
mulS 6 1
law 1767
subst 1714 929 1695 1766 1768
intro 1769
gen 1770
mp 1698 1712 1771
gen 1772
mp 51 1693 1773
intro 1774
* 39 97
= 1776 97
imp 44 1777
all 1778
* 39 0
= 1780 0
ind 44
mul0 39
law 1783
mp 1781 1782 1784
* 39 6
= 1786 1
+ 43 39
* 39 5
+ 1789 39
= 1790 1
+ 43 0
s 1792
+ 1789 0
s 1794
= 1795 1
s 43
s 1789
= 1798 97
refl 1797
law 1800
subst 1799 43 1 239 1801
= 1795 97
add0 43
law 1804
refl 1793
law 1806
subst 1803 1792 43 1805 1807
subst 1796 1797 97 1802 1808
addS 43 0
law 1810
subst 1791 1793 97 1809 1811
mulS 39 1
law 1813
subst 1787 1788 97 1812 1814
intro 1815
gen 1816
mp 1779 1785 1817
mp 45 1775 1818
intro 1819
* 5 39
= 1821 1
+ 1427 1
+ 1434 5
= 1824 1
= 1824 13
refl 1823
law 1827
subst 1826 1427 0 1439 1828
subst 1825 2 1 1414 1829
mulS 1 0
law 1831
subst 1822 1823 1 1830 1832
gen 1833
mp 42 1820 1834
intro 1835
* 0 97
= 1837 0
imp 37 1838
all 1839
* 0 0
= 1841 0
ind 37
mul0 0
law 1844
mp 1842 1843 1845
* 0 6
= 1847 1
+ 36 0
+ 1664 0
= 1850 1
add0 36
law 1852
subst 1851 36 0 239 1853
mulS 0 1
law 1855
subst 1848 1849 0 1854 1856
intro 1857
gen 1858
mp 1840 1846 1859
mp 38 1836 1860
intro 1861
+ 128 18
= 1863 1
+ 1514 5
= 1865 1
+ 276 1
+ 17 128
+ 1868 1
+ 17 393
= 1869 1870
+ 463 1
+ 128 8
= 1872 1873
all 1874
spec 23 5 239
spec 1875 17 1876
spec 1871 1 1877
= 1865 13
spec 1325 5 1326
refl 19
law 1881
subst 1879 18 276 1880 1882
subst 1866 1867 31 1878 1883
= 1 1865
+ 1514 1
+ 128 25
= 1886 1887
+ 1024 1
+ 156 8
= 1889 1890
all 1891
spec 23 17 239
spec 1892 5 1893
spec 1888 1 1894
subst 1885 19 20 1895 1882
subst 1864 19 31 1884 1896
gen 1897
gen 1898
gen 1899
mp 35 1862 1900
intro 1901
+ 17 13
+ 463 17
= 1 1904
spec 1892 1 1893
spec 1874 5 1906
refl 26
law 1908
subst 1905 26 1903 1907 1909
= 1863 393
= 25 279
spec 15 5 239
spec 1912 1 1913
refl 20
law 1915
subst 1911 8 13 1914 1916
subst 1864 1903 26 1910 1917
subst 1866 20 26 1918 1895
gen 1919
gen 1920
gen 1921
mp 30 1902 1922
intro 1923
+ 18 97
+ 17 1561
= 1925 1926
imp 21 1927
all 1928
+ 8 0
+ 5 1054
= 1930 1931
ind 21
+ 18 0
= 1934 1
= 18 25
= 1 1056
refl 1054
law 1938
subst 1937 1054 1 1060 1939
refl 8
law 1941
subst 1936 1 1054 1940 1942
add0 8
law 1944
subst 1935 8 1931 1943 1945
mp 1932 1933 1946
+ 1514 6
= 1948 1
s 19
s 1865
= 1951 1
s 20
s 1863
= 1954 1
+ 17 9
+ 128 1596
= 1957 393
= 1 1592
refl 1561
law 1960
subst 1959 1561 9 1646 1961
refl 1956
law 1963
subst 1958 9 1561 1962 1964
= 1 1957
addS 17 8
law 1967
subst 1966 1956 1953 1968 1964
subst 1955 1956 1926 1965 1969
= 1951 97
refl 1950
law 1972
subst 1971 19 20 239 1973
subst 1952 1953 1926 1970 1974
addS 18 1
law 1976
subst 1949 1950 1926 1975 1977
intro 1978
gen 1979
mp 1929 1947 1980
gen 1981
gen 1982
mp 24 1924 1983
intro 1984
+ 97 5
= 1561 1986
imp 14 1987
all 1988
= 1054 2
ind 14
= 1056 1
+ 0 5
= 1 1993
refl 2
law 1995
subst 1994 2 1 1414 1996
subst 1992 1 2 1997 1060
mp 1990 1991 1998
= 1592 1
= 1596 1
s 13
+ 6 17
= 1 2003
spec 11 1 239
spec 10 5 2005
refl 1986
law 2007
subst 2004 1986 2002 2006 2008
= 1596 97
refl 9
law 2011
subst 2010 8 13 239 2012
subst 2001 2002 1986 2009 2013
subst 2000 9 1986 2014 1646
intro 2015
gen 2016
mp 1989 1999 2017
gen 2018
mp 16 1985 2019
intro 2020
+ 6 97
s 1561
= 2022 2023
imp 10 2024
all 2025
+ 97 0
= 2027 1055
ind 10
+ 6 0
= 2030 1
subst 1258 1 1054 1940 1283
add0 97
law 2033
subst 2031 97 1055 2032 2034
mp 2028 2029 2035
+ 86 6
= 2037 1
s 7
+ 86 5
s 2040
= 2041 1
s 9
s 1596
= 2044 97
refl 2043
law 2046
subst 2045 9 1561 1962 2047
= 2041 97
refl 2039
law 2050
subst 2049 7 9 239 2051
subst 2042 2043 2023 2048 2052
addS 6 1
law 2054
subst 2038 2039 2023 2053 2055
intro 2056
gen 2057
mp 2026 2036 2058
gen 2059
mp 12 2021 2060
intro 2061
+ 0 97
= 2063 97
imp 3 2064
all 2065
+ 0 0
= 2067 0
ind 3
add0 0
law 2070
mp 2068 2069 2071
+ 0 6
= 2073 1
s 2
s 1993
= 2076 97
refl 2075
law 2078
subst 2077 2 1 239 2079
addS 0 1
law 2081
subst 2074 2075 97 2080 2082
intro 2083
gen 2084
mp 2066 2072 2085
mp 4 2062 2086"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n2) * n1))) + n6)) → False)) → False) → False)) → False) → (((((n5 + n4) = n6) → False) → ((n6 + n4) = n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n2) * n1))) + n6)))) ∧ ((((n5 + n4) = n6) → False) → ((n6 + n4) = n5))))))))))) :=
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
