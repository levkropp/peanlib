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
v n5
s 4
v n7
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n8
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
v n6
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
v n3
+ 24 44
= 45 2
imp 46 10
+ 2 44
= 48 24
imp 47 49
imp 50 10
imp 43 51
imp 52 10
imp 53 10
imp 23 54
imp 55 10
imp 56 10
all 57
imp 58 10
imp 59 10
all 60
imp 61 10
+ 24 0
= 63 2
imp 64 10
+ 2 0
= 66 24
imp 65 67
imp 68 10
imp 43 69
imp 70 10
imp 71 10
imp 23 72
imp 73 10
imp 74 10
all 75
imp 76 10
imp 77 10
all 78
imp 79 10
= 24 2
imp 80 81
imp 62 82
all 83
all 84
all 85
all 86
all 87
all 88"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 130 17
imp 199 89
= 18 107
imp 200 201
= 25 107
imp 110 203
imp 204 99
imp 202 205
all 206
all 207
all 208
all 209
= 7 17
imp 211 89
all 212
imp 213 89
imp 178 214
all 215
all 216
s 122
+ 218 1
v n5
s 220
= 219 221
imp 222 89
all 223
imp 224 89
* 218 5
+ 226 107
= 227 220
* 218 1
+ 229 17
= 230 220
imp 231 182
imp 228 232
imp 225 233
all 234
all 235
all 236
all 237
all 238
all 239
s 107
= 155 241
imp 242 89
all 243
imp 244 89
* 241 1
+ 246 17
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 7 241
imp 255 89
all 256
imp 257 89
+ 246 5
= 259 122
imp 260 89
all 261
imp 262 89
imp 263 89
imp 258 264
imp 265 89
imp 266 99
imp 254 267
all 268
all 269
all 270
all 271
* 154 107
s 273
= 7 274
imp 275 89
all 276
imp 277 89
* 1 274
+ 279 5
= 122 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 278 285
imp 286 89
* 274 1
+ 288 5
= 289 122
imp 290 89
all 291
imp 292 89
imp 293 89
imp 278 294
imp 295 89
imp 287 296
all 297
all 298
all 299
all 300
* 241 122
s 302
= 155 303
imp 304 89
all 305
imp 306 89
* 1 303
+ 308 17
= 220 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
= 7 303
imp 317 89
all 318
imp 319 89
+ 308 5
= 220 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 320 326
imp 327 89
imp 328 99
imp 316 329
all 330
all 331
all 332
all 333
all 334
v n7
* 221 336
s 337
= 155 338
imp 339 89
all 340
imp 341 89
v n8
* 1 338
+ 344 17
= 343 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 342 350
imp 351 89
v n6
s 353
* 354 336
s 355
= 7 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 5
= 343 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
+ 5 107
= 370 1
imp 371 89
+ 1 107
= 373 5
imp 372 374
imp 375 89
imp 369 376
imp 377 89
imp 378 89
imp 352 379
imp 380 89
imp 381 89
all 382
imp 383 89
imp 384 89
all 385
hyp
= 107 17
s 336
v n9
* 389 390
s 391
= 155 392
imp 393 89
all 394
imp 395 89
v n10
* 1 392
+ 398 17
= 397 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 396 404
imp 405 89
s 343
* 407 390
s 408
= 7 409
imp 410 89
all 411
imp 412 89
* 1 409
+ 414 5
= 397 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
+ 5 122
= 423 1
imp 424 89
+ 1 122
= 426 5
imp 425 427
imp 428 89
imp 422 429
imp 430 89
imp 431 89
imp 406 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
= 122 107
= 220 122
+ 107 122
= 442 17
imp 443 89
+ 17 122
= 445 107
imp 444 446
+ 107 220
= 448 17
imp 449 89
+ 17 220
= 451 107
imp 450 452
+ 122 353
= 454 107
imp 455 89
+ 107 353
= 457 122
imp 456 458
= 108 122
imp 125 460
= 353 1
imp 461 462
imp 459 463
+ 220 5
= 465 122
imp 466 89
+ 122 5
= 468 220
imp 467 469
+ 220 1
= 471 122
imp 472 89
= 123 220
imp 473 474
imp 475 99
imp 470 476
all 477
+ 353 5
= 479 17
imp 480 89
= 18 353
imp 481 482
+ 353 1
= 484 17
imp 485 89
= 25 353
imp 486 487
imp 488 99
imp 483 489
all 490
all 491
spec 209 107 387
spec 492 17 493
spec 478 220 494
spec 464 122 495
mp 453 496 387
+ 122 220
= 498 1
imp 499 89
+ 1 220
= 501 122
imp 500 502
+ 241 1
= 504 409
imp 505 89
all 506
imp 507 89
+ 414 107
= 397 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
s 390
* 517 397
s 518
= 155 519
imp 520 89
all 521
imp 522 89
v n11
* 1 519
+ 525 17
= 524 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 523 531
imp 532 89
= 7 519
imp 534 89
all 535
imp 536 89
+ 525 5
= 524 538
imp 539 89
all 540
imp 541 89
imp 542 89
imp 537 543
imp 544 89
imp 545 99
imp 533 546
s 397
* 548 524
s 549
= 155 550
imp 551 89
all 552
imp 553 89
v n12
* 1 550
+ 556 17
= 555 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 554 562
imp 563 89
= 7 550
imp 565 89
all 566
imp 567 89
+ 556 5
= 555 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 568 574
imp 575 89
imp 576 99
imp 564 577
all 578
* 241 555
s 580
= 155 581
imp 582 89
all 583
imp 584 89
v n13
* 1 581
+ 587 17
= 586 588
imp 589 89
all 590
imp 591 89
imp 592 89
imp 585 593
imp 594 89
= 7 581
imp 596 89
all 597
imp 598 89
+ 587 5
= 586 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 599 605
imp 606 89
imp 607 99
imp 595 608
all 609
all 610
v n14
= 612 309
imp 613 89
all 614
imp 615 89
imp 616 89
imp 307 617
imp 618 89
= 612 321
imp 620 89
all 621
imp 622 89
imp 623 89
imp 320 624
imp 625 89
imp 626 99
imp 619 627
all 628
all 629
all 630
spec 334 390 387
spec 631 343 632
spec 611 336 633
spec 579 1 634
spec 547 17 635
mp 422 636 387
mp 516 637 387
= 501 5
imp 639 89
+ 5 220
= 641 1
imp 640 642
= 219 392
imp 644 89
all 645
imp 646 89
+ 398 122
= 397 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 647 653
imp 654 89
* 407 397
s 656
= 504 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 107
= 524 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
= 7 657
imp 671 89
all 672
imp 673 89
+ 662 5
= 524 675
imp 676 89
all 677
imp 678 89
imp 679 89
imp 674 680
imp 681 89
= 17 1
imp 682 683
imp 670 684
* 517 524
s 686
= 155 687
imp 688 89
all 689
imp 690 89
* 1 687
+ 692 17
= 555 693
imp 694 89
all 695
imp 696 89
imp 697 89
imp 691 698
imp 699 89
= 7 687
imp 701 89
all 702
imp 703 89
+ 692 5
= 555 705
imp 706 89
all 707
imp 708 89
imp 709 89
imp 704 710
imp 711 89
imp 712 99
imp 700 713
all 714
spec 611 353 633
spec 715 5 716
spec 685 107 717
mp 406 718 387
mp 655 719 387
subst 643 5 107 720 387
subst 503 1 17 638 721
mp 447 497 722
intro 723
mp 428 387 387
intro 725
intro 726
mp 430 387 727
intro 728
dne 729
mp 428 724 730
intro 731
mp 422 387 387
intro 733
intro 734
mp 430 387 735
intro 736
dne 737
mp 422 732 738
intro 739
mp 431 387 387
intro 741
intro 742
mp 433 387 743
intro 744
dne 745
mp 431 740 746
intro 747
mp 406 387 387
intro 749
intro 750
mp 433 387 751
intro 752
dne 753
mp 406 748 754
intro 755
mp 434 756 387
mp 441 387 757
intro 758
gen 759
mp 436 387 760
intro 761
dne 762
mp 440 387 763
intro 764
gen 765
mp 439 387 766
intro 767
dne 768
intro 769
mp 375 387 387
intro 771
intro 772
mp 377 387 773
intro 774
dne 775
mp 375 770 776
intro 777
mp 369 387 387
intro 779
intro 780
mp 377 387 781
intro 782
dne 783
mp 369 778 784
intro 785
mp 378 387 387
intro 787
intro 788
mp 380 387 789
intro 790
dne 791
mp 378 786 792
intro 793
mp 352 387 387
intro 795
intro 796
mp 380 387 797
intro 798
dne 799
mp 352 794 800
intro 801
mp 381 802 387
mp 388 387 803
intro 804
gen 805
mp 383 387 806
intro 807
dne 808
mp 37 387 809
intro 810
gen 811
mp 386 387 812
intro 813
dne 814
intro 815
intro 816
gen 817
gen 818
gen 819
gen 820
gen 821
gen 822
intro 823
* 303 1
+ 825 5
= 826 220
imp 827 89
all 828
imp 829 89
imp 830 89
imp 320 831
imp 832 89
+ 825 17
= 834 220
imp 835 89
all 836
imp 837 89
imp 838 89
imp 307 839
imp 840 89
* 218 220
s 842
= 504 843
imp 844 89
all 845
imp 846 89
* 843 1
+ 848 107
= 849 353
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
= 7 843
imp 857 89
all 858
imp 859 89
+ 848 5
= 861 353
imp 862 89
all 863
imp 864 89
imp 865 89
imp 860 866
imp 867 89
imp 868 683
imp 856 869
* 221 353
s 871
= 155 872
imp 873 89
all 874
imp 875 89
* 872 1
+ 877 17
= 878 336
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
= 7 872
imp 886 89
all 887
imp 888 89
+ 877 5
= 890 336
imp 891 89
all 892
imp 893 89
imp 894 89
imp 889 895
imp 896 89
imp 897 99
imp 885 898
all 899
= 247 343
imp 901 89
all 902
imp 903 89
imp 904 89
imp 245 905
imp 906 89
= 259 343
imp 908 89
all 909
imp 910 89
imp 911 89
imp 258 912
imp 913 89
imp 914 99
imp 907 915
all 916
all 917
spec 271 122 387
spec 918 273 919
spec 900 5 920
spec 870 1 921
* 1 843
+ 923 5
= 353 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 860 929
imp 930 89
imp 931 868
* 154 353
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 336 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
* 934 1
+ 948 5
= 949 336
imp 950 89
all 951
imp 952 89
imp 953 89
imp 938 954
imp 955 89
imp 947 956
all 957
= 343 280
imp 959 89
all 960
imp 961 89
imp 962 89
imp 278 963
imp 964 89
= 289 343
imp 966 89
all 967
imp 968 89
imp 969 89
imp 278 970
imp 971 89
imp 965 972
all 973
all 974
spec 300 122 387
spec 975 107 976
spec 958 17 977
spec 932 5 978
mp 316 979 387
mp 841 922 980
spec 932 1 978
mp 328 982 387
mp 833 981 983
intro 984
intro 985
gen 986
gen 987
gen 988
gen 989
gen 990
mp 335 824 991
intro 992
mp 278 387 387
intro 994
intro 995
mp 286 387 996
intro 997
dne 998
mp 278 387 999
mp 284 387 387
intro 1001
intro 1002
mp 286 387 1003
intro 1004
dne 1005
spec 836 1 387
* 303 5
+ 1008 17
= 1009 1
= 1 220
refl 122
law 1012
subst 1011 122 280 387 1013
= 1009 42
= 825 308
spec 66 274 387
spec 1016 1 1017
refl 289
law 1019
subst 1015 288 279 1018 1020
subst 1010 280 122 1014 1021
mp 290 1007 1022
intro 1023
mp 838 387 1024
intro 1025
gen 1026
mp 283 1006 1027
intro 1028
dne 1029
mp 293 1000 1030
intro 1031
intro 1032
gen 1033
gen 1034
gen 1035
gen 1036
mp 301 993 1037
intro 1038
imp 231 89
all 1040
+ 226 17
= 227 1042
= 426 373
imp 1044 440
= 501 13
= 220 5
imp 1046 1047
all 1048
spec 46 107 387
spec 1049 17 1050
spec 1045 226 1051
* 221 17
+ 1053 122
= 1054 1
* 221 1
+ 1056 107
+ 1053 107
= 1057 1058
= 1 5
= 1 17
= 8 107
imp 1062 89
all 1063
imp 1064 89
imp 1065 683
imp 116 1066
spec 197 5 387
spec 1067 1 1068
= 504 221
imp 1070 89
all 1071
imp 1072 89
= 219 354
imp 1074 89
all 1075
imp 1076 89
* 221 5
+ 1078 107
= 1079 353
+ 1056 122
= 1081 353
imp 1082 182
imp 1080 1083
imp 1077 1084
+ 221 1
= 1086 389
imp 1087 89
all 1088
imp 1089 89
* 354 5
+ 1091 122
= 1092 336
* 354 1
+ 1094 220
= 1095 336
imp 1096 182
imp 1093 1097
imp 1090 1098
all 1099
+ 354 1
= 1101 407
imp 1102 89
all 1103
imp 1104 89
* 389 5
+ 1106 220
= 1107 343
* 389 1
+ 1109 17
= 1110 343
imp 1111 182
imp 1108 1112
imp 1105 1113
all 1114
all 1115
= 219 517
imp 1117 89
all 1118
imp 1119 89
* 407 5
+ 1121 107
= 1122 390
* 407 1
+ 1124 17
= 1125 390
imp 1126 182
imp 1123 1127
imp 1120 1128
all 1129
all 1130
all 1131
= 227 397
= 230 397
imp 1134 182
imp 1133 1135
imp 225 1136
all 1137
all 1138
all 1139
all 1140
spec 239 220 387
spec 1141 122 1142
spec 1132 17 1143
spec 1116 107 1144
spec 1100 1 1145
spec 1085 5 1146
mp 1073 1147 387
mp 231 1148 387
mp 228 1149 387
mp 103 1069 1150
= 1086 354
imp 1152 89
all 1153
imp 1154 89
= 1054 353
= 1057 353
imp 1157 1065
imp 1156 1158
imp 1155 1159
= 1101 389
imp 1161 89
all 1162
imp 1163 89
+ 1091 220
= 1165 336
+ 1094 122
= 1167 336
imp 1168 182
imp 1166 1169
imp 1164 1170
all 1171
+ 389 1
= 1173 407
imp 1174 89
all 1175
imp 1176 89
+ 1106 353
= 1178 343
imp 1179 1112
imp 1177 1180
all 1181
all 1182
spec 1132 107 1143
spec 1183 17 1184
spec 1172 5 1185
spec 1160 1 1186
mp 225 1187 387
mp 228 1188 387
mp 231 1189 387
mp 182 1151 1190
refl 5
law 1192
subst 1061 5 1 1191 1193
refl 1
law 1195
subst 1060 1 5 1194 1196
refl 1042
law 1198
subst 1059 5 1 1197 1199
= 1 1079
refl 230
law 1202
subst 1201 230 220 387 1203
subst 462 230 1042 1200 1204
subst 1055 220 1042 1205 387
mp 1043 1052 1206
mp 388 387 1207
intro 1208
gen 1209
mp 1041 387 1210
intro 1211
dne 1212
mp 37 387 1213
intro 1214
gen 1215
mp 250 387 1216
intro 1217
dne 1218
intro 1219
mp 263 387 387
intro 1221
intro 1222
mp 265 387 1223
intro 1224
dne 1225
mp 263 1220 1226
intro 1227
mp 258 387 387
intro 1229
intro 1230
mp 265 387 1231
intro 1232
dne 1233
mp 258 1228 1234
intro 1235
mp 266 1236 387
intro 1237
mp 251 387 387
intro 1239
intro 1240
mp 253 387 1241
intro 1242
dne 1243
mp 251 1238 1244
intro 1245
mp 245 387 387
intro 1247
intro 1248
mp 253 387 1249
intro 1250
dne 1251
mp 245 1246 1252
intro 1253
mp 254 1254 387
intro 1255
intro 1256
gen 1257
gen 1258
gen 1259
gen 1260
mp 272 1039 1261
intro 1262
s 1054
+ 1264 1
= 1265 1054
imp 1266 89
all 1267
imp 1268 89
spec 167 227 387
+ 1079 1
= 1271 1054
imp 1272 89
all 1273
imp 1274 89
= 1265 1079
imp 1276 89
all 1277
imp 1278 89
* 354 107
+ 1280 220
s 1281
+ 1282 1
* 354 17
+ 1284 122
= 1283 1285
imp 1286 89
all 1287
imp 1288 89
+ 1285 1
= 1290 5
imp 1291 89
all 1292
imp 1293 89
= 1283 5
imp 1295 89
all 1296
imp 1297 89
imp 1294 1298
imp 1289 1299
* 389 122
+ 1301 353
s 1302
+ 1303 1
= 1304 17
imp 1305 89
all 1306
imp 1307 89
= 1304 5
imp 1309 89
all 1310
imp 1311 89
imp 103 1312
imp 1308 1313
all 1314
s 227
spec 120 1316 387
spec 1315 230 1317
spec 1300 227 1318
+ 1053 221
+ 1320 1
= 1321 1079
imp 1322 89
all 1323
imp 1324 89
= 1265 1320
imp 1326 89
all 1327
imp 1328 89
+ 1280 354
= 1283 1330
imp 1331 89
all 1332
imp 1333 89
+ 1330 1
= 1335 5
imp 1336 89
all 1337
imp 1338 89
imp 1339 1298
imp 1334 1340
+ 226 218
spec 1315 1342 1317
spec 1341 230 1343
+ 1053 218
+ 1345 1
= 1346 1320
imp 1347 89
all 1348
imp 1349 89
= 1265 1345
imp 1351 89
all 1352
imp 1353 89
+ 1280 221
= 1283 1355
imp 1356 89
all 1357
imp 1358 89
+ 1355 1
= 1360 5
imp 1361 89
all 1362
imp 1363 89
imp 1364 1298
imp 1359 1365
+ 226 241
spec 1315 1367 1317
spec 1366 1342 1368
= 1316 1367
= 1264 1
imp 1371 1298
spec 105 1316 387
spec 1372 1367 1373
= 1 1345
addS 226 107
law 1376
refl 1367
law 1378
subst 1375 1367 1316 1377 1379
mp 1370 1374 1380
mp 1354 1369 1381
+ 1053 1
= 1383 1053
imp 1384 89
all 1385
imp 1386 89
+ 1280 1
= 1388 1280
imp 1389 89
all 1390
imp 1391 89
= 1086 5
imp 1393 89
all 1394
imp 1395 89
+ 1280 5
= 1360 1397
imp 1398 89
all 1399
imp 1400 89
imp 1396 1401
imp 1392 1402
+ 1301 1
= 1404 1301
imp 1405 89
all 1406
imp 1407 89
+ 1301 17
+ 1409 1
+ 1301 5
= 1410 1411
imp 1412 89
all 1413
imp 1414 89
imp 103 1415
imp 1408 1416
all 1417
* 407 220
+ 1419 1
= 1420 107
imp 1421 89
all 1422
imp 1423 89
+ 1419 17
+ 1425 1
= 1426 130
imp 1427 89
all 1428
imp 1429 89
imp 103 1430
imp 1424 1431
all 1432
all 1433
spec 139 226 387
spec 1434 226 1435
spec 1418 241 1436
spec 1403 218 1437
spec 92 226 387
mp 1387 1438 1439
mp 225 1440 387
mp 1350 1382 1441
mp 1329 1344 1442
+ 1078 1
= 1444 1079
imp 1445 89
all 1446
imp 1447 89
= 1321 1078
imp 1449 89
all 1450
imp 1451 89
= 1335 1284
imp 1453 89
all 1454
imp 1455 89
+ 1284 1
= 1457 5
imp 1458 89
all 1459
imp 1460 89
imp 1461 1339
imp 1456 1462
+ 1301 389
+ 1464 1
= 1465 17
imp 1466 89
all 1467
imp 1468 89
= 1465 5
imp 1470 89
all 1471
imp 1472 89
imp 103 1473
imp 1469 1474
all 1475
spec 120 1342 387
spec 1476 229 1477
spec 1463 230 1478
* 221 154
+ 1480 1
= 1481 1078
imp 1482 89
all 1483
imp 1484 89
= 1321 1480
imp 1486 89
all 1487
imp 1488 89
* 354 241
= 1335 1490
imp 1491 89
all 1492
imp 1493 89
+ 1490 1
= 1495 5
imp 1496 89
all 1497
imp 1498 89
imp 1499 1339
imp 1494 1500
* 218 6
spec 1476 1502 1477
spec 1501 229 1503
= 1342 1502
= 1320 1
imp 1506 1339
spec 105 1342 387
spec 1507 1502 1508
= 1 1480
mulS 218 5
law 1511
refl 1502
law 1513
subst 1510 1502 1342 1512 1514
mp 1505 1509 1515
mp 1489 1504 1516
= 1086 221
imp 1518 89
all 1519
imp 1520 89
= 1101 354
imp 1522 89
all 1523
imp 1524 89
= 504 5
imp 1526 89
all 1527
imp 1528 89
= 1495 1091
imp 1530 89
all 1531
imp 1532 89
imp 1529 1533
imp 1525 1534
= 1173 389
imp 1536 89
all 1537
imp 1538 89
* 389 17
+ 1540 1
= 1541 1106
imp 1542 89
all 1543
imp 1544 89
imp 103 1545
imp 1539 1546
all 1547
+ 407 1
= 1549 107
imp 1550 89
all 1551
imp 1552 89
* 407 17
+ 1554 1
= 1555 143
imp 1556 89
all 1557
imp 1558 89
imp 103 1559
imp 1553 1560
all 1561
all 1562
spec 152 218 387
spec 1563 218 1564
spec 1548 6 1565
spec 1535 1 1566
spec 92 218 387
mp 1521 1567 1568
mp 190 1569 387
mp 1485 1517 1570
mp 1452 1479 1571
= 230 230
spec 1446 17 387
mp 1573 1574 1203
intro 1575
mp 1448 1572 1576
mp 1325 1443 1577
mp 1279 1319 1578
= 230 227
= 1079 1
imp 1581 1294
spec 105 230 387
spec 1582 227 1583
= 1 1054
refl 227
law 1586
subst 1585 227 220 387 1587
subst 1581 220 227 1588 387
mp 1580 1584 1589
mp 1275 1579 1590
mp 1269 1270 1591
intro 1592
imp 182 89
spec 216 1 387
spec 215 5 1595
mp 1594 1596 387
mp 190 1593 1597
intro 1598
dne 1599
intro 1600
intro 1601
intro 1602
gen 1603
gen 1604
gen 1605
gen 1606
gen 1607
gen 1608
mp 240 1263 1609
intro 1610
imp 1060 89
spec 193 1 387
spec 192 5 1613
imp 116 89
imp 1615 1065
spec 184 5 387
spec 1616 1 1617
mp 178 1618 387
mp 182 1614 1619
imp 683 116
spec 105 5 387
spec 1621 1 1622
subst 1060 1 5 387 1196
mp 99 1623 1624
mp 103 387 1625
intro 1626
mp 1612 1620 1627
intro 1628
gen 1629
gen 1630
mp 217 1611 1631
intro 1632
= 18 25
= 373 13
= 107 5
imp 1635 1636
all 1637
spec 46 5 387
spec 1638 1 1639
spec 44 17 1640
+ 107 17
= 1642 1
= 1 130
refl 25
law 1645
subst 1644 25 107 387 1646
subst 1643 107 25 1647 387
mp 1634 1641 1648
intro 1649
mp 110 387 387
mp 203 1650 1651
mp 99 387 1652
intro 1653
= 17 107
= 130 1
= 468 1
subst 1657 17 107 387 387
= 130 13
subst 1659 17 107 387 1646
subst 1656 108 107 1658 1660
mp 203 1650 1661
intro 1662
imp 460 89
all 1664
imp 1665 89
= 123 5
imp 1667 89
all 1668
imp 1669 89
= 8 122
imp 1671 89
all 1672
imp 1673 89
= 107 1
imp 1674 1675
imp 1670 1676
spec 197 17 387
spec 1677 107 1678
spec 1664 5 387
mp 201 1680 387
intro 1681
mp 1666 1679 1682
spec 125 1 387
mp 109 1684 387
intro 1685
mp 127 1683 1686
mp 1655 1663 1687
mp 99 387 1688
intro 1689
mp 110 1654 1690
intro 1691
dne 1692
intro 1693
mp 200 387 387
mp 201 1694 1695
mp 99 387 1696
intro 1697
= 130 108
spec 44 107 1640
= 128 1
= 1 468
refl 108
law 1703
subst 1702 108 17 387 1704
subst 1701 17 108 1705 387
mp 1699 1700 1706
intro 1707
subst 1656 107 17 387 387
= 468 13
subst 1710 107 17 387 1704
subst 1657 25 17 1709 1711
mp 109 1708 1712
intro 1713
= 471 5
imp 1715 89
all 1716
imp 1717 89
= 8 220
imp 1719 89
all 1720
imp 1721 89
= 122 1
imp 1722 1723
imp 1718 1724
spec 197 107 387
spec 1725 17 1726
spec 125 5 387
mp 199 1728 387
intro 1729
mp 127 1727 1730
spec 1664 1 387
mp 203 1732 387
intro 1733
mp 1666 1731 1734
mp 388 1714 1735
intro 1736
mp 203 1737 1651
mp 99 387 1738
intro 1739
mp 99 387 1707
intro 1741
mp 110 1740 1742
intro 1743
dne 1744
mp 99 387 1745
intro 1746
mp 200 1698 1747
intro 1748
dne 1749
intro 1750
intro 1751
gen 1752
gen 1753
gen 1754
gen 1755
mp 210 1633 1756
intro 1757
= 155 17
imp 1759 89
all 1760
imp 1761 89
spec 167 5 387
= 504 17
imp 1764 89
all 1765
imp 1766 89
imp 103 1529
imp 1767 1768
= 219 17
imp 1770 89
all 1771
imp 1772 89
= 219 5
imp 1774 89
all 1775
imp 1776 89
imp 103 1777
imp 1773 1778
all 1779
spec 120 6 387
spec 1780 1 1781
spec 1769 5 1782
imp 683 89
imp 1784 1529
imp 116 1785
spec 193 5 387
spec 1786 1 1787
mp 103 1788 387
mp 186 1789 387
mp 190 1783 1790
mp 182 1791 387
mp 1762 1763 1792
intro 1793
dne 1794
intro 1795
intro 1796
gen 1797
gen 1798
mp 198 1758 1799
intro 1800
spec 176 1 387
mp 170 1802 387
= 219 107
imp 1804 89
all 1805
imp 1806 89
spec 1805 1 387
+ 218 5
= 1809 1
= 1 107
= 1 128
refl 130
law 1813
subst 1812 130 17 387 1814
refl 17
law 1816
subst 1811 17 130 1815 1817
= 1809 123
subst 1061 5 171 387 1193
+ 51 373
+ 107 171
+ 122 6
= 1 1823
= 1823 1
+ 51 1
+ 107 1826
+ 51 5
+ 122 1828
= 1829 1
+ 51 108
+ 51 468
= 1832 1826
= 123 426
spec 15 107 387
spec 1834 1 1835
refl 1831
law 1837
subst 1833 108 373 1836 1838
+ 122 1826
+ 51 123
= 1840 1841
+ 220 8
+ 5 471
= 1843 1844
all 1845
spec 34 107 387
spec 1846 51 1847
spec 1842 1 1848
subst 1830 1831 1821 1839 1849
= 1823 123
= 6 1
+ 1 51
spec 15 1 387
spec 14 51 1854
+ 5 51
= 1 1856
= 1856 1
+ 1 0
s 1859
+ 5 0
s 1861
= 1862 171
add0 1
law 1864
refl 1860
law 1866
subst 1863 1859 1 1865 1867
addS 1 0
law 1869
subst 1858 1860 171 1868 1870
refl 1853
law 1872
subst 1857 1853 171 1871 1873
subst 1852 1853 1826 1855 1874
refl 1822
law 1876
subst 1851 171 1826 1875 1877
subst 1825 1827 1821 1850 1878
subst 1824 1822 1821 1879 1877
+ 51 107
+ 1881 1
+ 51 122
+ 1883 5
= 1884 1
+ 1883 1
= 1886 1841
+ 1828 1
+ 51 8
= 1888 1889
all 1890
spec 23 51 387
spec 1891 107 1892
spec 1887 1 1893
subst 1885 1831 1821 1839 1894
= 1809 13
= 218 1
+ 107 51
spec 1834 51 1835
+ 122 51
= 1 1900
= 1900 1
+ 107 0
s 1903
+ 122 0
s 1905
= 1906 171
add0 107
law 1908
refl 1904
law 1910
subst 1907 1903 107 1909 1911
addS 107 0
law 1913
subst 1902 1904 241 1912 1914
refl 1898
law 1916
subst 1901 1898 241 1915 1917
subst 1897 1898 1881 1899 1918
refl 504
law 1920
subst 1896 241 1881 1919 1921
subst 1810 1882 1821 1895 1922
subst 1810 1821 1822 1880 1923
subst 1819 171 5 1820 1924
subst 1810 130 17 1818 1925
mp 1764 1808 1926
intro 1927
mp 1807 387 1928
intro 1929
gen 1930
mp 174 1803 1931
intro 1932
dne 1933
mp 1767 387 1934
intro 1935
= 107 108
subst 1060 1 0 387 1196
= 1 1903
+ 17 0
add0 17
law 1941
refl 1940
law 1943
subst 1939 1940 17 1942 1944
subst 1937 0 1 1938 1945
subst 1675 25 5 387 1946
mp 37 387 1947
intro 1948
dne 1949
mp 1767 387 1950
intro 1951
mp 170 1936 1952
intro 1953
dne 1954
mp 1767 387 1955
intro 1956
gen 1957
mp 102 387 1958
intro 1959
dne 1960
intro 1961
intro 1962
gen 1963
gen 1964
mp 194 1801 1965
intro 1966
imp 190 89
= 8 154
imp 1969 89
all 1970
imp 1971 89
imp 1968 1972
all 1973
imp 184 1974
all 1975
imp 97 89
= 8 0
imp 1978 89
all 1979
imp 1980 89
imp 1977 1981
all 1982
ind 184
spec 97 1 387
mp 97 387 1985
intro 1986
dne 1987
intro 1988
gen 1989
mp 1983 1984 1990
= 25 241
imp 1992 89
all 1993
imp 1994 89
= 8 218
imp 1996 89
all 1997
imp 1998 89
spec 161 1 387
spec 160 17 2000
imp 1670 89
imp 2002 1674
spec 2003 1 387
= 219 6
imp 2005 89
all 2006
imp 2007 89
imp 1670 2008
spec 161 17 387
spec 2009 1 2010
mp 116 2011 387
subst 1777 171 5 1820 2012
mp 1767 387 2013
intro 2014
mp 1615 2004 2015
mp 1065 2001 2016
subst 1999 171 5 1820 2017
mp 1995 387 2018
intro 2019
gen 2020
mp 174 1803 2021
intro 2022
dne 2023
mp 1972 387 2024
intro 2025
= 8 241
imp 2027 89
all 2028
imp 2029 89
spec 97 6 387
subst 2030 0 1 1938 2031
mp 1972 387 2032
intro 2033
mp 170 2026 2034
intro 2035
dne 2036
intro 2037
gen 2038
intro 2039
gen 2040
mp 1976 1991 2041
mp 185 1967 2042
intro 2043
= 171 0
imp 2045 89
= 6 171
imp 2047 89
all 2048
imp 2049 89
imp 2046 2050
imp 176 2051
all 2052
= 0 0
imp 2054 89
= 0 171
imp 2056 89
all 2057
imp 2058 89
imp 2055 2059
ind 176
refl 0
law 2062
mp 2054 387 2063
intro 2064
dne 2065
intro 2066
mp 2060 2061 2067
= 171 171
spec 2048 1 387
refl 171
law 2071
mp 2069 2070 2072
intro 2073
intro 2074
intro 2075
gen 2076
mp 2053 2068 2077
mp 177 2044 2078
intro 2079
nz 1
law 2081
+ 5 171
= 2083 1861
+ 1 6
= 2085 1859
= 6 0
imp 2086 2087
+ 1 154
= 2089 13
= 154 5
imp 2090 2091
all 2092
spec 46 171 387
spec 2093 0 2094
spec 2088 5 2095
+ 17 6
= 2097 1
+ 154 5
= 2099 1
= 1 1940
add0 5
law 2102
refl 1861
law 2104
subst 2101 1861 5 2103 2105
subst 2100 5 1861 2106 387
+ 51 13
= 1 2099
+ 51 17
+ 2110 5
= 2111 1
+ 51 18
= 2113 1826
= 25 42
spec 15 5 387
spec 2115 1 2116
refl 1889
law 2118
subst 2114 8 13 2117 2119
+ 2110 1
+ 51 25
= 2121 2122
spec 1891 5 1892
spec 2123 1 2124
subst 2112 1889 2108 2120 2125
= 2099 13
= 154 1
spec 2115 51 2116
+ 17 51
= 1 2130
= 2130 1
s 1940
= 2133 171
refl 1862
law 2135
subst 2134 1861 5 2103 2136
addS 5 0
law 2138
subst 2132 1862 6 2137 2139
refl 1856
law 2141
subst 2131 1856 6 2140 2142
subst 2128 1856 1828 2129 2143
refl 7
law 2145
subst 2127 6 1828 2144 2146
subst 2100 1888 2108 2126 2147
subst 2109 7 2108 2148 2146
+ 5 1826
+ 17 1828
= 2151 1
+ 17 1826
= 2153 2122
+ 107 8
+ 5 108
= 2155 2156
all 2157
spec 34 5 387
spec 2158 51 2159
spec 2154 1 2160
subst 2152 1889 2108 2120 2161
= 2097 25
refl 2083
law 2164
subst 2163 171 1826 1875 2165
subst 2098 2150 2108 2162 2166
subst 2098 2108 7 2149 2167
subst 2098 7 1861 2107 2168
mp 2084 2096 2169
mp 2045 2082 2170
mp 89 387 2171
intro 2172
gen 2173
mp 165 387 2174
intro 2175
dne 2176
intro 2177
gen 2178
mp 168 2080 2179
intro 2180
= 504 154
imp 2182 89
all 2183
imp 2184 89
spec 2183 1 387
+ 241 5
= 2187 171
subst 1644 25 5 387 1646
subst 1061 5 25 2189 1193
= 2187 1
+ 51 42
s 25
s 130
= 1 2194
= 2194 1
+ 42 51
+ 370 51
= 2198 1
+ 1 2110
= 2150 1889
spec 34 1 387
spec 33 51 2202
spec 2201 17 2203
+ 1 2130
+ 5 1898
= 2206 8
= 108 373
spec 15 17 387
spec 2208 51 2209
refl 2205
law 2211
subst 2207 2130 2110 2210 2212
+ 370 1
= 2214 2156
spec 23 1 387
spec 22 17 2216
spec 2215 51 2217
subst 2199 2205 2200 2213 2218
subst 2199 2200 2192 2204 2219
s 42
= 1 2198
+ 42 0
s 2223
+ 370 0
s 2225
= 2226 171
add0 42
law 2228
refl 2224
law 2230
subst 2227 2223 42 2229 2231
addS 42 0
law 2233
subst 2199 2224 2221 2232 2234
refl 2197
law 2236
subst 2222 2197 2221 2235 2237
= 2194 171
spec 2208 1 2209
refl 2193
law 2241
subst 2239 25 42 2240 2242
subst 2196 2221 2197 2238 2243
subst 2196 2197 2192 2220 2244
subst 2195 2193 2192 2245 2242
+ 1881 5
= 2247 1
+ 51 130
= 2249 1826
refl 2122
law 2251
subst 2250 25 42 2240 2252
= 1882 1831
spec 1891 17 1892
spec 2254 1 2255
subst 2248 2122 2192 2253 2256
= 2187 13
= 241 1
= 1 1898
= 1898 1
= 1904 171
refl 2133
law 2263
subst 2262 1940 17 1942 2264
addS 17 0
law 2266
subst 2261 2133 154 2265 2267
refl 2130
law 2269
subst 2260 2130 154 2268 2270
subst 2259 2130 2110 2210 2271
refl 155
law 2273
subst 2258 154 2110 2272 2274
subst 2191 2121 2192 2257 2275
subst 2191 2192 2193 2246 2276
subst 2188 25 5 2190 2277
mp 156 2186 2278
intro 2279
mp 2185 387 2280
intro 2281
gen 2282
mp 102 387 2283
intro 2284
dne 2285
intro 2286
gen 2287
gen 2288
mp 162 2181 2289
intro 2290
* 220 107
+ 2292 1
= 2293 141
imp 2294 89
all 2295
imp 2296 89
* 353 122
+ 2298 1
= 2299 2292
imp 2300 89
all 2301
imp 2302 89
* 5 107
* 122 1
+ 2304 2305
+ 2292 2306
= 2307 141
spec 2301 2306 387
* 17 122
+ 2310 64
+ 2298 2311
* 1 107
= 2312 2313
+ 353 17
= 1 2315
refl 465
law 2317
subst 2316 465 122 387 2318
subst 1011 122 465 2319 1013
* 2315 5
+ 2310 2321
+ 2298 2322
* 2315 1
= 2323 2324
subst 1811 17 108 1705 1817
= 2323 1
* 1 220
* 107 220
+ 2304 2329
+ 2328 2330
+ 64 2331
* 465 108
* 2315 468
= 1 2334
= 2334 1
* 641 373
+ 17 353
* 2338 423
= 2339 1
+ 64 2304
+ 2328 2329
+ 2341 2342
* 5 17
+ 2344 2310
* 5 353
* 122 353
+ 2346 2347
+ 2345 2348
= 2349 1
+ 2304 2342
+ 64 2351
+ 2310 2348
+ 2344 2353
+ 2344 1
= 2354 2355
+ 2346 1
+ 2310 2357
+ 2310 1
+ 2346 2359
= 2358 2360
+ 2329 8
+ 2329 1
+ 5 2363
= 2362 2364
all 2365
spec 34 2304 387
spec 2366 2328 2367
spec 2361 2329 2368
refl 2352
law 2370
subst 2356 2351 2331 2369 2371
+ 2345 1
+ 2344 2359
= 2373 2374
* 17 107
+ 2376 5
+ 2377 1
+ 2376 8
= 2378 2379
all 2380
spec 23 64 387
spec 2381 2304 2382
spec 2375 2342 2383
subst 2350 2352 2332 2372 2384
* 5 373
* 220 373
+ 2386 2387
* 17 423
* 353 423
+ 2389 2390
= 2391 1
+ 2341 2387
+ 2345 2390
= 2394 2373
= 2390 1
* 220 1
+ 2397 2292
* 353 5
+ 2399 2298
= 2400 1
+ 2328 2292
+ 2346 2298
= 2403 2357
* 353 1
* 1 353
= 2405 2406
spec 66 220 387
spec 2407 107 2408
refl 2402
law 2410
subst 2404 2292 2329 2409 2411
+ 1 2298
= 2400 2413
spec 2407 1 2408
refl 2398
law 2416
subst 2414 2397 2328 2415 2417
subst 2401 2402 2342 2412 2418
* 353 8
+ 2399 2405
= 2420 2421
* 336 8
* 336 5
* 336 1
+ 2424 2425
= 2423 2426
all 2427
spec 74 220 387
spec 2428 1 2429
spec 2422 107 2430
subst 2396 2398 2342 2419 2431
refl 2393
law 2433
subst 2395 2387 2342 2432 2434
+ 1 2390
= 2391 2436
= 2389 1
+ 59 2304
+ 69 2310
+ 1 2310
= 2440 2441
* 1 17
= 70 2443
spec 66 5 387
spec 2444 1 2445
refl 2439
law 2447
subst 2442 59 64 2446 2448
* 107 8
* 107 1
+ 143 2451
= 2450 2452
all 2453
spec 74 5 387
spec 2454 1 2455
spec 72 107 2456
subst 2438 2439 2341 2449 2457
refl 2388
law 2459
subst 2437 2386 2341 2458 2460
subst 2392 2393 2343 2435 2461
* 2338 1
+ 70 2405
= 2463 2464
* 130 1
+ 2451 59
= 2466 2467
all 2468
spec 80 5 387
spec 2469 220 2470
spec 2465 373 2471
subst 2340 2388 2343 2462 2472
subst 2340 2343 2332 2385 2473
* 641 108
* 2338 468
= 2476 2463
refl 2475
law 2478
subst 2477 108 373 1836 2479
* 1 468
= 2334 2481
+ 1 353
= 484 2483
spec 15 220 387
spec 2484 5 2485
refl 2333
law 2487
subst 2482 465 641 2486 2488
subst 2336 2475 2337 2480 2489
subst 2336 2337 2332 2474 2490
subst 2335 2333 2332 2491 2488
+ 2328 2304
+ 64 2493
+ 2329 2494
+ 2346 2310
+ 2344 2496
+ 2347 2497
= 2498 1
+ 2329 2493
+ 64 2500
+ 2347 2496
+ 2344 2502
= 2503 2355
= 2502 1
+ 2329 2304
+ 2328 2506
+ 2347 2310
+ 2346 2508
= 2509 2357
+ 2347 1
+ 1 2347
= 2511 2512
spec 15 2329 387
spec 2513 2304 2514
refl 2507
law 2516
subst 2510 2506 2330 2515 2517
+ 2347 2357
+ 2346 2511
= 2519 2520
* 220 336
+ 2522 8
+ 2522 1
+ 5 2524
= 2523 2525
all 2526
spec 34 2329 387
spec 2527 2328 2528
spec 2521 2304 2529
subst 2505 2507 2331 2518 2530
refl 2501
law 2532
subst 2504 2500 2331 2531 2533
+ 2347 2355
+ 2344 2511
= 2535 2536
spec 2527 64 2528
spec 2537 2493 2538
subst 2499 2501 2332 2534 2539
* 465 1
+ 2304 2541
+ 2329 2542
+ 2347 2322
= 2544 2511
= 2322 1
+ 64 2328
+ 2304 2547
+ 2344 2346
+ 2310 2549
= 2550 1
+ 2304 2328
+ 64 2552
+ 2310 2346
+ 2344 2554
= 2555 2355
= 2359 2441
spec 15 2304 387
spec 2557 2328 2558
refl 2553
law 2560
subst 2556 2552 2493 2559 2561
+ 2310 2355
= 2563 2374
spec 2366 64 2367
spec 2564 2328 2565
subst 2551 2553 2494 2562 2566
= 2322 2359
= 2321 1
* 641 1
* 2338 5
= 2571 1
+ 59 2397
+ 69 2399
= 2574 1
+ 64 2397
+ 2344 2399
= 2577 2355
refl 2576
law 2579
subst 2578 2397 2328 2415 2580
+ 1 2399
= 2574 2582
refl 2573
law 2584
subst 2583 59 64 2446 2585
subst 2575 2576 2547 2581 2586
spec 2465 1 2471
subst 2572 2573 2547 2587 2588
= 2321 64
refl 2541
law 2591
subst 2590 465 641 2486 2592
subst 2569 2570 2547 2589 2593
refl 2542
law 2595
subst 2568 2541 2547 2594 2596
subst 2546 2548 2494 2567 2597
refl 2543
law 2599
subst 2545 2542 2494 2598 2600
+ 1 2322
= 2323 2602
+ 2292 2542
refl 2604
law 2605
subst 2603 2292 2329 2409 2606
subst 2327 2543 2495 2601 2607
subst 2327 2495 2332 2540 2608
subst 2327 2332 2333 2492 2609
subst 2325 108 17 2326 2610
subst 2314 465 122 2320 2611
mp 2308 2309 2612
intro 2613
mp 2303 387 2614
intro 2615
gen 2616
mp 111 387 2617
intro 2618
dne 2619
mp 2297 387 2620
intro 2621
gen 2622
mp 126 387 2623
intro 2624
dne 2625
intro 2626
intro 2627
gen 2628
gen 2629
gen 2630
gen 2631
mp 153 2291 2632
intro 2633
+ 220 107
+ 2635 1
= 2636 128
imp 2637 89
all 2638
imp 2639 89
+ 353 122
+ 2641 1
= 2642 2635
imp 2643 89
all 2644
imp 2645 89
+ 2635 8
= 2647 128
spec 2644 8 387
+ 2641 18
= 2650 373
+ 2315 1
= 2650 2652
= 2650 1
+ 5 448
+ 1 2655
+ 465 108
+ 2315 468
= 1 2658
= 2658 1
+ 641 373
+ 2338 423
= 2662 1
+ 1 448
+ 5 2664
spec 2158 1 2159
spec 32 448 2666
+ 220 373
+ 5 2668
+ 353 423
+ 17 2670
= 2671 25
= 2670 1
+ 1 2635
+ 5 2641
= 2675 8
spec 2484 107 2485
refl 2674
law 2678
subst 2676 2635 448 2677 2679
+ 353 8
+ 5 484
= 2681 2682
+ 336 8
+ 336 1
+ 5 2685
= 2684 2686
all 2687
spec 34 220 387
spec 2688 1 2689
spec 2683 107 2690
subst 2673 2674 2664 2680 2691
refl 2669
law 2693
subst 2672 2668 2664 2692 2694
+ 2338 1
+ 17 484
= 2696 2697
+ 130 1
= 2699 2155
all 2700
spec 23 5 387
spec 2701 220 2702
spec 2698 373 2703
subst 2663 2669 2665 2695 2704
subst 2663 2665 2656 2667 2705
+ 641 108
+ 2338 468
= 2708 2696
refl 2707
law 2710
subst 2709 108 373 1836 2711
+ 1 468
= 2658 2713
refl 2657
law 2715
subst 2714 465 641 2486 2716
subst 2660 2707 2661 2712 2717
subst 2660 2661 2656 2706 2718
subst 2659 2657 2656 2719 2716
+ 448 13
+ 5 17
+ 454 2722
= 2723 1
+ 1 641
+ 107 2725
+ 5 2338
+ 122 2727
= 2728 1
+ 107 641
+ 1 2730
+ 122 2338
+ 5 2732
= 2733 8
+ 122 25
+ 17 123
= 2735 2736
spec 1846 5 1847
spec 2737 220 2738
refl 2731
law 2740
subst 2734 2730 2655 2739 2741
+ 122 8
+ 5 123
= 2743 2744
spec 1846 1 1847
spec 2745 641 2746
subst 2729 2731 2656 2742 2747
+ 220 13
+ 107 2749
+ 353 2722
+ 122 2751
= 2752 123
= 2751 1
+ 1 465
+ 5 2315
= 2756 8
refl 2755
law 2758
subst 2757 465 641 2486 2759
spec 2683 5 2690
subst 2754 2755 2725 2760 2761
refl 2750
law 2763
subst 2753 2749 2725 2762 2764
+ 454 1
+ 122 484
= 2766 2767
+ 465 1
= 2769 1843
all 2770
spec 23 107 387
spec 2771 220 2772
spec 2768 13 2773
subst 2724 2750 2726 2765 2774
subst 2724 2726 2656 2748 2775
+ 448 8
+ 454 18
= 2778 2766
refl 2777
law 2780
subst 2779 8 13 2117 2781
+ 1 18
= 2650 2783
refl 2647
law 2785
subst 2784 2635 448 2677 2786
subst 2654 2777 2721 2782 2787
subst 2654 2721 2656 2776 2788
subst 2654 2656 2657 2720 2789
subst 2653 108 17 2326 2790
subst 2651 465 122 2320 2791
mp 2648 2649 2792
intro 2793
mp 2646 387 2794
intro 2795
gen 2796
mp 111 387 2797
intro 2798
dne 2799
mp 2640 387 2800
intro 2801
gen 2802
mp 126 387 2803
intro 2804
dne 2805
intro 2806
intro 2807
gen 2808
gen 2809
gen 2810
gen 2811
mp 140 2634 2812
intro 2813
= 123 17
imp 2815 89
all 2816
imp 2817 89
= 471 107
imp 2819 89
all 2820
imp 2821 89
= 2743 17
spec 2820 8 387
+ 220 18
= 2825 1
= 2825 13
= 1 122
+ 220 17
= 1 2829
refl 468
law 2831
subst 2830 468 107 387 2832
refl 107
law 2834
subst 2828 107 468 2833 2835
+ 1 423
+ 468 1
+ 2829 5
= 1 2839
= 2839 1
+ 423 1
+ 451 5
= 2843 1
+ 5 426
spec 32 122 2666
+ 17 465
= 2847 25
= 471 501
spec 15 122 387
spec 2849 1 2850
refl 2744
law 2852
subst 2848 123 426 2851 2853
+ 451 1
+ 17 471
= 2855 2856
spec 2701 122 2702
spec 2857 1 2858
subst 2844 2744 2845 2854 2859
subst 2844 2845 2837 2846 2860
= 2839 13
spec 2849 5 2850
refl 2838
law 2864
subst 2862 468 423 2863 2865
subst 2841 2842 2837 2861 2866
subst 2840 2838 2837 2867 2865
+ 122 13
+ 220 2722
= 2870 1
+ 5 2829
= 2872 8
refl 2713
law 2874
subst 2873 468 423 2863 2875
all 2683
spec 34 122 387
spec 2877 1 2878
spec 1845 5 2879
subst 2871 2713 2837 2876 2880
= 2825 471
refl 2743
law 2883
subst 2882 8 13 2117 2884
subst 2826 2869 2837 2881 2885
subst 2826 2837 2838 2868 2886
subst 2827 468 107 2836 2887
subst 2826 108 17 2326 2888
mp 2823 2824 2889
intro 2890
mp 2822 387 2891
intro 2892
gen 2893
mp 111 387 2894
intro 2895
dne 2896
mp 2818 387 2897
intro 2898
gen 2899
mp 111 387 2900
intro 2901
dne 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
mp 121 2814 2908
intro 2909
= 1861 1
spec 101 0 387
= 1940 1
subst 2913 5 1 387 2103
mp 2911 2912 2914
intro 2915
intro 2916
gen 2917
gen 2918
mp 106 2910 2919
intro 2920
spec 95 1 387
spec 3 1 387
mp 3 2922 2923
intro 2924
gen 2925
mp 98 2921 2926
intro 2927
= 1859 1
spec 90 0 387
mp 2929 2930 1865
intro 2931
gen 2932
mp 93 2928 2933
intro 2934
* 69 171
* 5 171
* 17 2937
= 2936 2938
imp 84 2939
all 2940
* 59 0
* 1 0
* 5 2943
= 2942 2944
ind 84
* 69 0
= 2947 1
= 0 1
* 5 0
* 17 0
= 2951 70
= 1 2950
mul0 1
law 2954
refl 2943
law 2956
subst 2953 2943 0 2955 2957
refl 2950
law 2959
subst 2952 0 2943 2958 2960
= 1 2951
mul0 5
law 2963
subst 2962 2950 0 2964 2960
subst 2949 2950 2944 2961 2965
mul0 59
law 2967
subst 2948 0 2944 2966 2968
mp 2945 2946 2969
* 107 17
* 2971 6
= 2972 1
+ 82 69
* 2971 5
+ 2975 2971
= 2976 1
+ 83 69
* 107 69
+ 2979 2971
= 2980 1
+ 59 5
* 17 2982
+ 69 17
* 107 2984
= 2985 2451
* 17 6
= 1 2987
mulS 5 1
law 2989
refl 2937
law 2991
subst 2988 2937 2982 2990 2992
refl 2983
law 2994
subst 2986 2982 2937 2993 2995
= 1 2985
+ 69 1
* 107 2998
+ 2979 2451
= 2999 3000
* 122 8
* 122 5
+ 3003 2305
= 3002 3004
all 3005
spec 74 17 387
spec 3006 59 3007
spec 3001 5 3008
subst 2997 2983 2978 3009 2995
subst 2981 2983 2938 2996 3010
+ 1 2971
= 2976 3012
refl 2974
law 3014
subst 3013 82 83 387 3015
subst 2977 2978 2938 3011 3016
mulS 69 1
law 3018
subst 2973 2974 2938 3017 3019
intro 3020
gen 3021
mp 2941 2970 3022
gen 3023
gen 3024
mp 87 2935 3025
intro 3026
* 1642 5
= 3028 1
* 1 18
* 5 1642
= 3031 1
+ 2443 64
+ 2304 2344
= 3034 1
+ 70 64
+ 143 2344
+ 143 1
= 3037 3038
spec 66 1 387
spec 65 5 3040
refl 3036
law 3042
subst 3039 64 59 3041 3043
+ 1 2344
= 3034 3045
spec 65 17 3040
refl 3033
law 3048
subst 3046 2443 70 3047 3049
subst 3035 3036 77 3044 3050
* 5 108
+ 2304 59
= 3052 3053
spec 74 1 387
spec 73 17 3055
spec 3054 5 3056
subst 3032 3033 77 3051 3057
* 1642 1
* 1 1642
= 3059 3060
spec 66 18 387
spec 3061 1 3062
subst 3029 3030 77 3058 3063
gen 3064
gen 3065
gen 3066
mp 81 3027 3067
intro 3068
* 17 2083
* 17 171
+ 69 3071
= 3070 3072
imp 72 3073
all 3074
* 5 1859
+ 59 2950
= 3076 3077
ind 72
* 17 1861
= 3080 1
= 69 1
+ 59 0
+ 69 0
= 3084 2998
refl 3083
law 3086
subst 3085 0 2950 2965 3087
= 1 3084
add0 59
law 3090
subst 3089 3083 59 3091 3087
subst 3082 3083 3077 3088 3092
= 3080 70
refl 3076
law 3095
subst 3094 1859 1 1865 3096
subst 3081 59 3077 3093 3097
mp 3078 3079 3098
* 107 2097
= 3100 1
* 17 9
s 18
* 107 3103
= 3104 1
+ 68 17
* 107 18
+ 3107 107
= 3108 1
+ 71 17
+ 2971 143
+ 3111 107
= 3112 1
+ 70 17
+ 69 3114
+ 143 107
+ 2971 3116
+ 2971 1
= 3117 3118
* 107 6
= 1 3120
mulS 17 1
law 3122
refl 3071
law 3124
subst 3121 3071 3114 3123 3125
refl 3115
law 3127
subst 3119 3114 3071 3126 3128
+ 3111 1
+ 2971 3038
= 3130 3131
* 122 107
+ 3133 5
+ 3134 1
+ 3133 8
= 3135 3136
all 3137
spec 23 69 387
spec 3138 70 3139
spec 3132 17 3140
subst 3113 3115 3072 3129 3141
= 3108 373
refl 3106
law 3144
subst 3143 68 71 387 3145
subst 3109 3110 3072 3142 3146
mulS 17 8
law 3148
subst 3105 3106 3072 3147 3149
= 3100 2451
addS 5 1
law 3152
refl 3070
law 3154
subst 3151 2083 9 3153 3155
subst 3101 3102 3072 3150 3156
intro 3157
gen 3158
mp 3075 3099 3159
gen 3160
gen 3161
mp 75 3069 3162
intro 3163
* 171 5
= 2937 3165
imp 65 3166
all 3167
= 2943 48
ind 65
= 2950 1
* 0 5
= 1 3172
spec 49 1 387
refl 48
law 3175
subst 3173 48 0 3174 3176
subst 3171 0 48 3177 2955
mp 3169 3170 3178
= 2987 1
= 2984 1
+ 64 5
* 6 17
= 1 3183
spec 62 1 387
spec 61 5 3185
refl 3165
law 3187
subst 3184 3165 3182 3186 3188
= 2984 42
refl 2982
law 3191
subst 3190 59 64 387 3192
subst 3181 3182 3165 3189 3193
subst 3180 2982 3165 3194 2990
intro 3195
gen 3196
mp 3168 3179 3197
gen 3198
mp 67 3164 3199
intro 3200
* 6 171
+ 2937 171
= 3202 3203
imp 61 3204
all 3205
* 171 0
+ 2943 0
= 3207 3208
ind 61
* 6 0
= 3211 1
+ 2950 0
= 1 3213
add0 2943
law 3215
refl 3208
law 3217
subst 3214 3208 2943 3216 3218
subst 2949 2943 3208 3219 2958
mul0 171
law 3221
subst 3212 0 3208 3220 3222
mp 3209 3210 3223
* 154 6
= 3225 1
+ 58 6
* 154 5
+ 3228 154
= 3229 1
+ 60 6
+ 69 5
+ 3232 154
= 3233 1
+ 60 5
s 3235
+ 3232 17
s 3237
= 3238 1
+ 2982 1
s 3240
+ 2984 5
s 3242
= 3243 1
+ 2982 171
+ 2984 6
= 3246 2085
refl 3245
law 3248
subst 3247 2982 2937 2993 3249
= 1 3246
addS 2982 1
law 3252
subst 3251 3245 3241 3253 3249
subst 3244 3245 3203 3250 3254
= 3238 171
+ 3232 1
+ 2998 5
= 3257 3258
+ 2971 5
+ 3260 1
+ 3118 5
= 3261 3262
all 3263
spec 29 59 387
spec 3264 1 3265
spec 3259 5 3266
refl 3236
law 3268
subst 3256 3235 3240 3267 3269
subst 3239 3241 3203 3255 3270
addS 60 5
law 3272
subst 3234 3236 3203 3271 3273
= 3229 2089
refl 3227
law 3276
subst 3275 58 60 387 3277
subst 3230 3231 3203 3274 3278
mulS 6 1
law 3280
subst 3226 3227 3203 3279 3281
intro 3282
gen 3283
mp 3206 3224 3284
gen 3285
mp 63 3201 3286
intro 3287
* 51 171
= 3289 171
imp 56 3290
all 3291
* 51 0
= 3293 0
ind 56
mul0 51
law 3296
mp 3294 3295 3297
* 51 6
= 3299 1
+ 55 51
* 51 5
+ 3302 51
= 3303 1
+ 55 0
s 3305
+ 3302 0
s 3307
= 3308 1
s 55
s 3302
= 3311 171
refl 3310
law 3313
subst 3312 55 1 387 3314
= 3308 171
add0 55
law 3317
refl 3306
law 3319
subst 3316 3305 55 3318 3320
subst 3309 3310 171 3315 3321
addS 55 0
law 3323
subst 3304 3306 171 3322 3324
mulS 51 1
law 3326
subst 3300 3301 171 3325 3327
intro 3328
gen 3329
mp 3292 3298 3330
mp 57 3288 3331
intro 3332
* 5 51
= 3334 1
+ 2943 1
+ 2950 5
= 3337 1
= 3337 13
refl 3336
law 3340
subst 3339 2943 0 2955 3341
subst 3338 2 1 2923 3342
mulS 1 0
law 3344
subst 3335 3336 1 3343 3345
gen 3346
mp 54 3333 3347
intro 3348
* 0 171
= 3350 0
imp 49 3351
all 3352
* 0 0
= 3354 0
ind 49
mul0 0
law 3357
mp 3355 3356 3358
* 0 6
= 3360 1
+ 48 0
+ 3172 0
= 3363 1
add0 48
law 3365
subst 3364 48 0 387 3366
mulS 0 1
law 3368
subst 3361 3362 0 3367 3369
intro 3370
gen 3371
mp 3353 3359 3372
mp 50 3349 3373
intro 3374
= 108 25
imp 3376 388
= 123 8
= 122 5
imp 3378 3379
all 3380
spec 40 17 387
spec 3381 5 3382
spec 3377 1 3383
spec 14 5 1854
subst 371 13 8 3385 387
subst 1656 42 8 3386 2240
mp 36 3384 3387
intro 3388
gen 3389
gen 3390
gen 3391
mp 47 3375 3392
intro 3393
+ 17 171
= 3395 2083
imp 3396 37
imp 38 3397
all 3398
= 1861 1859
imp 3400 99
ind 38
subst 2913 1859 1 1865 387
subst 683 1861 1 3403 2106
intro 3404
mp 3401 3402 3405
= 2193 9
inj 25 8
law 3408
+ 107 6
= 3410 1
subst 3411 2083 9 3153 387
= 1 3410
addS 17 1
law 3414
refl 3395
law 3416
subst 3413 3395 2193 3415 3417
subst 2196 3395 9 3412 3418
mp 3407 3409 3419
mp 36 387 3420
intro 3421
intro 3422
gen 3423
mp 3399 3406 3424
gen 3425
gen 3426
mp 41 3394 3427
intro 3428
+ 107 18
= 3430 1
+ 1642 5
= 3432 1
+ 2722 1
+ 17 107
+ 3435 1
+ 17 108
= 3436 3437
spec 2701 17 2702
spec 3438 1 3439
= 3432 13
spec 2208 5 2209
refl 19
law 3443
subst 3441 18 2722 3442 3444
subst 3433 3434 31 3440 3445
= 1 3432
+ 1642 1
+ 107 25
= 3448 3449
= 2838 2743
all 3451
spec 23 17 387
spec 3452 5 3453
spec 3450 1 3454
subst 3447 19 20 3455 3444
subst 3431 19 31 3446 3456
gen 3457
gen 3458
gen 3459
mp 35 3429 3460
intro 3461
+ 17 13
+ 130 17
= 1 3464
spec 3452 1 3453
spec 2700 5 3466
refl 26
law 3468
subst 3465 26 3463 3467 3469
= 3430 108
refl 20
law 3472
subst 3471 8 13 2117 3473
subst 3431 3463 26 3470 3474
subst 3433 20 26 3475 3455
gen 3476
gen 3477
gen 3478
mp 30 3462 3479
intro 3480
+ 18 171
+ 17 2083
= 3482 3483
imp 21 3484
all 3485
+ 8 0
+ 5 1859
= 3487 3488
ind 21
+ 18 0
= 3491 1
= 1 1861
refl 1859
law 3494
subst 3493 1859 1 1865 3495
refl 8
law 3497
subst 1634 1 1859 3496 3498
add0 8
law 3500
subst 3492 8 3488 3499 3501
mp 3489 3490 3502
+ 1642 6
= 3504 1
s 19
s 3432
= 3507 1
s 20
s 3430
= 3510 1
+ 17 9
+ 107 3103
= 3513 108
= 1 2097
subst 3515 2083 9 3153 2165
refl 3512
law 3517
subst 3514 9 2083 3516 3518
= 1 3513
addS 17 8
law 3521
subst 3520 3512 3509 3522 3518
subst 3511 3512 3483 3519 3523
= 3507 171
refl 3506
law 3526
subst 3525 19 20 387 3527
subst 3508 3509 3483 3524 3528
addS 18 1
law 3530
subst 3505 3506 3483 3529 3531
intro 3532
gen 3533
mp 3486 3503 3534
gen 3535
gen 3536
mp 24 3481 3537
intro 3538
+ 171 5
= 2083 3540
imp 14 3541
all 3542
= 1859 2
ind 14
+ 0 5
= 1 3546
refl 2
law 3548
subst 3547 2 1 2923 3549
subst 2911 1 2 3550 1865
mp 3544 3545 3551
= 3103 1
s 13
+ 6 17
= 1 3555
spec 11 1 387
spec 10 5 3557
refl 3540
law 3559
subst 3556 3540 3554 3558 3560
= 3103 171
refl 9
law 3563
subst 3562 8 13 387 3564
subst 3553 3554 3540 3561 3565
subst 2098 9 3540 3566 3153
intro 3567
gen 3568
mp 3543 3552 3569
gen 3570
mp 16 3539 3571
intro 3572
+ 6 171
s 2083
= 3574 3575
imp 10 3576
all 3577
+ 171 0
= 3579 1860
ind 10
+ 6 0
= 3582 1
subst 2047 1 1859 3496 2072
add0 171
law 3585
subst 3583 171 1860 3584 3586
mp 3580 3581 3587
+ 154 6
= 3589 1
s 7
s 2099
= 3592 1
s 9
s 3103
= 3595 171
refl 3594
law 3597
subst 3596 9 2083 3516 3598
= 3592 171
refl 3591
law 3601
subst 3600 7 9 387 3602
subst 3593 3594 3575 3599 3603
addS 6 1
law 3605
subst 3590 3591 3575 3604 3606
intro 3607
gen 3608
mp 3578 3588 3609
gen 3610
mp 12 3573 3611
intro 3612
+ 0 171
= 3614 171
imp 3 3615
all 3616
+ 0 0
= 3618 0
ind 3
add0 0
law 3621
mp 3619 3620 3622
+ 0 6
= 3624 1
s 2
s 3546
= 3627 171
refl 3626
law 3629
subst 3628 2 1 387 3630
addS 0 1
law 3632
subst 3625 3626 171 3631 3633
intro 3634
gen 3635
mp 3617 3623 3636
mp 4 3613 3637"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + n4) = n7) → False) → ((n7 + n4) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + n5) = n7) → False) → ((n7 + n5) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)))) ∧ ((((n6 + n4) = n7) → False) → ((n7 + n4) = n6)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n2) * n1))) + n7)))) ∧ ((((n6 + n5) = n7) → False) → ((n7 + n5) = n6)))))) → (n4 = n5))))))))) :=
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
