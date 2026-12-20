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
  peanis_table% "v n4
v n2
+ 0 1
v n3
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
v n0
+ 0 10
v n5
= 11 12
imp 13 5
all 14
imp 15 5
v n1
+ 3 17
= 18 0
imp 16 19
+ 12 10
= 21 0
imp 22 5
all 23
imp 24 5
z
= 17 26
imp 25 27
imp 28 5
imp 20 29
imp 30 5
= 11 3
imp 25 32
= 10 26
imp 16 34
imp 35 5
imp 33 36
imp 37 5
+ 17 10
= 1 39
imp 38 40
imp 31 41
imp 9 42
all 43
all 44
all 45
all 46
all 47"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
v n3
+ 49 1
= 50 17
imp 51 44
all 52
imp 53 44
= 25 5
imp 55 44
all 56
imp 57 44
= 50 5
imp 59 44
all 60
imp 61 44
imp 58 62
imp 54 63
all 64
all 65
all 66
s 17
+ 68 1
= 69 6
imp 70 44
all 71
imp 72 44
imp 58 73
all 74
all 75
= 7 5
imp 77 44
all 78
imp 79 44
imp 80 44
all 81
= 1 0
imp 83 44
s 1
= 5 85
imp 86 44
all 87
imp 88 44
imp 84 89
all 90
imp 58 44
= 8 17
imp 93 44
all 94
imp 95 44
imp 92 96
all 97
all 98
= 5 1
imp 100 44
= 69 5
imp 102 44
all 103
imp 104 44
imp 101 105
imp 58 106
all 107
all 108
imp 96 100
imp 58 110
all 111
all 112
+ 49 5
= 114 17
imp 115 44
= 18 49
imp 116 117
= 25 49
imp 52 119
imp 120 100
imp 118 121
all 122
all 123
all 124
all 125
v n4
= 50 127
imp 128 44
all 129
imp 130 44
imp 131 117
+ 127 1
= 133 49
imp 134 44
all 135
imp 136 44
= 5 0
imp 137 138
imp 139 44
imp 132 140
imp 141 44
imp 137 51
imp 131 83
imp 144 44
imp 143 145
imp 146 44
+ 49 8
= 148 17
imp 149 44
= 20 49
imp 150 151
imp 147 152
imp 142 153
all 154
all 155
all 156
all 157
+ 127 8
= 159 49
imp 160 44
= 148 127
imp 161 162
+ 127 17
= 164 49
imp 165 44
+ 49 17
= 167 127
imp 166 168
v n5
+ 170 49
= 171 127
imp 172 44
+ 127 49
= 174 170
imp 173 175
+ 170 1
= 177 127
imp 178 44
= 133 170
imp 179 180
= 49 1
imp 181 182
imp 176 183
v n6
+ 185 5
= 186 170
imp 187 44
+ 170 5
= 189 185
imp 188 190
+ 185 1
= 192 170
imp 193 44
= 177 185
imp 194 195
imp 196 100
imp 191 197
all 198
v n7
+ 200 5
= 201 17
imp 202 44
= 18 200
imp 203 204
+ 200 1
= 206 17
imp 207 44
= 25 200
imp 208 209
imp 210 100
imp 205 211
all 212
all 213
hyp
spec 125 127 215
spec 214 49 216
spec 199 17 217
spec 184 8 218
mp 169 219 215
all 179
imp 221 44
imp 222 134
imp 180 44
all 224
imp 225 44
imp 226 83
imp 227 44
imp 223 228
imp 229 44
= 114 127
imp 226 231
imp 222 138
imp 233 44
imp 232 234
imp 235 44
imp 195 44
all 237
imp 238 44
= 164 170
imp 239 240
all 194
imp 242 44
= 17 0
imp 243 244
imp 245 44
imp 241 246
imp 247 44
imp 243 178
imp 239 83
imp 250 44
imp 249 251
imp 252 44
+ 170 25
= 254 127
imp 255 44
+ 127 25
= 257 170
imp 256 258
imp 253 259
imp 248 260
= 192 200
imp 262 44
all 263
imp 264 44
imp 265 190
= 206 185
imp 267 44
all 268
imp 269 44
imp 270 138
imp 271 44
imp 266 272
imp 273 44
imp 270 193
imp 265 83
imp 276 44
imp 275 277
imp 278 44
+ 185 8
= 280 170
imp 281 44
+ 170 8
= 283 185
imp 282 284
imp 279 285
imp 274 286
all 287
v n8
= 50 289
imp 290 44
all 291
imp 292 44
imp 293 204
+ 289 1
= 295 49
imp 296 44
all 297
imp 298 44
imp 299 138
imp 300 44
imp 294 301
imp 302 44
imp 299 207
imp 293 83
imp 305 44
imp 304 306
imp 307 44
+ 200 8
= 309 17
imp 310 44
= 20 200
imp 311 312
imp 308 313
imp 303 314
all 315
all 316
spec 157 127 215
spec 317 49 318
spec 288 5 319
spec 261 1 320
mp 236 321 215
mp 230 322 215
mp 163 220 323
intro 324
intro 325
intro 326
gen 327
gen 328
gen 329
gen 330
gen 331
intro 332
imp 137 44
+ 49 18
= 335 1
mp 132 215 215
intro 337
intro 338
mp 141 215 339
intro 340
dne 341
= 177 5
imp 343 44
all 344
imp 345 44
imp 346 44
= 8 170
imp 348 44
all 349
imp 350 44
imp 347 351
spec 98 49 215
spec 352 17 353
mp 334 354 215
mp 131 342 355
+ 49 25
= 357 167
= 1 5
mp 144 215 215
intro 360
intro 361
mp 146 215 362
intro 363
dne 364
mp 131 365 355
refl 1
law 367
subst 359 1 0 366 368
+ 17 0
+ 49 370
= 371 1
+ 5 17
= 1 167
+ 1 49
= 50 375
spec 15 17 215
spec 376 5 377
refl 18
law 379
subst 374 18 373 378 380
= 371 50
+ 5 0
add0 5
law 384
+ 17 383
refl 386
law 387
subst 382 383 5 385 388
subst 372 18 373 378 389
subst 372 373 18 381 390
subst 358 0 1 369 391
subst 336 18 49 356 392
intro 393
mp 152 215 394
intro 395
+ 127 18
= 397 1
mp 143 215 215
intro 399
intro 400
mp 146 215 401
intro 402
dne 403
mp 137 404 215
+ 127 13
+ 127 5
= 406 407
= 1 17
mp 139 215 215
intro 410
intro 411
mp 141 215 412
intro 413
dne 414
mp 137 415 215
refl 5
law 417
subst 409 5 0 416 418
+ 0 5
+ 127 420
= 421 1
= 1 407
+ 1 127
= 133 424
spec 15 49 215
spec 425 1 426
refl 50
law 428
subst 423 50 375 427 429
= 421 133
spec 3 1 215
+ 49 2
refl 433
law 434
subst 431 2 1 432 435
subst 422 50 375 427 436
subst 422 375 50 430 437
subst 408 0 5 419 438
subst 398 50 17 405 439
mp 149 215 440
intro 441
dne 442
intro 443
mp 152 215 444
intro 445
mp 334 396 446
intro 447
dne 448
intro 449
intro 450
gen 451
gen 452
gen 453
gen 454
mp 158 333 455
intro 456
= 18 25
= 375 13
= 49 5
imp 459 460
all 461
spec 41 5 215
spec 462 1 463
spec 39 17 464
= 167 1
= 1 114
refl 25
law 468
subst 467 25 49 215 469
subst 466 49 25 470 215
mp 458 465 471
intro 472
mp 52 215 215
mp 119 473 474
mp 100 215 475
intro 476
= 17 49
= 114 1
= 407 1
subst 480 17 49 215 215
= 114 13
subst 482 17 49 215 469
subst 479 50 49 481 483
mp 119 473 484
intro 485
= 133 5
imp 487 44
all 488
imp 489 44
= 8 127
imp 491 44
all 492
imp 493 44
imp 494 182
imp 490 495
spec 112 17 215
spec 496 49 497
spec 129 5 215
mp 117 499 215
intro 500
mp 131 498 501
spec 135 1 215
mp 51 503 215
intro 504
mp 137 502 505
mp 478 486 506
mp 100 215 507
intro 508
mp 52 477 509
intro 510
dne 511
intro 512
mp 116 215 215
mp 117 513 514
mp 100 215 515
intro 516
= 49 17
= 114 50
spec 39 49 464
= 164 1
subst 423 50 17 215 429
subst 521 17 50 522 215
mp 519 520 523
intro 524
subst 479 49 17 215 215
= 407 13
subst 527 49 17 215 429
subst 480 25 17 526 528
mp 51 525 529
intro 530
= 127 1
imp 351 532
imp 346 533
spec 112 49 215
spec 534 17 535
spec 135 5 215
mp 115 537 215
intro 538
mp 137 536 539
spec 129 1 215
mp 119 541 215
intro 542
mp 131 540 543
mp 518 531 544
intro 545
mp 119 546 474
mp 100 215 547
intro 548
mp 100 215 524
intro 550
mp 52 549 551
intro 552
dne 553
mp 100 215 554
intro 555
mp 116 517 556
intro 557
dne 558
intro 559
intro 560
gen 561
gen 562
gen 563
gen 564
mp 126 457 565
intro 566
= 69 17
imp 568 44
all 569
imp 570 44
spec 81 5 215
s 49
+ 573 1
= 574 17
imp 575 44
all 576
imp 577 44
= 574 5
imp 579 44
all 580
imp 581 44
imp 58 582
imp 578 583
s 127
+ 585 1
= 586 17
imp 587 44
all 588
imp 589 44
= 586 5
imp 591 44
all 592
imp 593 44
imp 58 594
imp 590 595
all 596
spec 66 6 215
spec 597 1 598
spec 584 5 599
= 17 1
imp 601 44
imp 602 582
imp 62 603
spec 108 5 215
spec 604 1 605
mp 58 606 215
mp 101 607 215
mp 105 600 608
mp 96 609 215
mp 571 572 610
intro 611
dne 612
intro 613
intro 614
gen 615
gen 616
mp 113 567 617
intro 618
spec 90 1 215
mp 84 620 215
= 586 49
imp 622 44
all 623
imp 624 44
spec 623 1 215
+ 585 5
= 627 1
= 1 49
= 1 164
refl 114
law 631
subst 630 114 17 215 632
refl 17
law 634
subst 629 17 114 633 635
= 627 133
subst 409 5 85 215 418
s 0
+ 639 375
+ 49 85
+ 127 6
= 1 642
= 642 1
+ 639 1
+ 49 645
+ 639 5
+ 127 647
= 648 1
+ 639 50
+ 639 407
= 651 645
refl 650
law 653
subst 652 50 375 427 654
+ 127 645
+ 639 133
= 656 657
+ 5 177
= 283 659
all 660
spec 29 49 215
spec 661 639 662
spec 658 1 663
subst 649 650 640 655 664
= 642 133
= 6 1
+ 1 639
spec 15 1 215
spec 14 639 669
+ 5 639
= 1 671
= 671 1
+ 1 0
s 674
s 383
= 676 85
add0 1
law 678
refl 675
law 680
subst 677 674 1 679 681
addS 1 0
law 683
subst 673 675 85 682 684
refl 668
law 686
subst 672 668 85 685 687
subst 667 668 645 670 688
refl 641
law 690
subst 666 85 645 689 691
subst 644 646 640 665 692
subst 643 641 640 693 691
+ 639 49
+ 695 1
+ 639 127
+ 697 5
= 698 1
+ 697 1
= 700 657
+ 647 1
+ 639 8
= 702 703
all 704
spec 23 639 215
spec 705 49 706
spec 701 1 707
subst 699 650 640 655 708
= 627 13
= 585 1
+ 49 639
spec 425 639 426
+ 127 639
= 1 714
= 714 1
+ 49 0
s 717
+ 127 0
s 719
= 720 85
add0 49
law 722
refl 718
law 724
subst 721 717 49 723 725
addS 49 0
law 727
subst 716 718 573 726 728
refl 712
law 730
subst 715 712 573 729 731
subst 711 712 695 713 732
refl 574
law 734
subst 710 573 695 733 735
subst 628 696 640 709 736
subst 628 640 641 694 737
subst 637 85 5 638 738
subst 628 114 17 636 739
mp 575 626 740
intro 741
mp 625 215 742
intro 743
gen 744
mp 88 621 745
intro 746
dne 747
mp 578 215 748
intro 749
= 49 50
subst 359 1 0 215 368
= 1 717
add0 17
law 754
refl 370
law 756
subst 753 370 17 755 757
subst 751 0 1 752 758
subst 182 25 5 215 759
mp 32 215 760
intro 761
dne 762
mp 578 215 763
intro 764
mp 84 750 765
intro 766
dne 767
mp 578 215 768
intro 769
gen 770
mp 57 215 771
intro 772
dne 773
intro 774
intro 775
gen 776
gen 777
mp 109 619 778
intro 779
imp 105 44
= 8 68
imp 782 44
all 783
imp 784 44
imp 781 785
all 786
imp 98 787
all 788
imp 47 44
= 8 0
imp 791 44
all 792
imp 793 44
imp 790 794
all 795
ind 98
spec 47 1 215
mp 47 215 798
intro 799
dne 800
intro 801
gen 802
mp 796 797 803
= 25 573
imp 805 44
all 806
imp 807 44
= 8 585
imp 809 44
all 810
imp 811 44
= 8 49
imp 813 44
all 814
imp 815 44
spec 75 1 215
spec 74 17 817
imp 62 44
imp 490 44
imp 820 494
spec 821 1 215
= 586 6
imp 823 44
all 824
imp 825 44
imp 490 826
spec 75 17 215
spec 827 1 828
mp 62 829 215
subst 594 85 5 638 830
mp 578 215 831
intro 832
mp 819 822 833
mp 816 818 834
subst 812 85 5 638 835
mp 808 215 836
intro 837
gen 838
mp 88 621 839
intro 840
dne 841
mp 785 215 842
intro 843
= 8 573
imp 845 44
all 846
imp 847 44
spec 47 6 215
subst 848 0 1 752 849
mp 785 215 850
intro 851
mp 84 844 852
intro 853
dne 854
intro 855
gen 856
intro 857
gen 858
mp 789 804 859
mp 99 780 860
intro 861
= 85 0
imp 863 44
= 6 85
imp 865 44
all 866
imp 867 44
imp 864 868
imp 90 869
all 870
= 0 0
imp 872 44
= 0 85
imp 874 44
all 875
imp 876 44
imp 873 877
ind 90
refl 0
law 880
mp 872 215 881
intro 882
dne 883
intro 884
mp 878 879 885
= 85 85
spec 866 1 215
refl 85
law 889
mp 887 888 890
intro 891
intro 892
intro 893
gen 894
mp 871 886 895
mp 91 862 896
intro 897
nz 1
law 899
+ 5 85
= 901 383
+ 1 6
= 903 674
= 6 0
imp 904 905
+ 1 68
= 907 13
= 68 5
imp 908 909
all 910
spec 41 85 215
spec 911 0 912
spec 906 5 913
+ 17 6
= 915 1
+ 68 5
= 917 1
= 1 370
refl 383
law 920
subst 919 383 5 385 921
subst 918 5 383 922 215
+ 639 13
= 1 917
+ 639 17
+ 926 5
= 927 1
+ 639 18
= 929 645
= 25 37
spec 15 5 215
spec 931 1 932
refl 703
law 934
subst 930 8 13 933 935
+ 926 1
+ 639 25
= 937 938
spec 705 5 706
spec 939 1 940
subst 928 703 924 936 941
= 917 13
= 68 1
spec 931 639 932
+ 17 639
= 1 946
= 946 1
s 370
= 949 85
refl 676
law 951
subst 950 383 5 385 952
addS 5 0
law 954
subst 948 676 6 953 955
refl 671
law 957
subst 947 671 6 956 958
subst 944 671 647 945 959
refl 7
law 961
subst 943 6 647 960 962
subst 918 702 924 942 963
subst 925 7 924 964 962
+ 5 645
+ 17 647
= 967 1
+ 17 645
= 969 938
+ 5 50
= 148 971
all 972
spec 29 5 215
spec 973 639 974
spec 970 1 975
subst 968 703 924 936 976
= 915 25
refl 901
law 979
subst 978 85 645 689 980
subst 916 966 924 977 981
subst 916 924 7 965 982
subst 916 7 383 923 983
mp 902 914 984
mp 863 900 985
mp 44 215 986
intro 987
gen 988
mp 79 215 989
intro 990
dne 991
intro 992
gen 993
mp 82 898 994
intro 995
= 574 68
imp 997 44
all 998
imp 999 44
spec 998 1 215
+ 573 5
= 1002 85
subst 467 25 5 215 469
subst 409 5 25 1004 418
= 1002 1
+ 639 37
s 25
s 114
= 1 1009
= 1009 1
+ 37 639
+ 5 49
+ 1013 639
= 1014 1
+ 1 926
= 966 703
spec 29 1 215
spec 28 639 1018
spec 1017 17 1019
+ 1 946
+ 5 712
= 1022 8
spec 376 639 377
refl 1021
law 1025
subst 1023 946 926 1024 1026
+ 1013 1
= 1028 971
spec 23 1 215
spec 22 17 1030
spec 1029 639 1031
subst 1015 1021 1016 1027 1032
subst 1015 1016 1007 1020 1033
s 37
= 1 1014
+ 37 0
s 1037
+ 1013 0
s 1039
= 1040 85
add0 37
law 1042
refl 1038
law 1044
subst 1041 1037 37 1043 1045
addS 37 0
law 1047
subst 1015 1038 1035 1046 1048
refl 1012
law 1050
subst 1036 1012 1035 1049 1051
= 1009 85
spec 376 1 377
refl 1008
law 1055
subst 1053 25 37 1054 1056
subst 1011 1035 1012 1052 1057
subst 1011 1012 1007 1034 1058
subst 1010 1008 1007 1059 1056
+ 695 5
= 1061 1
+ 639 114
= 1063 645
refl 938
law 1065
subst 1064 25 37 1054 1066
= 696 650
spec 705 17 706
spec 1068 1 1069
subst 1062 938 1007 1067 1070
= 1002 13
= 573 1
= 1 712
= 712 1
= 718 85
refl 949
law 1077
subst 1076 370 17 755 1078
addS 17 0
law 1080
subst 1075 949 68 1079 1081
refl 946
law 1083
subst 1074 946 68 1082 1084
subst 1073 946 926 1024 1085
refl 69
law 1087
subst 1072 68 926 1086 1088
subst 1006 937 1007 1071 1089
subst 1006 1007 1008 1060 1090
subst 1003 25 5 1005 1091
mp 70 1001 1092
intro 1093
mp 1000 215 1094
intro 1095
gen 1096
mp 57 215 1097
intro 1098
dne 1099
intro 1100
gen 1101
gen 1102
mp 76 996 1103
intro 1104
= 133 17
imp 1106 44
all 1107
imp 1108 44
= 177 49
imp 1110 44
all 1111
imp 1112 44
= 159 17
spec 1111 8 215
+ 170 18
= 1116 1
subst 629 17 50 522 635
= 1116 13
= 1 127
+ 170 17
= 1 1121
refl 407
law 1123
subst 1122 407 49 215 1124
refl 49
law 1126
subst 1120 49 407 1125 1127
+ 5 127
+ 1 1129
+ 407 1
+ 1121 5
= 1 1132
= 1132 1
+ 1129 1
+ 17 170
+ 1136 5
= 1137 1
+ 5 424
spec 973 1 974
spec 27 127 1140
+ 5 133
+ 17 189
= 1143 25
+ 1 170
= 177 1145
spec 15 127 215
spec 1146 1 1147
refl 1142
law 1149
subst 1144 133 424 1148 1150
+ 1136 1
+ 17 177
= 1152 1153
+ 114 1
= 1155 148
all 1156
spec 23 5 215
spec 1157 127 1158
spec 1154 1 1159
subst 1138 1142 1139 1151 1160
subst 1138 1139 1130 1141 1161
= 1132 13
spec 1146 5 1147
refl 1131
law 1165
subst 1163 407 1129 1164 1166
subst 1134 1135 1130 1162 1167
subst 1133 1131 1130 1168 1166
+ 170 373
= 1170 1
+ 1 407
+ 5 1121
= 1173 8
refl 1172
law 1175
subst 1174 407 1129 1164 1176
+ 5 192
= 280 1178
all 1179
spec 29 127 215
spec 1180 1 1181
spec 660 5 1182
subst 1171 1172 1130 1177 1183
= 1116 177
refl 159
law 1186
subst 1185 8 13 933 1187
subst 1117 406 1130 1184 1188
subst 1117 1130 1131 1169 1189
subst 1119 407 49 1128 1190
subst 1117 50 17 1118 1191
mp 1114 1115 1192
intro 1193
mp 1113 215 1194
intro 1195
gen 1196
mp 53 215 1197
intro 1198
dne 1199
mp 1109 215 1200
intro 1201
gen 1202
mp 53 215 1203
intro 1204
dne 1205
intro 1206
intro 1207
gen 1208
gen 1209
gen 1210
mp 67 1105 1211
intro 1212
spec 45 1 215
mp 3 1214 432
intro 1215
gen 1216
mp 48 1213 1217
intro 1218
= 50 25
imp 1220 518
= 133 8
= 127 5
imp 1222 1223
all 1224
spec 35 17 215
spec 1225 5 1226
spec 1221 1 1227
= 1013 1
spec 14 5 669
subst 1229 13 8 1230 215
subst 479 37 8 1231 1054
mp 31 1228 1232
intro 1233
gen 1234
gen 1235
gen 1236
mp 42 1219 1237
intro 1238
+ 17 85
= 1240 901
imp 1241 32
imp 33 1242
all 1243
= 383 674
imp 1245 100
ind 33
= 370 1
subst 1248 674 1 679 215
subst 601 383 1 1249 922
intro 1250
mp 1246 1247 1251
= 1008 9
inj 25 8
law 1254
+ 49 6
= 1256 1
addS 5 1
law 1258
subst 1257 901 9 1259 215
= 1 1256
addS 17 1
law 1262
refl 1240
law 1264
subst 1261 1240 1008 1263 1265
subst 1011 1240 9 1260 1266
mp 1253 1255 1267
mp 31 215 1268
intro 1269
intro 1270
gen 1271
mp 1244 1252 1272
gen 1273
gen 1274
mp 36 1239 1275
intro 1276
+ 167 5
= 1278 1
+ 373 1
+ 17 49
+ 1281 1
+ 17 50
= 1282 1283
spec 1157 17 1158
spec 1284 1 1285
= 1278 13
refl 19
law 1288
subst 1287 18 373 378 1289
subst 1279 1280 26 1286 1290
= 1 1278
+ 167 1
= 1293 357
= 1131 159
all 1295
spec 23 17 215
spec 1296 5 1297
spec 1294 1 1298
subst 1292 19 20 1299 1289
subst 336 19 26 1291 1300
gen 1301
gen 1302
gen 1303
mp 30 1277 1304
intro 1305
+ 18 85
+ 17 901
= 1307 1308
imp 21 1309
all 1310
+ 8 0
+ 5 674
= 1312 1313
ind 21
+ 18 0
= 1316 1
= 1 383
refl 674
law 1319
subst 1318 674 1 679 1320
refl 8
law 1322
subst 458 1 674 1321 1323
add0 8
law 1325
subst 1317 8 1313 1324 1326
mp 1314 1315 1327
+ 167 6
= 1329 1
s 19
s 1278
= 1332 1
s 20
s 335
= 1335 1
+ 17 9
s 18
+ 49 1338
= 1339 50
= 1 915
subst 1341 901 9 1259 980
refl 1337
law 1343
subst 1340 9 901 1342 1344
= 1 1339
addS 17 8
law 1347
subst 1346 1337 1334 1348 1344
subst 1336 1337 1308 1345 1349
= 1332 85
refl 1331
law 1352
subst 1351 19 20 215 1353
subst 1333 1334 1308 1350 1354
addS 18 1
law 1356
subst 1330 1331 1308 1355 1357
intro 1358
gen 1359
mp 1311 1328 1360
gen 1361
gen 1362
mp 24 1306 1363
intro 1364
+ 85 5
= 901 1366
imp 14 1367
all 1368
= 674 2
ind 14
= 383 1
= 1 420
refl 2
law 1374
subst 1373 2 1 432 1375
subst 1372 1 2 1376 679
mp 1370 1371 1377
= 1338 1
s 13
+ 6 17
= 1 1381
spec 11 1 215
spec 10 5 1383
refl 1366
law 1385
subst 1382 1366 1380 1384 1386
= 1338 85
refl 9
law 1389
subst 1388 8 13 215 1390
subst 1379 1380 1366 1387 1391
subst 916 9 1366 1392 1259
intro 1393
gen 1394
mp 1369 1378 1395
gen 1396
mp 16 1365 1397
intro 1398
+ 6 85
s 901
= 1400 1401
imp 10 1402
all 1403
+ 85 0
= 1405 675
ind 10
+ 6 0
= 1408 1
subst 865 1 674 1321 890
add0 85
law 1411
subst 1409 85 675 1410 1412
mp 1406 1407 1413
+ 68 6
= 1415 1
s 7
s 917
= 1418 1
s 9
s 1338
= 1421 85
refl 1420
law 1423
subst 1422 9 901 1342 1424
= 1418 85
refl 1417
law 1427
subst 1426 7 9 215 1428
subst 1419 1420 1401 1425 1429
addS 6 1
law 1431
subst 1416 1417 1401 1430 1432
intro 1433
gen 1434
mp 1404 1414 1435
gen 1436
mp 12 1399 1437
intro 1438
+ 0 85
= 1440 85
imp 3 1441
all 1442
+ 0 0
= 1444 0
ind 3
add0 0
law 1447
mp 1445 1446 1448
+ 0 6
= 1450 1
s 2
s 420
= 1453 85
refl 1452
law 1455
subst 1454 2 1 215 1456
addS 0 1
law 1458
subst 1451 1452 85 1457 1459
intro 1460
gen 1461
mp 1443 1449 1462
mp 4 1439 1463"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 16
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 16 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n0 + n4) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (n2 = (n3 + n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = 0))) → ((((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n0 + n4) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n4 = 0))) → (n2 = (n3 + n4)))))))))) :=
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
