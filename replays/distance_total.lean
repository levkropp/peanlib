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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
imp 9 5
all 10
imp 11 5
all 12
all 13"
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
imp 83 105
imp 112 77
all 113
imp 114 77
hyp
v n3
+ 117 1
= 118 5
imp 119 77
all 120
imp 121 77
imp 122 77
= 8 117
imp 124 77
all 125
imp 126 77
imp 123 127
spec 110 5 116
spec 128 1 129
mp 104 130 116
= 118 17
imp 132 77
= 25 117
imp 133 134
imp 135 77
all 136
imp 137 77
spec 136 1 116
intro 116
mp 112 139 140
intro 141
mp 138 116 142
intro 143
gen 144
mp 107 131 145
intro 146
dne 147
mp 115 116 148
intro 149
mp 82 116 116
intro 151
dne 152
intro 153
mp 112 139 154
intro 155
mp 138 116 156
intro 157
gen 158
mp 84 116 159
intro 160
dne 161
mp 115 116 162
intro 163
mp 104 150 164
intro 165
dne 166
gen 167
gen 168
intro 169
= 87 5
imp 171 77
all 172
imp 173 77
imp 174 77
= 8 86
imp 176 77
all 177
imp 178 77
imp 175 179
all 180
imp 110 181
all 182
imp 80 77
= 8 0
imp 185 77
all 186
imp 187 77
imp 184 188
all 189
ind 110
spec 80 1 116
mp 80 116 192
intro 193
dne 194
intro 195
gen 196
mp 190 191 197
spec 102 1 116
mp 96 199 116
s 117
= 25 201
imp 202 77
all 203
imp 204 77
v n4
s 206
= 8 207
imp 208 77
all 209
imp 210 77
= 1 17
refl 5
law 213
subst 212 5 97 116 214
spec 93 1 116
spec 92 17 216
+ 206 1
= 218 5
imp 219 77
all 220
imp 221 77
imp 222 77
= 8 206
imp 224 77
all 225
imp 226 77
imp 223 227
spec 228 1 116
+ 201 1
= 230 17
imp 231 77
all 232
imp 233 77
+ 207 1
= 235 5
imp 236 77
all 237
imp 238 77
= 235 6
imp 240 77
all 241
imp 242 77
imp 222 243
spec 93 17 116
spec 244 1 245
mp 122 246 116
subst 239 97 5 215 247
mp 234 116 248
intro 249
mp 123 229 250
mp 127 217 251
subst 211 97 5 215 252
mp 205 116 253
intro 254
gen 255
mp 100 200 256
intro 257
dne 258
mp 179 116 259
intro 260
= 8 201
imp 262 77
all 263
imp 264 77
= 1 5
refl 1
law 267
subst 266 1 0 116 268
spec 80 6 116
subst 265 0 1 269 270
mp 179 116 271
intro 272
mp 96 261 273
intro 274
dne 275
intro 276
gen 277
intro 278
gen 279
mp 183 198 280
mp 111 170 281
intro 282
= 97 0
imp 284 77
= 6 97
imp 286 77
all 287
imp 288 77
imp 285 289
imp 102 290
all 291
= 0 0
imp 293 77
= 0 97
imp 295 77
all 296
imp 297 77
imp 294 298
ind 102
refl 0
law 301
mp 293 116 302
intro 303
dne 304
intro 305
mp 299 300 306
= 97 97
spec 287 1 116
refl 97
law 310
mp 308 309 311
intro 312
intro 313
intro 314
gen 315
mp 292 307 316
mp 103 283 317
intro 318
= 230 86
imp 320 77
all 321
imp 322 77
spec 321 1 116
+ 201 5
= 325 97
+ 117 5
= 1 327
refl 25
law 329
subst 328 25 5 116 330
subst 212 5 25 331 214
= 325 1
+ 1 17
+ 39 334
s 25
s 327
= 1 337
= 337 1
+ 334 39
+ 5 117
+ 341 39
= 342 1
+ 39 17
+ 1 344
+ 39 1
+ 5 346
+ 39 8
= 347 348
spec 34 1 116
spec 33 39 350
spec 349 17 351
+ 17 39
+ 1 353
+ 117 39
+ 5 355
= 356 8
+ 1 117
= 118 358
spec 15 17 116
spec 359 39 360
refl 354
law 362
subst 357 353 344 361 363
+ 341 1
+ 5 118
= 365 366
spec 23 1 116
spec 22 17 368
spec 367 39 369
subst 343 354 345 364 370
subst 343 345 335 352 371
s 334
= 1 342
+ 334 0
s 375
+ 341 0
s 377
= 378 97
add0 334
law 380
refl 376
law 382
subst 379 375 334 381 383
addS 334 0
law 385
subst 343 376 373 384 386
refl 340
law 388
subst 374 340 373 387 389
= 337 97
spec 359 1 360
refl 336
law 393
subst 391 25 334 392 394
subst 339 373 340 390 395
subst 339 340 335 372 396
subst 338 336 335 397 394
+ 344 1
+ 39 117
+ 400 5
= 401 1
+ 39 25
+ 39 327
= 404 346
refl 403
law 406
subst 405 25 334 392 407
+ 400 1
+ 39 118
= 409 410
+ 39 5
+ 412 1
= 413 348
all 414
spec 23 39 116
spec 415 17 416
spec 411 1 417
subst 402 403 335 408 418
= 325 13
= 201 1
= 1 355
= 355 1
+ 17 0
s 424
+ 117 0
s 426
= 427 97
add0 17
law 429
refl 425
law 431
subst 428 424 17 430 432
addS 17 0
law 434
subst 423 425 86 433 435
refl 353
law 437
subst 422 353 86 436 438
subst 421 353 344 361 439
refl 87
law 441
subst 420 86 344 440 442
subst 333 399 335 419 443
subst 333 335 336 398 444
subst 326 25 5 332 445
mp 88 324 446
intro 447
mp 323 116 448
intro 449
gen 450
mp 84 116 451
intro 452
dne 453
intro 454
gen 455
gen 456
mp 94 319 457
intro 458
spec 78 1 116
spec 3 1 116
mp 3 460 461
intro 462
gen 463
mp 81 459 464
intro 465
* 57 97
* 5 97
* 17 468
= 467 469
imp 72 470
all 471
* 47 0
* 1 0
* 5 474
= 473 475
ind 72
* 57 0
= 478 1
= 0 1
* 5 0
* 17 0
= 482 58
= 1 481
mul0 1
law 485
refl 474
law 487
subst 484 474 0 486 488
refl 481
law 490
subst 483 0 474 489 491
= 1 482
mul0 5
law 494
subst 493 481 0 495 491
subst 480 481 475 492 496
mul0 47
law 498
subst 479 0 475 497 499
mp 476 477 500
* 117 17
* 502 6
= 503 1
+ 70 57
* 502 5
+ 506 502
= 507 1
+ 71 57
* 117 57
+ 510 502
= 511 1
+ 47 5
* 17 513
+ 57 17
* 117 515
* 117 1
= 516 517
* 17 6
= 1 519
mulS 5 1
law 521
refl 468
law 523
subst 520 468 513 522 524
refl 514
law 526
subst 518 513 468 525 527
= 1 516
+ 57 1
* 117 530
+ 510 517
= 531 532
* 206 8
* 206 5
* 206 1
+ 535 536
= 534 537
all 538
spec 62 17 116
spec 539 47 540
spec 533 5 541
subst 529 514 509 542 527
subst 512 514 469 528 543
+ 1 502
= 507 545
refl 505
law 547
subst 546 70 71 116 548
subst 508 509 469 544 549
mulS 57 1
law 551
subst 504 505 469 550 552
intro 553
gen 554
mp 472 501 555
gen 556
gen 557
mp 75 466 558
intro 559
+ 117 17
* 561 5
= 562 1
* 1 18
* 5 561
= 565 1
* 1 17
+ 567 52
* 5 117
* 5 17
+ 569 570
= 571 1
+ 58 52
* 117 5
+ 574 570
+ 574 1
= 575 576
spec 54 1 116
spec 53 5 578
refl 573
law 580
subst 577 52 47 579 581
+ 1 570
= 571 583
spec 53 17 578
refl 568
law 586
subst 584 567 58 585 587
subst 572 573 65 582 588
* 5 118
+ 569 47
= 590 591
spec 62 1 116
spec 61 17 593
spec 592 5 594
subst 566 568 65 589 595
* 561 1
* 1 561
= 597 598
spec 54 18 116
spec 599 1 600
subst 563 564 65 596 601
gen 602
gen 603
gen 604
mp 69 560 605
intro 606
+ 5 97
* 17 608
* 17 97
+ 57 610
= 609 611
imp 60 612
all 613
+ 1 0
* 5 615
+ 47 481
= 616 617
ind 60
+ 5 0
* 17 620
= 621 1
= 57 1
+ 47 0
+ 57 0
= 625 530
refl 624
law 627
subst 626 0 481 496 628
= 1 625
add0 47
law 631
subst 630 624 47 632 628
subst 623 624 617 629 633
= 621 58
add0 1
law 636
refl 616
law 638
subst 635 615 1 637 639
subst 622 47 617 634 640
mp 618 619 641
+ 17 6
* 117 643
= 644 1
* 17 9
s 18
* 117 647
= 648 1
+ 56 17
* 117 18
+ 651 117
= 652 1
+ 59 17
+ 502 574
+ 655 117
= 656 1
+ 58 17
+ 57 658
+ 574 117
+ 502 660
+ 502 1
= 661 662
* 117 6
= 1 664
mulS 17 1
law 666
refl 610
law 668
subst 665 610 658 667 669
refl 659
law 671
subst 663 658 610 670 672
+ 655 1
+ 502 576
= 674 675
* 206 117
+ 677 5
+ 678 1
+ 677 8
= 679 680
all 681
spec 23 57 116
spec 682 58 683
spec 676 17 684
subst 657 659 611 673 685
= 652 358
refl 650
law 688
subst 687 56 59 116 689
subst 653 654 611 686 690
mulS 17 8
law 692
subst 649 650 611 691 693
= 644 517
addS 5 1
law 696
refl 609
law 698
subst 695 608 9 697 699
subst 645 646 611 694 700
intro 701
gen 702
mp 614 642 703
gen 704
gen 705
mp 63 607 706
intro 707
* 97 5
= 468 709
imp 53 710
all 711
= 474 36
ind 53
= 481 1
* 0 5
= 1 716
spec 37 1 116
refl 36
law 719
subst 717 36 0 718 720
subst 715 0 36 721 486
mp 713 714 722
= 519 1
= 515 1
+ 52 5
* 6 17
= 1 727
spec 50 1 116
spec 49 5 729
refl 709
law 731
subst 728 709 726 730 732
= 515 334
refl 513
law 735
subst 734 47 52 116 736
subst 725 726 709 733 737
subst 724 513 709 738 522
intro 739
gen 740
mp 712 723 741
gen 742
mp 55 708 743
intro 744
* 6 97
+ 468 97
= 746 747
imp 49 748
all 749
* 97 0
+ 474 0
= 751 752
ind 49
* 6 0
= 755 1
+ 481 0
= 1 757
add0 474
law 759
refl 752
law 761
subst 758 752 474 760 762
subst 480 474 752 763 489
mul0 97
law 765
subst 756 0 752 764 766
mp 753 754 767
* 86 6
= 769 1
+ 46 6
* 86 5
+ 772 86
= 773 1
+ 48 6
+ 57 5
+ 776 86
= 777 1
+ 48 5
s 779
+ 776 17
s 781
= 782 1
+ 513 1
s 784
+ 515 5
s 786
= 787 1
+ 513 97
+ 515 6
+ 1 6
= 790 791
refl 789
law 793
subst 792 513 468 525 794
= 1 790
addS 513 1
law 797
subst 796 789 785 798 794
subst 788 789 747 795 799
= 782 97
+ 776 1
+ 530 5
= 802 803
+ 502 5
+ 805 1
+ 662 5
= 806 807
all 808
spec 29 47 116
spec 809 1 810
spec 804 5 811
refl 780
law 813
subst 801 779 784 812 814
subst 783 785 747 800 815
addS 48 5
law 817
subst 778 780 747 816 818
+ 1 86
= 773 820
refl 771
law 822
subst 821 46 48 116 823
subst 774 775 747 819 824
mulS 6 1
law 826
subst 770 771 747 825 827
intro 828
gen 829
mp 750 768 830
gen 831
mp 51 745 832
intro 833
* 39 97
= 835 97
imp 44 836
all 837
* 39 0
= 839 0
ind 44
mul0 39
law 842
mp 840 841 843
* 39 6
= 845 1
+ 43 39
* 39 5
+ 848 39
= 849 1
+ 43 0
s 851
+ 848 0
s 853
= 854 1
s 43
s 848
= 857 97
refl 856
law 859
subst 858 43 1 116 860
= 854 97
add0 43
law 863
refl 852
law 865
subst 862 851 43 864 866
subst 855 856 97 861 867
addS 43 0
law 869
subst 850 852 97 868 870
mulS 39 1
law 872
subst 846 847 97 871 873
intro 874
gen 875
mp 838 844 876
mp 45 834 877
intro 878
* 5 39
= 880 1
+ 474 1
+ 481 5
= 883 1
= 883 13
refl 882
law 886
subst 885 474 0 486 887
subst 884 2 1 461 888
mulS 1 0
law 890
subst 881 882 1 889 891
gen 892
mp 42 879 893
intro 894
* 0 97
= 896 0
imp 37 897
all 898
* 0 0
= 900 0
ind 37
mul0 0
law 903
mp 901 902 904
* 0 6
= 906 1
+ 36 0
+ 716 0
= 909 1
add0 36
law 911
subst 910 36 0 116 912
mulS 0 1
law 914
subst 907 908 0 913 915
intro 916
gen 917
mp 899 905 918
mp 38 895 919
intro 920
+ 117 18
= 922 1
+ 561 5
= 924 1
+ 5 17
+ 926 1
+ 17 117
+ 928 1
+ 17 118
= 929 930
+ 327 1
+ 117 8
= 932 933
all 934
spec 23 5 116
spec 935 17 936
spec 931 1 937
= 924 13
spec 359 5 360
refl 19
law 941
subst 939 18 926 940 942
subst 925 927 31 938 943
= 1 924
+ 561 1
+ 117 25
= 946 947
+ 206 5
+ 949 1
+ 206 8
= 950 951
all 952
spec 23 17 116
spec 953 5 954
spec 948 1 955
subst 945 19 20 956 942
subst 923 19 31 944 957
gen 958
gen 959
gen 960
mp 35 921 961
intro 962
+ 17 13
+ 327 17
= 1 965
spec 953 1 954
spec 934 5 967
refl 26
law 969
subst 966 26 964 968 970
= 922 118
= 25 334
spec 15 5 116
spec 973 1 974
refl 20
law 976
subst 972 8 13 975 977
subst 923 964 26 971 978
subst 925 20 26 979 956
gen 980
gen 981
gen 982
mp 30 963 983
intro 984
+ 18 97
+ 17 608
= 986 987
imp 21 988
all 989
+ 8 0
+ 5 615
= 991 992
ind 21
+ 18 0
= 995 1
= 18 25
= 1 620
refl 615
law 999
subst 998 615 1 637 1000
refl 8
law 1002
subst 997 1 615 1001 1003
add0 8
law 1005
subst 996 8 992 1004 1006
mp 993 994 1007
+ 561 6
= 1009 1
s 19
s 924
= 1012 1
s 20
s 922
= 1015 1
+ 17 9
+ 117 647
= 1018 118
= 1 643
refl 608
law 1021
subst 1020 608 9 697 1022
refl 1017
law 1024
subst 1019 9 608 1023 1025
= 1 1018
addS 17 8
law 1028
subst 1027 1017 1014 1029 1025
subst 1016 1017 987 1026 1030
= 1012 97
refl 1011
law 1033
subst 1032 19 20 116 1034
subst 1013 1014 987 1031 1035
addS 18 1
law 1037
subst 1010 1011 987 1036 1038
intro 1039
gen 1040
mp 990 1008 1041
gen 1042
gen 1043
mp 24 985 1044
intro 1045
+ 97 5
= 608 1047
imp 14 1048
all 1049
= 615 2
ind 14
= 620 1
+ 0 5
= 1 1054
refl 2
law 1056
subst 1055 2 1 461 1057
subst 1053 1 2 1058 637
mp 1051 1052 1059
= 643 1
= 647 1
s 13
+ 6 17
= 1 1064
spec 11 1 116
spec 10 5 1066
refl 1047
law 1068
subst 1065 1047 1063 1067 1069
= 647 97
refl 9
law 1072
subst 1071 8 13 116 1073
subst 1062 1063 1047 1070 1074
subst 1061 9 1047 1075 697
intro 1076
gen 1077
mp 1050 1060 1078
gen 1079
mp 16 1046 1080
intro 1081
+ 6 97
s 608
= 1083 1084
imp 10 1085
all 1086
+ 97 0
s 615
= 1088 1089
ind 10
+ 6 0
= 1092 1
subst 286 1 615 1001 311
add0 97
law 1095
subst 1093 97 1089 1094 1096
mp 1090 1091 1097
+ 86 6
= 1099 1
s 7
+ 86 5
s 1102
= 1103 1
s 9
s 647
= 1106 97
refl 1105
law 1108
subst 1107 9 608 1023 1109
= 1103 97
refl 1101
law 1112
subst 1111 7 9 116 1113
subst 1104 1105 1084 1110 1114
addS 6 1
law 1116
subst 1100 1101 1084 1115 1117
intro 1118
gen 1119
mp 1087 1098 1120
gen 1121
mp 12 1082 1122
intro 1123
+ 0 97
= 1125 97
imp 3 1126
all 1127
+ 0 0
= 1129 0
ind 3
add0 0
law 1132
mp 1130 1131 1133
+ 0 6
= 1135 1
s 2
s 1054
= 1138 97
refl 1137
law 1140
subst 1139 2 1 116 1141
addS 0 1
law 1143
subst 1136 1137 97 1142 1144
intro 1145
gen 1146
mp 1128 1134 1147
mp 4 1124 1148"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((((n0 + n2) = n1) → False) → ((n1 + n2) = n0))))) :=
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
