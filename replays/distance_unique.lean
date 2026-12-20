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
  peanis_table% "v n3
v n1
+ 0 1
v n2
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
v n0
+ 0 10
= 11 3
imp 12 5
+ 3 10
= 14 0
imp 13 15
= 1 10
imp 16 17
imp 9 18
all 19
all 20
all 21
all 22"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
= 1 0
imp 114 91
s 1
= 5 116
imp 117 91
all 118
imp 119 91
imp 115 120
all 121
= 5 1
imp 123 91
s 17
+ 125 1
= 126 5
imp 127 91
all 128
imp 129 91
imp 124 130
imp 98 131
all 132
all 133
= 8 17
imp 135 91
all 136
imp 137 91
imp 138 123
imp 98 139
all 140
all 141
+ 88 5
= 143 17
imp 144 91
hyp
= 18 88
= 25 88
= 18 25
+ 1 88
= 150 13
= 88 5
imp 151 152
all 153
spec 46 5 146
spec 154 1 155
spec 44 17 156
+ 88 17
= 158 1
= 1 143
refl 25
law 161
subst 160 25 88 146 162
subst 159 88 25 163 146
mp 149 157 164
intro 165
mp 92 146 146
mp 148 166 167
mp 123 146 168
intro 169
= 17 88
= 143 1
v n4
+ 173 5
= 174 1
subst 175 17 88 146 146
= 143 13
subst 177 17 88 146 162
subst 172 89 88 176 178
mp 148 166 179
intro 180
+ 173 1
= 182 88
imp 183 91
all 184
imp 185 91
= 89 173
imp 187 91
all 188
imp 189 91
= 182 5
imp 191 91
all 192
imp 193 91
= 8 173
imp 195 91
all 196
imp 197 91
= 88 1
imp 198 199
imp 194 200
spec 141 17 146
spec 201 88 202
spec 188 5 146
mp 147 204 146
intro 205
mp 190 203 206
spec 184 1 146
mp 90 208 146
intro 209
mp 186 207 210
mp 171 181 211
mp 123 146 212
intro 213
mp 92 170 214
intro 215
dne 216
intro 217
mp 145 146 146
mp 147 218 219
mp 123 146 220
intro 221
= 88 17
= 143 89
spec 44 88 156
+ 173 17
= 226 1
= 1 174
refl 89
law 229
subst 228 89 17 146 230
subst 227 17 89 231 146
mp 224 225 232
intro 233
subst 172 88 17 146 146
= 174 13
subst 236 88 17 146 230
subst 175 25 17 235 237
mp 90 234 238
intro 239
v n5
+ 241 1
= 242 5
imp 243 91
all 244
imp 245 91
= 8 241
imp 247 91
all 248
imp 249 91
= 173 1
imp 250 251
imp 246 252
spec 141 88 146
spec 253 17 254
spec 184 5 146
mp 144 256 146
intro 257
mp 186 255 258
spec 188 1 146
mp 148 260 146
intro 261
mp 190 259 262
mp 223 240 263
intro 264
mp 148 265 167
mp 123 146 266
intro 267
mp 123 146 233
intro 269
mp 92 268 270
intro 271
dne 272
mp 123 146 273
intro 274
mp 145 222 275
intro 276
dne 277
intro 278
intro 279
gen 280
gen 281
gen 282
gen 283
intro 284
= 126 17
imp 286 91
all 287
imp 288 91
spec 112 5 146
s 88
+ 291 1
= 292 17
imp 293 91
all 294
imp 295 91
= 292 5
imp 297 91
all 298
imp 299 91
imp 98 300
imp 296 301
s 173
+ 303 1
= 304 17
imp 305 91
all 306
imp 307 91
= 304 5
imp 309 91
all 310
imp 311 91
imp 98 312
imp 308 313
all 314
spec 106 6 146
spec 315 1 316
spec 302 5 317
= 17 1
imp 319 91
imp 320 300
imp 102 321
spec 133 5 146
spec 322 1 323
mp 98 324 146
mp 124 325 146
mp 130 318 326
mp 138 327 146
mp 289 290 328
intro 329
dne 330
intro 331
intro 332
gen 333
gen 334
mp 142 285 335
intro 336
spec 121 1 146
mp 115 338 146
= 304 88
imp 340 91
all 341
imp 342 91
spec 341 1 146
+ 303 5
= 345 1
= 1 88
= 1 226
refl 143
law 349
subst 348 143 17 146 350
refl 17
law 352
subst 347 17 143 351 353
= 345 182
= 1 17
refl 5
law 357
subst 356 5 116 146 358
+ 51 150
+ 88 116
+ 173 6
= 1 362
= 362 1
+ 51 1
+ 88 365
+ 51 5
+ 173 367
= 368 1
+ 51 89
+ 51 174
= 371 365
+ 1 173
= 182 373
spec 15 88 146
spec 374 1 375
refl 370
law 377
subst 372 89 150 376 378
+ 173 365
+ 51 182
= 380 381
+ 241 8
+ 5 242
= 383 384
all 385
spec 34 88 146
spec 386 51 387
spec 382 1 388
subst 369 370 360 379 389
= 362 182
= 6 1
+ 1 51
spec 15 1 146
spec 14 51 394
+ 5 51
= 1 396
= 396 1
+ 1 0
s 399
+ 5 0
s 401
= 402 116
add0 1
law 404
refl 400
law 406
subst 403 399 1 405 407
addS 1 0
law 409
subst 398 400 116 408 410
refl 393
law 412
subst 397 393 116 411 413
subst 392 393 365 395 414
refl 361
law 416
subst 391 116 365 415 417
subst 364 366 360 390 418
subst 363 361 360 419 417
+ 51 88
+ 421 1
+ 51 173
+ 423 5
= 424 1
+ 423 1
= 426 381
+ 367 1
+ 51 8
= 428 429
all 430
spec 23 51 146
spec 431 88 432
spec 427 1 433
subst 425 370 360 379 434
= 345 13
= 303 1
+ 88 51
spec 374 51 375
+ 173 51
= 1 440
= 440 1
+ 88 0
s 443
+ 173 0
s 445
= 446 116
add0 88
law 448
refl 444
law 450
subst 447 443 88 449 451
addS 88 0
law 453
subst 442 444 291 452 454
refl 438
law 456
subst 441 438 291 455 457
subst 437 438 421 439 458
refl 292
law 460
subst 436 291 421 459 461
subst 346 422 360 435 462
subst 346 360 361 420 463
subst 355 116 5 359 464
subst 346 143 17 354 465
mp 293 344 466
intro 467
mp 343 146 468
intro 469
gen 470
mp 119 339 471
intro 472
dne 473
mp 296 146 474
intro 475
= 88 89
= 1 5
refl 1
law 479
subst 478 1 0 146 480
= 1 443
+ 17 0
add0 17
law 484
refl 483
law 486
subst 482 483 17 485 487
subst 477 0 1 481 488
subst 199 25 5 146 489
mp 37 146 490
intro 491
dne 492
mp 296 146 493
intro 494
mp 115 476 495
intro 496
dne 497
mp 296 146 498
intro 499
gen 500
mp 97 146 501
intro 502
dne 503
intro 504
intro 505
gen 506
gen 507
mp 134 337 508
intro 509
= 116 0
imp 511 91
= 6 116
imp 513 91
all 514
imp 515 91
imp 512 516
imp 121 517
all 518
= 0 0
imp 520 91
= 0 116
imp 522 91
all 523
imp 524 91
imp 521 525
ind 121
refl 0
law 528
mp 520 146 529
intro 530
dne 531
intro 532
mp 526 527 533
= 116 116
spec 514 1 146
refl 116
law 537
mp 535 536 538
intro 539
intro 540
intro 541
gen 542
mp 519 534 543
mp 122 510 544
intro 545
nz 1
law 547
+ 5 116
= 549 401
+ 1 6
= 551 399
= 6 0
imp 552 553
+ 1 125
= 555 13
= 125 5
imp 556 557
all 558
spec 46 116 146
spec 559 0 560
spec 554 5 561
+ 17 6
= 563 1
+ 125 5
= 565 1
= 1 483
add0 5
law 568
refl 401
law 570
subst 567 401 5 569 571
subst 566 5 401 572 146
+ 51 13
= 1 565
+ 51 17
+ 576 5
= 577 1
+ 51 18
= 579 365
= 25 42
spec 15 5 146
spec 581 1 582
refl 429
law 584
subst 580 8 13 583 585
+ 576 1
+ 51 25
= 587 588
spec 431 5 432
spec 589 1 590
subst 578 429 574 586 591
= 565 13
= 125 1
spec 581 51 582
+ 17 51
= 1 596
= 596 1
s 483
= 599 116
refl 402
law 601
subst 600 401 5 569 602
addS 5 0
law 604
subst 598 402 6 603 605
refl 396
law 607
subst 597 396 6 606 608
subst 594 396 367 595 609
refl 7
law 611
subst 593 6 367 610 612
subst 566 428 574 592 613
subst 575 7 574 614 612
+ 5 365
+ 17 367
= 617 1
+ 17 365
= 619 588
+ 88 8
+ 5 89
= 621 622
all 623
spec 34 5 146
spec 624 51 625
spec 620 1 626
subst 618 429 574 586 627
= 563 25
refl 549
law 630
subst 629 116 365 415 631
subst 564 616 574 628 632
subst 564 574 7 615 633
subst 564 7 401 573 634
mp 550 562 635
mp 511 548 636
mp 91 146 637
intro 638
gen 639
mp 110 146 640
intro 641
dne 642
intro 643
gen 644
mp 113 546 645
intro 646
= 182 17
imp 648 91
all 649
imp 650 91
= 242 88
imp 652 91
all 653
imp 654 91
+ 173 8
= 656 17
spec 653 8 146
+ 241 18
= 659 1
subst 347 17 89 231 353
= 659 13
= 1 173
+ 241 17
= 1 664
refl 174
law 666
subst 665 174 88 146 667
refl 88
law 669
subst 663 88 174 668 670
+ 5 173
+ 1 672
+ 174 1
+ 664 5
= 1 675
= 675 1
+ 672 1
+ 17 241
+ 679 5
= 680 1
+ 5 373
spec 624 1 625
spec 32 173 683
+ 5 182
+ 241 5
+ 17 686
= 687 25
+ 1 241
= 242 689
spec 15 173 146
spec 690 1 691
refl 685
law 693
subst 688 182 373 692 694
+ 679 1
+ 17 242
= 696 697
+ 143 1
= 699 621
all 700
spec 23 5 146
spec 701 173 702
spec 698 1 703
subst 681 685 682 695 704
subst 681 682 673 684 705
= 675 13
spec 690 5 691
refl 674
law 709
subst 707 174 672 708 710
subst 677 678 673 706 711
subst 676 674 673 712 710
+ 173 13
+ 5 17
+ 241 715
= 716 1
+ 1 174
+ 5 664
= 719 8
refl 718
law 721
subst 720 174 672 708 722
v n6
+ 724 8
+ 724 1
+ 5 726
= 725 727
all 728
spec 34 173 146
spec 729 1 730
spec 385 5 731
subst 717 718 673 723 732
= 659 242
refl 656
law 735
subst 734 8 13 583 736
subst 660 714 673 733 737
subst 660 673 674 713 738
subst 662 174 88 671 739
subst 660 89 17 661 740
mp 657 658 741
intro 742
mp 655 146 743
intro 744
gen 745
mp 93 146 746
intro 747
dne 748
mp 651 146 749
intro 750
gen 751
mp 93 146 752
intro 753
dne 754
intro 755
intro 756
gen 757
gen 758
gen 759
mp 107 647 760
intro 761
* 69 116
* 5 116
* 17 764
= 763 765
imp 84 766
all 767
* 59 0
* 1 0
* 5 770
= 769 771
ind 84
* 69 0
= 774 1
= 0 1
* 5 0
* 17 0
= 778 70
= 1 777
mul0 1
law 781
refl 770
law 783
subst 780 770 0 782 784
refl 777
law 786
subst 779 0 770 785 787
= 1 778
mul0 5
law 790
subst 789 777 0 791 787
subst 776 777 771 788 792
mul0 59
law 794
subst 775 0 771 793 795
mp 772 773 796
* 88 17
* 798 6
= 799 1
+ 82 69
* 798 5
+ 802 798
= 803 1
+ 83 69
* 88 69
+ 806 798
= 807 1
+ 59 5
* 17 809
+ 69 17
* 88 811
* 88 1
= 812 813
* 17 6
= 1 815
mulS 5 1
law 817
refl 764
law 819
subst 816 764 809 818 820
refl 810
law 822
subst 814 809 764 821 823
= 1 812
+ 69 1
* 88 826
+ 806 813
= 827 828
* 173 8
* 173 5
* 173 1
+ 831 832
= 830 833
all 834
spec 74 17 146
spec 835 59 836
spec 829 5 837
subst 825 810 805 838 823
subst 808 810 765 824 839
+ 1 798
= 803 841
refl 801
law 843
subst 842 82 83 146 844
subst 804 805 765 840 845
mulS 69 1
law 847
subst 800 801 765 846 848
intro 849
gen 850
mp 768 797 851
gen 852
gen 853
mp 87 762 854
intro 855
* 158 5
= 857 1
* 1 18
* 5 158
= 860 1
* 1 17
+ 862 64
* 5 88
* 5 17
+ 864 865
= 866 1
+ 70 64
* 88 5
+ 869 865
+ 869 1
= 870 871
spec 66 1 146
spec 65 5 873
refl 868
law 875
subst 872 64 59 874 876
+ 1 865
= 866 878
spec 65 17 873
refl 863
law 881
subst 879 862 70 880 882
subst 867 868 77 877 883
* 5 89
+ 864 59
= 885 886
spec 74 1 146
spec 73 17 888
spec 887 5 889
subst 861 863 77 884 890
* 158 1
* 1 158
= 892 893
spec 66 18 146
spec 894 1 895
subst 858 859 77 891 896
gen 897
gen 898
gen 899
mp 81 856 900
intro 901
* 17 549
* 17 116
+ 69 904
= 903 905
imp 72 906
all 907
* 5 399
+ 59 777
= 909 910
ind 72
* 17 401
= 913 1
= 69 1
+ 59 0
+ 69 0
= 917 826
refl 916
law 919
subst 918 0 777 792 920
= 1 917
add0 59
law 923
subst 922 916 59 924 920
subst 915 916 910 921 925
= 913 70
refl 909
law 928
subst 927 399 1 405 929
subst 914 59 910 926 930
mp 911 912 931
* 88 563
= 933 1
* 17 9
s 18
* 88 936
= 937 1
+ 68 17
* 88 18
+ 940 88
= 941 1
+ 71 17
+ 798 869
+ 944 88
= 945 1
+ 70 17
+ 69 947
+ 869 88
+ 798 949
+ 798 1
= 950 951
* 88 6
= 1 953
mulS 17 1
law 955
refl 904
law 957
subst 954 904 947 956 958
refl 948
law 960
subst 952 947 904 959 961
+ 944 1
+ 798 871
= 963 964
* 173 88
+ 966 5
+ 967 1
+ 966 8
= 968 969
all 970
spec 23 69 146
spec 971 70 972
spec 965 17 973
subst 946 948 905 962 974
= 941 150
refl 939
law 977
subst 976 68 71 146 978
subst 942 943 905 975 979
mulS 17 8
law 981
subst 938 939 905 980 982
= 933 813
addS 5 1
law 985
refl 903
law 987
subst 984 549 9 986 988
subst 934 935 905 983 989
intro 990
gen 991
mp 908 932 992
gen 993
gen 994
mp 75 902 995
intro 996
* 116 5
= 764 998
imp 65 999
all 1000
= 770 48
ind 65
= 777 1
* 0 5
= 1 1005
spec 49 1 146
refl 48
law 1008
subst 1006 48 0 1007 1009
subst 1004 0 48 1010 782
mp 1002 1003 1011
= 815 1
= 811 1
+ 64 5
* 6 17
= 1 1016
spec 62 1 146
spec 61 5 1018
refl 998
law 1020
subst 1017 998 1015 1019 1021
= 811 42
refl 809
law 1024
subst 1023 59 64 146 1025
subst 1014 1015 998 1022 1026
subst 1013 809 998 1027 818
intro 1028
gen 1029
mp 1001 1012 1030
gen 1031
mp 67 997 1032
intro 1033
* 6 116
+ 764 116
= 1035 1036
imp 61 1037
all 1038
* 116 0
+ 770 0
= 1040 1041
ind 61
* 6 0
= 1044 1
+ 777 0
= 1 1046
add0 770
law 1048
refl 1041
law 1050
subst 1047 1041 770 1049 1051
subst 776 770 1041 1052 785
mul0 116
law 1054
subst 1045 0 1041 1053 1055
mp 1042 1043 1056
* 125 6
= 1058 1
+ 58 6
* 125 5
+ 1061 125
= 1062 1
+ 60 6
+ 69 5
+ 1065 125
= 1066 1
+ 60 5
s 1068
+ 1065 17
s 1070
= 1071 1
+ 809 1
s 1073
+ 811 5
s 1075
= 1076 1
+ 809 116
+ 811 6
= 1079 551
refl 1078
law 1081
subst 1080 809 764 821 1082
= 1 1079
addS 809 1
law 1085
subst 1084 1078 1074 1086 1082
subst 1077 1078 1036 1083 1087
= 1071 116
+ 1065 1
+ 826 5
= 1090 1091
+ 798 5
+ 1093 1
+ 951 5
= 1094 1095
all 1096
spec 29 59 146
spec 1097 1 1098
spec 1092 5 1099
refl 1069
law 1101
subst 1089 1068 1073 1100 1102
subst 1072 1074 1036 1088 1103
addS 60 5
law 1105
subst 1067 1069 1036 1104 1106
= 1062 555
refl 1060
law 1109
subst 1108 58 60 146 1110
subst 1063 1064 1036 1107 1111
mulS 6 1
law 1113
subst 1059 1060 1036 1112 1114
intro 1115
gen 1116
mp 1039 1057 1117
gen 1118
mp 63 1034 1119
intro 1120
* 51 116
= 1122 116
imp 56 1123
all 1124
* 51 0
= 1126 0
ind 56
mul0 51
law 1129
mp 1127 1128 1130
* 51 6
= 1132 1
+ 55 51
* 51 5
+ 1135 51
= 1136 1
+ 55 0
s 1138
+ 1135 0
s 1140
= 1141 1
s 55
s 1135
= 1144 116
refl 1143
law 1146
subst 1145 55 1 146 1147
= 1141 116
add0 55
law 1150
refl 1139
law 1152
subst 1149 1138 55 1151 1153
subst 1142 1143 116 1148 1154
addS 55 0
law 1156
subst 1137 1139 116 1155 1157
mulS 51 1
law 1159
subst 1133 1134 116 1158 1160
intro 1161
gen 1162
mp 1125 1131 1163
mp 57 1121 1164
intro 1165
* 5 51
= 1167 1
+ 770 1
+ 777 5
= 1170 1
spec 3 1 146
= 1170 13
refl 1169
law 1174
subst 1173 770 0 782 1175
subst 1171 2 1 1172 1176
mulS 1 0
law 1178
subst 1168 1169 1 1177 1179
gen 1180
mp 54 1166 1181
intro 1182
* 0 116
= 1184 0
imp 49 1185
all 1186
* 0 0
= 1188 0
ind 49
mul0 0
law 1191
mp 1189 1190 1192
* 0 6
= 1194 1
+ 48 0
+ 1005 0
= 1197 1
add0 48
law 1199
subst 1198 48 0 146 1200
mulS 0 1
law 1202
subst 1195 1196 0 1201 1203
intro 1204
gen 1205
mp 1187 1193 1206
mp 50 1183 1207
intro 1208
= 89 25
imp 1210 223
= 182 8
= 173 5
imp 1212 1213
all 1214
spec 40 17 146
spec 1215 5 1216
spec 1211 1 1217
+ 5 88
= 1219 1
spec 14 5 394
subst 1220 13 8 1221 146
= 89 150
spec 15 17 146
spec 1223 1 1224
subst 172 42 8 1222 1225
mp 36 1218 1226
intro 1227
gen 1228
gen 1229
gen 1230
mp 47 1209 1231
intro 1232
+ 17 116
= 1234 549
imp 1235 37
imp 38 1236
all 1237
= 401 399
imp 1239 123
ind 38
= 483 1
subst 1242 399 1 405 146
subst 319 401 1 1243 572
intro 1244
mp 1240 1241 1245
s 25
= 1247 9
inj 25 8
law 1249
s 143
= 1251 1
+ 88 6
= 1253 1
subst 1254 549 9 986 146
= 1 1253
addS 17 1
law 1257
refl 1234
law 1259
subst 1256 1234 1247 1258 1260
subst 1252 1234 9 1255 1261
mp 1248 1250 1262
mp 36 146 1263
intro 1264
intro 1265
gen 1266
mp 1238 1246 1267
gen 1268
gen 1269
mp 41 1233 1270
intro 1271
+ 88 18
= 1273 1
+ 158 5
= 1275 1
+ 715 1
+ 17 88
+ 1278 1
+ 17 89
= 1279 1280
spec 701 17 702
spec 1281 1 1282
= 1275 13
spec 1223 5 1224
refl 19
law 1286
subst 1284 18 715 1285 1287
subst 1276 1277 31 1283 1288
= 1 1275
+ 158 1
+ 88 25
= 1291 1292
= 674 656
all 1294
spec 23 17 146
spec 1295 5 1296
spec 1293 1 1297
subst 1290 19 20 1298 1287
subst 1274 19 31 1289 1299
gen 1300
gen 1301
gen 1302
mp 35 1272 1303
intro 1304
+ 17 13
+ 143 17
= 1 1307
spec 1295 1 1296
spec 700 5 1309
refl 26
law 1311
subst 1308 26 1306 1310 1312
= 1273 89
refl 20
law 1315
subst 1314 8 13 583 1316
subst 1274 1306 26 1313 1317
subst 1276 20 26 1318 1298
gen 1319
gen 1320
gen 1321
mp 30 1305 1322
intro 1323
+ 18 116
+ 17 549
= 1325 1326
imp 21 1327
all 1328
+ 8 0
+ 5 399
= 1330 1331
ind 21
+ 18 0
= 1334 1
= 1 401
refl 399
law 1337
subst 1336 399 1 405 1338
refl 8
law 1340
subst 149 1 399 1339 1341
add0 8
law 1343
subst 1335 8 1331 1342 1344
mp 1332 1333 1345
+ 158 6
= 1347 1
s 19
s 1275
= 1350 1
s 20
s 1273
= 1353 1
+ 17 9
+ 88 936
= 1356 89
= 1 563
subst 1358 549 9 986 631
refl 1355
law 1360
subst 1357 9 549 1359 1361
= 1 1356
addS 17 8
law 1364
subst 1363 1355 1352 1365 1361
subst 1354 1355 1326 1362 1366
= 1350 116
refl 1349
law 1369
subst 1368 19 20 146 1370
subst 1351 1352 1326 1367 1371
addS 18 1
law 1373
subst 1348 1349 1326 1372 1374
intro 1375
gen 1376
mp 1329 1346 1377
gen 1378
gen 1379
mp 24 1324 1380
intro 1381
+ 116 5
= 549 1383
imp 14 1384
all 1385
= 399 2
ind 14
= 401 1
+ 0 5
= 1 1390
refl 2
law 1392
subst 1391 2 1 1172 1393
subst 1389 1 2 1394 405
mp 1387 1388 1395
= 936 1
s 13
+ 6 17
= 1 1399
spec 11 1 146
spec 10 5 1401
refl 1383
law 1403
subst 1400 1383 1398 1402 1404
= 936 116
refl 9
law 1407
subst 1406 8 13 146 1408
subst 1397 1398 1383 1405 1409
subst 564 9 1383 1410 986
intro 1411
gen 1412
mp 1386 1396 1413
gen 1414
mp 16 1382 1415
intro 1416
+ 6 116
s 549
= 1418 1419
imp 10 1420
all 1421
+ 116 0
= 1423 400
ind 10
+ 6 0
= 1426 1
subst 513 1 399 1339 538
add0 116
law 1429
subst 1427 116 400 1428 1430
mp 1424 1425 1431
+ 125 6
= 1433 1
s 7
s 565
= 1436 1
s 9
s 936
= 1439 116
refl 1438
law 1441
subst 1440 9 549 1359 1442
= 1436 116
refl 1435
law 1445
subst 1444 7 9 146 1446
subst 1437 1438 1419 1443 1447
addS 6 1
law 1449
subst 1434 1435 1419 1448 1450
intro 1451
gen 1452
mp 1422 1432 1453
gen 1454
mp 12 1417 1455
intro 1456
+ 0 116
= 1458 116
imp 3 1459
all 1460
+ 0 0
= 1462 0
ind 3
add0 0
law 1465
mp 1463 1464 1466
+ 0 6
= 1468 1
s 2
s 1390
= 1471 116
refl 1470
law 1473
subst 1472 2 1 146 1474
addS 0 1
law 1476
subst 1469 1470 116 1475 1477
intro 1478
gen 1479
mp 1461 1467 1480
mp 4 1457 1481"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (((((n0 + n3) = n1) → False) → ((n1 + n3) = n0)) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (((((n0 + n3) = n1) → False) → ((n1 + n3) = n0)) → (n2 = n3))))))) :=
  exportedNegative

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
