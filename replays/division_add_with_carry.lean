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
  peanis_table% "v n5
z
= 0 1
v n4
v n7
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n6
= 9 10
bot
imp 11 12
all 13
imp 14 12
s 0
+ 16 8
= 17 10
imp 18 12
all 19
imp 20 12
* 10 8
+ 22 0
v n8
= 23 24
imp 25 12
all 26
imp 27 12
imp 28 12
imp 21 29
imp 30 12
imp 15 31
imp 32 12
imp 6 33
imp 34 12
v n3
= 36 10
imp 2 37
s 3
+ 39 8
= 40 10
imp 41 12
all 42
imp 43 12
+ 22 3
= 45 4
imp 46 12
all 47
imp 48 12
imp 49 12
imp 44 50
imp 51 12
imp 15 52
imp 53 12
imp 38 54
imp 55 12
v n2
= 57 1
imp 2 58
v n1
s 60
+ 61 8
= 62 4
imp 63 12
all 64
imp 65 12
* 10 36
+ 67 8
= 68 24
imp 69 12
imp 66 70
imp 71 12
imp 72 12
all 73
imp 74 12
imp 15 75
imp 76 12
imp 59 77
imp 78 12
= 60 1
imp 2 80
* 10 57
+ 82 8
= 83 4
imp 84 12
imp 66 85
imp 86 12
imp 87 12
all 88
imp 89 12
imp 15 90
imp 91 12
imp 81 92
imp 93 12
+ 0 8
+ 3 36
= 95 96
= 62 10
imp 98 12
all 99
imp 100 12
+ 57 60
+ 102 7
* 0 103
+ 104 8
+ 4 10
= 105 106
imp 107 12
imp 101 108
imp 109 12
imp 97 110
imp 15 111
imp 94 112
imp 79 113
imp 56 114
imp 35 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
+ 126 1
= 150 18
imp 151 80
all 152
imp 153 80
imp 154 108
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 80
all 162
imp 163 80
imp 99 164
all 165
all 166
= 7 5
imp 168 80
all 169
imp 170 80
imp 171 80
all 172
= 160 5
imp 174 80
all 175
imp 176 80
imp 95 80
imp 177 178
all 179
all 180
= 1 0
imp 182 80
s 1
= 5 184
imp 185 80
all 186
imp 187 80
imp 183 188
all 189
imp 99 80
= 8 17
imp 192 80
all 193
imp 194 80
imp 191 195
all 196
all 197
imp 178 177
imp 99 199
all 200
all 201
imp 195 95
imp 99 203
all 204
all 205
s 126
+ 207 1
= 208 18
imp 209 80
all 210
imp 211 80
s 103
+ 213 1
= 214 17
imp 215 80
all 216
imp 217 80
imp 212 218
all 219
all 220
all 221
s 118
+ 223 1
= 224 103
imp 225 80
all 226
imp 227 80
s 124
+ 229 1
= 230 126
imp 231 80
all 232
imp 233 80
imp 99 234
imp 228 235
all 236
all 237
all 238
all 239
+ 51 1
= 241 5
imp 242 80
all 243
imp 244 80
imp 245 188
all 246
= 7 17
imp 248 80
all 249
imp 250 80
imp 191 251
all 252
all 253
v n5
s 255
= 224 256
imp 257 80
all 258
imp 259 80
* 223 5
+ 261 103
= 262 255
* 223 1
+ 264 17
= 265 255
imp 266 195
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
= 214 255
imp 276 80
all 277
imp 278 80
* 118 103
+ 280 17
= 281 255
imp 282 80
imp 279 283
imp 284 80
= 7 255
imp 286 80
all 287
imp 288 80
* 118 5
+ 290 1
= 291 255
imp 292 80
imp 289 293
imp 294 80
= 103 5
= 17 1
imp 297 80
imp 296 298
imp 299 80
imp 295 300
imp 285 301
all 302
all 303
all 304
all 305
all 306
all 307
= 241 103
imp 309 80
all 310
imp 311 80
= 17 0
= 5 0
imp 313 314
= 7 118
imp 316 80
all 317
imp 318 80
* 103 17
+ 320 1
= 321 118
imp 322 80
imp 319 323
imp 324 80
imp 325 80
all 326
imp 327 80
imp 312 328
imp 329 80
imp 315 330
imp 331 80
= 1 103
imp 313 333
= 7 103
imp 335 80
all 336
imp 337 80
* 103 1
+ 339 5
= 340 118
imp 341 80
all 342
imp 343 80
imp 344 80
imp 338 345
imp 346 80
imp 312 347
imp 348 80
imp 334 349
imp 350 80
+ 66 1
= 352 103
imp 353 80
imp 338 354
imp 355 80
imp 351 356
imp 332 357
imp 312 358
all 359
all 360
all 361
all 362
imp 351 353
imp 332 364
all 365
all 366
all 367
all 368
+ 18 51
* 255 370
+ 371 1
v n7
v n6
+ 373 374
= 372 375
= 7 374
imp 377 80
all 378
imp 379 80
hyp
+ 5 374
s 382
+ 383 1
+ 374 374
= 384 385
imp 386 80
all 387
imp 388 80
s 18
+ 390 1
+ 373 5
= 391 392
imp 393 80
all 394
imp 395 80
= 160 373
imp 397 80
all 398
imp 399 80
imp 396 400
spec 221 1 381
spec 220 255 402
spec 401 255 403
+ 373 373
= 7 405
imp 406 80
all 407
imp 408 80
+ 118 103
+ 1 255
+ 255 118
= 412 1
+ 255 1
+ 374 1
+ 1 374
= 415 416
spec 15 255 381
spec 417 1 418
+ 374 5
= 1 420
refl 414
law 422
subst 421 414 410 381 423
subst 413 414 411 419 424
= 119 374
imp 426 80
all 427
imp 428 80
+ 256 1
= 430 374
imp 431 80
all 432
imp 433 80
s 374
+ 435 1
= 436 373
imp 437 80
all 438
imp 439 80
= 414 5
imp 441 80
all 442
imp 443 80
+ 374 255
s 445
+ 446 1
= 447 392
imp 448 80
all 449
imp 450 80
imp 444 451
imp 440 452
s 373
+ 454 1
v n8
= 455 456
imp 457 80
all 458
imp 459 80
+ 373 17
s 461
+ 462 1
+ 456 5
= 463 464
imp 465 80
all 466
imp 467 80
imp 99 468
imp 460 469
all 470
s 456
+ 472 1
= 473 103
imp 474 80
all 475
imp 476 80
+ 456 17
s 478
+ 479 1
= 480 126
imp 481 80
all 482
imp 483 80
imp 99 484
imp 477 485
all 486
all 487
spec 239 118 381
spec 488 255 489
spec 471 103 490
spec 453 255 491
* 374 1
+ 493 255
= 494 456
imp 495 80
all 496
imp 497 80
imp 498 80
imp 434 499
= 241 374
imp 501 80
all 502
imp 503 80
= 255 0
= 118 373
imp 505 506
imp 500 80
imp 504 508
imp 509 80
imp 507 510
mp 509 381 381
intro 512
intro 513
mp 511 381 514
intro 515
dne 516
mp 504 517 381
mp 434 381 381
intro 519
intro 520
mp 500 518 521
intro 522
dne 523
mp 434 492 524
= 224 374
imp 526 80
all 527
imp 528 80
= 119 223
imp 530 80
all 531
imp 532 80
= 414 256
imp 534 80
all 535
imp 536 80
= 430 5
imp 538 80
all 539
imp 540 80
imp 541 444
imp 537 542
= 415 17
imp 544 80
all 545
imp 546 80
= 415 5
imp 548 80
all 549
imp 550 80
imp 99 551
imp 547 552
all 553
spec 116 103 381
spec 554 213 555
spec 543 255 556
spec 93 103 381
mp 533 557 558
+ 493 118
= 560 373
imp 561 80
all 562
imp 563 80
imp 564 80
imp 529 565
= 103 374
imp 505 567
imp 566 80
imp 504 569
imp 570 80
imp 568 571
mp 570 381 381
intro 573
intro 574
mp 572 381 575
intro 576
dne 577
mp 504 578 381
mp 529 381 381
intro 580
intro 581
mp 566 579 582
intro 583
dne 584
mp 529 559 585
mp 429 525 586
subst 409 410 411 425 587
mp 389 404 588
mp 380 381 589
+ 103 17
+ 591 51
* 374 592
+ 593 5
= 594 1
* 255 18
+ 596 414
* 374 591
+ 598 420
= 599 1
+ 596 410
+ 598 412
= 602 1
* 255 17
+ 604 118
* 255 5
+ 606 103
+ 605 607
* 374 103
+ 609 255
* 374 17
+ 611 118
+ 610 612
= 613 1
+ 373 607
+ 456 612
+ 456 1
= 616 617
imp 572 80
imp 505 314
= 7 373
imp 621 80
all 622
imp 623 80
+ 611 1
= 625 373
imp 626 80
imp 624 627
imp 628 80
imp 629 80
all 630
imp 631 80
imp 504 632
imp 633 80
imp 620 634
imp 635 80
= 374 0
imp 637 313
= 241 373
imp 639 80
all 640
imp 641 80
= 7 456
imp 643 80
all 644
imp 645 80
* 373 103
+ 647 1
= 648 456
imp 649 80
imp 646 650
imp 651 80
imp 652 80
all 653
imp 654 80
imp 642 655
imp 656 80
imp 638 657
imp 658 80
= 1 373
imp 637 660
* 373 1
+ 662 5
= 663 456
imp 664 80
all 665
imp 666 80
imp 667 80
imp 624 668
imp 669 80
imp 642 670
imp 671 80
imp 661 672
imp 673 80
imp 674 626
imp 659 675
= 373 0
imp 677 314
= 241 456
imp 679 80
all 680
imp 681 80
v n9
= 7 683
imp 684 80
all 685
imp 686 80
* 456 17
+ 688 1
= 689 683
imp 690 80
imp 687 691
imp 692 80
imp 693 80
all 694
imp 695 80
imp 682 696
imp 697 80
imp 678 698
imp 699 80
= 1 456
imp 677 701
* 456 1
+ 703 5
= 704 683
imp 705 80
all 706
imp 707 80
imp 708 80
imp 646 709
imp 710 80
imp 682 711
imp 712 80
imp 702 713
imp 714 80
* 373 5
+ 716 1
= 717 456
imp 715 718
imp 700 719
all 720
v n10
= 321 722
imp 723 80
imp 319 724
imp 725 80
imp 726 80
all 727
imp 728 80
imp 312 729
imp 730 80
imp 315 731
imp 732 80
= 1 683
imp 313 734
= 340 722
imp 736 80
all 737
imp 738 80
imp 739 80
imp 338 740
imp 741 80
imp 312 742
imp 743 80
imp 735 744
imp 745 80
= 352 683
imp 746 747
imp 733 748
all 749
all 750
spec 368 374 381
spec 751 255 752
spec 721 5 753
spec 676 103 754
mp 636 755 381
mp 619 756 381
refl 615
law 758
subst 618 607 374 757 759
+ 1 612
= 613 761
imp 511 80
imp 505 313
+ 609 1
= 765 456
imp 766 80
imp 624 767
imp 768 80
imp 769 80
all 770
imp 771 80
imp 504 772
imp 773 80
imp 764 774
imp 775 80
= 103 0
imp 637 777
* 373 118
+ 779 1
= 780 683
imp 781 80
imp 646 782
imp 783 80
imp 784 80
all 785
imp 786 80
imp 642 787
imp 788 80
imp 778 789
imp 790 80
imp 637 701
= 663 683
imp 793 80
all 794
imp 795 80
imp 796 80
imp 624 797
imp 798 80
imp 642 799
imp 800 80
imp 792 801
imp 802 80
imp 803 766
imp 791 804
= 689 722
imp 806 80
imp 687 807
imp 808 80
imp 809 80
all 810
imp 811 80
imp 682 812
imp 813 80
imp 678 814
imp 815 80
imp 677 734
= 704 722
imp 818 80
all 819
imp 820 80
imp 821 80
imp 646 822
imp 823 80
imp 682 824
imp 825 80
imp 817 826
imp 827 80
= 717 683
imp 828 829
imp 816 830
all 831
v n11
= 321 833
imp 834 80
imp 319 835
imp 836 80
imp 837 80
all 838
imp 839 80
imp 312 840
imp 841 80
imp 315 842
imp 843 80
= 1 722
imp 313 845
= 340 833
imp 847 80
all 848
imp 849 80
imp 850 80
imp 338 851
imp 852 80
imp 312 853
imp 854 80
imp 846 855
imp 856 80
= 352 722
imp 857 858
imp 844 859
all 860
all 861
spec 368 373 381
spec 862 255 863
spec 832 17 864
spec 805 118 865
mp 776 866 381
mp 763 867 381
refl 608
law 869
subst 762 605 373 868 870
subst 614 615 375 760 871
* 5 255
* 17 255
+ 103 118
+ 874 875
+ 873 876
= 1 613
+ 874 118
+ 873 103
+ 879 880
* 103 374
+ 882 255
* 17 374
+ 884 118
+ 883 885
= 886 1
+ 873 875
+ 874 888
+ 884 1
+ 882 890
+ 882 1
+ 884 892
= 891 893
* 118 373
+ 895 8
+ 895 1
+ 5 897
= 896 898
all 899
spec 34 874 381
spec 900 873 901
spec 894 875 902
+ 118 880
+ 874 904
+ 255 885
+ 882 906
= 907 892
= 906 1
+ 873 410
+ 884 412
= 911 890
= 414 411
spec 15 118 381
spec 913 103 914
refl 910
law 916
subst 912 410 875 915 917
+ 255 890
+ 884 414
= 919 920
+ 374 8
+ 5 415
= 922 923
all 924
spec 34 118 381
spec 925 873 926
spec 921 103 927
subst 909 910 888 918 928
refl 905
law 930
subst 908 904 888 929 931
+ 883 1
+ 882 414
= 933 934
+ 895 5
+ 936 1
= 937 896
all 938
spec 23 874 381
spec 939 118 940
spec 935 880 941
subst 887 905 889 932 942
subst 887 889 877 903 943
+ 879 607
+ 883 612
= 946 933
+ 1 118
= 612 948
* 1 374
= 493 950
spec 63 255 381
spec 951 5 952
refl 607
law 954
subst 949 606 873 953 955
refl 945
law 957
subst 947 607 880 956 958
= 610 411
spec 951 17 952
refl 605
law 962
subst 960 604 874 961 963
subst 762 605 879 964 870
subst 614 945 881 959 965
subst 614 881 877 944 966
subst 878 608 877 967 870
+ 873 874
+ 969 875
+ 884 882
+ 971 1
= 972 893
* 103 373
+ 974 5
+ 975 1
+ 974 8
= 976 977
all 978
spec 23 873 381
spec 979 874 980
spec 973 875 981
+ 969 410
+ 971 412
= 984 972
refl 983
law 986
subst 985 410 875 915 987
+ 1 412
= 602 989
= 598 1
+ 5 17
* 255 992
+ 17 103
* 374 994
= 995 1
+ 606 604
+ 611 609
= 998 1
+ 873 604
+ 884 609
= 1001 890
refl 1000
law 1003
subst 1002 604 874 961 1004
+ 1 609
= 998 1006
refl 997
law 1008
subst 1007 606 873 953 1009
subst 999 1000 969 1005 1010
* 374 25
+ 611 493
= 1012 1013
* 373 8
+ 716 662
= 1015 1016
all 1017
spec 71 255 381
spec 1018 5 1019
spec 1014 17 1020
subst 996 997 969 1011 1021
= 598 493
+ 1 103
= 104 1024
spec 15 17 381
spec 1025 5 1026
refl 596
law 1028
subst 1023 18 992 1027 1029
subst 991 993 969 1022 1030
refl 601
law 1032
subst 990 596 969 1031 1033
subst 603 983 970 988 1034
subst 603 970 877 982 1035
subst 603 877 608 968 1036
subst 603 608 375 872 1037
+ 598 1
= 599 1039
refl 597
law 1041
subst 1040 414 410 381 1042
subst 600 601 375 1038 1043
+ 874 255
+ 873 1045
+ 1 1046
= 1 599
+ 969 411
+ 971 382
= 1050 1
+ 1 1045
+ 873 1052
+ 884 8
+ 5 890
= 1054 1055
+ 974 1
+ 5 1057
= 977 1058
all 1059
spec 34 873 381
spec 1060 1 1061
spec 1056 1045 1062
+ 874 411
+ 873 1064
+ 882 382
+ 884 1066
= 1067 890
+ 882 8
+ 5 892
= 1069 1070
spec 900 1 901
spec 1071 255 1072
refl 1065
law 1074
subst 1068 1064 1052 1073 1075
spec 973 411 981
subst 1051 1065 1053 1076 1077
subst 1051 1053 1047 1063 1078
+ 969 414
+ 971 420
= 1081 972
refl 1080
law 1083
subst 1082 414 411 419 1084
+ 1 420
= 599 1086
subst 1087 596 969 1031 1042
subst 600 1080 1049 1085 1088
subst 600 1049 1047 1079 1089
subst 1048 597 1047 1090 1042
+ 1046 1
+ 882 374
+ 884 1093
+ 1094 5
= 1095 1
+ 1045 1
+ 873 1097
+ 1093 5
+ 884 1099
= 1100 890
= 1099 1
+ 874 414
+ 882 420
= 1104 892
refl 1103
law 1106
subst 1105 414 411 419 1107
+ 1093 1
+ 882 415
= 1109 1110
spec 939 255 940
spec 1111 1 1112
subst 1102 1103 1064 1108 1113
subst 1102 1064 1052 1073 1114
refl 1098
law 1116
subst 1101 1097 1052 1115 1117
+ 1094 1
+ 884 1109
= 1119 1120
spec 979 1045 980
spec 1121 1 1122
subst 1096 1098 1053 1118 1123
subst 1096 1053 1047 1063 1124
= 594 13
= 593 1
+ 51 992
* 255 1128
+ 51 994
* 374 1130
= 1131 1
+ 255 969
+ 374 971
= 1134 1
+ 255 874
+ 873 1136
+ 374 882
+ 884 1138
= 1139 890
spec 417 874 418
refl 1137
law 1142
subst 1140 1136 1045 1141 1143
+ 374 890
+ 884 415
= 1145 1146
+ 373 8
+ 373 1
+ 5 1149
= 1148 1150
all 1151
spec 34 255 381
spec 1152 873 1153
spec 1147 874 1154
subst 1135 1137 1046 1144 1155
* 255 51
+ 1157 993
* 374 51
+ 1159 995
= 1160 1
+ 255 993
+ 374 995
= 1163 415
refl 1162
law 1165
subst 1164 993 969 1022 1166
+ 1 995
= 1160 1168
spec 53 255 381
refl 1158
law 1171
subst 1169 1157 255 1170 1172
subst 1161 1162 1133 1167 1173
* 374 241
+ 1159 493
= 1175 1176
spec 1018 51 1019
spec 1177 992 1178
subst 1132 1158 1133 1174 1179
subst 1132 1133 1046 1156 1180
= 593 493
= 592 1
+ 992 51
+ 994 51
= 1185 1
+ 51 17
+ 5 1187
+ 17 241
+ 51 25
= 1189 1190
+ 103 8
+ 5 104
= 1192 1193
all 1194
spec 34 5 381
spec 1195 51 1196
spec 1191 17 1197
+ 17 51
+ 5 1199
+ 103 51
+ 17 1201
= 1202 25
spec 1025 51 1026
refl 1200
law 1205
subst 1203 1199 1187 1204 1206
+ 994 1
+ 17 104
= 1208 1209
= 150 1192
all 1211
spec 23 5 381
spec 1212 17 1213
spec 1210 51 1214
subst 1186 1200 1188 1207 1215
subst 1186 1188 1128 1198 1216
+ 1 51
= 592 1218
refl 370
law 1220
subst 1219 18 992 1027 1221
subst 1183 1184 1128 1217 1222
refl 371
law 1224
subst 1182 370 1128 1223 1225
subst 1127 1129 1046 1181 1226
refl 372
law 1228
subst 1126 371 1046 1227 1229
subst 595 1092 1047 1125 1230
subst 595 1047 597 1091 1231
subst 595 597 375 1044 1232
mp 376 590 1233
intro 1234
intro 1235
intro 1236
intro 1237
intro 1238
intro 1239
intro 1240
gen 1241
gen 1242
gen 1243
gen 1244
gen 1245
gen 1246
gen 1247
gen 1248
intro 1249
imp 313 80
= 241 118
imp 1252 80
all 1253
imp 1254 80
imp 777 313
+ 280 1
= 1257 255
imp 1258 80
imp 289 1259
imp 1260 80
imp 1261 80
all 1262
imp 1263 80
imp 1255 1264
imp 1265 80
imp 1256 1266
imp 1267 80
= 1 118
imp 777 1269
* 118 1
+ 1271 5
= 1272 255
imp 1273 80
all 1274
imp 1275 80
imp 1276 80
imp 319 1277
imp 1278 80
imp 1255 1279
imp 1280 80
imp 1270 1281
imp 1282 80
imp 1283 325
imp 1268 1284
imp 1255 1285
= 241 255
imp 1287 80
all 1288
imp 1289 80
= 118 0
imp 1291 314
+ 604 1
= 1293 374
imp 1294 80
imp 380 1295
imp 1296 80
imp 1297 80
all 1298
imp 1299 80
imp 1290 1300
imp 1301 80
imp 1292 1302
imp 1303 80
= 1 255
imp 1291 1305
* 255 1
+ 1307 5
= 1308 374
imp 1309 80
all 1310
imp 1311 80
imp 1312 80
imp 289 1313
imp 1314 80
imp 1290 1315
imp 1316 80
imp 1306 1317
imp 1318 80
imp 1319 295
imp 1304 1320
imp 1290 1321
all 1322
= 321 373
imp 1324 80
imp 319 1325
imp 1326 80
imp 1327 80
all 1328
imp 1329 80
imp 312 1330
imp 1331 80
imp 315 1332
imp 1333 80
= 1 374
imp 313 1335
= 340 373
imp 1337 80
all 1338
imp 1339 80
imp 1340 80
imp 338 1341
imp 1342 80
imp 312 1343
imp 1344 80
imp 1336 1345
imp 1346 80
= 352 374
imp 1348 80
imp 338 1349
imp 1350 80
imp 1347 1351
imp 1334 1352
imp 312 1353
all 1354
all 1355
spec 362 103 381
spec 1356 17 1357
spec 1323 5 1358
spec 1286 1 1359
= 0 17
imp 1361 80
= 2 103
imp 1363 80
all 1364
imp 1365 80
= 0 1
imp 1367 80
imp 1368 245
imp 88 1369
spec 201 0 381
spec 1370 17 1371
spec 88 17 381
mp 1366 1372 1373
refl 0
law 1375
subst 182 0 17 381 1376
mp 313 381 1377
intro 1378
mp 1362 1374 1379
mp 312 1360 1380
mp 332 1381 381
mp 351 1382 381
mp 353 381 381
intro 1384
intro 1385
mp 355 1383 1386
intro 1387
dne 1388
mp 353 381 1389
intro 1390
+ 320 5
= 1392 1
mp 334 381 381
intro 1394
intro 1395
mp 350 381 1396
intro 1397
dne 1398
mp 313 1399 381
spec 3 1 381
= 1392 13
= 320 1
* 0 5
spec 49 5 381
* 1 17
= 320 1406
refl 66
law 1408
subst 1407 17 0 381 1409
subst 1403 1404 0 1405 1410
refl 352
law 1412
subst 1402 66 0 1411 1413
subst 1393 2 1 1401 1414
subst 1393 1 103 1400 1415
mp 353 381 1416
intro 1417
mp 1251 1391 1418
intro 1419
dne 1420
intro 1421
intro 1422
gen 1423
gen 1424
gen 1425
gen 1426
mp 369 1250 1427
intro 1428
mp 329 381 381
intro 1430
intro 1431
mp 331 381 1432
intro 1433
dne 1434
mp 312 1435 381
= 160 118
imp 1437 80
all 1438
imp 1439 80
= 1392 118
imp 1441 80
imp 1440 1442
imp 1443 80
+ 1271 17
= 1445 255
imp 1446 80
all 1447
imp 1448 80
imp 1449 80
imp 1440 1450
imp 1451 80
imp 279 1447
imp 1453 80
* 255 118
+ 1455 1
= 1456 374
imp 1457 80
imp 380 1458
imp 1459 80
= 103 1
= 5 17
imp 1462 80
imp 1461 1463
= 160 255
imp 1465 80
all 1466
imp 1467 80
+ 280 5
= 1469 255
imp 1470 80
imp 1468 1471
imp 1472 80
= 214 374
imp 1474 80
all 1475
imp 1476 80
+ 1455 17
= 1478 374
imp 1479 80
imp 1477 1480
imp 1481 80
+ 606 1
= 1483 374
imp 1484 80
imp 380 1485
imp 1486 80
= 118 5
imp 1488 298
imp 1489 80
imp 1487 1490
imp 1482 1491
= 224 373
imp 1493 80
all 1494
imp 1495 80
* 374 255
+ 1497 103
= 1498 373
imp 1499 80
imp 1496 1500
imp 1501 80
* 374 5
+ 1503 1
= 1504 373
imp 1505 80
imp 624 1506
imp 1507 80
= 255 5
imp 1461 80
imp 1509 1510
imp 1511 80
imp 1508 1512
imp 1502 1513
all 1514
= 214 456
imp 1516 80
all 1517
imp 1518 80
* 373 374
+ 1520 17
= 1521 456
imp 1522 80
imp 1519 1523
imp 1524 80
imp 718 80
imp 646 1526
imp 1527 80
= 374 5
imp 1529 298
imp 1530 80
imp 1528 1531
imp 1525 1532
all 1533
all 1534
= 214 683
imp 1536 80
all 1537
imp 1538 80
* 456 103
+ 1540 17
= 1541 683
imp 1542 80
imp 1539 1543
imp 1544 80
* 456 5
+ 1546 1
= 1547 683
imp 1548 80
imp 687 1549
imp 1550 80
imp 1551 300
imp 1545 1552
all 1553
all 1554
all 1555
= 281 722
imp 1557 80
imp 279 1558
imp 1559 80
= 291 722
imp 1561 80
imp 289 1562
imp 1563 80
imp 1564 300
imp 1560 1565
all 1566
all 1567
all 1568
all 1569
spec 307 255 381
spec 1570 118 1571
spec 1556 103 1572
spec 1535 5 1573
spec 1515 1 1574
spec 1492 17 1575
mp 1473 1576 381
mp 1454 1577 381
mp 1462 381 381
intro 1579
intro 1580
mp 1464 1578 1581
intro 1582
dne 1583
subst 1460 5 17 1584 381
intro 1585
mp 279 381 381
mp 1446 1587 381
intro 1588
mp 1454 1586 1589
mp 285 381 1590
intro 1591
gen 1592
mp 1448 381 1593
intro 1594
dne 1595
intro 1596
mp 1449 381 381
intro 1598
intro 1599
mp 1451 381 1600
intro 1601
dne 1602
mp 1449 1597 1603
intro 1604
mp 1440 381 381
intro 1606
intro 1607
mp 1451 381 1608
intro 1609
dne 1610
mp 1440 1605 1611
intro 1612
= 5 118
imp 777 1614
imp 1255 1452
imp 1616 80
imp 1615 1617
mp 1616 381 381
intro 1619
intro 1620
mp 1618 381 1621
intro 1622
dne 1623
mp 1255 1624 381
mp 1452 1613 1625
intro 1626
mp 322 381 381
intro 1628
intro 1629
mp 324 381 1630
intro 1631
dne 1632
mp 322 1627 1633
intro 1634
mp 319 381 381
intro 1636
intro 1637
mp 324 381 1638
intro 1639
dne 1640
mp 319 1635 1641
intro 1642
mp 325 1643 381
mp 1444 381 1644
intro 1645
gen 1646
mp 327 1436 1647
intro 1648
dne 1649
intro 1650
intro 1651
intro 1652
gen 1653
gen 1654
gen 1655
gen 1656
mp 363 1429 1657
intro 1658
= 255 184
imp 1660 80
all 1661
spec 246 118 381
= 241 213
imp 1664 80
all 1665
imp 1666 80
= 241 223
imp 1668 80
all 1669
imp 1670 80
= 224 5
imp 1672 80
all 1673
imp 1674 80
imp 1675 245
imp 1671 1676
= 241 17
imp 1678 80
all 1679
imp 1680 80
imp 99 245
imp 1681 1682
all 1683
spec 116 51 381
spec 1684 159 1685
spec 1677 118 1686
= 241 6
imp 1688 80
all 1689
imp 1690 80
imp 88 1691
spec 166 0 381
spec 1692 17 1693
mp 1366 1694 1373
mp 1667 1687 1695
intro 1587
intro 1697
mp 284 381 1698
intro 1699
dne 1700
mp 279 1696 1701
mp 1290 1663 1702
= 118 17
imp 296 80
imp 1704 1705
imp 1706 80
= 224 6
imp 1708 80
all 1709
imp 1710 80
* 184 118
+ 1712 103
= 1713 374
imp 1714 80
imp 1711 1715
imp 1716 80
* 184 17
+ 1718 5
= 1719 374
imp 1720 80
imp 164 1721
imp 1722 80
= 104 255
imp 1724 80
all 1725
imp 1726 80
= 414 103
imp 1728 80
all 1729
imp 1730 80
= 8 374
imp 1732 80
all 1733
imp 1734 80
= 255 1
imp 1735 1736
imp 551 1737
spec 205 118 381
spec 1738 17 1739
= 214 159
imp 1741 80
all 1742
imp 1743 80
* 6 103
+ 1745 17
= 1746 373
+ 55 118
= 1748 373
= 8 118
imp 1750 80
all 1751
imp 1752 80
imp 1749 1753
imp 1747 1754
imp 1744 1755
= 224 213
imp 1757 80
all 1758
imp 1759 80
* 159 5
+ 1761 103
= 1762 456
* 159 1
+ 1764 255
= 1765 456
imp 1766 195
imp 1763 1767
imp 1760 1768
all 1769
= 430 223
imp 1771 80
all 1772
imp 1773 80
* 213 5
+ 1775 118
= 1776 683
* 213 1
+ 1778 17
= 1779 683
imp 1780 195
imp 1777 1781
imp 1774 1782
all 1783
all 1784
= 262 722
= 265 722
imp 1787 195
imp 1786 1788
imp 260 1789
all 1790
all 1791
all 1792
= 262 833
= 265 833
imp 1795 195
imp 1794 1796
imp 260 1797
all 1798
all 1799
all 1800
all 1801
spec 274 374 381
spec 1802 1 1803
spec 1793 5 1804
spec 1785 103 1805
spec 1770 17 1806
spec 1756 118 1807
mp 164 1808 381
mp 1720 1809 381
mp 1714 1810 381
mp 1731 1740 1811
= 430 159
imp 1813 80
all 1814
imp 1815 80
* 6 255
+ 1817 118
= 1818 373
+ 55 17
= 1820 373
imp 1821 1735
imp 1819 1822
imp 1816 1823
= 436 213
imp 1825 80
all 1826
imp 1827 80
+ 1761 255
= 1829 456
+ 1764 103
= 1831 456
imp 1832 195
imp 1830 1833
imp 1828 1834
all 1835
= 455 223
imp 1837 80
all 1838
imp 1839 80
+ 1775 374
= 1841 683
imp 1842 1781
imp 1840 1843
all 1844
all 1845
spec 1793 103 1804
spec 1846 5 1847
spec 1836 118 1848
spec 1824 17 1849
mp 1711 1850 381
mp 1714 1851 381
mp 1720 1852 381
mp 1727 1812 1853
mp 1704 381 1854
+ 1712 5
= 1713 1856
= 948 42
imp 1858 1704
= 411 13
imp 1860 1509
all 1861
spec 46 103 381
spec 1862 5 1863
spec 1859 1712 1864
= 1818 1
= 373 1
= 1746 1820
refl 118
law 1869
subst 1305 118 17 1854 1870
refl 1719
law 1872
subst 1868 17 118 1871 1873
= 1 1746
subst 1875 1719 374 381 1873
subst 1867 1719 1856 1874 1876
subst 1866 374 1856 1877 381
mp 1857 1865 1878
mp 296 1855 1879
intro 1880
intro 1881
mp 1720 381 381
intro 1883
intro 1884
mp 1722 381 1885
intro 1886
dne 1887
mp 1720 1882 1888
intro 1889
mp 164 381 381
intro 1891
intro 1892
mp 1722 381 1893
intro 1894
dne 1895
mp 164 1890 1896
intro 1897
= 214 5
imp 1899 80
all 1900
imp 1901 80
* 1 103
+ 1903 17
= 1904 373
imp 1905 80
imp 1902 1906
imp 1907 80
subst 1908 255 184 381 381
mp 1723 1898 1909
intro 1910
mp 1714 381 381
intro 1912
intro 1913
mp 1716 381 1914
intro 1915
dne 1916
mp 1714 1911 1917
intro 1918
mp 1711 381 381
intro 1920
intro 1921
mp 1716 381 1922
intro 1923
dne 1924
mp 1711 1919 1925
intro 1926
* 1 255
+ 1928 118
= 1929 373
imp 1930 80
imp 541 1931
imp 1932 80
subst 1933 255 184 381 381
mp 1717 1927 1934
mp 1707 381 1935
intro 1936
gen 1937
mp 1662 1703 1938
intro 1939
dne 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
gen 1946
gen 1947
gen 1948
mp 308 1659 1949
intro 1950
* 256 17
+ 1952 118
s 1953
+ 1954 1
= 1955 1953
imp 1956 80
all 1957
imp 1958 80
spec 172 262 381
* 256 5
+ 1961 103
+ 1962 1
= 1963 1953
imp 1964 80
all 1965
imp 1966 80
= 1955 1962
imp 1968 80
all 1969
imp 1970 80
* 435 103
+ 1972 255
s 1973
+ 1974 1
* 435 17
+ 1976 118
= 1975 1977
imp 1978 80
all 1979
imp 1980 80
+ 1977 1
= 1982 5
imp 1983 80
all 1984
imp 1985 80
= 1975 5
imp 1987 80
all 1988
imp 1989 80
imp 1986 1990
imp 1981 1991
* 454 118
+ 1993 374
s 1994
+ 1995 1
= 1996 17
imp 1997 80
all 1998
imp 1999 80
= 1996 5
imp 2001 80
all 2002
imp 2003 80
imp 99 2004
imp 2000 2005
all 2006
s 262
spec 116 2008 381
spec 2007 265 2009
spec 1992 262 2010
+ 1952 256
+ 2012 1
= 2013 1962
imp 2014 80
all 2015
imp 2016 80
= 1955 2012
imp 2018 80
all 2019
imp 2020 80
+ 1972 435
= 1975 2022
imp 2023 80
all 2024
imp 2025 80
+ 2022 1
= 2027 5
imp 2028 80
all 2029
imp 2030 80
imp 2031 1990
imp 2026 2032
+ 261 223
spec 2007 2034 2009
spec 2033 265 2035
+ 1952 223
+ 2037 1
= 2038 2012
imp 2039 80
all 2040
imp 2041 80
= 1955 2037
imp 2043 80
all 2044
imp 2045 80
+ 1972 256
= 1975 2047
imp 2048 80
all 2049
imp 2050 80
+ 2047 1
= 2052 5
imp 2053 80
all 2054
imp 2055 80
imp 2056 1990
imp 2051 2057
+ 261 213
spec 2007 2059 2009
spec 2058 2034 2060
= 2008 2059
= 1954 1
imp 2063 1990
spec 101 2008 381
spec 2064 2059 2065
= 1 2037
addS 261 103
law 2068
refl 2059
law 2070
subst 2067 2059 2008 2069 2071
mp 2062 2066 2072
mp 2046 2061 2073
+ 1952 1
= 2075 1952
imp 2076 80
all 2077
imp 2078 80
+ 1972 1
= 2080 1972
imp 2081 80
all 2082
imp 2083 80
+ 1972 5
= 2052 2085
imp 2086 80
all 2087
imp 2088 80
imp 541 2089
imp 2084 2090
+ 1993 1
= 2092 1993
imp 2093 80
all 2094
imp 2095 80
+ 1993 17
+ 2097 1
+ 1993 5
= 2098 2099
imp 2100 80
all 2101
imp 2102 80
imp 99 2103
imp 2096 2104
all 2105
* 472 255
+ 2107 1
= 2108 103
imp 2109 80
all 2110
imp 2111 80
+ 2107 17
+ 2113 1
= 2114 126
imp 2115 80
all 2116
imp 2117 80
imp 99 2118
imp 2112 2119
all 2120
all 2121
spec 135 261 381
spec 2122 261 2123
spec 2106 213 2124
spec 2091 223 2125
spec 83 261 381
mp 2079 2126 2127
mp 260 2128 381
mp 2042 2074 2129
mp 2021 2036 2130
+ 1961 1
= 2132 1962
imp 2133 80
all 2134
imp 2135 80
= 2013 1961
imp 2137 80
all 2138
imp 2139 80
= 2027 1976
imp 2141 80
all 2142
imp 2143 80
+ 1976 1
= 2145 5
imp 2146 80
all 2147
imp 2148 80
imp 2149 2031
imp 2144 2150
+ 1993 454
+ 2152 1
= 2153 17
imp 2154 80
all 2155
imp 2156 80
= 2153 5
imp 2158 80
all 2159
imp 2160 80
imp 99 2161
imp 2157 2162
all 2163
spec 116 2034 381
spec 2164 264 2165
spec 2151 265 2166
* 256 159
+ 2168 1
= 2169 1961
imp 2170 80
all 2171
imp 2172 80
= 2013 2168
imp 2174 80
all 2175
imp 2176 80
* 435 213
= 2027 2178
imp 2179 80
all 2180
imp 2181 80
+ 2178 1
= 2183 5
imp 2184 80
all 2185
imp 2186 80
imp 2187 2031
imp 2182 2188
* 223 6
spec 2164 2190 2165
spec 2189 264 2191
= 2034 2190
= 2012 1
imp 2194 2031
spec 101 2034 381
spec 2195 2190 2196
= 1 2168
mulS 223 5
law 2199
refl 2190
law 2201
subst 2198 2190 2034 2200 2202
mp 2193 2197 2203
mp 2177 2192 2204
= 430 256
imp 2206 80
all 2207
imp 2208 80
= 436 435
imp 2210 80
all 2211
imp 2212 80
* 435 5
= 2183 2214
imp 2215 80
all 2216
imp 2217 80
imp 1902 2218
imp 2213 2219
= 455 454
imp 2221 80
all 2222
imp 2223 80
* 454 17
+ 2225 1
* 454 5
= 2226 2227
imp 2228 80
all 2229
imp 2230 80
imp 99 2231
imp 2224 2232
all 2233
* 472 17
+ 2235 1
= 2236 139
imp 2237 80
all 2238
imp 2239 80
imp 99 2240
imp 477 2241
all 2242
all 2243
spec 148 223 381
spec 2244 223 2245
spec 2234 6 2246
spec 2220 1 2247
spec 83 223 381
mp 2209 2248 2249
mp 177 2250 381
mp 2173 2205 2251
mp 2140 2167 2252
= 265 265
spec 2134 17 381
refl 265
law 2256
mp 2254 2255 2257
intro 2258
mp 2136 2253 2259
mp 2017 2131 2260
mp 1971 2011 2261
= 265 262
= 1962 1
imp 2264 1986
spec 101 265 381
spec 2265 262 2266
= 1 1953
refl 262
law 2269
subst 2268 262 255 381 2270
subst 2264 255 262 2271 381
mp 2263 2267 2272
mp 1967 2262 2273
mp 1959 1960 2274
intro 2275
imp 195 80
spec 253 1 381
spec 252 5 2278
mp 2277 2279 381
mp 177 2276 2280
intro 2281
dne 2282
intro 2283
intro 2284
intro 2285
gen 2286
gen 2287
gen 2288
gen 2289
gen 2290
gen 2291
mp 275 1951 2292
intro 2293
= 1 5
imp 2295 80
spec 201 1 381
spec 200 5 2297
imp 112 80
= 8 103
imp 2300 80
all 2301
imp 2302 80
imp 2299 2303
spec 197 5 381
spec 2304 1 2305
mp 191 2306 381
mp 195 2298 2307
imp 297 112
spec 101 5 381
spec 2309 1 2310
refl 1
law 2312
subst 2295 1 5 381 2313
mp 95 2311 2314
mp 99 381 2315
intro 2316
mp 2296 2308 2317
intro 2318
gen 2319
gen 2320
mp 254 2294 2321
intro 2322
spec 189 1 381
imp 245 1368
spec 180 0 381
spec 2325 1 2326
mp 245 2327 381
subst 2295 1 0 381 2313
mp 1367 2328 2329
intro 2330
mp 183 2324 2331
intro 2332
gen 2333
mp 247 2323 2334
intro 2335
+ 223 17
+ 2337 1
= 2338 126
imp 2339 80
all 2340
imp 2341 80
= 230 2337
imp 2343 80
all 2344
imp 2345 80
+ 255 103
s 2347
+ 2348 1
+ 256 103
= 2349 2350
imp 2351 80
all 2352
imp 2353 80
+ 2350 1
= 2355 5
imp 2356 80
all 2357
imp 2358 80
= 2349 5
imp 2360 80
all 2361
imp 2362 80
imp 2359 2363
imp 2354 2364
+ 374 118
s 2366
+ 2367 1
= 2368 17
imp 2369 80
all 2370
imp 2371 80
= 2368 5
imp 2373 80
all 2374
imp 2375 80
imp 99 2376
imp 2372 2377
all 2378
+ 213 5
spec 116 207 381
spec 2379 2380 2381
spec 2365 25 2382
= 207 2380
= 229 1
imp 2385 2363
spec 101 207 381
spec 2386 2380 2387
= 1 2337
s 119
= 224 2390
spec 11 103 381
spec 2391 5 2392
refl 2380
law 2394
subst 2389 2380 207 2393 2395
mp 2384 2388 2396
mp 2346 2383 2397
= 430 118
imp 2399 80
all 2400
imp 2401 80
+ 118 5
= 2355 2403
imp 2404 80
all 2405
imp 2406 80
imp 112 2407
imp 2402 2408
= 436 255
imp 2410 80
all 2411
imp 2412 80
+ 435 17
+ 2414 1
+ 255 5
= 2415 2416
imp 2417 80
all 2418
imp 2419 80
imp 99 2420
imp 2413 2421
all 2422
= 455 103
imp 2424 80
all 2425
imp 2426 80
+ 454 17
+ 2428 1
= 2429 126
imp 2430 80
all 2431
imp 2432 80
imp 99 2433
imp 2427 2434
all 2435
all 2436
spec 135 213 381
spec 2437 17 2438
spec 2423 5 2439
spec 2409 1 2440
mp 228 2441 381
mp 99 2442 381
mp 2342 2398 2443
intro 2444
intro 2445
gen 2446
gen 2447
gen 2448
gen 2449
mp 240 2336 2450
intro 2451
+ 2380 1
= 2453 18
imp 2454 80
all 2455
imp 2456 80
+ 223 5
+ 2458 1
= 2459 126
imp 2460 80
all 2461
imp 2462 80
imp 2463 228
+ 256 5
+ 2465 1
= 2466 18
imp 2467 80
all 2468
imp 2469 80
= 430 17
imp 2471 80
all 2472
imp 2473 80
imp 2470 2474
all 2475
spec 157 159 381
spec 2476 5 2477
spec 2464 1 2478
= 2453 207
imp 2480 80
all 2481
imp 2482 80
= 2338 229
imp 2484 80
all 2485
imp 2486 80
= 230 5
imp 2488 80
all 2489
imp 2490 80
= 2338 5
imp 2492 80
all 2493
imp 2494 80
imp 2491 2495
imp 2487 2496
= 2355 17
imp 2498 80
all 2499
imp 2500 80
imp 99 2359
imp 2501 2502
all 2503
s 25
spec 116 160 381
spec 2504 2505 2506
spec 2497 8 2507
= 160 2505
= 2380 1
imp 2510 2495
spec 101 160 381
spec 2511 2505 2512
s 104
= 214 2514
spec 11 17 381
spec 2515 1 2516
mp 2509 2513 2517
mp 2483 2508 2518
mp 212 2519 381
mp 2457 2479 2520
intro 2521
gen 2522
gen 2523
gen 2524
mp 222 2452 2525
intro 2526
= 160 17
imp 2528 80
all 2529
imp 2530 80
spec 172 5 381
imp 99 1902
imp 218 2533
= 224 17
imp 2535 80
all 2536
imp 2537 80
imp 99 1675
imp 2538 2539
all 2540
spec 116 6 381
spec 2541 1 2542
spec 2534 5 2543
imp 298 1902
imp 112 2545
spec 201 5 381
spec 2546 1 2547
mp 99 2548 381
mp 178 2549 381
mp 177 2544 2550
mp 195 2551 381
mp 2531 2532 2552
intro 2553
dne 2554
intro 2555
intro 2556
gen 2557
gen 2558
mp 206 2527 2559
intro 2560
mp 183 2324 381
spec 226 1 381
= 2458 1
= 1 124
refl 126
law 2566
subst 2565 126 17 381 2567
refl 17
law 2569
subst 333 17 126 2568 2570
= 2458 119
= 1 17
refl 5
law 2574
subst 2573 5 184 381 2575
+ 51 1024
+ 103 184
+ 118 6
= 1 2579
= 2579 1
+ 103 241
+ 51 5
+ 118 2583
= 2584 1
+ 51 104
+ 51 2403
= 2587 241
= 119 948
spec 15 103 381
spec 2589 1 2590
refl 2586
law 2592
subst 2588 104 1024 2591 2593
+ 118 241
+ 51 119
= 2595 2596
+ 255 8
+ 5 414
= 2598 2599
all 2600
spec 34 103 381
spec 2601 51 2602
spec 2597 1 2603
subst 2585 2586 2577 2594 2604
= 2579 119
= 6 1
spec 15 1 381
spec 14 51 2608
+ 5 51
= 1 2610
= 2610 1
+ 1 0
s 2613
+ 5 0
s 2615
= 2616 184
add0 1
law 2618
refl 2614
law 2620
subst 2617 2613 1 2619 2621
addS 1 0
law 2623
subst 2612 2614 184 2622 2624
refl 1218
law 2626
subst 2611 1218 184 2625 2627
subst 2607 1218 241 2609 2628
refl 2578
law 2630
subst 2606 184 241 2629 2631
subst 2581 2582 2577 2605 2632
subst 2580 2578 2577 2633 2631
+ 51 103
+ 2635 1
+ 51 118
+ 2637 5
= 2638 1
+ 2637 1
= 2640 2596
+ 2583 1
+ 51 8
= 2642 2643
all 2644
spec 23 51 381
spec 2645 103 2646
spec 2641 1 2647
subst 2639 2586 2577 2594 2648
= 2458 13
= 223 1
spec 2589 51 2590
+ 118 51
= 1 2653
= 2653 1
+ 103 0
s 2656
+ 118 0
s 2658
= 2659 184
add0 103
law 2661
refl 2657
law 2663
subst 2660 2656 103 2662 2664
addS 103 0
law 2666
subst 2655 2657 213 2665 2667
refl 1201
law 2669
subst 2654 1201 213 2668 2670
subst 2651 1201 2635 2652 2671
refl 214
law 2673
subst 2650 213 2635 2672 2674
subst 2564 2636 2577 2649 2675
subst 2564 2577 2578 2634 2676
subst 2572 184 5 2576 2677
subst 2564 126 17 2571 2678
mp 215 2563 2679
intro 2680
mp 228 381 2681
intro 2682
gen 2683
mp 187 2562 2684
intro 2685
dne 2686
mp 218 381 2687
intro 2688
= 103 104
= 1 2656
+ 17 0
add0 17
law 2693
refl 2692
law 2695
subst 2691 2692 17 2694 2696
subst 2690 0 1 2329 2697
subst 1461 25 5 381 2698
mp 37 381 2699
intro 2700
dne 2701
mp 218 381 2702
intro 2703
mp 183 2689 2704
intro 2705
dne 2706
mp 218 381 2707
intro 2708
gen 2709
mp 98 381 2710
intro 2711
dne 2712
intro 2713
intro 2714
gen 2715
gen 2716
mp 202 2561 2717
intro 2718
imp 177 80
= 8 159
imp 2721 80
all 2722
imp 2723 80
imp 2720 2724
all 2725
imp 197 2726
all 2727
imp 88 80
= 8 0
imp 2730 80
all 2731
imp 2732 80
imp 2729 2733
all 2734
ind 197
spec 88 1 381
mp 88 381 2737
intro 2738
dne 2739
intro 2740
gen 2741
mp 2735 2736 2742
= 25 213
imp 2744 80
all 2745
imp 2746 80
= 8 223
imp 2748 80
all 2749
imp 2750 80
spec 166 1 381
spec 165 17 2752
= 119 5
imp 2754 80
all 2755
imp 2756 80
imp 2757 80
imp 2758 1753
spec 2759 1 381
imp 2757 1711
spec 166 17 381
spec 2761 1 2762
mp 112 2763 381
subst 1675 184 5 2576 2764
mp 218 381 2765
intro 2766
mp 2299 2760 2767
mp 2303 2753 2768
subst 2751 184 5 2576 2769
mp 2747 381 2770
intro 2771
gen 2772
mp 187 2562 2773
intro 2774
dne 2775
mp 2724 381 2776
intro 2777
= 8 213
imp 2779 80
all 2780
imp 2781 80
spec 88 6 381
subst 2782 0 1 2329 2783
mp 2724 381 2784
intro 2785
mp 183 2778 2786
intro 2787
dne 2788
intro 2789
gen 2790
intro 2791
gen 2792
mp 2728 2743 2793
mp 198 2719 2794
intro 2795
= 184 0
imp 2797 80
= 6 184
imp 2799 80
all 2800
imp 2801 80
imp 2798 2802
imp 189 2803
all 2804
= 0 0
imp 2806 80
= 0 184
imp 2808 80
all 2809
imp 2810 80
imp 2807 2811
ind 189
mp 2806 381 1376
intro 2814
dne 2815
intro 2816
mp 2812 2813 2817
= 184 184
spec 2800 1 381
refl 184
law 2821
mp 2819 2820 2822
intro 2823
intro 2824
intro 2825
gen 2826
mp 2805 2818 2827
mp 190 2796 2828
intro 2829
mp 177 2544 381
spec 101 1 381
spec 100 5 2832
subst 2573 5 1 381 2575
mp 2295 2833 2834
mp 195 2831 2835
mp 2531 2532 2836
intro 2837
intro 2838
gen 2839
gen 2840
mp 181 2830 2841
intro 2842
nz 1
law 2844
+ 5 184
= 2846 2615
+ 1 6
= 2848 2613
= 6 0
imp 2849 2850
+ 1 159
= 2852 13
= 159 5
imp 2853 2854
all 2855
spec 46 184 381
spec 2856 0 2857
spec 2851 5 2858
+ 17 6
= 2860 1
+ 159 5
= 2862 1
= 1 2692
add0 5
law 2865
refl 2615
law 2867
subst 2864 2615 5 2866 2868
subst 2863 5 2615 2869 381
+ 51 13
= 1 2862
+ 1187 5
= 2873 1
+ 51 18
= 2875 241
= 25 42
spec 15 5 381
spec 2877 1 2878
refl 2643
law 2880
subst 2876 8 13 2879 2881
+ 1187 1
= 2883 1190
spec 2645 5 2646
spec 2884 1 2885
subst 2874 2643 2871 2882 2886
= 2862 13
= 159 1
spec 2877 51 2878
= 1 1199
= 1199 1
s 2692
= 2893 184
refl 2616
law 2895
subst 2894 2615 5 2866 2896
addS 5 0
law 2898
subst 2892 2616 6 2897 2899
refl 2610
law 2901
subst 2891 2610 6 2900 2902
subst 2889 2610 2583 2890 2903
refl 7
law 2905
subst 2888 6 2583 2904 2906
subst 2863 2642 2871 2887 2907
subst 2872 7 2871 2908 2906
+ 5 241
+ 17 2583
= 2911 1
spec 1191 1 1197
subst 2912 2643 2871 2882 2913
= 2860 25
refl 2846
law 2916
subst 2915 184 241 2629 2917
subst 2861 2910 2871 2914 2918
subst 2861 2871 7 2909 2919
subst 2861 7 2615 2870 2920
mp 2847 2859 2921
mp 2797 2845 2922
mp 80 381 2923
intro 2924
gen 2925
mp 170 381 2926
intro 2927
dne 2928
intro 2929
gen 2930
mp 173 2843 2931
intro 2932
spec 1742 1 381
= 2380 184
= 1 126
refl 25
law 2937
subst 2936 25 5 381 2938
subst 2573 5 25 2939 2575
+ 51 42
= 1 207
= 207 1
+ 42 51
+ 5 103
+ 2945 51
= 2946 1
+ 1 1187
= 2910 2643
spec 34 1 381
spec 33 51 2950
spec 2949 17 2951
+ 1 1199
+ 5 1201
= 2954 8
refl 2953
law 2956
subst 2955 1199 1187 1204 2957
+ 2945 1
= 2959 1193
spec 23 1 381
spec 22 17 2961
spec 2960 51 2962
subst 2947 2953 2948 2958 2963
subst 2947 2948 2941 2952 2964
s 42
= 1 2946
+ 42 0
s 2968
+ 2945 0
s 2970
= 2971 184
add0 42
law 2973
refl 2969
law 2975
subst 2972 2968 42 2974 2976
addS 42 0
law 2978
subst 2947 2969 2966 2977 2979
refl 2944
law 2981
subst 2967 2944 2966 2980 2982
= 207 184
spec 1025 1 1026
refl 2505
law 2986
subst 2984 25 42 2985 2987
subst 2943 2966 2944 2983 2988
subst 2943 2944 2941 2965 2989
subst 2942 2505 2941 2990 2987
+ 2635 5
= 2992 1
+ 51 126
= 2994 241
refl 1190
law 2996
subst 2995 25 42 2985 2997
= 2636 2586
spec 2645 17 2646
spec 2999 1 3000
subst 2993 1190 2941 2998 3001
= 2380 13
= 213 1
= 1 1201
= 1201 1
= 2657 184
refl 2893
law 3008
subst 3007 2692 17 2694 3009
addS 17 0
law 3011
subst 3006 2893 159 3010 3012
refl 1199
law 3014
subst 3005 1199 159 3013 3015
subst 3004 1199 1187 1204 3016
refl 160
law 3018
subst 3003 159 1187 3017 3019
subst 2510 2883 2941 3002 3020
subst 2510 2941 2505 2991 3021
subst 2935 25 5 2940 3022
mp 161 2934 3023
intro 3024
mp 1744 381 3025
intro 3026
gen 3027
mp 98 381 3028
intro 3029
dne 3030
intro 3031
gen 3032
gen 3033
mp 167 2933 3034
intro 3035
spec 121 1 381
+ 104 5
= 3038 18
+ 2403 1
= 3040 104
= 2403 103
imp 3041 3042
+ 255 17
+ 3044 1
= 3045 8
= 3044 5
imp 3046 3047
all 3048
spec 40 104 381
spec 3049 17 3050
spec 3043 5 3051
+ 2403 17
= 3053 1
+ 1 2945
+ 124 5
= 1 3056
= 3056 1
+ 17 118
+ 3059 5
= 3060 1
+ 5 1024
spec 1195 1 1196
spec 32 103 3063
+ 17 2403
= 3065 25
refl 1193
law 3067
subst 3066 104 1024 2591 3068
+ 3059 1
+ 17 119
= 3070 3071
spec 1212 103 1213
spec 3072 1 3073
subst 3061 1193 3062 3069 3074
subst 3061 3062 3055 3064 3075
= 3056 13
spec 2589 5 2590
refl 150
law 3079
subst 3077 126 2945 3078 3080
subst 3058 2959 3055 3076 3081
subst 3057 150 3055 3082 3080
+ 1024 5
+ 5 118
+ 3085 17
= 3086 1
+ 1 126
+ 5 124
= 3089 8
refl 3088
law 3091
subst 3090 126 2945 3078 3092
+ 3085 1
+ 5 119
= 3094 3095
spec 22 103 2961
spec 3096 5 3097
subst 3087 3088 3055 3093 3098
= 3053 42
refl 3038
law 3101
subst 3100 104 1024 2591 3102
subst 3054 3084 3055 3099 3103
subst 3054 3055 150 3083 3104
subst 3054 150 18 381 3105
mp 3039 3052 3106
mp 105 3037 3107
intro 3108
mp 123 381 3109
intro 3110
gen 3111
mp 153 381 3112
intro 3113
dne 3114
intro 3115
gen 3116
gen 3117
gen 3118
mp 158 3036 3119
intro 3120
* 255 103
+ 3122 1
= 3123 137
imp 3124 80
all 3125
imp 3126 80
* 374 118
+ 3128 1
= 3129 3122
imp 3130 80
all 3131
imp 3132 80
* 5 103
+ 3134 1271
+ 3122 3135
= 3136 137
spec 3131 3135 381
* 17 118
+ 3139 61
+ 3128 3140
= 3141 1903
+ 374 17
= 1 3143
refl 2416
law 3145
subst 3144 2416 118 381 3146
subst 1305 118 2416 3147 1870
* 3143 5
+ 3139 3149
+ 3128 3150
* 3143 1
= 3151 3152
= 1 2403
refl 104
law 3155
subst 3154 104 17 381 3156
subst 333 17 104 3157 2570
= 3151 1
* 103 255
+ 3134 3160
+ 1928 3161
+ 61 3162
* 2416 104
* 3143 2403
= 1 3165
= 3165 1
+ 5 255
* 3168 1024
+ 17 374
* 3170 3085
= 3171 1
+ 61 3134
+ 1928 3160
+ 3173 3174
* 5 17
+ 3176 3139
* 5 374
* 118 374
+ 3178 3179
+ 3177 3180
= 3181 1
+ 3134 3174
+ 61 3183
+ 3139 3180
+ 3176 3185
+ 3176 1
= 3186 3187
+ 3178 1
+ 3139 3189
+ 3139 1
+ 3178 3191
= 3190 3192
+ 3160 8
+ 3160 1
+ 5 3195
= 3194 3196
all 3197
spec 34 3134 381
spec 3198 1928 3199
spec 3193 3160 3200
refl 3184
law 3202
subst 3188 3183 3162 3201 3203
+ 3177 1
+ 3176 3191
= 3205 3206
* 17 103
+ 3208 5
+ 3209 1
+ 3208 8
= 3210 3211
all 3212
spec 23 61 381
spec 3213 3134 3214
spec 3207 3174 3215
subst 3182 3184 3163 3204 3216
* 5 1024
* 255 1024
+ 3218 3219
* 17 3085
* 374 3085
+ 3221 3222
= 3223 1
+ 3173 3219
+ 3177 3222
= 3226 3205
= 3222 1
+ 1307 3122
+ 1503 3128
= 3230 1
+ 1928 3122
+ 3178 3128
= 3233 3189
spec 951 103 952
refl 3232
law 3236
subst 3234 3122 3160 3235 3237
+ 1 3128
= 3230 3239
spec 951 1 952
refl 3229
law 3242
subst 3240 1307 1928 3241 3243
subst 3231 3232 3174 3238 3244
* 374 8
+ 1503 493
= 3246 3247
spec 1018 1 1019
spec 3248 103 3249
subst 3228 3229 3174 3245 3250
refl 3225
law 3252
subst 3227 3219 3174 3251 3253
+ 1 3222
= 3223 3255
= 3221 1
+ 56 3134
+ 66 3139
+ 1 3139
= 3259 3260
= 67 1406
spec 63 5 381
spec 3262 1 3263
refl 3258
law 3265
subst 3261 56 61 3264 3266
* 103 8
+ 139 339
= 3268 3269
all 3270
spec 71 5 381
spec 3271 1 3272
spec 69 103 3273
subst 3257 3258 3173 3267 3274
refl 3220
law 3276
subst 3256 3218 3173 3275 3277
subst 3224 3225 3175 3254 3278
* 3170 1
+ 67 493
= 3280 3281
* 126 1
+ 339 56
= 3283 3284
all 3285
spec 77 5 381
spec 3286 255 3287
spec 3282 1024 3288
subst 3172 3220 3175 3279 3289
subst 3172 3175 3163 3217 3290
* 3168 104
* 3170 2403
= 3293 3280
refl 3292
law 3295
subst 3294 104 1024 2591 3296
* 1 2403
= 3165 3298
spec 417 5 418
refl 3164
law 3301
subst 3299 2416 3168 3300 3302
subst 3167 3292 3169 3297 3303
subst 3167 3169 3163 3291 3304
subst 3166 3164 3163 3305 3302
+ 1928 3134
+ 61 3307
+ 3160 3308
+ 3178 3139
+ 3176 3310
+ 3179 3311
= 3312 1
+ 3160 3307
+ 61 3314
+ 3179 3310
+ 3176 3316
= 3317 3187
= 3316 1
+ 3160 3134
+ 1928 3320
+ 3179 3139
+ 3178 3322
= 3323 3189
+ 3179 1
+ 1 3179
= 3325 3326
spec 15 3160 381
spec 3327 3134 3328
refl 3321
law 3330
subst 3324 3320 3161 3329 3331
+ 3179 3189
+ 3178 3325
= 3333 3334
* 255 373
+ 3336 8
+ 3336 1
+ 5 3338
= 3337 3339
all 3340
spec 34 3160 381
spec 3341 1928 3342
spec 3335 3134 3343
subst 3319 3321 3162 3332 3344
refl 3315
law 3346
subst 3318 3314 3162 3345 3347
+ 3179 3187
+ 3176 3325
= 3349 3350
spec 3341 61 3342
spec 3351 3307 3352
subst 3313 3315 3163 3348 3353
* 2416 1
+ 3134 3355
+ 3160 3356
+ 3179 3150
= 3358 3325
= 3150 1
+ 61 1928
+ 3134 3361
+ 3176 3178
+ 3139 3363
= 3364 1
+ 3134 1928
+ 61 3366
+ 3139 3178
+ 3176 3368
= 3369 3187
= 3191 3260
spec 15 3134 381
spec 3371 1928 3372
refl 3367
law 3374
subst 3370 3366 3307 3373 3375
+ 3139 3187
= 3377 3206
spec 3198 61 3199
spec 3378 1928 3379
subst 3365 3367 3308 3376 3380
= 3150 3191
= 3149 1
* 3168 1
* 3170 5
= 3385 1
+ 56 1307
+ 66 1503
= 3388 1
+ 61 1307
+ 3176 1503
= 3391 3187
refl 3390
law 3393
subst 3392 1307 1928 3241 3394
+ 1 1503
= 3388 3396
refl 3387
law 3398
subst 3397 56 61 3264 3399
subst 3389 3390 3361 3395 3400
spec 3282 1 3288
subst 3386 3387 3361 3401 3402
= 3149 61
refl 3355
law 3405
subst 3404 2416 3168 3300 3406
subst 3383 3384 3361 3403 3407
refl 3356
law 3409
subst 3382 3355 3361 3408 3410
subst 3360 3362 3308 3381 3411
refl 3357
law 3413
subst 3359 3356 3308 3412 3414
+ 1 3150
= 3151 3416
+ 3122 3356
refl 3418
law 3419
subst 3417 3122 3160 3235 3420
subst 3159 3357 3309 3415 3421
subst 3159 3309 3163 3354 3422
subst 3159 3163 3164 3306 3423
subst 3153 104 17 3158 3424
subst 3142 2416 118 3148 3425
mp 3137 3138 3426
intro 3427
mp 3133 381 3428
intro 3429
gen 3430
mp 107 381 3431
intro 3432
dne 3433
mp 3127 381 3434
intro 3435
gen 3436
mp 122 381 3437
intro 3438
dne 3439
intro 3440
intro 3441
gen 3442
gen 3443
gen 3444
gen 3445
mp 149 3121 3446
intro 3447
+ 2347 1
= 3449 124
imp 3450 80
all 3451
imp 3452 80
+ 2366 1
= 3454 2347
imp 3455 80
all 3456
imp 3457 80
+ 2347 8
= 3459 124
spec 3456 8 381
+ 2366 18
= 3462 1024
+ 3143 1
= 3462 3464
= 3462 1
+ 103 255
+ 5 3467
+ 1 3468
+ 2416 104
+ 3143 2403
= 1 3471
= 3471 1
+ 3168 1024
+ 3170 3085
= 3475 1
+ 1 3467
+ 5 3477
spec 32 3467 3063
+ 255 1024
+ 5 3480
+ 374 3085
+ 17 3482
= 3483 25
= 3482 1
+ 1 2347
+ 5 2366
= 3487 8
spec 417 103 418
refl 3486
law 3490
subst 3488 2347 3467 3489 3491
spec 1152 1 1153
spec 924 103 3493
subst 3485 3486 3477 3492 3494
refl 3481
law 3496
subst 3484 3480 3477 3495 3497
+ 3170 1
+ 17 415
= 3499 3500
spec 1212 255 1213
spec 3501 1024 3502
subst 3476 3481 3478 3498 3503
subst 3476 3478 3469 3479 3504
+ 3168 104
+ 3170 2403
= 3507 3499
refl 3506
law 3509
subst 3508 104 1024 2591 3510
+ 1 2403
= 3471 3512
refl 3470
law 3514
subst 3513 2416 3168 3300 3515
subst 3473 3506 3474 3511 3516
subst 3473 3474 3469 3505 3517
subst 3472 3470 3469 3518 3515
+ 3467 13
+ 118 374
+ 3521 992
= 3522 1
+ 1 3168
+ 103 3524
+ 5 3170
+ 118 3526
= 3527 1
+ 103 3168
+ 1 3529
+ 118 3170
+ 5 3531
= 3532 8
+ 118 25
= 3534 3071
spec 2601 5 2602
spec 3535 255 3536
refl 3530
law 3538
subst 3533 3529 3468 3537 3539
+ 118 8
= 3541 3095
spec 2601 1 2602
spec 3542 3168 3543
subst 3528 3530 3469 3540 3544
+ 255 13
+ 103 3546
+ 374 992
+ 118 3548
= 3549 119
= 3548 1
+ 1 2416
+ 5 3143
= 3553 8
refl 3552
law 3555
subst 3554 2416 3168 3300 3556
spec 924 5 3493
subst 3551 3552 3524 3557 3558
refl 3547
law 3560
subst 3550 3546 3524 3559 3561
+ 3521 1
+ 118 415
= 3563 3564
+ 2416 1
= 3566 2598
all 3567
spec 23 103 381
spec 3568 255 3569
spec 3565 13 3570
subst 3523 3547 3525 3562 3571
subst 3523 3525 3469 3545 3572
+ 3467 8
+ 3521 18
= 3575 3563
refl 3574
law 3577
subst 3576 8 13 2879 3578
+ 1 18
= 3462 3580
refl 3459
law 3582
subst 3581 2347 3467 3489 3583
subst 3466 3574 3520 3579 3584
subst 3466 3520 3469 3573 3585
subst 3466 3469 3470 3519 3586
subst 3465 104 17 3158 3587
subst 3463 2416 118 3148 3588
mp 3460 3461 3589
intro 3590
mp 3458 381 3591
intro 3592
gen 3593
mp 107 381 3594
intro 3595
dne 3596
mp 3453 381 3597
intro 3598
gen 3599
mp 122 381 3600
intro 3601
dne 3602
intro 3603
intro 3604
gen 3605
gen 3606
gen 3607
gen 3608
mp 136 3448 3609
intro 3610
= 119 17
imp 3612 80
all 3613
imp 3614 80
= 3541 17
spec 1729 8 381
+ 255 18
= 3618 1
= 3618 13
= 1 3044
refl 2403
law 3622
subst 3621 2403 103 381 3623
refl 103
law 3625
subst 1269 103 2403 3624 3626
+ 1 3085
+ 3044 5
= 1 3629
= 3629 1
+ 17 255
+ 3632 5
= 3633 1
+ 5 948
spec 32 118 3063
+ 17 2416
= 3637 25
spec 913 1 914
refl 3095
law 3640
subst 3638 119 948 3639 3641
+ 3632 1
+ 17 414
= 3643 3644
spec 1212 118 1213
spec 3645 1 3646
subst 3634 3095 3635 3642 3647
subst 3634 3635 3628 3636 3648
= 3629 13
spec 913 5 914
refl 3040
law 3652
subst 3650 2403 3085 3651 3653
subst 3631 3094 3628 3649 3654
subst 3630 3040 3628 3655 3653
+ 118 13
+ 255 992
= 3658 1
+ 5 3044
= 3660 8
refl 3512
law 3662
subst 3661 2403 3085 3651 3663
spec 925 1 926
spec 2600 5 3665
subst 3659 3512 3628 3664 3666
= 3618 414
refl 3541
law 3669
subst 3668 8 13 2879 3670
subst 3619 3657 3628 3667 3671
subst 3619 3628 3040 3656 3672
subst 3620 2403 103 3627 3673
subst 3619 104 17 3158 3674
mp 3616 3617 3675
intro 3676
mp 1731 381 3677
intro 3678
gen 3679
mp 107 381 3680
intro 3681
dne 3682
mp 3615 381 3683
intro 3684
gen 3685
mp 107 381 3686
intro 3687
dne 3688
intro 3689
intro 3690
gen 3691
gen 3692
gen 3693
mp 117 3611 3694
intro 3695
= 2615 1
spec 97 0 381
= 2692 1
subst 3699 5 1 381 2866
mp 3697 3698 3700
intro 3701
intro 3702
gen 3703
gen 3704
mp 102 3696 3705
intro 3706
= 1218 184
spec 91 51 381
= 1 6
subst 3710 184 241 2629 2822
subst 2612 241 184 3711 2609
mp 3708 3709 3712
intro 3713
gen 3714
mp 94 3707 3715
intro 3716
spec 86 1 381
mp 3 3718 1401
intro 3719
gen 3720
mp 89 3717 3721
intro 3722
= 2613 1
spec 81 0 381
mp 3724 3725 2619
intro 3726
gen 3727
mp 84 3723 3728
intro 3729
* 591 5
= 3731 1
* 1 18
* 5 591
= 3734 1
+ 1406 61
+ 3134 3176
= 3737 1
+ 67 61
+ 139 3176
+ 139 1
= 3740 3741
spec 63 1 381
spec 62 5 3743
refl 3739
law 3745
subst 3742 61 56 3744 3746
+ 1 3176
= 3737 3748
spec 62 17 3743
refl 3736
law 3751
subst 3749 1406 67 3750 3752
subst 3738 3739 74 3747 3753
* 5 104
+ 3134 56
= 3755 3756
spec 71 1 381
spec 70 17 3758
spec 3757 5 3759
subst 3735 3736 74 3754 3760
* 591 1
* 1 591
= 3762 3763
spec 63 18 381
spec 3764 1 3765
subst 3732 3733 74 3761 3766
gen 3767
gen 3768
gen 3769
mp 78 3730 3770
intro 3771
* 17 2846
* 17 184
+ 66 3774
= 3773 3775
imp 69 3776
all 3777
* 5 2613
* 5 0
+ 56 3780
= 3779 3781
ind 69
* 17 2615
= 3784 1
= 66 1
+ 56 0
+ 66 0
= 3788 352
* 17 0
= 1 3790
mul0 5
law 3792
refl 3780
law 3794
subst 3791 3780 0 3793 3795
refl 3787
law 3797
subst 3789 0 3780 3796 3798
= 1 3788
add0 56
law 3801
subst 3800 3787 56 3802 3798
subst 3786 3787 3781 3799 3803
= 3784 67
refl 3779
law 3806
subst 3805 2613 1 2619 3807
subst 3785 56 3781 3804 3808
mp 3782 3783 3809
* 103 2860
= 3811 1
* 17 9
* 103 390
= 3814 1
+ 65 17
* 103 18
+ 3817 103
= 3818 1
+ 68 17
+ 320 139
+ 3821 103
= 3822 1
+ 67 17
+ 66 3824
+ 139 103
+ 320 3826
= 3827 321
* 103 6
= 1 3829
mulS 17 1
law 3831
refl 3774
law 3833
subst 3830 3774 3824 3832 3834
refl 3825
law 3836
subst 3828 3824 3774 3835 3837
+ 3821 1
+ 320 3741
= 3839 3840
+ 1469 1
+ 280 8
= 3842 3843
all 3844
spec 23 66 381
spec 3845 67 3846
spec 3841 17 3847
subst 3823 3825 3775 3838 3848
= 3818 1024
refl 3816
law 3851
subst 3850 65 68 381 3852
subst 3819 3820 3775 3849 3853
mulS 17 8
law 3855
subst 3815 3816 3775 3854 3856
= 3811 339
addS 5 1
law 3859
refl 3773
law 3861
subst 3858 2846 9 3860 3862
subst 3812 3813 3775 3857 3863
intro 3864
gen 3865
mp 3778 3810 3866
gen 3867
gen 3868
mp 72 3772 3869
intro 3870
* 5 184
* 184 5
= 3872 3873
imp 62 3874
all 3875
* 1 0
= 3877 48
ind 62
= 3780 1
= 1 1404
spec 49 1 381
refl 48
law 3883
subst 3881 48 0 3882 3884
mul0 1
law 3886
subst 3880 0 48 3885 3887
mp 3878 3879 3888
* 17 6
= 3890 1
+ 56 5
+ 66 17
= 3893 1
+ 61 5
* 6 17
= 1 3896
spec 59 1 381
spec 58 5 3898
refl 3873
law 3900
subst 3897 3873 3895 3899 3901
= 3893 42
refl 3892
law 3904
subst 3903 56 61 381 3905
subst 3894 3895 3873 3902 3906
mulS 5 1
law 3908
subst 3891 3892 3873 3907 3909
intro 3910
gen 3911
mp 3876 3889 3912
gen 3913
mp 64 3871 3914
intro 3915
* 6 184
+ 3872 184
= 3917 3918
imp 58 3919
all 3920
* 184 0
+ 3877 0
= 3922 3923
ind 58
* 6 0
= 3926 1
+ 3780 0
= 1 3928
add0 3877
law 3930
refl 3923
law 3932
subst 3929 3923 3877 3931 3933
= 1 3780
refl 3877
law 3936
subst 3935 3877 0 3887 3937
subst 1367 3877 3923 3934 3938
mul0 184
law 3940
subst 3927 0 3923 3939 3941
mp 3924 3925 3942
* 159 6
= 3944 1
+ 55 6
+ 1761 159
= 3947 1
+ 57 6
+ 66 5
+ 3950 159
= 3951 1
+ 57 5
s 3953
+ 3950 17
s 3955
= 3956 1
+ 3892 1
s 3958
+ 3893 5
s 3960
= 3961 1
+ 3892 184
+ 3893 6
= 3964 2848
= 1 3890
refl 3872
law 3967
subst 3966 3872 3892 3909 3968
refl 3963
law 3970
subst 3965 3892 3872 3969 3971
= 1 3964
addS 3892 1
law 3974
subst 3973 3963 3959 3975 3971
subst 3962 3963 3918 3972 3976
= 3956 184
+ 3950 1
+ 352 5
= 3979 3980
+ 1392 1
+ 321 5
= 3982 3983
all 3984
spec 29 56 381
spec 3985 1 3986
spec 3981 5 3987
refl 3954
law 3989
subst 3978 3953 3958 3988 3990
subst 3957 3959 3918 3977 3991
addS 57 5
law 3993
subst 3952 3954 3918 3992 3994
= 3947 2852
refl 3946
law 3997
subst 3996 55 57 381 3998
subst 3948 3949 3918 3995 3999
mulS 6 1
law 4001
subst 3945 3946 3918 4000 4002
intro 4003
gen 4004
mp 3921 3943 4005
gen 4006
mp 60 3916 4007
intro 4008
* 5 51
= 4010 1
+ 3877 1
+ 3780 5
= 4013 1
= 4013 13
refl 4012
law 4016
subst 4015 3877 0 3887 4017
subst 4014 2 1 1401 4018
mulS 1 0
law 4020
subst 4011 4012 1 4019 4021
gen 4022
mp 54 4009 4023
intro 4024
* 0 184
= 4026 0
imp 49 4027
all 4028
* 0 0
= 4030 0
ind 49
mul0 0
law 4033
mp 4031 4032 4034
* 0 6
= 4036 1
+ 48 0
+ 1404 0
= 4039 1
add0 48
law 4041
subst 4040 48 0 381 4042
mulS 0 1
law 4044
subst 4037 4038 0 4043 4045
intro 4046
gen 4047
mp 4029 4035 4048
mp 50 4025 4049
intro 4050
= 104 25
= 103 17
imp 4052 4053
= 119 8
imp 4055 1488
all 4056
spec 40 17 381
spec 4057 5 4058
spec 4054 1 4059
= 126 1
= 2945 1
spec 14 5 2608
subst 4062 13 8 4063 381
subst 4061 42 8 4064 2985
mp 36 4060 4065
intro 4066
gen 4067
gen 4068
gen 4069
mp 47 4051 4070
intro 4071
+ 17 184
= 4073 2846
imp 4074 37
imp 38 4075
all 4076
= 2615 2613
imp 4078 95
ind 38
subst 3699 2613 1 2619 381
subst 297 2615 1 4081 2869
intro 4082
mp 4079 4080 4083
= 2505 9
inj 25 8
law 4086
+ 103 6
= 4088 1
subst 4089 2846 9 3860 381
= 1 4088
addS 17 1
law 4092
refl 4073
law 4094
subst 4091 4073 2505 4093 4095
subst 2943 4073 9 4090 4096
mp 4085 4087 4097
mp 36 381 4098
intro 4099
intro 4100
gen 4101
mp 4077 4084 4102
gen 4103
gen 4104
mp 41 4072 4105
intro 4106
+ 103 18
= 4108 1
+ 591 5
= 4110 1
+ 992 1
spec 1210 1 1214
= 4110 13
refl 19
law 4115
subst 4114 18 992 1027 4116
subst 4111 4112 31 4113 4117
= 1 4110
+ 591 1
+ 103 25
= 4120 4121
= 3040 3541
all 4123
spec 23 17 381
spec 4124 5 4125
spec 4122 1 4126
subst 4119 19 20 4127 4116
subst 4109 19 31 4118 4128
gen 4129
gen 4130
gen 4131
mp 35 4107 4132
intro 4133
+ 17 13
+ 126 17
= 1 4136
spec 4124 1 4125
spec 1211 5 4138
refl 26
law 4140
subst 4137 26 4135 4139 4141
= 4108 104
refl 20
law 4144
subst 4143 8 13 2879 4145
subst 4109 4135 26 4142 4146
subst 4111 20 26 4147 4127
gen 4148
gen 4149
gen 4150
mp 30 4134 4151
intro 4152
+ 18 184
+ 17 2846
= 4154 4155
imp 21 4156
all 4157
+ 8 0
+ 5 2613
= 4159 4160
ind 21
+ 18 0
= 4163 1
= 18 25
= 1 2615
refl 2613
law 4167
subst 4166 2613 1 2619 4168
refl 8
law 4170
subst 4165 1 2613 4169 4171
add0 8
law 4173
subst 4164 8 4160 4172 4174
mp 4161 4162 4175
+ 591 6
= 4177 1
s 19
s 4110
= 4180 1
s 20
s 4108
= 4183 1
+ 17 9
+ 103 390
= 4186 104
= 1 2860
subst 4188 2846 9 3860 2917
refl 4185
law 4190
subst 4187 9 2846 4189 4191
= 1 4186
addS 17 8
law 4194
subst 4193 4185 4182 4195 4191
subst 4184 4185 4155 4192 4196
= 4180 184
refl 4179
law 4199
subst 4198 19 20 381 4200
subst 4181 4182 4155 4197 4201
addS 18 1
law 4203
subst 4178 4179 4155 4202 4204
intro 4205
gen 4206
mp 4158 4176 4207
gen 4208
gen 4209
mp 24 4153 4210
intro 4211
+ 184 5
= 2846 4213
imp 14 4214
all 4215
= 2613 2
ind 14
+ 0 5
= 1 4219
refl 2
law 4221
subst 4220 2 1 1401 4222
subst 3697 1 2 4223 2619
mp 4217 4218 4224
= 390 1
s 13
+ 6 17
= 1 4228
spec 11 1 381
spec 10 5 4230
refl 4213
law 4232
subst 4229 4213 4227 4231 4233
= 390 184
refl 9
law 4236
subst 4235 8 13 381 4237
subst 4226 4227 4213 4234 4238
subst 2861 9 4213 4239 3860
intro 4240
gen 4241
mp 4216 4225 4242
gen 4243
mp 16 4212 4244
intro 4245
+ 6 184
s 2846
= 4247 4248
imp 10 4249
all 4250
+ 184 0
= 4252 2614
ind 10
+ 6 0
= 4255 1
subst 2799 1 2613 4169 2822
add0 184
law 4258
subst 4256 184 2614 4257 4259
mp 4253 4254 4260
+ 159 6
= 4262 1
s 7
s 2862
= 4265 1
s 9
s 390
= 4268 184
refl 4267
law 4270
subst 4269 9 2846 4189 4271
= 4265 184
refl 4264
law 4274
subst 4273 7 9 381 4275
subst 4266 4267 4248 4272 4276
addS 6 1
law 4278
subst 4263 4264 4248 4277 4279
intro 4280
gen 4281
mp 4251 4261 4282
gen 4283
mp 12 4246 4284
intro 4285
+ 0 184
= 4287 184
imp 3 4288
all 4289
+ 0 0
= 4291 0
ind 3
add0 0
law 4294
mp 4292 4293 4295
+ 0 6
= 4297 1
s 2
s 4219
= 4300 184
refl 4299
law 4302
subst 4301 2 1 381 4303
addS 0 1
law 4305
subst 4298 4299 184 4304 4306
intro 4307
gen 4308
mp 4290 4296 4309
mp 4 4286 4310"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((n2 * n8) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((n2 * n8) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((((n2 * n5) + n8) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n6 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((((n2 * n6) + n8) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → (((n2 + n7) = (n3 + n4)) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((((n2 * ((n5 + n6) + (Nat.succ 0))) + n7) = (n0 + n1)) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) ∧ (∃ n8 : Nat, (((n2 * n8) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n2)) ∧ (∃ n8 : Nat, (((n2 * n8) + n4) = n1))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) ∧ (((n2 * n5) + n8) = n0))))) → ((((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) ∧ (((n2 * n6) + n8) = n1))))) → ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → (((n2 + n7) = (n3 + n4)) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) ∧ (((n2 * ((n5 + n6) + (Nat.succ 0))) + n7) = (n0 + n1))))))))))))))))) :=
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
