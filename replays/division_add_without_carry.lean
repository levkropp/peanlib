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
z
= 0 1
v n3
v n6
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n5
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
v n7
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
v n2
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
v n1
= 57 1
imp 2 58
s 57
+ 60 8
= 61 4
imp 62 12
all 63
imp 64 12
* 10 36
+ 66 8
= 67 24
imp 68 12
imp 65 69
imp 70 12
imp 71 12
all 72
imp 73 12
imp 15 74
imp 75 12
imp 59 76
imp 77 12
= 8 1
imp 2 79
* 10 57
+ 81 8
= 82 4
imp 83 12
imp 65 84
imp 85 12
imp 86 12
all 87
imp 88 12
imp 15 89
imp 90 12
imp 80 91
imp 92 12
+ 0 3
s 94
+ 95 8
= 96 10
imp 97 12
all 98
imp 99 12
+ 57 8
* 0 101
+ 3 36
+ 102 103
+ 4 10
= 104 105
imp 106 12
imp 100 107
imp 108 12
imp 100 109
imp 93 110
imp 78 111
imp 56 112
imp 35 113
all 114
all 115
all 116
all 117
all 118
all 119
all 120"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 190 94
imp 262 76
all 263
imp 264 76
= 17 0
= 5 0
imp 266 267
= 7 109
imp 269 76
all 270
imp 271 76
* 94 17
+ 273 1
= 274 109
imp 275 76
imp 272 276
imp 277 76
imp 278 76
all 279
imp 280 76
imp 265 281
imp 282 76
imp 268 283
imp 284 76
= 1 94
imp 266 286
= 7 94
imp 288 76
all 289
imp 290 76
* 94 1
+ 292 5
= 293 109
imp 294 76
all 295
imp 296 76
imp 297 76
imp 291 298
imp 299 76
imp 265 300
imp 301 76
imp 287 302
imp 303 76
+ 62 1
= 305 94
imp 306 76
imp 291 307
imp 308 76
imp 304 309
imp 285 310
imp 265 311
all 312
all 313
all 314
all 315
imp 304 306
imp 285 317
all 318
all 319
all 320
all 321
* 109 8
+ 94 17
+ 323 324
v n6
+ 326 206
= 325 327
+ 109 94
s 329
+ 330 1
= 331 206
imp 332 76
all 333
imp 334 76
hyp
mp 335 336 336
* 206 18
+ 338 329
= 339 1
+ 243 94
* 109 1
+ 342 17
+ 341 343
* 206 17
+ 345 109
* 206 5
+ 347 94
+ 346 348
= 349 1
+ 326 343
v n7
+ 352 348
+ 352 1
= 353 354
= 109 0
= 17 206
imp 356 357
= 190 206
imp 359 76
all 360
imp 361 76
* 206 1
+ 363 94
= 364 326
imp 365 76
all 366
imp 367 76
imp 368 76
imp 232 369
imp 370 76
imp 362 371
imp 372 76
imp 358 373
imp 374 76
imp 356 164
= 7 326
imp 377 76
all 378
imp 379 76
+ 347 1
= 381 326
imp 382 76
imp 380 383
imp 384 76
imp 385 76
all 386
imp 387 76
imp 362 388
imp 389 76
imp 376 390
imp 391 76
= 206 0
imp 393 267
= 190 326
imp 395 76
all 396
imp 397 76
= 7 352
imp 399 76
all 400
imp 401 76
* 326 17
+ 403 1
= 404 352
imp 405 76
imp 402 406
imp 407 76
imp 408 76
all 409
imp 410 76
imp 398 411
imp 412 76
imp 394 413
imp 414 76
= 1 326
imp 393 416
* 326 1
+ 418 5
= 419 352
imp 420 76
all 421
imp 422 76
imp 423 76
imp 380 424
imp 425 76
imp 398 426
imp 427 76
imp 417 428
imp 429 76
imp 430 382
imp 415 431
= 326 0
imp 433 267
= 190 352
imp 435 76
all 436
imp 437 76
v n8
= 7 439
imp 440 76
all 441
imp 442 76
* 352 17
+ 444 1
= 445 439
imp 446 76
imp 443 447
imp 448 76
imp 449 76
all 450
imp 451 76
imp 438 452
imp 453 76
imp 434 454
imp 455 76
= 1 352
imp 433 457
* 352 1
+ 459 5
= 460 439
imp 461 76
all 462
imp 463 76
imp 464 76
imp 402 465
imp 466 76
imp 438 467
imp 468 76
imp 458 469
imp 470 76
* 326 5
+ 472 1
= 473 352
imp 471 474
imp 456 475
all 476
v n9
= 274 478
imp 479 76
imp 272 480
imp 481 76
imp 482 76
all 483
imp 484 76
imp 265 485
imp 486 76
imp 268 487
imp 488 76
= 1 439
imp 266 490
= 293 478
imp 492 76
all 493
imp 494 76
imp 495 76
imp 291 496
imp 497 76
imp 265 498
imp 499 76
imp 491 500
imp 501 76
= 305 439
imp 502 503
imp 489 504
all 505
all 506
spec 321 206 336
spec 507 109 508
spec 477 1 509
spec 432 17 510
mp 392 511 336
mp 375 512 336
refl 351
law 514
subst 355 343 206 513 515
+ 1 348
= 349 517
= 94 326
imp 356 519
= 205 206
imp 521 76
all 522
imp 523 76
+ 363 109
= 525 352
imp 526 76
all 527
imp 528 76
imp 529 76
imp 524 530
imp 531 76
imp 362 532
imp 533 76
imp 520 534
imp 535 76
imp 356 267
+ 345 1
= 538 352
imp 539 76
imp 380 540
imp 541 76
imp 542 76
all 543
imp 544 76
imp 362 545
imp 546 76
imp 537 547
imp 548 76
imp 393 266
* 326 94
+ 551 1
= 552 439
imp 553 76
imp 402 554
imp 555 76
imp 556 76
all 557
imp 558 76
imp 398 559
imp 560 76
imp 550 561
imp 562 76
imp 393 457
= 419 439
imp 565 76
all 566
imp 567 76
imp 568 76
imp 380 569
imp 570 76
imp 398 571
imp 572 76
imp 564 573
imp 574 76
imp 575 539
imp 563 576
= 445 478
imp 578 76
imp 443 579
imp 580 76
imp 581 76
all 582
imp 583 76
imp 438 584
imp 585 76
imp 434 586
imp 587 76
imp 433 490
= 460 478
imp 590 76
all 591
imp 592 76
imp 593 76
imp 402 594
imp 595 76
imp 438 596
imp 597 76
imp 589 598
imp 599 76
= 473 439
imp 600 601
imp 588 602
all 603
v n10
= 274 605
imp 606 76
imp 272 607
imp 608 76
imp 609 76
all 610
imp 611 76
imp 265 612
imp 613 76
imp 268 614
imp 615 76
= 1 478
imp 266 617
= 293 605
imp 619 76
all 620
imp 621 76
imp 622 76
imp 291 623
imp 624 76
imp 265 625
imp 626 76
imp 618 627
imp 628 76
= 305 478
imp 629 630
imp 616 631
all 632
all 633
spec 321 326 336
spec 634 109 635
spec 604 5 636
spec 577 94 637
mp 549 638 336
mp 536 639 336
refl 344
law 641
subst 518 341 326 640 642
subst 350 351 327 516 643
* 1 109
* 5 109
+ 17 94
+ 646 647
+ 645 648
= 1 349
+ 646 94
+ 645 17
+ 651 652
* 17 206
+ 654 109
* 5 206
+ 656 94
+ 655 657
= 658 1
+ 645 647
+ 646 660
+ 656 1
+ 654 662
+ 654 1
+ 656 664
= 663 665
* 94 326
+ 667 8
+ 667 1
+ 5 669
= 668 670
all 671
spec 34 646 336
spec 672 645 673
spec 666 647 674
+ 94 652
+ 646 676
+ 109 657
+ 654 678
= 679 664
= 678 1
+ 645 324
+ 656 329
= 683 662
+ 1 109
= 110 685
spec 15 94 336
spec 686 17 687
refl 682
law 689
subst 684 324 647 688 690
+ 109 662
+ 656 110
= 692 693
+ 206 8
+ 206 1
+ 5 696
= 695 697
all 698
spec 34 94 336
spec 699 645 700
spec 694 17 701
subst 681 682 660 691 702
refl 677
law 704
subst 680 676 660 703 705
+ 655 1
+ 654 110
= 707 708
+ 667 5
+ 710 1
= 711 668
all 712
spec 23 646 336
spec 713 94 714
spec 709 652 715
subst 659 677 661 706 716
subst 659 661 649 675 717
+ 651 343
+ 655 348
= 720 707
+ 1 94
= 348 722
* 1 206
= 363 724
spec 59 109 336
spec 725 1 726
refl 343
law 728
subst 723 342 645 727 729
refl 719
law 731
subst 721 343 652 730 732
= 346 685
spec 725 5 726
refl 341
law 736
subst 734 243 646 735 737
subst 518 341 651 738 642
subst 350 719 653 733 739
subst 350 653 649 718 740
subst 650 344 649 741 642
+ 645 646
+ 743 647
+ 656 654
+ 745 1
= 746 665
* 17 326
+ 748 5
+ 749 1
+ 748 8
= 750 751
all 752
spec 23 645 336
spec 753 646 754
spec 747 647 755
+ 743 324
+ 745 329
= 758 746
refl 757
law 760
subst 759 324 647 688 761
+ 1 329
= 339 763
= 338 1
* 109 13
+ 5 17
* 206 767
= 768 1
+ 342 243
+ 347 345
= 771 1
+ 645 243
+ 656 345
= 774 662
refl 773
law 776
subst 775 243 646 735 777
+ 1 345
= 771 779
refl 770
law 781
subst 780 342 645 727 782
subst 772 773 743 778 783
* 206 8
+ 347 363
= 785 786
* 326 8
+ 472 418
= 788 789
all 790
spec 67 109 336
spec 791 1 792
spec 787 5 793
subst 769 770 743 784 794
= 338 363
= 25 42
spec 15 5 336
spec 797 1 798
refl 323
law 800
subst 796 8 13 799 801
subst 765 766 743 795 802
refl 325
law 804
subst 764 323 743 803 805
subst 340 757 744 762 806
subst 340 744 649 756 807
subst 340 649 344 742 808
subst 340 344 327 644 809
mp 328 337 810
intro 811
intro 812
intro 813
intro 814
intro 815
intro 816
gen 817
gen 818
gen 819
gen 820
gen 821
gen 822
gen 823
intro 824
imp 266 76
= 190 109
imp 827 76
all 828
imp 829 76
= 94 0
imp 831 266
+ 233 1
= 833 206
imp 834 76
imp 242 835
imp 836 76
imp 837 76
all 838
imp 839 76
imp 830 840
imp 841 76
imp 832 842
imp 843 76
= 1 109
imp 831 845
+ 342 5
= 847 206
imp 848 76
all 849
imp 850 76
imp 851 76
imp 272 852
imp 853 76
imp 830 854
imp 855 76
imp 846 856
imp 857 76
imp 858 278
imp 844 859
imp 830 860
= 538 326
imp 862 76
imp 380 863
imp 864 76
imp 865 76
all 866
imp 867 76
imp 362 868
imp 869 76
imp 537 870
imp 871 76
= 1 206
imp 356 873
+ 363 5
= 875 326
imp 876 76
all 877
imp 878 76
imp 879 76
imp 242 880
imp 881 76
imp 362 882
imp 883 76
imp 874 884
imp 885 76
imp 886 248
imp 872 887
imp 362 888
all 889
= 274 352
imp 891 76
imp 272 892
imp 893 76
imp 894 76
all 895
imp 896 76
imp 265 897
imp 898 76
imp 268 899
imp 900 76
imp 266 416
= 293 352
imp 903 76
all 904
imp 905 76
imp 906 76
imp 291 907
imp 908 76
imp 265 909
imp 910 76
imp 902 911
imp 912 76
= 305 326
imp 914 76
imp 291 915
imp 916 76
imp 913 917
imp 901 918
imp 265 919
all 920
all 921
spec 315 94 336
spec 922 17 923
spec 890 5 924
spec 861 1 925
= 0 17
imp 927 76
= 2 94
imp 929 76
all 930
imp 931 76
= 0 1
imp 933 76
imp 934 194
imp 84 935
spec 183 0 336
spec 936 17 937
spec 84 17 336
mp 932 938 939
refl 0
law 941
subst 164 0 17 336 942
mp 266 336 943
intro 944
mp 928 940 945
mp 265 926 946
mp 285 947 336
mp 304 948 336
mp 306 336 336
intro 950
intro 951
mp 308 949 952
intro 953
dne 954
mp 306 336 955
intro 956
+ 273 5
= 958 1
mp 287 336 336
intro 960
intro 961
mp 303 336 962
intro 963
dne 964
mp 266 965 336
spec 3 1 336
= 958 13
= 273 1
* 0 5
spec 49 5 336
* 1 17
= 273 972
refl 62
law 974
subst 973 17 0 336 975
subst 969 970 0 971 976
refl 305
law 978
subst 968 62 0 977 979
subst 959 2 1 967 980
subst 959 1 94 966 981
mp 306 336 982
intro 983
mp 826 957 984
intro 985
dne 986
intro 987
intro 988
gen 989
gen 990
gen 991
gen 992
mp 322 825 993
intro 994
mp 282 336 336
intro 996
intro 997
mp 284 336 998
intro 999
dne 1000
mp 265 1001 336
= 142 109
imp 1003 76
all 1004
imp 1005 76
= 958 109
imp 1007 76
imp 1006 1008
imp 1009 76
= 343 206
imp 1011 76
all 1012
imp 1013 76
imp 1014 76
imp 1006 1015
imp 1016 76
imp 232 1012
imp 1018 76
* 206 109
+ 1020 1
= 1021 326
imp 1022 76
imp 380 1023
imp 1024 76
= 94 1
= 5 17
imp 1027 76
imp 1026 1028
= 142 206
imp 1030 76
all 1031
imp 1032 76
+ 233 5
= 1034 206
imp 1035 76
imp 1033 1036
imp 1037 76
= 228 326
imp 1039 76
all 1040
imp 1041 76
+ 1020 17
= 1043 326
imp 1044 76
imp 1042 1045
imp 1046 76
= 109 5
imp 1048 251
imp 1049 76
imp 385 1050
imp 1047 1051
= 205 352
imp 1053 76
all 1054
imp 1055 76
* 326 206
+ 1057 94
= 1058 352
imp 1059 76
imp 1056 1060
imp 1061 76
imp 474 76
imp 402 1063
imp 1064 76
= 206 5
imp 1026 76
imp 1066 1067
imp 1068 76
imp 1065 1069
imp 1062 1070
all 1071
= 228 439
imp 1073 76
all 1074
imp 1075 76
* 352 326
+ 1077 17
= 1078 439
imp 1079 76
imp 1076 1080
imp 1081 76
* 352 5
+ 1083 1
= 1084 439
imp 1085 76
imp 443 1086
imp 1087 76
= 326 5
imp 1089 251
imp 1090 76
imp 1088 1091
imp 1082 1092
all 1093
all 1094
= 228 478
imp 1096 76
all 1097
imp 1098 76
* 439 94
+ 1100 17
= 1101 478
imp 1102 76
imp 1099 1103
imp 1104 76
= 7 478
imp 1106 76
all 1107
imp 1108 76
* 439 5
+ 1110 1
= 1111 478
imp 1112 76
imp 1109 1113
imp 1114 76
imp 1115 253
imp 1105 1116
all 1117
all 1118
all 1119
= 234 605
imp 1121 76
imp 232 1122
imp 1123 76
= 244 605
imp 1125 76
imp 242 1126
imp 1127 76
imp 1128 253
imp 1124 1129
all 1130
all 1131
all 1132
all 1133
spec 260 206 336
spec 1134 109 1135
spec 1120 94 1136
spec 1095 5 1137
spec 1072 1 1138
spec 1052 17 1139
mp 1038 1140 336
mp 1019 1141 336
mp 1027 336 336
intro 1143
intro 1144
mp 1029 1142 1145
intro 1146
dne 1147
subst 1025 5 17 1148 336
intro 1149
mp 232 336 336
mp 1011 1151 336
intro 1152
mp 1019 1150 1153
mp 238 336 1154
intro 1155
gen 1156
mp 1013 336 1157
intro 1158
dne 1159
intro 1160
mp 1014 336 336
intro 1162
intro 1163
mp 1016 336 1164
intro 1165
dne 1166
mp 1014 1161 1167
intro 1168
mp 1006 336 336
intro 1170
intro 1171
mp 1016 336 1172
intro 1173
dne 1174
mp 1006 1169 1175
intro 1176
= 5 109
imp 831 1178
imp 830 1017
imp 1180 76
imp 1179 1181
mp 1180 336 336
intro 1183
intro 1184
mp 1182 336 1185
intro 1186
dne 1187
mp 830 1188 336
mp 1017 1177 1189
intro 1190
mp 275 336 336
intro 1192
intro 1193
mp 277 336 1194
intro 1195
dne 1196
mp 275 1191 1197
intro 1198
mp 272 336 336
intro 1200
intro 1201
mp 277 336 1202
intro 1203
dne 1204
mp 272 1199 1205
intro 1206
mp 278 1207 336
mp 1010 336 1208
intro 1209
gen 1210
mp 280 1002 1211
intro 1212
dne 1213
intro 1214
intro 1215
intro 1216
gen 1217
gen 1218
gen 1219
gen 1220
mp 316 995 1221
intro 1222
= 206 166
imp 1224 76
all 1225
spec 195 109 336
= 190 227
imp 1228 76
all 1229
imp 1230 76
= 190 204
imp 1232 76
all 1233
imp 1234 76
= 205 5
imp 1236 76
all 1237
imp 1238 76
imp 1239 194
imp 1235 1240
= 190 17
imp 1242 76
all 1243
imp 1244 76
imp 90 194
imp 1245 1246
all 1247
spec 107 189 336
spec 1248 141 1249
spec 1241 109 1250
= 190 6
imp 1252 76
all 1253
imp 1254 76
imp 84 1255
spec 148 0 336
spec 1256 17 1257
mp 932 1258 939
mp 1231 1251 1259
intro 1151
intro 1261
mp 237 336 1262
intro 1263
dne 1264
mp 232 1260 1265
mp 362 1227 1266
= 109 17
imp 249 76
imp 1268 1269
imp 1270 76
= 205 6
imp 1272 76
all 1273
imp 1274 76
* 166 109
+ 1276 94
= 1277 326
imp 1278 76
imp 1275 1279
imp 1280 76
* 166 17
+ 1282 5
= 1283 326
imp 1284 76
imp 146 1285
imp 1286 76
= 95 206
imp 1288 76
all 1289
imp 1290 76
= 696 94
imp 1292 76
all 1293
imp 1294 76
+ 326 1
= 1296 5
imp 1297 76
all 1298
imp 1299 76
= 8 326
imp 1301 76
all 1302
imp 1303 76
= 206 1
imp 1304 1305
imp 1300 1306
spec 187 109 336
spec 1307 17 1308
= 228 141
imp 1310 76
all 1311
imp 1312 76
* 6 94
+ 1314 17
= 1315 352
+ 51 109
= 1317 352
= 8 109
imp 1319 76
all 1320
imp 1321 76
imp 1318 1322
imp 1316 1323
imp 1313 1324
= 205 227
imp 1326 76
all 1327
imp 1328 76
* 141 5
+ 1330 94
= 1331 439
* 141 1
+ 1333 206
= 1334 439
imp 1335 177
imp 1332 1336
imp 1329 1337
all 1338
+ 207 1
= 1340 204
imp 1341 76
all 1342
imp 1343 76
* 227 5
+ 1345 109
= 1346 478
* 227 1
+ 1348 17
= 1349 478
imp 1350 177
imp 1347 1351
imp 1344 1352
all 1353
all 1354
= 213 605
= 216 605
imp 1357 177
imp 1356 1358
imp 211 1359
all 1360
all 1361
all 1362
v n11
= 213 1364
= 216 1364
imp 1366 177
imp 1365 1367
imp 211 1368
all 1369
all 1370
all 1371
all 1372
spec 225 326 336
spec 1373 1 1374
spec 1363 5 1375
spec 1355 94 1376
spec 1339 17 1377
spec 1325 109 1378
mp 146 1379 336
mp 1284 1380 336
mp 1278 1381 336
mp 1295 1309 1382
= 1340 141
imp 1384 76
all 1385
imp 1386 76
* 6 206
+ 1388 109
= 1389 352
+ 51 17
= 1391 352
imp 1392 1304
imp 1390 1393
imp 1387 1394
s 326
+ 1396 1
= 1397 227
imp 1398 76
all 1399
imp 1400 76
+ 1330 206
= 1402 439
+ 1333 94
= 1404 439
imp 1405 177
imp 1403 1406
imp 1401 1407
all 1408
s 352
+ 1410 1
= 1411 204
imp 1412 76
all 1413
imp 1414 76
+ 1345 326
= 1416 478
imp 1417 1351
imp 1415 1418
all 1419
all 1420
spec 1363 94 1375
spec 1421 5 1422
spec 1409 109 1423
spec 1395 17 1424
mp 1275 1425 336
mp 1278 1426 336
mp 1284 1427 336
mp 1291 1383 1428
mp 1268 336 1429
+ 1276 5
= 1277 1431
= 685 42
imp 1433 1268
+ 1 206
= 1435 13
imp 1436 1066
all 1437
spec 46 94 336
spec 1438 5 1439
spec 1434 1276 1440
= 1389 1
= 352 1
= 1315 1391
refl 109
law 1445
subst 873 109 17 1429 1446
refl 1283
law 1448
subst 1444 17 109 1447 1449
= 1 1315
subst 1451 1283 326 336 1449
subst 1443 1283 1431 1450 1452
subst 1442 326 1431 1453 336
mp 1432 1441 1454
mp 249 1430 1455
intro 1456
intro 1457
mp 1284 336 336
intro 1459
intro 1460
mp 1286 336 1461
intro 1462
dne 1463
mp 1284 1458 1464
intro 1465
mp 146 336 336
intro 1467
intro 1468
mp 1286 336 1469
intro 1470
dne 1471
mp 146 1466 1472
intro 1473
= 228 5
imp 1475 76
all 1476
imp 1477 76
* 1 94
+ 1479 17
= 1480 352
imp 1481 76
imp 1478 1482
imp 1483 76
subst 1484 206 166 336 336
mp 1287 1474 1485
intro 1486
mp 1278 336 336
intro 1488
intro 1489
mp 1280 336 1490
intro 1491
dne 1492
mp 1278 1487 1493
intro 1494
mp 1275 336 336
intro 1496
intro 1497
mp 1280 336 1498
intro 1499
dne 1500
mp 1275 1495 1501
intro 1502
= 1340 5
imp 1504 76
all 1505
imp 1506 76
+ 724 109
= 1508 352
imp 1509 76
imp 1507 1510
imp 1511 76
subst 1512 206 166 336 336
mp 1281 1503 1513
mp 1271 336 1514
intro 1515
gen 1516
mp 1226 1267 1517
intro 1518
dne 1519
intro 1520
intro 1521
gen 1522
gen 1523
gen 1524
gen 1525
gen 1526
gen 1527
mp 261 1223 1528
intro 1529
* 207 17
+ 1531 109
s 1532
+ 1533 1
= 1534 1532
imp 1535 76
all 1536
imp 1537 76
spec 154 213 336
* 207 5
+ 1540 94
+ 1541 1
= 1542 1532
imp 1543 76
all 1544
imp 1545 76
= 1534 1541
imp 1547 76
all 1548
imp 1549 76
* 1396 94
+ 1551 206
s 1552
+ 1553 1
* 1396 17
+ 1555 109
= 1554 1556
imp 1557 76
all 1558
imp 1559 76
+ 1556 1
= 1561 5
imp 1562 76
all 1563
imp 1564 76
= 1554 5
imp 1566 76
all 1567
imp 1568 76
imp 1565 1569
imp 1560 1570
* 1410 109
+ 1572 326
s 1573
+ 1574 1
= 1575 17
imp 1576 76
all 1577
imp 1578 76
= 1575 5
imp 1580 76
all 1581
imp 1582 76
imp 90 1583
imp 1579 1584
all 1585
s 213
spec 107 1587 336
spec 1586 216 1588
spec 1571 213 1589
+ 1531 207
+ 1591 1
= 1592 1541
imp 1593 76
all 1594
imp 1595 76
= 1534 1591
imp 1597 76
all 1598
imp 1599 76
+ 1551 1396
= 1554 1601
imp 1602 76
all 1603
imp 1604 76
+ 1601 1
= 1606 5
imp 1607 76
all 1608
imp 1609 76
imp 1610 1569
imp 1605 1611
+ 212 204
spec 1586 1613 1588
spec 1612 216 1614
+ 1531 204
+ 1616 1
= 1617 1591
imp 1618 76
all 1619
imp 1620 76
= 1534 1616
imp 1622 76
all 1623
imp 1624 76
+ 1551 207
= 1554 1626
imp 1627 76
all 1628
imp 1629 76
+ 1626 1
= 1631 5
imp 1632 76
all 1633
imp 1634 76
imp 1635 1569
imp 1630 1636
+ 212 227
spec 1586 1638 1588
spec 1637 1613 1639
= 1587 1638
= 1533 1
imp 1642 1569
spec 92 1587 336
spec 1643 1638 1644
= 1 1616
addS 212 94
law 1647
refl 1638
law 1649
subst 1646 1638 1587 1648 1650
mp 1641 1645 1651
mp 1625 1640 1652
+ 1531 1
= 1654 1531
imp 1655 76
all 1656
imp 1657 76
+ 1551 1
= 1659 1551
imp 1660 76
all 1661
imp 1662 76
+ 1551 5
= 1631 1664
imp 1665 76
all 1666
imp 1667 76
imp 1507 1668
imp 1663 1669
+ 1572 1
= 1671 1572
imp 1672 76
all 1673
imp 1674 76
+ 1572 17
+ 1676 1
+ 1572 5
= 1677 1678
imp 1679 76
all 1680
imp 1681 76
imp 90 1682
imp 1675 1683
all 1684
s 439
* 1686 206
+ 1687 1
= 1688 94
imp 1689 76
all 1690
imp 1691 76
+ 1687 17
+ 1693 1
= 1694 117
imp 1695 76
all 1696
imp 1697 76
imp 90 1698
imp 1692 1699
all 1700
all 1701
spec 126 212 336
spec 1702 212 1703
spec 1685 227 1704
spec 1670 204 1705
spec 79 212 336
mp 1658 1706 1707
mp 211 1708 336
mp 1621 1653 1709
mp 1600 1615 1710
+ 1540 1
= 1712 1541
imp 1713 76
all 1714
imp 1715 76
= 1592 1540
imp 1717 76
all 1718
imp 1719 76
= 1606 1555
imp 1721 76
all 1722
imp 1723 76
+ 1555 1
= 1725 5
imp 1726 76
all 1727
imp 1728 76
imp 1729 1610
imp 1724 1730
+ 1572 1410
+ 1732 1
= 1733 17
imp 1734 76
all 1735
imp 1736 76
= 1733 5
imp 1738 76
all 1739
imp 1740 76
imp 90 1741
imp 1737 1742
all 1743
spec 107 1613 336
spec 1744 215 1745
spec 1731 216 1746
* 207 141
+ 1748 1
= 1749 1540
imp 1750 76
all 1751
imp 1752 76
= 1592 1748
imp 1754 76
all 1755
imp 1756 76
* 1396 227
= 1606 1758
imp 1759 76
all 1760
imp 1761 76
+ 1758 1
= 1763 5
imp 1764 76
all 1765
imp 1766 76
imp 1767 1610
imp 1762 1768
* 204 6
spec 1744 1770 1745
spec 1769 215 1771
= 1613 1770
= 1591 1
imp 1774 1610
spec 92 1613 336
spec 1775 1770 1776
= 1 1748
mulS 204 5
law 1779
refl 1770
law 1781
subst 1778 1770 1613 1780 1782
mp 1773 1777 1783
mp 1757 1772 1784
= 1340 207
imp 1786 76
all 1787
imp 1788 76
= 1397 1396
imp 1790 76
all 1791
imp 1792 76
* 1396 5
= 1763 1794
imp 1795 76
all 1796
imp 1797 76
imp 1478 1798
imp 1793 1799
= 1411 1410
imp 1801 76
all 1802
imp 1803 76
* 1410 17
+ 1805 1
* 1410 5
= 1806 1807
imp 1808 76
all 1809
imp 1810 76
imp 90 1811
imp 1804 1812
all 1813
+ 1686 1
= 1815 94
imp 1816 76
all 1817
imp 1818 76
* 1686 17
+ 1820 1
= 1821 130
imp 1822 76
all 1823
imp 1824 76
imp 90 1825
imp 1819 1826
all 1827
all 1828
spec 139 204 336
spec 1829 204 1830
spec 1814 6 1831
spec 1800 1 1832
spec 79 204 336
mp 1789 1833 1834
mp 159 1835 336
mp 1753 1785 1836
mp 1720 1747 1837
= 216 216
spec 1714 17 336
refl 216
law 1841
mp 1839 1840 1842
intro 1843
mp 1716 1838 1844
mp 1596 1711 1845
mp 1550 1590 1846
= 216 213
= 1541 1
imp 1849 1565
spec 92 216 336
spec 1850 213 1851
= 1 1532
refl 213
law 1854
subst 1853 213 206 336 1855
subst 1849 206 213 1856 336
mp 1848 1852 1857
mp 1546 1847 1858
mp 1538 1539 1859
intro 1860
imp 177 76
spec 202 1 336
spec 201 5 1863
mp 1862 1864 336
mp 159 1861 1865
intro 1866
dne 1867
intro 1868
intro 1869
intro 1870
gen 1871
gen 1872
gen 1873
gen 1874
gen 1875
gen 1876
mp 226 1530 1877
intro 1878
= 1 5
imp 1880 76
spec 183 1 336
spec 182 5 1882
imp 103 76
= 8 94
imp 1885 76
all 1886
imp 1887 76
imp 1884 1888
spec 179 5 336
spec 1889 1 1890
mp 173 1891 336
mp 177 1883 1892
imp 250 103
spec 92 5 336
spec 1894 1 1895
refl 1
law 1897
subst 1880 1 5 336 1898
mp 86 1896 1899
mp 90 336 1900
intro 1901
mp 1881 1893 1902
intro 1903
gen 1904
gen 1905
mp 203 1879 1906
intro 1907
spec 171 1 336
imp 194 934
spec 162 0 336
spec 1910 1 1911
mp 194 1912 336
subst 1880 1 0 336 1898
mp 933 1913 1914
intro 1915
mp 165 1909 1916
intro 1917
gen 1918
mp 196 1908 1919
intro 1920
= 142 17
imp 1922 76
all 1923
imp 1924 76
spec 154 5 336
= 228 17
imp 1927 76
all 1928
imp 1929 76
imp 90 1478
imp 1930 1931
= 205 17
imp 1933 76
all 1934
imp 1935 76
imp 90 1239
imp 1936 1937
all 1938
spec 107 6 336
spec 1939 1 1940
spec 1932 5 1941
imp 251 1478
imp 103 1943
spec 183 5 336
spec 1944 1 1945
mp 90 1946 336
mp 160 1947 336
mp 159 1942 1948
mp 177 1949 336
mp 1925 1926 1950
intro 1951
dne 1952
intro 1953
intro 1954
gen 1955
gen 1956
mp 188 1921 1957
intro 1958
mp 165 1909 336
= 205 94
imp 1961 76
all 1962
imp 1963 76
spec 1962 1 336
+ 204 5
= 1966 1
= 1 115
refl 117
law 1969
subst 1968 117 17 336 1970
refl 17
law 1972
subst 286 17 117 1971 1973
= 1966 110
= 1 17
refl 5
law 1977
subst 1976 5 166 336 1978
+ 189 722
+ 94 166
+ 109 6
= 1 1982
= 1982 1
+ 94 190
+ 189 5
+ 109 1986
= 1987 1
+ 189 95
+ 109 5
+ 189 1990
= 1991 190
spec 686 1 687
refl 1989
law 1994
subst 1992 95 722 1993 1995
+ 109 190
+ 189 110
= 1997 1998
spec 699 189 700
spec 1999 1 2000
subst 1988 1989 1980 1996 2001
= 1982 110
= 6 1
+ 1 189
spec 15 1 336
spec 14 189 2006
+ 5 189
= 1 2008
= 2008 1
+ 1 0
s 2011
+ 5 0
s 2013
= 2014 166
add0 1
law 2016
refl 2012
law 2018
subst 2015 2011 1 2017 2019
addS 1 0
law 2021
subst 2010 2012 166 2020 2022
refl 2005
law 2024
subst 2009 2005 166 2023 2025
subst 2004 2005 190 2007 2026
refl 1981
law 2028
subst 2003 166 190 2027 2029
subst 1984 1985 1980 2002 2030
subst 1983 1981 1980 2031 2029
+ 189 94
+ 2033 1
+ 189 109
+ 2035 5
= 2036 1
+ 2035 1
= 2038 1998
+ 1986 1
+ 189 8
= 2040 2041
all 2042
spec 23 189 336
spec 2043 94 2044
spec 2039 1 2045
subst 2037 1989 1980 1996 2046
= 1966 13
= 204 1
+ 94 189
spec 686 189 687
+ 109 189
= 1 2052
= 2052 1
+ 94 0
s 2055
+ 109 0
s 2057
= 2058 166
add0 94
law 2060
refl 2056
law 2062
subst 2059 2055 94 2061 2063
addS 94 0
law 2065
subst 2054 2056 227 2064 2066
refl 2050
law 2068
subst 2053 2050 227 2067 2069
subst 2049 2050 2033 2051 2070
refl 228
law 2072
subst 2048 227 2033 2071 2073
subst 1967 2034 1980 2047 2074
subst 1967 1980 1981 2032 2075
subst 1975 166 5 1979 2076
subst 1967 117 17 1974 2077
mp 1927 1965 2078
intro 2079
mp 1964 336 2080
intro 2081
gen 2082
mp 169 1960 2083
intro 2084
dne 2085
mp 1930 336 2086
intro 2087
= 94 95
= 1 2055
+ 17 0
add0 17
law 2092
refl 2091
law 2094
subst 2090 2091 17 2093 2095
subst 2089 0 1 1914 2096
subst 1026 25 5 336 2097
mp 37 336 2098
intro 2099
dne 2100
mp 1930 336 2101
intro 2102
mp 165 2088 2103
intro 2104
dne 2105
mp 1930 336 2106
intro 2107
gen 2108
mp 89 336 2109
intro 2110
dne 2111
intro 2112
intro 2113
gen 2114
gen 2115
mp 184 1959 2116
intro 2117
imp 159 76
= 8 141
imp 2120 76
all 2121
imp 2122 76
imp 2119 2123
all 2124
imp 179 2125
all 2126
imp 84 76
= 8 0
imp 2129 76
all 2130
imp 2131 76
imp 2128 2132
all 2133
ind 179
spec 84 1 336
mp 84 336 2136
intro 2137
dne 2138
intro 2139
gen 2140
mp 2134 2135 2141
= 25 227
imp 2143 76
all 2144
imp 2145 76
= 8 204
imp 2147 76
all 2148
imp 2149 76
spec 148 1 336
spec 147 17 2151
= 110 5
imp 2153 76
all 2154
imp 2155 76
imp 2156 76
imp 2157 1322
spec 2158 1 336
imp 2156 1275
spec 148 17 336
spec 2160 1 2161
mp 103 2162 336
subst 1239 166 5 1979 2163
mp 1930 336 2164
intro 2165
mp 1884 2159 2166
mp 1888 2152 2167
subst 2150 166 5 1979 2168
mp 2146 336 2169
intro 2170
gen 2171
mp 169 1960 2172
intro 2173
dne 2174
mp 2123 336 2175
intro 2176
= 8 227
imp 2178 76
all 2179
imp 2180 76
spec 84 6 336
subst 2181 0 1 1914 2182
mp 2123 336 2183
intro 2184
mp 165 2177 2185
intro 2186
dne 2187
intro 2188
gen 2189
intro 2190
gen 2191
mp 2127 2142 2192
mp 180 2118 2193
intro 2194
= 166 0
imp 2196 76
= 6 166
imp 2198 76
all 2199
imp 2200 76
imp 2197 2201
imp 171 2202
all 2203
= 0 0
imp 2205 76
= 0 166
imp 2207 76
all 2208
imp 2209 76
imp 2206 2210
ind 171
mp 2205 336 942
intro 2213
dne 2214
intro 2215
mp 2211 2212 2216
= 166 166
spec 2199 1 336
refl 166
law 2220
mp 2218 2219 2221
intro 2222
intro 2223
intro 2224
gen 2225
mp 2204 2217 2226
mp 172 2195 2227
intro 2228
mp 159 1942 336
spec 92 1 336
spec 91 5 2231
subst 1976 5 1 336 1978
mp 1880 2232 2233
mp 177 2230 2234
mp 1925 1926 2235
intro 2236
intro 2237
gen 2238
gen 2239
mp 163 2229 2240
intro 2241
nz 1
law 2243
+ 5 166
= 2245 2013
+ 1 6
= 2247 2011
= 6 0
imp 2248 2249
+ 1 141
= 2251 13
= 141 5
imp 2252 2253
all 2254
spec 46 166 336
spec 2255 0 2256
spec 2250 5 2257
+ 17 6
= 2259 1
+ 141 5
= 2261 1
= 1 2091
add0 5
law 2264
refl 2013
law 2266
subst 2263 2013 5 2265 2267
subst 2262 5 2013 2268 336
+ 189 13
= 1 2261
+ 189 17
+ 2272 5
= 2273 1
+ 189 18
= 2275 190
refl 2041
law 2277
subst 2276 8 13 799 2278
+ 2272 1
+ 189 25
= 2280 2281
spec 2043 5 2044
spec 2282 1 2283
subst 2274 2041 2270 2279 2284
= 2261 13
= 141 1
spec 797 189 798
+ 17 189
= 1 2289
= 2289 1
s 2091
= 2292 166
refl 2014
law 2294
subst 2293 2013 5 2265 2295
addS 5 0
law 2297
subst 2291 2014 6 2296 2298
refl 2008
law 2300
subst 2290 2008 6 2299 2301
subst 2287 2008 1986 2288 2302
refl 7
law 2304
subst 2286 6 1986 2303 2305
subst 2262 2040 2270 2285 2306
subst 2271 7 2270 2307 2305
+ 5 190
+ 17 1986
= 2310 1
+ 17 190
= 2312 2281
+ 94 8
+ 5 95
= 2314 2315
all 2316
spec 34 5 336
spec 2317 189 2318
spec 2313 1 2319
subst 2311 2041 2270 2279 2320
= 2259 25
refl 2245
law 2323
subst 2322 166 190 2027 2324
subst 2260 2309 2270 2321 2325
subst 2260 2270 7 2308 2326
subst 2260 7 2013 2269 2327
mp 2246 2258 2328
mp 2196 2244 2329
mp 76 336 2330
intro 2331
gen 2332
mp 152 336 2333
intro 2334
dne 2335
intro 2336
gen 2337
mp 155 2242 2338
intro 2339
spec 1311 1 336
+ 227 5
= 2342 166
= 1 117
refl 25
law 2345
subst 2344 25 5 336 2346
subst 1976 5 25 2347 1978
= 2342 1
+ 189 42
s 25
s 117
= 1 2352
= 2352 1
+ 42 189
+ 5 94
+ 2356 189
= 2357 1
+ 1 2272
= 2309 2041
spec 34 1 336
spec 33 189 2361
spec 2360 17 2362
+ 1 2289
+ 5 2050
= 2365 8
= 95 722
spec 15 17 336
spec 2367 189 2368
refl 2364
law 2370
subst 2366 2289 2272 2369 2371
+ 2356 1
= 2373 2315
spec 23 1 336
spec 22 17 2375
spec 2374 189 2376
subst 2358 2364 2359 2372 2377
subst 2358 2359 2350 2363 2378
s 42
= 1 2357
+ 42 0
s 2382
+ 2356 0
s 2384
= 2385 166
add0 42
law 2387
refl 2383
law 2389
subst 2386 2382 42 2388 2390
addS 42 0
law 2392
subst 2358 2383 2380 2391 2393
refl 2355
law 2395
subst 2381 2355 2380 2394 2396
= 2352 166
spec 2367 1 2368
refl 2351
law 2400
subst 2398 25 42 2399 2401
subst 2354 2380 2355 2397 2402
subst 2354 2355 2350 2379 2403
subst 2353 2351 2350 2404 2401
+ 2033 5
= 2406 1
+ 189 117
= 2408 190
refl 2281
law 2410
subst 2409 25 42 2399 2411
= 2034 1989
spec 2043 17 2044
spec 2413 1 2414
subst 2407 2281 2350 2412 2415
= 2342 13
= 227 1
= 1 2050
= 2050 1
= 2056 166
refl 2292
law 2422
subst 2421 2091 17 2093 2423
addS 17 0
law 2425
subst 2420 2292 141 2424 2426
refl 2289
law 2428
subst 2419 2289 141 2427 2429
subst 2418 2289 2272 2369 2430
refl 142
law 2432
subst 2417 141 2272 2431 2433
subst 2349 2280 2350 2416 2434
subst 2349 2350 2351 2405 2435
subst 2343 25 5 2348 2436
mp 143 2341 2437
intro 2438
mp 1313 336 2439
intro 2440
gen 2441
mp 89 336 2442
intro 2443
dne 2444
intro 2445
gen 2446
gen 2447
mp 149 2340 2448
intro 2449
* 206 94
+ 2451 1
= 2452 128
imp 2453 76
all 2454
imp 2455 76
* 326 109
+ 2457 1
= 2458 2451
imp 2459 76
all 2460
imp 2461 76
* 5 94
+ 2463 342
+ 2451 2464
= 2465 128
spec 2460 2464 336
* 17 109
+ 2468 57
+ 2457 2469
= 2470 1479
+ 206 5
+ 326 17
= 1 2473
refl 2472
law 2475
subst 2474 2472 109 336 2476
subst 873 109 2472 2477 1446
* 2473 5
+ 2468 2479
+ 2457 2480
* 2473 1
= 2481 2482
= 1 1990
refl 95
law 2485
subst 2484 95 17 336 2486
subst 286 17 95 2487 1973
= 2481 1
* 94 206
+ 2463 2490
+ 724 2491
+ 57 2492
* 2472 95
* 2473 1990
= 1 2495
= 2495 1
+ 5 206
* 2498 722
+ 17 326
+ 5 109
* 2500 2501
= 2502 1
+ 57 2463
+ 724 2490
+ 2504 2505
* 5 17
+ 2507 2468
* 5 326
* 109 326
+ 2509 2510
+ 2508 2511
= 2512 1
+ 2463 2505
+ 57 2514
+ 2468 2511
+ 2507 2516
+ 2507 1
= 2517 2518
+ 2509 1
+ 2468 2520
+ 2468 1
+ 2509 2522
= 2521 2523
+ 2490 8
+ 2490 1
+ 5 2526
= 2525 2527
all 2528
spec 34 2463 336
spec 2529 724 2530
spec 2524 2490 2531
refl 2515
law 2533
subst 2519 2514 2492 2532 2534
+ 2508 1
+ 2507 2522
= 2536 2537
* 17 94
+ 2539 5
+ 2540 1
+ 2539 8
= 2541 2542
all 2543
spec 23 57 336
spec 2544 2463 2545
spec 2538 2505 2546
subst 2513 2515 2493 2535 2547
* 5 722
* 206 722
+ 2549 2550
* 17 2501
* 326 2501
+ 2552 2553
= 2554 1
+ 2504 2550
+ 2508 2553
= 2557 2536
= 2553 1
+ 363 2451
+ 472 2457
= 2561 1
+ 724 2451
+ 2509 2457
= 2564 2520
* 1 326
= 418 2566
spec 59 206 336
spec 2567 94 2568
refl 2563
law 2570
subst 2565 2451 2490 2569 2571
+ 1 2457
= 2561 2573
spec 2567 1 2568
refl 2560
law 2576
subst 2574 363 724 2575 2577
subst 2562 2563 2505 2572 2578
* 352 8
+ 1083 459
= 2580 2581
all 2582
spec 67 206 336
spec 2583 1 2584
spec 790 94 2585
subst 2559 2560 2505 2579 2586
refl 2556
law 2588
subst 2558 2550 2505 2587 2589
+ 1 2553
= 2554 2591
= 2552 1
+ 52 2463
+ 62 2468
+ 1 2468
= 2595 2596
= 63 972
spec 59 5 336
spec 2598 1 2599
refl 2594
law 2601
subst 2597 52 57 2600 2602
* 94 8
+ 130 292
= 2604 2605
all 2606
spec 67 5 336
spec 2607 1 2608
spec 65 94 2609
subst 2593 2594 2504 2603 2610
refl 2551
law 2612
subst 2592 2549 2504 2611 2613
subst 2555 2556 2506 2590 2614
* 2500 1
+ 63 418
= 2616 2617
* 117 1
+ 292 52
= 2619 2620
all 2621
spec 73 5 336
spec 2622 206 2623
spec 2618 722 2624
subst 2503 2551 2506 2615 2625
subst 2503 2506 2493 2548 2626
* 2498 95
* 2500 1990
= 2629 2616
refl 2628
law 2631
subst 2630 95 722 1993 2632
* 1 1990
= 2495 2634
+ 1 326
= 1296 2636
spec 15 206 336
spec 2637 5 2638
refl 2494
law 2640
subst 2635 2472 2498 2639 2641
subst 2497 2628 2499 2633 2642
subst 2497 2499 2493 2627 2643
subst 2496 2494 2493 2644 2641
+ 724 2463
+ 57 2646
+ 2490 2647
+ 2509 2468
+ 2507 2649
+ 2510 2650
= 2651 1
+ 2490 2646
+ 57 2653
+ 2510 2649
+ 2507 2655
= 2656 2518
= 2655 1
+ 2490 2463
+ 724 2659
+ 2510 2468
+ 2509 2661
= 2662 2520
+ 2510 1
+ 1 2510
= 2664 2665
spec 15 2490 336
spec 2666 2463 2667
refl 2660
law 2669
subst 2663 2659 2491 2668 2670
+ 2510 2520
+ 2509 2664
= 2672 2673
* 206 352
+ 2675 8
+ 2675 1
+ 5 2677
= 2676 2678
all 2679
spec 34 2490 336
spec 2680 724 2681
spec 2674 2463 2682
subst 2658 2660 2492 2671 2683
refl 2654
law 2685
subst 2657 2653 2492 2684 2686
+ 2510 2518
+ 2507 2664
= 2688 2689
spec 2680 57 2681
spec 2690 2646 2691
subst 2652 2654 2493 2687 2692
* 2472 1
+ 2463 2694
+ 2490 2695
+ 2510 2480
= 2697 2664
= 2480 1
+ 57 724
+ 2463 2700
+ 2507 2509
+ 2468 2702
= 2703 1
+ 2463 724
+ 57 2705
+ 2468 2509
+ 2507 2707
= 2708 2518
= 2522 2596
spec 15 2463 336
spec 2710 724 2711
refl 2706
law 2713
subst 2709 2705 2646 2712 2714
+ 2468 2518
= 2716 2537
spec 2529 57 2530
spec 2717 724 2718
subst 2704 2706 2647 2715 2719
= 2480 2522
= 2479 1
* 2498 1
* 2500 5
= 2724 1
+ 52 363
+ 62 472
= 2727 1
+ 57 363
+ 2507 472
= 2730 2518
refl 2729
law 2732
subst 2731 363 724 2575 2733
+ 1 472
= 2727 2735
refl 2726
law 2737
subst 2736 52 57 2600 2738
subst 2728 2729 2700 2734 2739
spec 2618 1 2624
subst 2725 2726 2700 2740 2741
= 2479 57
refl 2694
law 2744
subst 2743 2472 2498 2639 2745
subst 2722 2723 2700 2742 2746
refl 2695
law 2748
subst 2721 2694 2700 2747 2749
subst 2699 2701 2647 2720 2750
refl 2696
law 2752
subst 2698 2695 2647 2751 2753
+ 1 2480
= 2481 2755
+ 2451 2695
refl 2757
law 2758
subst 2756 2451 2490 2569 2759
subst 2489 2696 2648 2754 2760
subst 2489 2648 2493 2693 2761
subst 2489 2493 2494 2645 2762
subst 2483 95 17 2488 2763
subst 2471 2472 109 2478 2764
mp 2466 2467 2765
intro 2766
mp 2462 336 2767
intro 2768
gen 2769
mp 98 336 2770
intro 2771
dne 2772
mp 2456 336 2773
intro 2774
gen 2775
mp 113 336 2776
intro 2777
dne 2778
intro 2779
intro 2780
gen 2781
gen 2782
gen 2783
gen 2784
mp 140 2450 2785
intro 2786
+ 206 94
+ 2788 1
= 2789 115
imp 2790 76
all 2791
imp 2792 76
+ 326 109
+ 2794 1
= 2795 2788
imp 2796 76
all 2797
imp 2798 76
+ 2788 8
= 2800 115
spec 2797 8 336
+ 2794 18
= 2803 722
+ 2473 1
= 2803 2805
= 2803 1
+ 94 206
+ 5 2808
+ 1 2809
+ 2472 95
+ 2473 1990
= 1 2812
= 2812 1
+ 2498 722
+ 2500 2501
= 2816 1
+ 1 2808
+ 5 2818
spec 2317 1 2318
spec 32 2808 2820
+ 206 722
+ 5 2822
+ 326 2501
+ 17 2824
= 2825 25
= 2824 1
+ 1 2788
+ 5 2794
= 2829 8
spec 2637 94 2638
refl 2828
law 2832
subst 2830 2788 2808 2831 2833
+ 326 8
+ 5 1296
= 2835 2836
+ 352 8
+ 5 354
= 2838 2839
all 2840
spec 34 206 336
spec 2841 1 2842
spec 2837 94 2843
subst 2827 2828 2818 2834 2844
refl 2823
law 2846
subst 2826 2822 2818 2845 2847
+ 2500 1
+ 17 1296
= 2849 2850
+ 117 1
= 2852 2314
all 2853
spec 23 5 336
spec 2854 206 2855
spec 2851 722 2856
subst 2817 2823 2819 2848 2857
subst 2817 2819 2810 2821 2858
+ 2498 95
+ 2500 1990
= 2861 2849
refl 2860
law 2863
subst 2862 95 722 1993 2864
+ 1 1990
= 2812 2866
refl 2811
law 2868
subst 2867 2472 2498 2639 2869
subst 2814 2860 2815 2865 2870
subst 2814 2815 2810 2859 2871
subst 2813 2811 2810 2872 2869
+ 2808 13
+ 109 326
+ 2875 767
= 2876 1
+ 1 2498
+ 94 2878
+ 5 2500
+ 109 2880
= 2881 1
+ 94 2498
+ 1 2883
+ 109 2500
+ 5 2885
= 2886 8
+ 109 25
+ 17 110
= 2888 2889
spec 699 5 700
spec 2890 206 2891
refl 2884
law 2893
subst 2887 2883 2809 2892 2894
+ 109 8
+ 5 110
= 2896 2897
spec 699 1 700
spec 2898 2498 2899
subst 2882 2884 2810 2895 2900
+ 206 13
+ 94 2902
+ 326 767
+ 109 2904
= 2905 110
= 2904 1
+ 1 2472
+ 5 2473
= 2909 8
refl 2908
law 2911
subst 2910 2472 2498 2639 2912
spec 2837 5 2843
subst 2907 2908 2878 2913 2914
refl 2903
law 2916
subst 2906 2902 2878 2915 2917
+ 2875 1
+ 109 1296
= 2919 2920
+ 2472 1
= 2922 695
all 2923
spec 23 94 336
spec 2924 206 2925
spec 2921 13 2926
subst 2877 2903 2879 2918 2927
subst 2877 2879 2810 2901 2928
+ 2808 8
+ 2875 18
= 2931 2919
refl 2930
law 2933
subst 2932 8 13 799 2934
+ 1 18
= 2803 2936
refl 2800
law 2938
subst 2937 2788 2808 2831 2939
subst 2807 2930 2874 2935 2940
subst 2807 2874 2810 2929 2941
subst 2807 2810 2811 2873 2942
subst 2806 95 17 2488 2943
subst 2804 2472 109 2478 2944
mp 2801 2802 2945
intro 2946
mp 2799 336 2947
intro 2948
gen 2949
mp 98 336 2950
intro 2951
dne 2952
mp 2793 336 2953
intro 2954
gen 2955
mp 113 336 2956
intro 2957
dne 2958
intro 2959
intro 2960
gen 2961
gen 2962
gen 2963
gen 2964
mp 127 2787 2965
intro 2966
= 110 17
imp 2968 76
all 2969
imp 2970 76
= 2896 17
spec 1293 8 336
+ 206 18
= 2974 1
= 2974 13
+ 206 17
= 1 2977
refl 1990
law 2979
subst 2978 1990 94 336 2980
refl 94
law 2982
subst 845 94 1990 2981 2983
+ 1 2501
+ 1990 1
+ 2977 5
= 1 2987
= 2987 1
+ 2501 1
+ 17 206
+ 2991 5
= 2992 1
+ 5 685
spec 32 109 2820
+ 17 2472
= 2996 25
= 696 1435
spec 15 109 336
spec 2998 1 2999
refl 2897
law 3001
subst 2997 110 685 3000 3002
+ 2991 1
+ 17 696
= 3004 3005
spec 2854 109 2855
spec 3006 1 3007
subst 2993 2897 2994 3003 3008
subst 2993 2994 2985 2995 3009
= 2987 13
spec 2998 5 2999
refl 2986
law 3013
subst 3011 1990 2501 3012 3014
subst 2989 2990 2985 3010 3015
subst 2988 2986 2985 3016 3014
+ 109 13
+ 206 767
= 3019 1
+ 5 2977
= 3021 8
refl 2866
law 3023
subst 3022 1990 2501 3012 3024
all 2837
spec 34 109 336
spec 3026 1 3027
spec 698 5 3028
subst 3020 2866 2985 3025 3029
= 2974 696
refl 2896
law 3032
subst 3031 8 13 799 3033
subst 2975 3018 2985 3030 3034
subst 2975 2985 2986 3017 3035
subst 2976 1990 94 2984 3036
subst 2975 95 17 2488 3037
mp 2972 2973 3038
intro 3039
mp 1295 336 3040
intro 3041
gen 3042
mp 98 336 3043
intro 3044
dne 3045
mp 2971 336 3046
intro 3047
gen 3048
mp 98 336 3049
intro 3050
dne 3051
intro 3052
intro 3053
gen 3054
gen 3055
gen 3056
mp 108 2967 3057
intro 3058
= 2013 1
spec 88 0 336
= 2091 1
subst 3062 5 1 336 2265
mp 3060 3061 3063
intro 3064
intro 3065
gen 3066
gen 3067
mp 93 3059 3068
intro 3069
spec 82 1 336
mp 3 3071 967
intro 3072
gen 3073
mp 85 3070 3074
intro 3075
= 2011 1
spec 77 0 336
mp 3077 3078 2017
intro 3079
gen 3080
mp 80 3076 3081
intro 3082
* 324 5
= 3084 1
* 1 18
* 5 324
= 3087 1
+ 972 57
+ 2463 2507
= 3090 1
+ 63 57
+ 130 2507
+ 130 1
= 3093 3094
spec 59 1 336
spec 58 5 3096
refl 3092
law 3098
subst 3095 57 52 3097 3099
+ 1 2507
= 3090 3101
spec 58 17 3096
refl 3089
law 3104
subst 3102 972 63 3103 3105
subst 3091 3092 70 3100 3106
* 5 95
+ 2463 52
= 3108 3109
spec 67 1 336
spec 66 17 3111
spec 3110 5 3112
subst 3088 3089 70 3107 3113
* 324 1
* 1 324
= 3115 3116
spec 59 18 336
spec 3117 1 3118
subst 3085 3086 70 3114 3119
gen 3120
gen 3121
gen 3122
mp 74 3083 3123
intro 3124
* 17 2245
* 17 166
+ 62 3127
= 3126 3128
imp 65 3129
all 3130
* 5 2011
* 5 0
+ 52 3133
= 3132 3134
ind 65
* 17 2013
= 3137 1
= 62 1
+ 52 0
+ 62 0
= 3141 305
* 17 0
= 1 3143
mul0 5
law 3145
refl 3133
law 3147
subst 3144 3133 0 3146 3148
refl 3140
law 3150
subst 3142 0 3133 3149 3151
= 1 3141
add0 52
law 3154
subst 3153 3140 52 3155 3151
subst 3139 3140 3134 3152 3156
= 3137 63
refl 3132
law 3159
subst 3158 2011 1 2017 3160
subst 3138 52 3134 3157 3161
mp 3135 3136 3162
* 94 2259
= 3164 1
* 17 9
s 18
* 94 3167
= 3168 1
+ 61 17
* 94 18
+ 3171 94
= 3172 1
+ 64 17
+ 273 130
+ 3175 94
= 3176 1
+ 63 17
+ 62 3178
+ 130 94
+ 273 3180
= 3181 274
* 94 6
= 1 3183
mulS 17 1
law 3185
refl 3127
law 3187
subst 3184 3127 3178 3186 3188
refl 3179
law 3190
subst 3182 3178 3127 3189 3191
+ 3175 1
+ 273 3094
= 3193 3194
+ 1034 1
+ 233 8
= 3196 3197
all 3198
spec 23 62 336
spec 3199 63 3200
spec 3195 17 3201
subst 3177 3179 3128 3192 3202
= 3172 722
refl 3170
law 3205
subst 3204 61 64 336 3206
subst 3173 3174 3128 3203 3207
mulS 17 8
law 3209
subst 3169 3170 3128 3208 3210
= 3164 292
addS 5 1
law 3213
refl 3126
law 3215
subst 3212 2245 9 3214 3216
subst 3165 3166 3128 3211 3217
intro 3218
gen 3219
mp 3131 3163 3220
gen 3221
gen 3222
mp 68 3125 3223
intro 3224
* 5 166
* 166 5
= 3226 3227
imp 58 3228
all 3229
* 1 0
= 3231 48
ind 58
= 3133 1
= 1 970
spec 49 1 336
refl 48
law 3237
subst 3235 48 0 3236 3238
mul0 1
law 3240
subst 3234 0 48 3239 3241
mp 3232 3233 3242
* 17 6
= 3244 1
+ 52 5
+ 62 17
= 3247 1
+ 57 5
* 6 17
= 1 3250
spec 55 1 336
spec 54 5 3252
refl 3227
law 3254
subst 3251 3227 3249 3253 3255
= 3247 42
refl 3246
law 3258
subst 3257 52 57 336 3259
subst 3248 3249 3227 3256 3260
mulS 5 1
law 3262
subst 3245 3246 3227 3261 3263
intro 3264
gen 3265
mp 3230 3243 3266
gen 3267
mp 60 3225 3268
intro 3269
* 6 166
+ 3226 166
= 3271 3272
imp 54 3273
all 3274
* 166 0
+ 3231 0
= 3276 3277
ind 54
* 6 0
= 3280 1
+ 3133 0
= 1 3282
add0 3231
law 3284
refl 3277
law 3286
subst 3283 3277 3231 3285 3287
= 1 3133
refl 3231
law 3290
subst 3289 3231 0 3241 3291
subst 933 3231 3277 3288 3292
mul0 166
law 3294
subst 3281 0 3277 3293 3295
mp 3278 3279 3296
* 141 6
= 3298 1
+ 51 6
+ 1330 141
= 3301 1
+ 53 6
+ 62 5
+ 3304 141
= 3305 1
+ 53 5
s 3307
+ 3304 17
s 3309
= 3310 1
+ 3246 1
s 3312
+ 3247 5
s 3314
= 3315 1
+ 3246 166
+ 3247 6
= 3318 2247
= 1 3244
refl 3226
law 3321
subst 3320 3226 3246 3263 3322
refl 3317
law 3324
subst 3319 3246 3226 3323 3325
= 1 3318
addS 3246 1
law 3328
subst 3327 3317 3313 3329 3325
subst 3316 3317 3272 3326 3330
= 3310 166
+ 3304 1
+ 305 5
= 3333 3334
+ 958 1
+ 274 5
= 3336 3337
all 3338
spec 29 52 336
spec 3339 1 3340
spec 3335 5 3341
refl 3308
law 3343
subst 3332 3307 3312 3342 3344
subst 3311 3313 3272 3331 3345
addS 53 5
law 3347
subst 3306 3308 3272 3346 3348
= 3301 2251
refl 3300
law 3351
subst 3350 51 53 336 3352
subst 3302 3303 3272 3349 3353
mulS 6 1
law 3355
subst 3299 3300 3272 3354 3356
intro 3357
gen 3358
mp 3275 3297 3359
gen 3360
mp 56 3270 3361
intro 3362
* 0 166
= 3364 0
imp 49 3365
all 3366
* 0 0
= 3368 0
ind 49
mul0 0
law 3371
mp 3369 3370 3372
* 0 6
= 3374 1
+ 48 0
+ 970 0
= 3377 1
add0 48
law 3379
subst 3378 48 0 336 3380
mulS 0 1
law 3382
subst 3375 3376 0 3381 3383
intro 3384
gen 3385
mp 3367 3373 3386
mp 50 3363 3387
intro 3388
= 95 25
= 94 17
imp 3390 3391
= 110 8
imp 3393 1048
all 3394
spec 40 17 336
spec 3395 5 3396
spec 3392 1 3397
= 117 1
= 2356 1
spec 14 5 2006
subst 3400 13 8 3401 336
subst 3399 42 8 3402 2399
mp 36 3398 3403
intro 3404
gen 3405
gen 3406
gen 3407
mp 47 3389 3408
intro 3409
+ 17 166
= 3411 2245
imp 3412 37
imp 38 3413
all 3414
= 2013 2011
imp 3416 86
ind 38
subst 3062 2011 1 2017 336
subst 250 2013 1 3419 2268
intro 3420
mp 3417 3418 3421
= 2351 9
inj 25 8
law 3424
+ 94 6
= 3426 1
subst 3427 2245 9 3214 336
= 1 3426
addS 17 1
law 3430
refl 3411
law 3432
subst 3429 3411 2351 3431 3433
subst 2354 3411 9 3428 3434
mp 3423 3425 3435
mp 36 336 3436
intro 3437
intro 3438
gen 3439
mp 3415 3422 3440
gen 3441
gen 3442
mp 41 3410 3443
intro 3444
+ 94 18
= 3446 1
+ 324 5
= 3448 1
+ 767 1
+ 647 1
+ 17 95
= 3451 3452
spec 2854 17 2855
spec 3453 1 3454
= 3448 13
spec 2367 5 2368
refl 19
law 3458
subst 3456 18 767 3457 3459
subst 3449 3450 31 3455 3460
= 1 3448
+ 324 1
+ 94 25
= 3463 3464
= 2986 2896
all 3466
spec 23 17 336
spec 3467 5 3468
spec 3465 1 3469
subst 3462 19 20 3470 3459
subst 3447 19 31 3461 3471
gen 3472
gen 3473
gen 3474
mp 35 3445 3475
intro 3476
+ 17 13
+ 117 17
= 1 3479
spec 3467 1 3468
spec 2853 5 3481
refl 26
law 3483
subst 3480 26 3478 3482 3484
= 3446 95
refl 20
law 3487
subst 3486 8 13 799 3488
subst 3447 3478 26 3485 3489
subst 3449 20 26 3490 3470
gen 3491
gen 3492
gen 3493
mp 30 3477 3494
intro 3495
+ 18 166
+ 17 2245
= 3497 3498
imp 21 3499
all 3500
+ 8 0
+ 5 2011
= 3502 3503
ind 21
+ 18 0
= 3506 1
= 18 25
= 1 2013
refl 2011
law 3510
subst 3509 2011 1 2017 3511
refl 8
law 3513
subst 3508 1 2011 3512 3514
add0 8
law 3516
subst 3507 8 3503 3515 3517
mp 3504 3505 3518
+ 324 6
= 3520 1
s 19
s 3448
= 3523 1
s 20
s 3446
= 3526 1
+ 17 9
+ 94 3167
= 3529 95
= 1 2259
subst 3531 2245 9 3214 2324
refl 3528
law 3533
subst 3530 9 2245 3532 3534
= 1 3529
addS 17 8
law 3537
subst 3536 3528 3525 3538 3534
subst 3527 3528 3498 3535 3539
= 3523 166
refl 3522
law 3542
subst 3541 19 20 336 3543
subst 3524 3525 3498 3540 3544
addS 18 1
law 3546
subst 3521 3522 3498 3545 3547
intro 3548
gen 3549
mp 3501 3519 3550
gen 3551
gen 3552
mp 24 3496 3553
intro 3554
+ 166 5
= 2245 3556
imp 14 3557
all 3558
= 2011 2
ind 14
+ 0 5
= 1 3562
refl 2
law 3564
subst 3563 2 1 967 3565
subst 3060 1 2 3566 2017
mp 3560 3561 3567
= 3167 1
s 13
+ 6 17
= 1 3571
spec 11 1 336
spec 10 5 3573
refl 3556
law 3575
subst 3572 3556 3570 3574 3576
= 3167 166
refl 9
law 3579
subst 3578 8 13 336 3580
subst 3569 3570 3556 3577 3581
subst 2260 9 3556 3582 3214
intro 3583
gen 3584
mp 3559 3568 3585
gen 3586
mp 16 3555 3587
intro 3588
+ 6 166
s 2245
= 3590 3591
imp 10 3592
all 3593
+ 166 0
= 3595 2012
ind 10
+ 6 0
= 3598 1
subst 2198 1 2011 3512 2221
add0 166
law 3601
subst 3599 166 2012 3600 3602
mp 3596 3597 3603
+ 141 6
= 3605 1
s 7
s 2261
= 3608 1
s 9
s 3167
= 3611 166
refl 3610
law 3613
subst 3612 9 2245 3532 3614
= 3608 166
refl 3607
law 3617
subst 3616 7 9 336 3618
subst 3609 3610 3591 3615 3619
addS 6 1
law 3621
subst 3606 3607 3591 3620 3622
intro 3623
gen 3624
mp 3594 3604 3625
gen 3626
mp 12 3589 3627
intro 3628
+ 0 166
= 3630 166
imp 3 3631
all 3632
+ 0 0
= 3634 0
ind 3
add0 0
law 3637
mp 3635 3636 3638
+ 0 6
= 3640 1
s 2
s 3562
= 3643 166
refl 3642
law 3645
subst 3644 2 1 336 3646
addS 0 1
law 3648
subst 3641 3642 166 3647 3649
intro 3650
gen 3651
mp 3633 3639 3652
mp 4 3629 3653"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n2 = 0) → (n3 = n0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((n2 * n7) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((n2 * n7) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((((n2 * n5) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((((n2 * n6) + n7) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = n2) → False)) → False) → ((((n2 * (n5 + n6)) + (n3 + n4)) = (n0 + n1)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n2 = 0) → (n3 = n0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) ∧ (∃ n7 : Nat, (((n2 * n7) + n3) = n0))))) → ((((n2 = 0) → (n4 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) ∧ (∃ n7 : Nat, (((n2 * n7) + n4) = n1))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) ∧ (((n2 * n5) + n7) = n0))))) → ((((n2 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) ∧ (((n2 * n6) + n7) = n1))))) → ((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = n2)) ∧ (((n2 * (n5 + n6)) + (n3 + n4)) = (n0 + n1))))))))))))))) :=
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
