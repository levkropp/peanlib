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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
* 10 0
+ 11 2
= 12 4
imp 13 6
imp 9 14
imp 15 6
z
= 10 17
= 0 17
imp 18 19
s 17
+ 21 2
= 22 4
imp 23 6
all 24
imp 25 6
v n4
= 3 27
imp 28 6
all 29
imp 30 6
* 4 10
+ 32 2
= 33 27
imp 34 6
imp 31 35
imp 36 6
imp 37 6
all 38
imp 39 6
imp 26 40
imp 41 6
imp 20 42
imp 43 6
imp 16 44
all 45
all 46
all 47
all 48"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 118 5
imp 132 89
all 133
imp 134 89
imp 94 89
imp 135 136
all 137
all 138
+ 51 1
= 140 102
imp 141 89
all 142
imp 143 89
v n4
= 7 145
imp 146 89
all 147
imp 148 89
* 102 17
+ 150 1
= 151 145
imp 152 89
imp 149 153
imp 154 89
imp 155 89
all 156
imp 157 89
imp 144 158
= 17 0
= 5 0
imp 160 161
hyp
= 0 17
= 140 5
imp 165 89
all 166
imp 167 89
= 0 1
imp 169 89
imp 168 170
spec 138 0 163
spec 171 17 172
= 7 102
imp 174 89
all 175
imp 176 89
= 140 6
imp 178 89
all 179
imp 180 89
= 140 117
imp 182 89
all 183
imp 184 89
imp 135 168
imp 185 186
= 140 17
imp 188 89
all 189
imp 190 89
imp 98 168
imp 191 192
all 193
s 1
spec 115 51 163
spec 194 195 196
spec 187 17 197
imp 92 181
spec 124 0 163
spec 199 1 200
spec 92 1 163
mp 92 201 202
mp 181 198 203
+ 69 1
= 205 102
imp 206 89
imp 177 207
mp 177 163 163
intro 209
intro 210
mp 208 163 211
intro 212
dne 213
mp 177 204 214
mp 144 173 215
= 1 102
refl 17
law 218
subst 217 17 0 163 219
mp 164 216 220
intro 221
dne 222
intro 223
mp 162 163 224
imp 208 89
spec 156 1 163
mp 226 227 163
intro 228
intro 229
mp 159 225 230
intro 231
intro 232
gen 233
gen 234
gen 235
gen 236
intro 237
= 118 17
imp 239 89
all 240
imp 241 89
spec 130 5 163
= 8 17
imp 244 89
all 245
imp 246 89
s 102
+ 248 1
= 249 17
imp 250 89
all 251
imp 252 89
= 249 5
imp 254 89
all 255
imp 256 89
imp 98 257
imp 253 258
s 145
+ 260 1
= 261 17
imp 262 89
all 263
imp 264 89
= 261 5
imp 266 89
all 267
imp 268 89
imp 98 269
imp 265 270
all 271
spec 115 6 163
spec 272 1 273
spec 259 5 274
mp 135 275 163
= 1 5
spec 100 1 163
spec 99 5 278
= 1 17
refl 5
law 281
subst 280 5 1 163 282
mp 277 279 283
mp 247 276 284
mp 242 243 285
intro 286
intro 287
gen 288
gen 289
mp 139 238 290
intro 291
= 195 0
nz 1
law 294
+ 5 195
+ 5 0
= 296 297
+ 1 6
+ 1 0
= 299 300
= 6 0
imp 301 302
+ 1 117
= 304 13
= 117 5
imp 305 306
all 307
spec 46 195 163
spec 308 0 309
spec 303 5 310
+ 17 6
= 312 1
+ 117 5
= 314 1
+ 17 0
= 1 316
add0 5
law 318
refl 297
law 320
subst 317 297 5 319 321
subst 315 5 297 322 163
+ 51 13
= 1 314
+ 51 5
+ 326 1
+ 51 17
+ 328 5
= 329 1
+ 51 8
+ 51 18
= 332 140
= 25 42
spec 15 5 163
spec 334 1 335
refl 331
law 337
subst 333 8 13 336 338
+ 328 1
+ 51 25
= 340 341
= 327 331
all 343
spec 23 51 163
spec 344 5 345
spec 342 1 346
subst 330 331 324 339 347
= 314 13
= 117 1
+ 5 51
spec 334 51 335
+ 17 51
= 1 353
= 353 1
s 297
s 316
= 357 195
refl 356
law 359
subst 358 297 5 319 360
addS 5 0
law 362
subst 355 356 6 361 363
refl 351
law 365
subst 354 351 6 364 366
subst 350 351 326 352 367
refl 7
law 369
subst 349 6 326 368 370
subst 315 327 324 348 371
subst 325 7 324 372 370
+ 5 140
+ 17 326
= 375 1
+ 17 140
= 377 341
+ 102 8
+ 5 103
= 379 380
all 381
spec 34 5 163
spec 382 51 383
spec 378 1 384
subst 376 331 324 339 385
= 312 25
= 6 1
+ 1 51
spec 15 1 163
spec 14 51 390
= 1 351
= 351 1
s 300
= 356 195
add0 1
law 396
refl 394
law 398
subst 395 300 1 397 399
addS 1 0
law 401
subst 393 394 195 400 402
refl 389
law 404
subst 392 389 195 403 405
subst 388 389 140 391 406
refl 296
law 408
subst 387 195 140 407 409
subst 313 374 324 386 410
subst 313 324 7 373 411
subst 313 7 297 323 412
mp 298 311 413
mp 293 295 414
mp 89 163 415
intro 416
gen 417
mp 128 163 418
intro 419
dne 420
intro 421
gen 422
mp 131 292 423
intro 424
= 249 117
imp 426 89
all 427
imp 428 89
spec 427 1 163
+ 248 5
= 431 195
+ 102 5
= 1 433
refl 25
law 435
subst 434 25 5 163 436
subst 280 5 25 437 282
= 431 1
+ 51 42
s 25
s 433
= 1 442
= 442 1
+ 42 51
+ 5 102
+ 446 51
= 447 1
+ 1 328
= 374 331
spec 34 1 163
spec 33 51 451
spec 450 17 452
+ 1 353
+ 102 51
+ 5 455
= 456 8
+ 1 102
= 103 458
spec 15 17 163
spec 459 51 460
refl 454
law 462
subst 457 353 328 461 463
+ 446 1
= 465 380
spec 23 1 163
spec 22 17 467
spec 466 51 468
subst 448 454 449 464 469
subst 448 449 440 453 470
s 42
= 1 447
+ 42 0
s 474
+ 446 0
s 476
= 477 195
add0 42
law 479
refl 475
law 481
subst 478 474 42 480 482
addS 42 0
law 484
subst 448 475 472 483 485
refl 445
law 487
subst 473 445 472 486 488
= 442 195
spec 459 1 460
refl 441
law 492
subst 490 25 42 491 493
subst 444 472 445 489 494
subst 444 445 440 471 495
subst 443 441 440 496 493
+ 51 102
+ 498 5
= 499 1
+ 51 433
= 501 140
refl 341
law 503
subst 502 25 42 491 504
+ 498 1
+ 51 103
= 506 507
spec 344 17 345
spec 508 1 509
subst 500 341 440 505 510
= 431 13
= 248 1
= 1 455
= 455 1
+ 102 0
s 516
= 517 195
add0 17
law 519
refl 357
law 521
subst 518 316 17 520 522
addS 17 0
law 524
subst 515 357 117 523 525
refl 353
law 527
subst 514 353 117 526 528
subst 513 353 328 461 529
refl 118
law 531
subst 512 117 328 530 532
subst 439 340 440 511 533
subst 439 440 441 497 534
subst 432 25 5 438 535
mp 119 430 536
intro 537
mp 429 163 538
intro 539
gen 540
mp 97 163 541
intro 542
dne 543
intro 544
gen 545
gen 546
mp 125 425 547
intro 548
+ 145 1
= 550 17
imp 551 89
all 552
imp 553 89
v n5
+ 555 1
= 556 102
imp 557 89
all 558
imp 559 89
+ 145 8
= 561 17
spec 558 8 163
+ 555 18
= 564 1
+ 145 5
= 1 566
refl 103
law 568
subst 567 103 17 163 569
subst 217 17 103 570 219
= 564 13
= 1 145
+ 555 17
= 1 574
refl 566
law 576
subst 575 566 102 163 577
refl 102
law 579
subst 573 102 566 578 580
+ 5 145
+ 1 582
+ 566 1
+ 574 5
= 1 585
= 585 1
+ 582 1
+ 17 555
+ 589 5
= 590 1
+ 1 145
+ 5 592
spec 382 1 383
spec 32 145 594
+ 5 550
+ 555 5
+ 17 597
= 598 25
+ 1 555
= 556 600
spec 15 145 163
spec 601 1 602
refl 596
law 604
subst 599 550 592 603 605
+ 589 1
+ 17 556
= 607 608
+ 433 1
= 610 379
all 611
spec 23 5 163
spec 612 145 613
spec 609 1 614
subst 591 596 593 606 615
subst 591 593 583 595 616
= 585 13
spec 601 5 602
refl 584
law 620
subst 618 566 582 619 621
subst 587 588 583 617 622
subst 586 584 583 623 621
+ 145 13
+ 5 17
+ 555 626
= 627 1
+ 1 566
+ 5 574
= 630 8
refl 629
law 632
subst 631 566 582 619 633
+ 555 8
+ 5 556
= 635 636
v n6
+ 638 8
+ 638 1
+ 5 640
= 639 641
all 642
spec 34 145 163
spec 643 1 644
spec 637 5 645
subst 628 629 583 634 646
= 564 556
refl 561
law 649
subst 648 8 13 336 650
subst 565 625 583 647 651
subst 565 583 584 624 652
subst 572 566 102 581 653
subst 565 103 17 571 654
mp 562 563 655
intro 656
mp 560 163 657
intro 658
gen 659
mp 106 163 660
intro 661
dne 662
mp 554 163 663
intro 664
gen 665
mp 106 163 666
intro 667
dne 668
intro 669
intro 670
gen 671
gen 672
gen 673
mp 116 549 674
intro 675
= 297 1
spec 96 0 163
= 316 1
subst 679 5 1 163 319
mp 677 678 680
intro 681
intro 682
gen 683
gen 684
mp 101 676 685
intro 686
spec 90 1 163
spec 3 1 163
mp 3 688 689
intro 690
gen 691
mp 93 687 692
intro 693
* 69 195
* 5 195
* 17 696
= 695 697
imp 84 698
all 699
* 59 0
* 1 0
* 5 702
= 701 703
ind 84
* 69 0
= 706 1
* 5 0
* 17 0
= 709 70
= 1 708
mul0 1
law 712
refl 702
law 714
subst 711 702 0 713 715
refl 708
law 717
subst 710 0 702 716 718
= 1 709
mul0 5
law 721
subst 720 708 0 722 718
subst 169 708 703 719 723
mul0 59
law 725
subst 707 0 703 724 726
mp 704 705 727
* 150 6
= 729 1
+ 82 69
* 150 5
+ 732 150
= 733 1
+ 83 69
* 102 69
+ 736 150
= 737 1
+ 59 5
* 17 739
+ 69 17
* 102 741
* 102 1
= 742 743
* 17 6
= 1 745
mulS 5 1
law 747
refl 696
law 749
subst 746 696 739 748 750
refl 740
law 752
subst 744 739 696 751 753
= 1 742
* 102 205
+ 736 743
= 756 757
* 145 8
* 145 5
* 145 1
+ 760 761
= 759 762
all 763
spec 74 17 163
spec 764 59 765
spec 758 5 766
subst 755 740 735 767 753
subst 738 740 697 754 768
+ 1 150
= 733 770
refl 731
law 772
subst 771 82 83 163 773
subst 734 735 697 769 774
mulS 69 1
law 776
subst 730 731 697 775 777
intro 778
gen 779
mp 700 728 780
gen 781
gen 782
mp 87 694 783
intro 784
+ 102 17
* 786 5
= 787 1
* 1 18
* 5 786
= 790 1
* 1 17
+ 792 64
* 5 102
* 5 17
+ 794 795
= 796 1
+ 70 64
* 102 5
+ 799 795
+ 799 1
= 800 801
spec 66 1 163
spec 65 5 803
refl 798
law 805
subst 802 64 59 804 806
+ 1 795
= 796 808
spec 65 17 803
refl 793
law 811
subst 809 792 70 810 812
subst 797 798 77 807 813
* 5 103
+ 794 59
= 815 816
spec 74 1 163
spec 73 17 818
spec 817 5 819
subst 791 793 77 814 820
* 786 1
* 1 786
= 822 823
spec 66 18 163
spec 824 1 825
subst 788 789 77 821 826
gen 827
gen 828
gen 829
mp 81 785 830
intro 831
* 17 296
* 17 195
+ 69 834
= 833 835
imp 72 836
all 837
* 5 300
+ 59 708
= 839 840
ind 72
* 17 297
= 843 1
= 69 1
+ 59 0
+ 69 0
= 847 205
refl 846
law 849
subst 848 0 708 723 850
= 1 847
add0 59
law 853
subst 852 846 59 854 850
subst 845 846 840 851 855
= 843 70
refl 839
law 858
subst 857 300 1 397 859
subst 844 59 840 856 860
mp 841 842 861
* 102 312
= 863 1
* 17 9
s 18
* 102 866
= 867 1
+ 68 17
* 102 18
+ 870 102
= 871 1
+ 71 17
+ 150 799
+ 874 102
= 875 1
+ 70 17
+ 69 877
+ 799 102
+ 150 879
= 880 151
* 102 6
= 1 882
mulS 17 1
law 884
refl 834
law 886
subst 883 834 877 885 887
refl 878
law 889
subst 881 877 834 888 890
+ 874 1
+ 150 801
= 892 893
* 145 102
+ 895 5
+ 896 1
+ 895 8
= 897 898
all 899
spec 23 69 163
spec 900 70 901
spec 894 17 902
subst 876 878 835 891 903
= 871 458
refl 869
law 906
subst 905 68 71 163 907
subst 872 873 835 904 908
mulS 17 8
law 910
subst 868 869 835 909 911
= 863 743
addS 5 1
law 914
refl 833
law 916
subst 913 296 9 915 917
subst 864 865 835 912 918
intro 919
gen 920
mp 838 862 921
gen 922
gen 923
mp 75 832 924
intro 925
* 195 5
= 696 927
imp 65 928
all 929
= 702 48
ind 65
= 708 1
* 0 5
= 1 934
spec 49 1 163
refl 48
law 937
subst 935 48 0 936 938
subst 933 0 48 939 713
mp 931 932 940
= 745 1
= 741 1
+ 64 5
* 6 17
= 1 945
spec 62 1 163
spec 61 5 947
refl 927
law 949
subst 946 927 944 948 950
= 741 42
refl 739
law 953
subst 952 59 64 163 954
subst 943 944 927 951 955
subst 942 739 927 956 748
intro 957
gen 958
mp 930 941 959
gen 960
mp 67 926 961
intro 962
* 6 195
+ 696 195
= 964 965
imp 61 966
all 967
* 195 0
+ 702 0
= 969 970
ind 61
* 6 0
= 973 1
+ 708 0
= 1 975
add0 702
law 977
refl 970
law 979
subst 976 970 702 978 980
subst 169 702 970 981 716
mul0 195
law 983
subst 974 0 970 982 984
mp 971 972 985
* 117 6
= 987 1
+ 58 6
* 117 5
+ 990 117
= 991 1
+ 60 6
+ 69 5
+ 994 117
= 995 1
+ 60 5
s 997
+ 994 17
s 999
= 1000 1
+ 739 1
s 1002
+ 741 5
s 1004
= 1005 1
+ 739 195
+ 741 6
= 1008 299
refl 1007
law 1010
subst 1009 739 696 751 1011
= 1 1008
addS 739 1
law 1014
subst 1013 1007 1003 1015 1011
subst 1006 1007 965 1012 1016
= 1000 195
+ 994 1
+ 205 5
= 1019 1020
+ 150 5
+ 1022 1
+ 151 5
= 1023 1024
all 1025
spec 29 59 163
spec 1026 1 1027
spec 1021 5 1028
refl 998
law 1030
subst 1018 997 1002 1029 1031
subst 1001 1003 965 1017 1032
addS 60 5
law 1034
subst 996 998 965 1033 1035
= 991 304
refl 989
law 1038
subst 1037 58 60 163 1039
subst 992 993 965 1036 1040
mulS 6 1
law 1042
subst 988 989 965 1041 1043
intro 1044
gen 1045
mp 968 986 1046
gen 1047
mp 63 963 1048
intro 1049
* 51 195
= 1051 195
imp 56 1052
all 1053
* 51 0
= 1055 0
ind 56
mul0 51
law 1058
mp 1056 1057 1059
* 51 6
= 1061 1
+ 55 51
* 51 5
+ 1064 51
= 1065 1
+ 55 0
s 1067
+ 1064 0
s 1069
= 1070 1
s 55
s 1064
= 1073 195
refl 1072
law 1075
subst 1074 55 1 163 1076
= 1070 195
add0 55
law 1079
refl 1068
law 1081
subst 1078 1067 55 1080 1082
subst 1071 1072 195 1077 1083
addS 55 0
law 1085
subst 1066 1068 195 1084 1086
mulS 51 1
law 1088
subst 1062 1063 195 1087 1089
intro 1090
gen 1091
mp 1054 1060 1092
mp 57 1050 1093
intro 1094
* 5 51
= 1096 1
+ 702 1
+ 708 5
= 1099 1
= 1099 13
refl 1098
law 1102
subst 1101 702 0 713 1103
subst 1100 2 1 689 1104
mulS 1 0
law 1106
subst 1097 1098 1 1105 1107
gen 1108
mp 54 1095 1109
intro 1110
* 0 195
= 1112 0
imp 49 1113
all 1114
* 0 0
= 1116 0
ind 49
mul0 0
law 1119
mp 1117 1118 1120
* 0 6
= 1122 1
+ 48 0
+ 934 0
= 1125 1
add0 48
law 1127
subst 1126 48 0 163 1128
mulS 0 1
law 1130
subst 1123 1124 0 1129 1131
intro 1132
gen 1133
mp 1115 1121 1134
mp 50 1111 1135
intro 1136
= 103 25
= 102 17
imp 1138 1139
= 550 8
= 145 5
imp 1141 1142
all 1143
spec 40 17 163
spec 1144 5 1145
spec 1140 1 1146
= 433 1
= 446 1
spec 14 5 390
subst 1149 13 8 1150 163
subst 1148 42 8 1151 491
mp 36 1147 1152
intro 1153
gen 1154
gen 1155
gen 1156
mp 47 1137 1157
intro 1158
+ 17 195
= 1160 296
imp 1161 37
imp 38 1162
all 1163
= 297 300
imp 1165 94
ind 38
= 17 1
subst 679 300 1 397 163
subst 1168 297 1 1169 322
intro 1170
mp 1166 1167 1171
= 441 9
inj 25 8
law 1174
+ 102 6
= 1176 1
subst 1177 296 9 915 163
= 1 1176
addS 17 1
law 1180
refl 1160
law 1182
subst 1179 1160 441 1181 1183
subst 444 1160 9 1178 1184
mp 1173 1175 1185
mp 36 163 1186
intro 1187
intro 1188
gen 1189
mp 1164 1172 1190
gen 1191
gen 1192
mp 41 1159 1193
intro 1194
+ 102 18
= 1196 1
+ 786 5
= 1198 1
+ 626 1
+ 17 102
+ 1201 1
+ 17 103
= 1202 1203
spec 612 17 613
spec 1204 1 1205
= 1198 13
spec 459 5 460
refl 19
law 1209
subst 1207 18 626 1208 1210
subst 1199 1200 31 1206 1211
= 1 1198
+ 786 1
+ 102 25
= 1214 1215
= 584 561
all 1217
spec 23 17 163
spec 1218 5 1219
spec 1216 1 1220
subst 1213 19 20 1221 1210
subst 1197 19 31 1212 1222
gen 1223
gen 1224
gen 1225
mp 35 1195 1226
intro 1227
+ 17 13
+ 433 17
= 1 1230
spec 1218 1 1219
spec 611 5 1232
refl 26
law 1234
subst 1231 26 1229 1233 1235
= 1196 103
refl 20
law 1238
subst 1237 8 13 336 1239
subst 1197 1229 26 1236 1240
subst 1199 20 26 1241 1221
gen 1242
gen 1243
gen 1244
mp 30 1228 1245
intro 1246
+ 18 195
+ 17 296
= 1248 1249
imp 21 1250
all 1251
+ 8 0
+ 5 300
= 1253 1254
ind 21
+ 18 0
= 1257 1
= 18 25
= 1 297
refl 300
law 1261
subst 1260 300 1 397 1262
refl 8
law 1264
subst 1259 1 300 1263 1265
add0 8
law 1267
subst 1258 8 1254 1266 1268
mp 1255 1256 1269
+ 786 6
= 1271 1
s 19
s 1198
= 1274 1
s 20
s 1196
= 1277 1
+ 17 9
+ 102 866
= 1280 103
= 1 312
subst 1282 296 9 915 409
refl 1279
law 1284
subst 1281 9 296 1283 1285
= 1 1280
addS 17 8
law 1288
subst 1287 1279 1276 1289 1285
subst 1278 1279 1249 1286 1290
= 1274 195
refl 1273
law 1293
subst 1292 19 20 163 1294
subst 1275 1276 1249 1291 1295
addS 18 1
law 1297
subst 1272 1273 1249 1296 1298
intro 1299
gen 1300
mp 1252 1270 1301
gen 1302
gen 1303
mp 24 1247 1304
intro 1305
+ 195 5
= 296 1307
imp 14 1308
all 1309
= 300 2
ind 14
+ 0 5
= 1 1313
refl 2
law 1315
subst 1314 2 1 689 1316
subst 677 1 2 1317 397
mp 1311 1312 1318
= 866 1
s 13
+ 6 17
= 1 1322
spec 11 1 163
spec 10 5 1324
refl 1307
law 1326
subst 1323 1307 1321 1325 1327
= 866 195
refl 9
law 1330
subst 1329 8 13 163 1331
subst 1320 1321 1307 1328 1332
subst 313 9 1307 1333 915
intro 1334
gen 1335
mp 1310 1319 1336
gen 1337
mp 16 1306 1338
intro 1339
+ 6 195
s 296
= 1341 1342
imp 10 1343
all 1344
+ 195 0
= 1346 394
ind 10
+ 6 0
= 1349 1
= 6 195
refl 195
law 1352
subst 1351 1 300 1263 1353
add0 195
law 1355
subst 1350 195 394 1354 1356
mp 1347 1348 1357
+ 117 6
= 1359 1
s 7
s 314
= 1362 1
s 9
s 866
= 1365 195
refl 1364
law 1367
subst 1366 9 296 1283 1368
= 1362 195
refl 1361
law 1371
subst 1370 7 9 163 1372
subst 1363 1364 1342 1369 1373
addS 6 1
law 1375
subst 1360 1361 1342 1374 1376
intro 1377
gen 1378
mp 1345 1358 1379
gen 1380
mp 12 1340 1381
intro 1382
+ 0 195
= 1384 195
imp 3 1385
all 1386
+ 0 0
= 1388 0
ind 3
add0 0
law 1391
mp 1389 1390 1392
+ 0 6
= 1394 1
s 2
s 1313
= 1397 195
refl 1396
law 1399
subst 1398 2 1 163 1400
addS 0 1
law 1402
subst 1395 1396 195 1401 1403
intro 1404
gen 1405
mp 1387 1393 1406
mp 4 1383 1407"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → ((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0)))))))))) :=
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
