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
= 2 4
imp 18 19
s 17
+ 21 2
= 22 4
imp 23 6
all 24
imp 25 6
* 4 2
+ 27 0
v n4
= 28 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 9 34
imp 35 6
imp 26 36
imp 37 6
imp 20 38
imp 39 6
imp 16 40
all 41
all 42
all 43
all 44"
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
= 7 102
imp 145 89
all 146
imp 147 89
* 102 1
+ 149 5
v n4
= 150 151
imp 152 89
all 153
imp 154 89
imp 155 89
imp 148 156
imp 157 89
imp 144 158
= 17 0
= 1 102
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
= 140 6
imp 174 89
all 175
imp 176 89
= 140 117
imp 178 89
all 179
imp 180 89
imp 135 168
imp 181 182
= 140 17
imp 184 89
all 185
imp 186 89
imp 98 168
imp 187 188
all 189
s 1
spec 115 51 163
spec 190 191 192
spec 183 17 193
imp 92 177
spec 124 0 163
spec 195 1 196
spec 92 1 163
mp 92 197 198
mp 177 194 199
+ 69 1
= 201 102
imp 202 89
imp 148 203
mp 148 163 163
intro 205
intro 206
mp 204 163 207
intro 208
dne 209
mp 148 200 210
mp 144 173 211
refl 17
law 213
subst 161 17 0 163 214
mp 164 212 215
intro 216
dne 217
intro 218
mp 162 163 219
mp 148 163 210
spec 153 5 163
mp 202 163 163
intro 223
intro 224
mp 204 163 225
intro 226
dne 227
mp 202 222 228
intro 229
mp 155 221 230
intro 231
intro 232
mp 159 220 233
intro 234
intro 235
gen 236
gen 237
gen 238
gen 239
intro 240
= 118 17
imp 242 89
all 243
imp 244 89
spec 130 5 163
= 8 17
imp 247 89
all 248
imp 249 89
s 102
+ 251 1
= 252 17
imp 253 89
all 254
imp 255 89
= 252 5
imp 257 89
all 258
imp 259 89
imp 98 260
imp 256 261
s 151
+ 263 1
= 264 17
imp 265 89
all 266
imp 267 89
= 264 5
imp 269 89
all 270
imp 271 89
imp 98 272
imp 268 273
all 274
spec 115 6 163
spec 275 1 276
spec 262 5 277
mp 135 278 163
= 1 5
spec 100 1 163
spec 99 5 281
= 1 17
refl 5
law 284
subst 283 5 1 163 285
mp 280 282 286
mp 250 279 287
mp 245 246 288
intro 289
intro 290
gen 291
gen 292
mp 139 241 293
intro 294
= 191 0
nz 1
law 297
+ 5 191
+ 5 0
= 299 300
+ 1 6
+ 1 0
= 302 303
= 6 0
imp 304 305
+ 1 117
= 307 13
= 117 5
imp 308 309
all 310
spec 46 191 163
spec 311 0 312
spec 306 5 313
+ 17 6
= 315 1
+ 117 5
= 317 1
+ 17 0
= 1 319
add0 5
law 321
refl 300
law 323
subst 320 300 5 322 324
subst 318 5 300 325 163
+ 51 13
= 1 317
+ 51 5
+ 329 1
+ 51 17
+ 331 5
= 332 1
+ 51 8
+ 51 18
= 335 140
= 25 42
spec 15 5 163
spec 337 1 338
refl 334
law 340
subst 336 8 13 339 341
+ 331 1
+ 51 25
= 343 344
= 330 334
all 346
spec 23 51 163
spec 347 5 348
spec 345 1 349
subst 333 334 327 342 350
= 317 13
= 117 1
+ 5 51
spec 337 51 338
+ 17 51
= 1 356
= 356 1
s 300
s 319
= 360 191
refl 359
law 362
subst 361 300 5 322 363
addS 5 0
law 365
subst 358 359 6 364 366
refl 354
law 368
subst 357 354 6 367 369
subst 353 354 329 355 370
refl 7
law 372
subst 352 6 329 371 373
subst 318 330 327 351 374
subst 328 7 327 375 373
+ 5 140
+ 17 329
= 378 1
+ 17 140
= 380 344
+ 102 8
+ 5 103
= 382 383
all 384
spec 34 5 163
spec 385 51 386
spec 381 1 387
subst 379 334 327 342 388
= 315 25
= 6 1
+ 1 51
spec 15 1 163
spec 14 51 393
= 1 354
= 354 1
s 303
= 359 191
add0 1
law 399
refl 397
law 401
subst 398 303 1 400 402
addS 1 0
law 404
subst 396 397 191 403 405
refl 392
law 407
subst 395 392 191 406 408
subst 391 392 140 394 409
refl 299
law 411
subst 390 191 140 410 412
subst 316 377 327 389 413
subst 316 327 7 376 414
subst 316 7 300 326 415
mp 301 314 416
mp 296 298 417
mp 89 163 418
intro 419
gen 420
mp 128 163 421
intro 422
dne 423
intro 424
gen 425
mp 131 295 426
intro 427
= 252 117
imp 429 89
all 430
imp 431 89
spec 430 1 163
+ 251 5
= 434 191
+ 102 5
= 1 436
refl 25
law 438
subst 437 25 5 163 439
subst 283 5 25 440 285
= 434 1
+ 51 42
s 25
s 436
= 1 445
= 445 1
+ 42 51
+ 5 102
+ 449 51
= 450 1
+ 1 331
= 377 334
spec 34 1 163
spec 33 51 454
spec 453 17 455
+ 1 356
+ 102 51
+ 5 458
= 459 8
+ 1 102
= 103 461
spec 15 17 163
spec 462 51 463
refl 457
law 465
subst 460 356 331 464 466
+ 449 1
= 468 383
spec 23 1 163
spec 22 17 470
spec 469 51 471
subst 451 457 452 467 472
subst 451 452 443 456 473
s 42
= 1 450
+ 42 0
s 477
+ 449 0
s 479
= 480 191
add0 42
law 482
refl 478
law 484
subst 481 477 42 483 485
addS 42 0
law 487
subst 451 478 475 486 488
refl 448
law 490
subst 476 448 475 489 491
= 445 191
spec 462 1 463
refl 444
law 495
subst 493 25 42 494 496
subst 447 475 448 492 497
subst 447 448 443 474 498
subst 446 444 443 499 496
+ 51 102
+ 501 5
= 502 1
+ 51 436
= 504 140
refl 344
law 506
subst 505 25 42 494 507
+ 501 1
+ 51 103
= 509 510
spec 347 17 348
spec 511 1 512
subst 503 344 443 508 513
= 434 13
= 251 1
= 1 458
= 458 1
+ 102 0
s 519
= 520 191
add0 17
law 522
refl 360
law 524
subst 521 319 17 523 525
addS 17 0
law 527
subst 518 360 117 526 528
refl 356
law 530
subst 517 356 117 529 531
subst 516 356 331 464 532
refl 118
law 534
subst 515 117 331 533 535
subst 442 343 443 514 536
subst 442 443 444 500 537
subst 435 25 5 441 538
mp 119 433 539
intro 540
mp 432 163 541
intro 542
gen 543
mp 97 163 544
intro 545
dne 546
intro 547
gen 548
gen 549
mp 125 428 550
intro 551
+ 151 1
= 553 17
imp 554 89
all 555
imp 556 89
v n5
+ 558 1
= 559 102
imp 560 89
all 561
imp 562 89
+ 151 8
= 564 17
spec 561 8 163
+ 558 18
= 567 1
+ 151 5
= 1 569
refl 103
law 571
subst 570 103 17 163 572
subst 161 17 103 573 214
= 567 13
= 1 151
+ 558 17
= 1 577
refl 569
law 579
subst 578 569 102 163 580
refl 102
law 582
subst 576 102 569 581 583
+ 5 151
+ 1 585
+ 569 1
+ 577 5
= 1 588
= 588 1
+ 585 1
+ 17 558
+ 592 5
= 593 1
+ 1 151
+ 5 595
spec 385 1 386
spec 32 151 597
+ 5 553
+ 558 5
+ 17 600
= 601 25
+ 1 558
= 559 603
spec 15 151 163
spec 604 1 605
refl 599
law 607
subst 602 553 595 606 608
+ 592 1
+ 17 559
= 610 611
+ 436 1
= 613 382
all 614
spec 23 5 163
spec 615 151 616
spec 612 1 617
subst 594 599 596 609 618
subst 594 596 586 598 619
= 588 13
spec 604 5 605
refl 587
law 623
subst 621 569 585 622 624
subst 590 591 586 620 625
subst 589 587 586 626 624
+ 151 13
+ 5 17
+ 558 629
= 630 1
+ 1 569
+ 5 577
= 633 8
refl 632
law 635
subst 634 569 585 622 636
+ 558 8
+ 5 559
= 638 639
v n6
+ 641 8
+ 641 1
+ 5 643
= 642 644
all 645
spec 34 151 163
spec 646 1 647
spec 640 5 648
subst 631 632 586 637 649
= 567 559
refl 564
law 652
subst 651 8 13 339 653
subst 568 628 586 650 654
subst 568 586 587 627 655
subst 575 569 102 584 656
subst 568 103 17 574 657
mp 565 566 658
intro 659
mp 563 163 660
intro 661
gen 662
mp 106 163 663
intro 664
dne 665
mp 557 163 666
intro 667
gen 668
mp 106 163 669
intro 670
dne 671
intro 672
intro 673
gen 674
gen 675
gen 676
mp 116 552 677
intro 678
= 300 1
spec 96 0 163
= 319 1
subst 682 5 1 163 322
mp 680 681 683
intro 684
intro 685
gen 686
gen 687
mp 101 679 688
intro 689
spec 90 1 163
spec 3 1 163
mp 3 691 692
intro 693
gen 694
mp 93 690 695
intro 696
* 69 191
* 5 191
* 17 699
= 698 700
imp 84 701
all 702
* 59 0
* 1 0
* 5 705
= 704 706
ind 84
* 69 0
= 709 1
* 5 0
* 17 0
= 712 70
= 1 711
mul0 1
law 715
refl 705
law 717
subst 714 705 0 716 718
refl 711
law 720
subst 713 0 705 719 721
= 1 712
mul0 5
law 724
subst 723 711 0 725 721
subst 169 711 706 722 726
mul0 59
law 728
subst 710 0 706 727 729
mp 707 708 730
* 102 17
* 732 6
= 733 1
+ 82 69
* 732 5
+ 736 732
= 737 1
+ 83 69
* 102 69
+ 740 732
= 741 1
+ 59 5
* 17 743
+ 69 17
* 102 745
= 746 149
* 17 6
= 1 748
mulS 5 1
law 750
refl 699
law 752
subst 749 699 743 751 753
refl 744
law 755
subst 747 743 699 754 756
= 1 746
* 102 201
+ 740 149
= 759 760
* 151 8
* 151 5
* 151 1
+ 763 764
= 762 765
all 766
spec 74 17 163
spec 767 59 768
spec 761 5 769
subst 758 744 739 770 756
subst 742 744 700 757 771
+ 1 732
= 737 773
refl 735
law 775
subst 774 82 83 163 776
subst 738 739 700 772 777
mulS 69 1
law 779
subst 734 735 700 778 780
intro 781
gen 782
mp 703 731 783
gen 784
gen 785
mp 87 697 786
intro 787
+ 102 17
* 789 5
= 790 1
* 1 18
* 5 789
= 793 1
* 1 17
+ 795 64
* 5 102
* 5 17
+ 797 798
= 799 1
+ 70 64
* 102 5
+ 802 798
+ 802 1
= 803 804
spec 66 1 163
spec 65 5 806
refl 801
law 808
subst 805 64 59 807 809
+ 1 798
= 799 811
spec 65 17 806
refl 796
law 814
subst 812 795 70 813 815
subst 800 801 77 810 816
* 5 103
+ 797 59
= 818 819
spec 74 1 163
spec 73 17 821
spec 820 5 822
subst 794 796 77 817 823
* 789 1
* 1 789
= 825 826
spec 66 18 163
spec 827 1 828
subst 791 792 77 824 829
gen 830
gen 831
gen 832
mp 81 788 833
intro 834
* 17 299
* 17 191
+ 69 837
= 836 838
imp 72 839
all 840
* 5 303
+ 59 711
= 842 843
ind 72
* 17 300
= 846 1
= 69 1
+ 59 0
+ 69 0
= 850 201
refl 849
law 852
subst 851 0 711 726 853
= 1 850
add0 59
law 856
subst 855 849 59 857 853
subst 848 849 843 854 858
= 846 70
refl 842
law 861
subst 860 303 1 400 862
subst 847 59 843 859 863
mp 844 845 864
* 102 315
= 866 1
* 17 9
s 18
* 102 869
= 870 1
+ 68 17
* 102 18
+ 873 102
= 874 1
+ 71 17
+ 732 802
+ 877 102
= 878 1
+ 70 17
+ 69 880
+ 802 102
+ 732 882
+ 732 1
= 883 884
* 102 6
= 1 886
mulS 17 1
law 888
refl 837
law 890
subst 887 837 880 889 891
refl 881
law 893
subst 885 880 837 892 894
+ 877 1
+ 732 804
= 896 897
* 151 102
+ 899 5
+ 900 1
+ 899 8
= 901 902
all 903
spec 23 69 163
spec 904 70 905
spec 898 17 906
subst 879 881 838 895 907
= 874 461
refl 872
law 910
subst 909 68 71 163 911
subst 875 876 838 908 912
mulS 17 8
law 914
subst 871 872 838 913 915
= 866 149
addS 5 1
law 918
refl 836
law 920
subst 917 299 9 919 921
subst 867 868 838 916 922
intro 923
gen 924
mp 841 865 925
gen 926
gen 927
mp 75 835 928
intro 929
* 191 5
= 699 931
imp 65 932
all 933
= 705 48
ind 65
= 711 1
* 0 5
= 1 938
spec 49 1 163
refl 48
law 941
subst 939 48 0 940 942
subst 937 0 48 943 716
mp 935 936 944
= 748 1
= 745 1
+ 64 5
* 6 17
= 1 949
spec 62 1 163
spec 61 5 951
refl 931
law 953
subst 950 931 948 952 954
= 745 42
refl 743
law 957
subst 956 59 64 163 958
subst 947 948 931 955 959
subst 946 743 931 960 751
intro 961
gen 962
mp 934 945 963
gen 964
mp 67 930 965
intro 966
* 6 191
+ 699 191
= 968 969
imp 61 970
all 971
* 191 0
+ 705 0
= 973 974
ind 61
* 6 0
= 977 1
+ 711 0
= 1 979
add0 705
law 981
refl 974
law 983
subst 980 974 705 982 984
subst 169 705 974 985 719
mul0 191
law 987
subst 978 0 974 986 988
mp 975 976 989
* 117 6
= 991 1
+ 58 6
* 117 5
+ 994 117
= 995 1
+ 60 6
+ 69 5
+ 998 117
= 999 1
+ 60 5
s 1001
+ 998 17
s 1003
= 1004 1
+ 743 1
s 1006
+ 745 5
s 1008
= 1009 1
+ 743 191
+ 745 6
= 1012 302
refl 1011
law 1014
subst 1013 743 699 754 1015
= 1 1012
addS 743 1
law 1018
subst 1017 1011 1007 1019 1015
subst 1010 1011 969 1016 1020
= 1004 191
+ 998 1
+ 201 5
= 1023 1024
+ 732 5
+ 1026 1
+ 884 5
= 1027 1028
all 1029
spec 29 59 163
spec 1030 1 1031
spec 1025 5 1032
refl 1002
law 1034
subst 1022 1001 1006 1033 1035
subst 1005 1007 969 1021 1036
addS 60 5
law 1038
subst 1000 1002 969 1037 1039
= 995 307
refl 993
law 1042
subst 1041 58 60 163 1043
subst 996 997 969 1040 1044
mulS 6 1
law 1046
subst 992 993 969 1045 1047
intro 1048
gen 1049
mp 972 990 1050
gen 1051
mp 63 967 1052
intro 1053
* 51 191
= 1055 191
imp 56 1056
all 1057
* 51 0
= 1059 0
ind 56
mul0 51
law 1062
mp 1060 1061 1063
* 51 6
= 1065 1
+ 55 51
* 51 5
+ 1068 51
= 1069 1
+ 55 0
s 1071
+ 1068 0
s 1073
= 1074 1
s 55
s 1068
= 1077 191
refl 1076
law 1079
subst 1078 55 1 163 1080
= 1074 191
add0 55
law 1083
refl 1072
law 1085
subst 1082 1071 55 1084 1086
subst 1075 1076 191 1081 1087
addS 55 0
law 1089
subst 1070 1072 191 1088 1090
mulS 51 1
law 1092
subst 1066 1067 191 1091 1093
intro 1094
gen 1095
mp 1058 1064 1096
mp 57 1054 1097
intro 1098
* 5 51
= 1100 1
+ 705 1
+ 711 5
= 1103 1
= 1103 13
refl 1102
law 1106
subst 1105 705 0 716 1107
subst 1104 2 1 692 1108
mulS 1 0
law 1110
subst 1101 1102 1 1109 1111
gen 1112
mp 54 1099 1113
intro 1114
* 0 191
= 1116 0
imp 49 1117
all 1118
* 0 0
= 1120 0
ind 49
mul0 0
law 1123
mp 1121 1122 1124
* 0 6
= 1126 1
+ 48 0
+ 938 0
= 1129 1
add0 48
law 1131
subst 1130 48 0 163 1132
mulS 0 1
law 1134
subst 1127 1128 0 1133 1135
intro 1136
gen 1137
mp 1119 1125 1138
mp 50 1115 1139
intro 1140
= 103 25
= 102 17
imp 1142 1143
= 553 8
= 151 5
imp 1145 1146
all 1147
spec 40 17 163
spec 1148 5 1149
spec 1144 1 1150
= 436 1
= 449 1
spec 14 5 393
subst 1153 13 8 1154 163
subst 1152 42 8 1155 494
mp 36 1151 1156
intro 1157
gen 1158
gen 1159
gen 1160
mp 47 1141 1161
intro 1162
+ 17 191
= 1164 299
imp 1165 37
imp 38 1166
all 1167
= 300 303
imp 1169 94
ind 38
= 17 1
subst 682 303 1 400 163
subst 1172 300 1 1173 325
intro 1174
mp 1170 1171 1175
= 444 9
inj 25 8
law 1178
+ 102 6
= 1180 1
subst 1181 299 9 919 163
= 1 1180
addS 17 1
law 1184
refl 1164
law 1186
subst 1183 1164 444 1185 1187
subst 447 1164 9 1182 1188
mp 1177 1179 1189
mp 36 163 1190
intro 1191
intro 1192
gen 1193
mp 1168 1176 1194
gen 1195
gen 1196
mp 41 1163 1197
intro 1198
+ 102 18
= 1200 1
+ 789 5
= 1202 1
+ 629 1
+ 17 102
+ 1205 1
+ 17 103
= 1206 1207
spec 615 17 616
spec 1208 1 1209
= 1202 13
spec 462 5 463
refl 19
law 1213
subst 1211 18 629 1212 1214
subst 1203 1204 31 1210 1215
= 1 1202
+ 789 1
+ 102 25
= 1218 1219
= 587 564
all 1221
spec 23 17 163
spec 1222 5 1223
spec 1220 1 1224
subst 1217 19 20 1225 1214
subst 1201 19 31 1216 1226
gen 1227
gen 1228
gen 1229
mp 35 1199 1230
intro 1231
+ 17 13
+ 436 17
= 1 1234
spec 1222 1 1223
spec 614 5 1236
refl 26
law 1238
subst 1235 26 1233 1237 1239
= 1200 103
refl 20
law 1242
subst 1241 8 13 339 1243
subst 1201 1233 26 1240 1244
subst 1203 20 26 1245 1225
gen 1246
gen 1247
gen 1248
mp 30 1232 1249
intro 1250
+ 18 191
+ 17 299
= 1252 1253
imp 21 1254
all 1255
+ 8 0
+ 5 303
= 1257 1258
ind 21
+ 18 0
= 1261 1
= 18 25
= 1 300
refl 303
law 1265
subst 1264 303 1 400 1266
refl 8
law 1268
subst 1263 1 303 1267 1269
add0 8
law 1271
subst 1262 8 1258 1270 1272
mp 1259 1260 1273
+ 789 6
= 1275 1
s 19
s 1202
= 1278 1
s 20
s 1200
= 1281 1
+ 17 9
+ 102 869
= 1284 103
= 1 315
subst 1286 299 9 919 412
refl 1283
law 1288
subst 1285 9 299 1287 1289
= 1 1284
addS 17 8
law 1292
subst 1291 1283 1280 1293 1289
subst 1282 1283 1253 1290 1294
= 1278 191
refl 1277
law 1297
subst 1296 19 20 163 1298
subst 1279 1280 1253 1295 1299
addS 18 1
law 1301
subst 1276 1277 1253 1300 1302
intro 1303
gen 1304
mp 1256 1274 1305
gen 1306
gen 1307
mp 24 1251 1308
intro 1309
+ 191 5
= 299 1311
imp 14 1312
all 1313
= 303 2
ind 14
+ 0 5
= 1 1317
refl 2
law 1319
subst 1318 2 1 692 1320
subst 680 1 2 1321 400
mp 1315 1316 1322
= 869 1
s 13
+ 6 17
= 1 1326
spec 11 1 163
spec 10 5 1328
refl 1311
law 1330
subst 1327 1311 1325 1329 1331
= 869 191
refl 9
law 1334
subst 1333 8 13 163 1335
subst 1324 1325 1311 1332 1336
subst 316 9 1311 1337 919
intro 1338
gen 1339
mp 1314 1323 1340
gen 1341
mp 16 1310 1342
intro 1343
+ 6 191
s 299
= 1345 1346
imp 10 1347
all 1348
+ 191 0
= 1350 397
ind 10
+ 6 0
= 1353 1
= 6 191
refl 191
law 1356
subst 1355 1 303 1267 1357
add0 191
law 1359
subst 1354 191 397 1358 1360
mp 1351 1352 1361
+ 117 6
= 1363 1
s 7
s 317
= 1366 1
s 9
s 869
= 1369 191
refl 1368
law 1371
subst 1370 9 299 1287 1372
= 1366 191
refl 1365
law 1375
subst 1374 7 9 163 1376
subst 1367 1368 1346 1373 1377
addS 6 1
law 1379
subst 1364 1365 1346 1378 1380
intro 1381
gen 1382
mp 1349 1362 1383
gen 1384
mp 12 1344 1385
intro 1386
+ 0 191
= 1388 191
imp 3 1389
all 1390
+ 0 0
= 1392 0
ind 3
add0 0
law 1395
mp 1393 1394 1396
+ 0 6
= 1398 1
s 2
s 1317
= 1401 191
refl 1400
law 1403
subst 1402 2 1 163 1404
addS 0 1
law 1406
subst 1399 1400 191 1405 1407
intro 1408
gen 1409
mp 1391 1397 1410
mp 4 1387 1411"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → ((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0)))))))))) :=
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
