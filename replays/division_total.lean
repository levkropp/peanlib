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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
v n2
* 17 4
+ 18 2
= 19 12
imp 20 6
imp 16 21
imp 22 6
imp 23 6
all 24
imp 25 6
imp 26 6
all 27
imp 28 6
imp 9 29
all 30
all 31"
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
= 1 0
imp 140 89
s 1
= 5 142
imp 143 89
all 144
imp 145 89
imp 141 146
all 147
imp 136 135
imp 98 149
all 150
all 151
+ 51 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 157 146
all 158
= 153 6
imp 160 89
all 161
imp 162 89
all 163
s 102
= 7 165
imp 166 89
all 167
imp 168 89
* 165 1
+ 170 5
= 171 17
imp 172 89
all 173
imp 174 89
imp 175 89
imp 169 176
imp 177 89
imp 178 89
all 179
imp 180 89
all 181
all 182
hyp
spec 158 1 184
mp 157 185 184
v n4
= 7 187
imp 188 89
all 189
imp 190 89
* 102 5
+ 192 1
= 193 187
imp 194 89
imp 191 195
imp 196 89
imp 197 89
all 198
imp 199 89
imp 200 89
all 201
imp 202 89
= 7 102
imp 204 89
all 205
imp 206 89
+ 69 1
v n5
= 208 209
imp 210 89
imp 207 211
imp 212 89
imp 213 89
all 214
imp 215 89
imp 216 89
all 217
imp 218 89
= 1 17
refl 5
law 221
subst 220 5 142 184 222
= 7 117
imp 224 89
all 225
imp 226 89
* 117 1
+ 228 5
= 229 187
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
imp 236 89
all 237
spec 182 1 184
spec 181 17 239
s 187
= 7 241
imp 242 89
all 243
imp 244 89
* 165 5
+ 246 1
= 247 209
imp 248 89
imp 245 249
imp 250 89
imp 251 89
all 252
imp 253 89
imp 254 89
all 255
imp 256 89
s 209
= 7 258
imp 259 89
all 260
imp 261 89
* 241 5
+ 263 1
v n6
= 264 265
imp 266 89
imp 262 267
imp 268 89
imp 269 89
all 270
imp 271 89
imp 272 89
all 273
imp 274 89
spec 273 1 184
= 118 165
imp 277 89
all 278
imp 279 89
imp 280 231
imp 281 89
spec 252 5 184
mp 280 184 184
mp 230 284 184
intro 285
mp 282 283 286
intro 287
mp 254 276 288
intro 289
mp 275 184 290
intro 291
gen 292
mp 232 184 293
intro 294
dne 295
intro 296
mp 233 184 184
intro 298
intro 299
mp 235 184 300
intro 301
dne 302
mp 233 297 303
intro 304
mp 227 184 184
intro 306
intro 307
mp 235 184 308
intro 309
dne 310
mp 227 305 311
intro 312
mp 236 313 184
mp 257 184 314
intro 315
gen 316
mp 238 240 317
intro 318
dne 319
subst 219 142 5 223 320
mp 203 184 321
intro 322
gen 323
mp 145 186 324
intro 325
dne 326
intro 327
gen 328
gen 329
intro 330
= 171 117
imp 332 89
all 333
imp 334 89
imp 335 89
imp 169 336
imp 337 89
imp 338 89
all 339
imp 340 89
imp 181 341
all 342
= 229 0
imp 344 89
all 345
imp 346 89
imp 347 89
imp 227 348
imp 349 89
imp 350 89
all 351
imp 352 89
ind 181
+ 58 0
= 355 0
imp 356 89
all 357
imp 358 89
imp 359 89
imp 163 360
imp 361 89
spec 351 0 184
spec 163 1 184
mp 163 184 364
* 142 0
+ 366 0
= 367 0
spec 357 0 184
* 6 0
+ 370 0
= 371 1
mul0 142
law 373
add0 366
law 375
subst 372 366 0 374 376
mp 368 369 377
intro 378
mp 359 365 379
intro 380
mp 362 363 381
intro 382
mp 353 354 383
* 241 1
+ 385 5
= 386 165
imp 387 89
all 388
imp 389 89
imp 390 89
imp 245 391
imp 392 89
imp 393 89
all 394
imp 395 89
mp 175 184 184
intro 397
intro 398
mp 177 184 399
intro 400
dne 401
* 258 1
+ 403 5
= 404 241
imp 405 89
all 406
imp 407 89
imp 408 89
imp 262 409
imp 410 89
imp 411 89
all 412
imp 413 89
= 6 165
imp 415 89
s 117
+ 417 1
= 418 241
imp 419 89
all 420
imp 421 89
+ 385 117
= 423 165
imp 424 89
all 425
imp 426 89
imp 427 89
imp 422 428
imp 429 89
spec 412 6 184
= 118 241
imp 432 89
all 433
imp 434 89
+ 165 1
= 436 5
imp 437 89
all 438
imp 439 89
= 117 1
imp 441 89
s 165
+ 443 1
= 444 5
imp 445 89
all 446
imp 447 89
imp 442 448
imp 440 449
spec 151 6 184
spec 450 165 451
mp 435 452 184
mp 416 453 184
mp 422 184 454
+ 170 6
= 456 117
spec 425 1 184
+ 263 117
= 459 1
s 171
+ 263 17
s 462
= 463 142
refl 461
law 465
subst 464 171 17 184 466
addS 170 5
law 468
subst 460 461 117 467 469
mp 457 458 470
intro 471
mp 427 455 472
intro 473
mp 430 431 474
intro 475
mp 414 184 476
intro 477
= 153 241
imp 479 89
all 480
imp 481 89
+ 385 0
= 483 165
imp 484 89
all 485
imp 486 89
imp 487 89
imp 482 488
imp 489 89
spec 412 0 184
spec 163 102 184
mp 482 184 492
* 165 142
+ 494 0
= 495 117
spec 485 142 184
* 241 6
+ 498 0
= 499 1
+ 170 165
+ 263 241
= 502 1
+ 64 1
+ 64 117
= 504 505
= 1 241
= 1 117
refl 6
law 509
subst 508 6 165 184 510
refl 165
law 512
subst 507 165 6 511 513
+ 58 6
refl 515
law 516
subst 506 6 165 514 517
subst 503 456 117 470 518
mulS 165 1
law 520
add0 494
law 522
subst 500 494 501 521 523
subst 500 501 117 519 524
mp 496 497 525
intro 526
mp 487 493 527
intro 528
mp 490 491 529
intro 530
mp 414 184 531
intro 532
mp 416 478 533
intro 534
dne 535
mp 414 184 536
intro 537
gen 538
mp 174 402 539
intro 540
dne 541
intro 542
mp 169 184 184
intro 544
intro 545
mp 177 184 546
intro 547
dne 548
mp 169 543 549
mp 396 184 550
intro 551
gen 552
mp 180 184 553
intro 554
dne 555
intro 556
gen 557
mp 343 384 558
gen 559
mp 183 331 560
intro 561
imp 92 163
spec 124 0 184
spec 563 1 564
spec 92 1 184
mp 92 565 566
gen 567
mp 164 562 568
intro 569
spec 147 1 184
= 0 1
imp 572 89
imp 157 573
spec 138 0 184
spec 574 1 575
mp 157 576 184
= 1 5
refl 1
law 579
subst 578 1 0 184 580
mp 572 577 581
intro 582
mp 141 571 583
intro 584
gen 585
mp 159 570 586
intro 587
= 436 17
imp 589 89
all 590
imp 591 89
mp 141 571 184
+ 241 1
= 594 102
imp 595 89
all 596
imp 597 89
spec 596 1 184
+ 241 5
= 600 1
+ 102 5
= 1 102
+ 187 17
= 1 604
refl 602
law 606
subst 605 602 17 184 607
refl 17
law 609
subst 603 17 602 608 610
+ 187 1
= 600 612
+ 1 102
+ 51 614
+ 102 142
+ 187 6
= 1 617
= 617 1
+ 102 153
+ 51 5
+ 187 621
= 622 1
+ 51 103
+ 187 5
+ 51 625
= 626 153
+ 1 187
= 612 628
spec 15 102 184
spec 629 1 630
refl 624
law 632
subst 627 103 614 631 633
+ 187 153
+ 51 612
= 635 636
+ 209 8
+ 209 1
+ 5 639
= 638 640
all 641
spec 34 102 184
spec 642 51 643
spec 637 1 644
subst 623 624 615 634 645
= 617 612
= 6 1
+ 1 51
spec 15 1 184
spec 14 51 650
+ 5 51
= 1 652
= 652 1
+ 1 0
s 655
+ 5 0
s 657
= 658 142
add0 1
law 660
refl 656
law 662
subst 659 655 1 661 663
addS 1 0
law 665
subst 654 656 142 664 666
refl 649
law 668
subst 653 649 142 667 669
subst 648 649 153 651 670
refl 616
law 672
subst 647 142 153 671 673
subst 619 620 615 646 674
subst 618 616 615 675 673
+ 51 102
+ 677 1
+ 51 187
+ 679 5
= 680 1
+ 679 1
= 682 636
+ 621 1
+ 51 8
= 684 685
all 686
spec 23 51 184
spec 687 102 688
spec 683 1 689
subst 681 624 615 634 690
= 600 13
= 241 1
+ 102 51
spec 629 51 630
+ 187 51
= 1 696
= 696 1
+ 102 0
s 699
+ 187 0
s 701
= 702 142
add0 102
law 704
refl 700
law 706
subst 703 699 102 705 707
addS 102 0
law 709
subst 698 700 165 708 710
refl 694
law 712
subst 697 694 165 711 713
subst 693 694 677 695 714
refl 436
law 716
subst 692 165 677 715 717
subst 601 678 615 691 718
subst 601 615 616 676 719
subst 613 142 5 223 720
subst 601 602 17 611 721
mp 589 599 722
intro 723
mp 598 184 724
intro 725
gen 726
mp 145 593 727
intro 728
dne 729
mp 592 184 730
intro 731
= 102 1
= 102 103
= 1 699
+ 17 0
add0 17
law 737
refl 736
law 739
subst 735 736 17 738 740
subst 734 0 1 581 741
subst 733 25 5 184 742
mp 37 184 743
intro 744
dne 745
mp 592 184 746
intro 747
mp 141 732 748
intro 749
dne 750
mp 592 184 751
intro 752
gen 753
mp 97 184 754
intro 755
dne 756
intro 757
intro 758
gen 759
gen 760
mp 152 588 761
intro 762
= 142 0
imp 764 89
= 6 142
imp 766 89
all 767
imp 768 89
imp 765 769
imp 147 770
all 771
= 0 0
imp 773 89
= 0 142
imp 775 89
all 776
imp 777 89
imp 774 778
ind 147
refl 0
law 781
mp 773 184 782
intro 783
dne 784
intro 785
mp 779 780 786
= 142 142
spec 767 1 184
refl 142
law 790
mp 788 789 791
intro 792
intro 793
intro 794
gen 795
mp 772 787 796
mp 148 763 797
intro 798
= 118 17
imp 800 89
all 801
imp 802 89
spec 130 5 184
= 8 17
imp 805 89
all 806
imp 807 89
imp 98 440
imp 592 809
= 594 17
imp 811 89
all 812
imp 813 89
= 594 5
imp 815 89
all 816
imp 817 89
imp 98 818
imp 814 819
all 820
spec 115 6 184
spec 821 1 822
spec 810 5 823
mp 135 824 184
spec 100 1 184
spec 99 5 826
subst 220 5 1 184 222
mp 578 827 828
mp 808 825 829
mp 803 804 830
intro 831
intro 832
gen 833
gen 834
mp 139 799 835
intro 836
nz 1
law 838
+ 5 142
= 840 657
+ 1 6
= 842 655
= 6 0
imp 843 844
+ 1 117
= 846 13
= 117 5
imp 847 848
all 849
spec 46 142 184
spec 850 0 851
spec 845 5 852
+ 17 6
= 854 1
+ 117 5
= 856 1
= 1 736
add0 5
law 859
refl 657
law 861
subst 858 657 5 860 862
subst 857 5 657 863 184
+ 51 13
= 1 856
+ 51 17
+ 867 5
= 868 1
+ 51 18
= 870 153
= 25 42
spec 15 5 184
spec 872 1 873
refl 685
law 875
subst 871 8 13 874 876
+ 867 1
+ 51 25
= 878 879
spec 687 5 688
spec 880 1 881
subst 869 685 865 877 882
= 856 13
spec 872 51 873
+ 17 51
= 1 886
= 886 1
s 736
= 889 142
refl 658
law 891
subst 890 657 5 860 892
addS 5 0
law 894
subst 888 658 6 893 895
refl 652
law 897
subst 887 652 6 896 898
subst 441 652 621 885 899
refl 7
law 901
subst 884 6 621 900 902
subst 857 684 865 883 903
subst 866 7 865 904 902
+ 5 153
+ 17 621
= 907 1
+ 17 153
= 909 879
+ 102 8
+ 5 103
= 911 912
all 913
spec 34 5 184
spec 914 51 915
spec 910 1 916
subst 908 685 865 877 917
= 854 25
refl 840
law 920
subst 919 142 153 671 921
subst 855 906 865 918 922
subst 855 865 7 905 923
subst 855 7 657 864 924
mp 841 853 925
mp 764 839 926
mp 89 184 927
intro 928
gen 929
mp 128 184 930
intro 931
dne 932
intro 933
gen 934
mp 131 837 935
intro 936
= 436 117
imp 938 89
all 939
imp 940 89
spec 939 1 184
+ 165 5
= 943 142
= 1 602
refl 25
law 946
subst 945 25 5 184 947
subst 220 5 25 948 222
= 943 1
+ 51 42
s 25
s 602
= 1 953
= 953 1
+ 42 51
+ 5 102
+ 957 51
= 958 1
+ 1 867
= 906 685
spec 34 1 184
spec 33 51 962
spec 961 17 963
+ 1 886
+ 5 694
= 966 8
= 103 614
spec 15 17 184
spec 968 51 969
refl 965
law 971
subst 967 886 867 970 972
+ 957 1
= 974 912
spec 23 1 184
spec 22 17 976
spec 975 51 977
subst 959 965 960 973 978
subst 959 960 951 964 979
s 42
= 1 958
+ 42 0
s 983
+ 957 0
s 985
= 986 142
add0 42
law 988
refl 984
law 990
subst 987 983 42 989 991
addS 42 0
law 993
subst 959 984 981 992 994
refl 956
law 996
subst 982 956 981 995 997
= 953 142
spec 968 1 969
refl 952
law 1001
subst 999 25 42 1000 1002
subst 955 981 956 998 1003
subst 955 956 951 980 1004
subst 954 952 951 1005 1002
+ 677 5
= 1007 1
+ 51 602
= 1009 153
refl 879
law 1011
subst 1010 25 42 1000 1012
= 678 624
spec 687 17 688
spec 1014 1 1015
subst 1008 879 951 1013 1016
= 943 13
= 165 1
= 1 694
= 694 1
= 700 142
refl 889
law 1023
subst 1022 736 17 738 1024
addS 17 0
law 1026
subst 1021 889 117 1025 1027
refl 886
law 1029
subst 1020 886 117 1028 1030
subst 1019 886 867 970 1031
refl 118
law 1033
subst 1018 117 867 1032 1034
subst 950 878 951 1017 1035
subst 950 951 952 1006 1036
subst 944 25 5 949 1037
mp 119 942 1038
intro 1039
mp 941 184 1040
intro 1041
gen 1042
mp 97 184 1043
intro 1044
dne 1045
intro 1046
gen 1047
gen 1048
mp 125 937 1049
intro 1050
= 612 17
imp 1052 89
all 1053
imp 1054 89
= 639 102
imp 1056 89
all 1057
imp 1058 89
+ 187 8
= 1060 17
spec 1057 8 184
+ 209 18
= 1063 1
= 1 625
refl 103
law 1066
subst 1065 103 17 184 1067
subst 603 17 103 1068 610
= 1063 13
= 1 187
+ 209 17
= 1 1072
refl 625
law 1074
subst 1073 625 102 184 1075
refl 102
law 1077
subst 1071 102 625 1076 1078
+ 5 187
+ 1 1080
+ 625 1
+ 1072 5
= 1 1083
= 1083 1
+ 1080 1
+ 17 209
+ 1087 5
= 1088 1
+ 5 628
spec 914 1 915
spec 32 187 1091
+ 5 612
+ 209 5
+ 17 1094
= 1095 25
+ 1 209
= 639 1097
spec 15 187 184
spec 1098 1 1099
refl 1093
law 1101
subst 1096 612 628 1100 1102
+ 1087 1
+ 17 639
= 1104 1105
+ 602 1
= 1107 911
all 1108
spec 23 5 184
spec 1109 187 1110
spec 1106 1 1111
subst 1089 1093 1090 1103 1112
subst 1089 1090 1081 1092 1113
= 1083 13
spec 1098 5 1099
refl 1082
law 1117
subst 1115 625 1080 1116 1118
subst 1085 1086 1081 1114 1119
subst 1084 1082 1081 1120 1118
+ 187 13
+ 5 17
+ 209 1123
= 1124 1
+ 1 625
+ 5 1072
= 1127 8
refl 1126
law 1129
subst 1128 625 1080 1116 1130
+ 265 8
+ 265 1
+ 5 1133
= 1132 1134
all 1135
spec 34 187 184
spec 1136 1 1137
spec 641 5 1138
subst 1125 1126 1081 1131 1139
= 1063 639
refl 1060
law 1142
subst 1141 8 13 874 1143
subst 1064 1122 1081 1140 1144
subst 1064 1081 1082 1121 1145
subst 1070 625 102 1079 1146
subst 1064 103 17 1069 1147
mp 1061 1062 1148
intro 1149
mp 1059 184 1150
intro 1151
gen 1152
mp 106 184 1153
intro 1154
dne 1155
mp 1055 184 1156
intro 1157
gen 1158
mp 106 184 1159
intro 1160
dne 1161
intro 1162
intro 1163
gen 1164
gen 1165
gen 1166
mp 116 1051 1167
intro 1168
= 657 1
spec 96 0 184
= 736 1
subst 1172 5 1 184 860
mp 1170 1171 1173
intro 1174
intro 1175
gen 1176
gen 1177
mp 101 1169 1178
intro 1179
spec 90 1 184
spec 3 1 184
mp 3 1181 1182
intro 1183
gen 1184
mp 93 1180 1185
intro 1186
* 69 142
* 5 142
* 17 1189
= 1188 1190
imp 84 1191
all 1192
* 59 0
* 1 0
* 5 1195
= 1194 1196
ind 84
* 69 0
= 1199 1
* 5 0
* 17 0
= 1202 70
= 1 1201
mul0 1
law 1205
refl 1195
law 1207
subst 1204 1195 0 1206 1208
refl 1201
law 1210
subst 1203 0 1195 1209 1211
= 1 1202
mul0 5
law 1214
subst 1213 1201 0 1215 1211
subst 572 1201 1196 1212 1216
mul0 59
law 1218
subst 1200 0 1196 1217 1219
mp 1197 1198 1220
* 102 17
* 1222 6
= 1223 1
+ 82 69
* 1222 5
+ 1226 1222
= 1227 1
+ 83 69
* 102 69
+ 1230 1222
= 1231 1
+ 59 5
* 17 1233
+ 69 17
* 102 1235
* 102 1
= 1236 1237
* 17 6
= 1 1239
mulS 5 1
law 1241
refl 1189
law 1243
subst 1240 1189 1233 1242 1244
refl 1234
law 1246
subst 1238 1233 1189 1245 1247
= 1 1236
* 102 208
+ 1230 1237
= 1250 1251
* 187 8
* 187 5
* 187 1
+ 1254 1255
= 1253 1256
all 1257
spec 74 17 184
spec 1258 59 1259
spec 1252 5 1260
subst 1249 1234 1229 1261 1247
subst 1232 1234 1190 1248 1262
+ 1 1222
= 1227 1264
refl 1225
law 1266
subst 1265 82 83 184 1267
subst 1228 1229 1190 1263 1268
mulS 69 1
law 1270
subst 1224 1225 1190 1269 1271
intro 1272
gen 1273
mp 1193 1221 1274
gen 1275
gen 1276
mp 87 1187 1277
intro 1278
+ 102 17
* 1280 5
= 1281 1
* 1 18
* 5 1280
= 1284 1
* 1 17
+ 1286 64
* 5 102
* 5 17
+ 1288 1289
= 1290 1
+ 70 64
+ 192 1289
= 1293 193
spec 66 1 184
spec 65 5 1295
refl 1292
law 1297
subst 1294 64 59 1296 1298
+ 1 1289
= 1290 1300
spec 65 17 1295
refl 1287
law 1303
subst 1301 1286 70 1302 1304
subst 1291 1292 77 1299 1305
* 5 103
+ 1288 59
= 1307 1308
spec 74 1 184
spec 73 17 1310
spec 1309 5 1311
subst 1285 1287 77 1306 1312
* 1280 1
* 1 1280
= 1314 1315
spec 66 18 184
spec 1316 1 1317
subst 1282 1283 77 1313 1318
gen 1319
gen 1320
gen 1321
mp 81 1279 1322
intro 1323
* 17 840
* 17 142
+ 69 1326
= 1325 1327
imp 72 1328
all 1329
* 5 655
+ 59 1201
= 1331 1332
ind 72
* 17 657
= 1335 1
= 69 1
+ 59 0
+ 69 0
= 1339 208
refl 1338
law 1341
subst 1340 0 1201 1216 1342
= 1 1339
add0 59
law 1345
subst 1344 1338 59 1346 1342
subst 1337 1338 1332 1343 1347
= 1335 70
refl 1331
law 1350
subst 1349 655 1 661 1351
subst 1336 59 1332 1348 1352
mp 1333 1334 1353
* 102 854
= 1355 1
* 17 9
s 18
* 102 1358
= 1359 1
+ 68 17
* 102 18
+ 1362 102
= 1363 1
+ 71 17
+ 1222 192
+ 1366 102
= 1367 1
+ 70 17
+ 69 1369
+ 192 102
+ 1222 1371
+ 1222 1
= 1372 1373
* 102 6
= 1 1375
mulS 17 1
law 1377
refl 1326
law 1379
subst 1376 1326 1369 1378 1380
refl 1370
law 1382
subst 1374 1369 1326 1381 1383
+ 1366 1
+ 1222 193
= 1385 1386
* 187 102
+ 1388 5
+ 1389 1
+ 1388 8
= 1390 1391
all 1392
spec 23 69 184
spec 1393 70 1394
spec 1387 17 1395
subst 1368 1370 1327 1384 1396
= 1363 614
refl 1361
law 1399
subst 1398 68 71 184 1400
subst 1364 1365 1327 1397 1401
mulS 17 8
law 1403
subst 1360 1361 1327 1402 1404
= 1355 1237
addS 5 1
law 1407
refl 1325
law 1409
subst 1406 840 9 1408 1410
subst 1356 1357 1327 1405 1411
intro 1412
gen 1413
mp 1330 1354 1414
gen 1415
gen 1416
mp 75 1324 1417
intro 1418
* 142 5
= 1189 1420
imp 65 1421
all 1422
= 1195 48
ind 65
= 1201 1
* 0 5
= 1 1427
spec 49 1 184
refl 48
law 1430
subst 1428 48 0 1429 1431
subst 1426 0 48 1432 1206
mp 1424 1425 1433
= 1239 1
= 1235 1
+ 64 5
* 6 17
= 1 1438
spec 62 1 184
spec 61 5 1440
refl 1420
law 1442
subst 1439 1420 1437 1441 1443
= 1235 42
refl 1233
law 1446
subst 1445 59 64 184 1447
subst 1436 1437 1420 1444 1448
subst 1435 1233 1420 1449 1242
intro 1450
gen 1451
mp 1423 1434 1452
gen 1453
mp 67 1419 1454
intro 1455
* 6 142
+ 1189 142
= 1457 1458
imp 61 1459
all 1460
+ 1195 0
= 366 1462
ind 61
= 370 1
+ 1201 0
= 1 1466
add0 1195
law 1468
refl 1462
law 1470
subst 1467 1462 1195 1469 1471
subst 572 1195 1462 1472 1209
subst 1465 0 1462 1473 374
mp 1463 1464 1474
* 117 6
= 1476 1
* 117 5
+ 1478 117
= 1479 1
+ 60 6
+ 69 5
+ 1482 117
= 1483 1
+ 60 5
s 1485
+ 1482 17
s 1487
= 1488 1
+ 1233 1
s 1490
+ 1235 5
s 1492
= 1493 1
+ 1233 142
+ 1235 6
= 1496 842
refl 1495
law 1498
subst 1497 1233 1189 1245 1499
= 1 1496
addS 1233 1
law 1502
subst 1501 1495 1491 1503 1499
subst 1494 1495 1458 1500 1504
= 1488 142
+ 1482 1
+ 208 5
= 1507 1508
+ 1222 5
+ 1510 1
+ 1373 5
= 1511 1512
all 1513
spec 29 59 184
spec 1514 1 1515
spec 1509 5 1516
refl 1486
law 1518
subst 1506 1485 1490 1517 1519
subst 1489 1491 1458 1505 1520
addS 60 5
law 1522
subst 1484 1486 1458 1521 1523
= 1479 846
subst 1525 58 60 184 517
subst 1480 1481 1458 1524 1526
mulS 6 1
law 1528
subst 1477 515 1458 1527 1529
intro 1530
gen 1531
mp 1461 1475 1532
gen 1533
mp 63 1456 1534
intro 1535
* 51 142
= 1537 142
imp 56 1538
all 1539
* 51 0
= 1541 0
ind 56
mul0 51
law 1544
mp 1542 1543 1545
* 51 6
= 1547 1
+ 55 51
* 51 5
+ 1550 51
= 1551 1
+ 55 0
s 1553
+ 1550 0
s 1555
= 1556 1
s 55
s 1550
= 1559 142
refl 1558
law 1561
subst 1560 55 1 184 1562
= 1556 142
add0 55
law 1565
refl 1554
law 1567
subst 1564 1553 55 1566 1568
subst 1557 1558 142 1563 1569
addS 55 0
law 1571
subst 1552 1554 142 1570 1572
mulS 51 1
law 1574
subst 1548 1549 142 1573 1575
intro 1576
gen 1577
mp 1540 1546 1578
mp 57 1536 1579
intro 1580
* 5 51
= 1582 1
+ 1195 1
+ 1201 5
= 1585 1
= 1585 13
refl 1584
law 1588
subst 1587 1195 0 1206 1589
subst 1586 2 1 1182 1590
mulS 1 0
law 1592
subst 1583 1584 1 1591 1593
gen 1594
mp 54 1581 1595
intro 1596
* 0 142
= 1598 0
imp 49 1599
all 1600
* 0 0
= 1602 0
ind 49
mul0 0
law 1605
mp 1603 1604 1606
* 0 6
= 1608 1
+ 48 0
+ 1427 0
= 1611 1
add0 48
law 1613
subst 1612 48 0 184 1614
mulS 0 1
law 1616
subst 1609 1610 0 1615 1617
intro 1618
gen 1619
mp 1601 1607 1620
mp 50 1597 1621
intro 1622
= 103 25
= 102 17
imp 1624 1625
= 612 8
= 187 5
imp 1627 1628
all 1629
spec 40 17 184
spec 1630 5 1631
spec 1626 1 1632
= 602 1
= 957 1
spec 14 5 650
subst 1635 13 8 1636 184
subst 1634 42 8 1637 1000
mp 36 1633 1638
intro 1639
gen 1640
gen 1641
gen 1642
mp 47 1623 1643
intro 1644
+ 17 142
= 1646 840
imp 1647 37
imp 38 1648
all 1649
= 657 655
imp 1651 94
ind 38
= 17 1
subst 1172 655 1 661 184
subst 1654 657 1 1655 863
intro 1656
mp 1652 1653 1657
= 952 9
inj 25 8
law 1660
+ 102 6
= 1662 1
subst 1663 840 9 1408 184
= 1 1662
addS 17 1
law 1666
refl 1646
law 1668
subst 1665 1646 952 1667 1669
subst 955 1646 9 1664 1670
mp 1659 1661 1671
mp 36 184 1672
intro 1673
intro 1674
gen 1675
mp 1650 1658 1676
gen 1677
gen 1678
mp 41 1645 1679
intro 1680
+ 102 18
= 1682 1
+ 1280 5
= 1684 1
+ 1123 1
+ 17 102
+ 1687 1
+ 17 103
= 1688 1689
spec 1109 17 1110
spec 1690 1 1691
= 1684 13
spec 968 5 969
refl 19
law 1695
subst 1693 18 1123 1694 1696
subst 1685 1686 31 1692 1697
= 1 1684
+ 1280 1
+ 102 25
= 1700 1701
= 1082 1060
all 1703
spec 23 17 184
spec 1704 5 1705
spec 1702 1 1706
subst 1699 19 20 1707 1696
subst 1683 19 31 1698 1708
gen 1709
gen 1710
gen 1711
mp 35 1681 1712
intro 1713
+ 17 13
+ 602 17
= 1 1716
spec 1704 1 1705
spec 1108 5 1718
refl 26
law 1720
subst 1717 26 1715 1719 1721
= 1682 103
refl 20
law 1724
subst 1723 8 13 874 1725
subst 1683 1715 26 1722 1726
subst 1685 20 26 1727 1707
gen 1728
gen 1729
gen 1730
mp 30 1714 1731
intro 1732
+ 18 142
+ 17 840
= 1734 1735
imp 21 1736
all 1737
+ 8 0
+ 5 655
= 1739 1740
ind 21
+ 18 0
= 1743 1
= 18 25
= 1 657
refl 655
law 1747
subst 1746 655 1 661 1748
refl 8
law 1750
subst 1745 1 655 1749 1751
add0 8
law 1753
subst 1744 8 1740 1752 1754
mp 1741 1742 1755
+ 1280 6
= 1757 1
s 19
s 1684
= 1760 1
s 20
s 1682
= 1763 1
+ 17 9
+ 102 1358
= 1766 103
= 1 854
subst 1768 840 9 1408 921
refl 1765
law 1770
subst 1767 9 840 1769 1771
= 1 1766
addS 17 8
law 1774
subst 1773 1765 1762 1775 1771
subst 1764 1765 1735 1772 1776
= 1760 142
refl 1759
law 1779
subst 1778 19 20 184 1780
subst 1761 1762 1735 1777 1781
addS 18 1
law 1783
subst 1758 1759 1735 1782 1784
intro 1785
gen 1786
mp 1738 1756 1787
gen 1788
gen 1789
mp 24 1733 1790
intro 1791
+ 142 5
= 840 1793
imp 14 1794
all 1795
= 655 2
ind 14
+ 0 5
= 1 1799
refl 2
law 1801
subst 1800 2 1 1182 1802
subst 1170 1 2 1803 661
mp 1797 1798 1804
= 1358 1
s 13
+ 6 17
= 1 1808
spec 11 1 184
spec 10 5 1810
refl 1793
law 1812
subst 1809 1793 1807 1811 1813
= 1358 142
refl 9
law 1816
subst 1815 8 13 184 1817
subst 1806 1807 1793 1814 1818
subst 855 9 1793 1819 1408
intro 1820
gen 1821
mp 1796 1805 1822
gen 1823
mp 16 1792 1824
intro 1825
+ 6 142
s 840
= 1827 1828
imp 10 1829
all 1830
+ 142 0
= 1832 656
ind 10
+ 6 0
= 1835 1
subst 766 1 655 1749 791
add0 142
law 1838
subst 1836 142 656 1837 1839
mp 1833 1834 1840
+ 117 6
= 1842 1
s 7
s 856
= 1845 1
s 9
s 1358
= 1848 142
refl 1847
law 1850
subst 1849 9 840 1769 1851
= 1845 142
refl 1844
law 1854
subst 1853 7 9 184 1855
subst 1846 1847 1828 1852 1856
addS 6 1
law 1858
subst 1843 1844 1828 1857 1859
intro 1860
gen 1861
mp 1831 1841 1862
gen 1863
mp 12 1826 1864
intro 1865
+ 0 142
= 1867 142
imp 3 1868
all 1869
+ 0 0
= 1871 0
ind 3
add0 0
law 1874
mp 1872 1873 1875
+ 0 6
= 1877 1
s 2
s 1799
= 1880 142
refl 1879
law 1882
subst 1881 2 1 184 1883
addS 0 1
law 1885
subst 1878 1879 142 1884 1886
intro 1887
gen 1888
mp 1870 1876 1889
mp 4 1866 1890"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))))) :=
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
