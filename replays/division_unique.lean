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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
* 10 0
v n2
+ 11 12
= 13 4
imp 14 6
imp 9 15
imp 16 6
v n1
s 18
+ 19 2
= 20 4
imp 21 6
all 22
imp 23 6
* 10 18
+ 25 2
= 26 4
imp 27 6
imp 24 28
imp 29 6
= 0 18
= 12 2
imp 32 6
imp 31 33
imp 34 6
imp 30 35
imp 17 36
all 37
all 38
all 39
all 40
all 41
all 42"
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
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
= 218 179
imp 239 89
all 240
= 202 218
imp 242 89
all 243
imp 244 89
hyp
spec 207 122 246
s 107
+ 248 1
= 249 218
imp 250 89
all 251
imp 252 89
= 202 248
imp 254 89
all 255
imp 256 89
= 202 216
imp 258 89
all 259
imp 260 89
= 217 5
imp 262 89
all 263
imp 264 89
imp 265 206
imp 261 266
= 202 17
imp 268 89
all 269
imp 270 89
imp 103 206
imp 271 272
all 273
spec 120 51 246
spec 274 154 275
spec 267 122 276
= 2 107
imp 278 89
all 279
imp 280 89
= 202 6
imp 282 89
all 283
imp 284 89
imp 97 285
spec 161 0 246
spec 286 17 287
spec 97 17 246
mp 281 288 289
mp 257 277 290
* 122 107
+ 292 17
= 293 218
imp 294 89
imp 253 295
mp 253 246 246
intro 297
intro 298
mp 296 246 299
intro 300
dne 301
mp 253 291 302
mp 245 247 303
= 122 17
= 107 5
imp 306 89
imp 305 307
imp 308 89
= 217 6
imp 310 89
all 311
imp 312 89
* 179 122
+ 314 107
v n6
= 315 316
imp 317 89
imp 313 318
imp 319 89
* 179 17
+ 321 5
= 322 316
imp 323 89
imp 159 324
imp 325 89
= 108 218
imp 327 89
all 328
imp 329 89
+ 218 1
= 331 107
imp 332 89
all 333
imp 334 89
+ 316 1
= 336 5
imp 337 89
all 338
imp 339 89
= 8 316
imp 341 89
all 342
imp 343 89
= 218 1
imp 344 345
imp 340 346
spec 200 122 246
spec 347 17 348
= 249 154
imp 350 89
all 351
imp 352 89
* 6 107
+ 354 17
v n7
= 355 356
+ 58 122
= 358 356
= 8 122
imp 360 89
all 361
imp 362 89
imp 359 363
imp 357 364
imp 353 365
= 217 248
imp 367 89
all 368
imp 369 89
* 154 5
+ 371 107
v n8
= 372 373
* 154 1
+ 375 218
= 376 373
imp 377 190
imp 374 378
imp 370 379
all 380
+ 219 1
= 382 216
imp 383 89
all 384
imp 385 89
* 248 5
+ 387 122
v n9
= 388 389
* 248 1
+ 391 17
= 392 389
imp 393 190
imp 390 394
imp 386 395
all 396
all 397
v n10
= 225 399
= 228 399
imp 401 190
imp 400 402
imp 223 403
all 404
all 405
all 406
v n11
= 225 408
= 228 408
imp 410 190
imp 409 411
imp 223 412
all 413
all 414
all 415
all 416
spec 237 316 246
spec 417 1 418
spec 407 5 419
spec 398 107 420
spec 381 17 421
spec 366 122 422
mp 159 423 246
mp 323 424 246
mp 317 425 246
mp 335 349 426
= 382 154
imp 428 89
all 429
imp 430 89
* 6 218
+ 432 122
= 433 356
+ 58 17
= 435 356
imp 436 344
imp 434 437
imp 431 438
s 316
+ 440 1
= 441 248
imp 442 89
all 443
imp 444 89
+ 371 218
= 446 373
+ 375 107
= 448 373
imp 449 190
imp 447 450
imp 445 451
all 452
s 356
+ 454 1
= 455 216
imp 456 89
all 457
imp 458 89
+ 387 316
= 460 389
imp 461 394
imp 459 462
all 463
all 464
spec 407 107 419
spec 465 5 466
spec 453 122 467
spec 439 17 468
mp 313 469 246
mp 317 470 246
mp 323 471 246
mp 330 427 472
mp 305 246 473
+ 314 5
= 315 475
+ 1 122
= 477 42
imp 478 305
+ 1 218
= 480 13
= 218 5
imp 481 482
all 483
spec 46 107 246
spec 484 5 485
spec 479 314 486
= 433 1
= 356 1
= 355 435
= 1 218
refl 122
law 492
subst 491 122 17 473 493
refl 322
law 495
subst 490 17 122 494 496
= 1 355
subst 498 322 316 246 496
subst 489 322 475 497 499
subst 488 316 475 500 246
mp 476 487 501
mp 306 474 502
intro 503
intro 504
mp 323 246 246
intro 506
intro 507
mp 325 246 508
intro 509
dne 510
mp 323 505 511
intro 512
mp 159 246 246
intro 514
intro 515
mp 325 246 516
intro 517
dne 518
mp 159 513 519
intro 520
= 249 5
imp 522 89
all 523
imp 524 89
* 1 107
+ 526 17
= 527 356
imp 528 89
imp 525 529
imp 530 89
subst 531 218 179 246 246
mp 326 521 532
intro 533
mp 317 246 246
intro 535
intro 536
mp 319 246 537
intro 538
dne 539
mp 317 534 540
intro 541
mp 313 246 246
intro 543
intro 544
mp 319 246 545
intro 546
dne 547
mp 313 542 548
intro 549
= 382 5
imp 551 89
all 552
imp 553 89
* 1 218
+ 555 122
= 556 356
imp 557 89
imp 554 558
imp 559 89
subst 560 218 179 246 246
mp 320 550 561
mp 309 246 562
intro 563
gen 564
mp 241 304 565
intro 566
dne 567
intro 568
intro 569
gen 570
gen 571
gen 572
gen 573
gen 574
gen 575
intro 576
* 219 17
+ 578 122
s 579
+ 580 1
= 581 579
imp 582 89
all 583
imp 584 89
spec 167 225 246
* 219 5
+ 587 107
+ 588 1
= 589 579
imp 590 89
all 591
imp 592 89
= 581 588
imp 594 89
all 595
imp 596 89
* 440 107
+ 598 218
s 599
+ 600 1
* 440 17
+ 602 122
= 601 603
imp 604 89
all 605
imp 606 89
+ 603 1
= 608 5
imp 609 89
all 610
imp 611 89
= 601 5
imp 613 89
all 614
imp 615 89
imp 612 616
imp 607 617
* 454 122
+ 619 316
s 620
+ 621 1
= 622 17
imp 623 89
all 624
imp 625 89
= 622 5
imp 627 89
all 628
imp 629 89
imp 103 630
imp 626 631
all 632
s 225
spec 120 634 246
spec 633 228 635
spec 618 225 636
+ 578 219
+ 638 1
= 639 588
imp 640 89
all 641
imp 642 89
= 581 638
imp 644 89
all 645
imp 646 89
+ 598 440
= 601 648
imp 649 89
all 650
imp 651 89
+ 648 1
= 653 5
imp 654 89
all 655
imp 656 89
imp 657 616
imp 652 658
+ 224 216
spec 633 660 635
spec 659 228 661
+ 578 216
+ 663 1
= 664 638
imp 665 89
all 666
imp 667 89
= 581 663
imp 669 89
all 670
imp 671 89
+ 598 219
= 601 673
imp 674 89
all 675
imp 676 89
+ 673 1
= 678 5
imp 679 89
all 680
imp 681 89
imp 682 616
imp 677 683
+ 224 248
spec 633 685 635
spec 684 660 686
= 634 685
= 580 1
imp 689 616
spec 105 634 246
spec 690 685 691
= 1 663
addS 224 107
law 694
refl 685
law 696
subst 693 685 634 695 697
mp 688 692 698
mp 672 687 699
+ 578 1
= 701 578
imp 702 89
all 703
imp 704 89
+ 598 1
= 706 598
imp 707 89
all 708
imp 709 89
+ 598 5
= 678 711
imp 712 89
all 713
imp 714 89
imp 554 715
imp 710 716
+ 619 1
= 718 619
imp 719 89
all 720
imp 721 89
+ 619 17
+ 723 1
+ 619 5
= 724 725
imp 726 89
all 727
imp 728 89
imp 103 729
imp 722 730
all 731
s 373
* 733 218
+ 734 1
= 735 107
imp 736 89
all 737
imp 738 89
+ 734 17
+ 740 1
= 741 130
imp 742 89
all 743
imp 744 89
imp 103 745
imp 739 746
all 747
all 748
spec 139 224 246
spec 749 224 750
spec 732 248 751
spec 717 216 752
spec 92 224 246
mp 705 753 754
mp 223 755 246
mp 668 700 756
mp 647 662 757
+ 587 1
= 759 588
imp 760 89
all 761
imp 762 89
= 639 587
imp 764 89
all 765
imp 766 89
= 653 602
imp 768 89
all 769
imp 770 89
+ 602 1
= 772 5
imp 773 89
all 774
imp 775 89
imp 776 657
imp 771 777
+ 619 454
+ 779 1
= 780 17
imp 781 89
all 782
imp 783 89
= 780 5
imp 785 89
all 786
imp 787 89
imp 103 788
imp 784 789
all 790
spec 120 660 246
spec 791 227 792
spec 778 228 793
* 219 154
+ 795 1
= 796 587
imp 797 89
all 798
imp 799 89
= 639 795
imp 801 89
all 802
imp 803 89
* 440 248
= 653 805
imp 806 89
all 807
imp 808 89
+ 805 1
= 810 5
imp 811 89
all 812
imp 813 89
imp 814 657
imp 809 815
* 216 6
spec 791 817 792
spec 816 227 818
= 660 817
= 638 1
imp 821 657
spec 105 660 246
spec 822 817 823
= 1 795
mulS 216 5
law 826
refl 817
law 828
subst 825 817 660 827 829
mp 820 824 830
mp 804 819 831
= 382 219
imp 833 89
all 834
imp 835 89
= 441 440
imp 837 89
all 838
imp 839 89
* 440 5
= 810 841
imp 842 89
all 843
imp 844 89
imp 525 845
imp 840 846
= 455 454
imp 848 89
all 849
imp 850 89
* 454 17
+ 852 1
* 454 5
= 853 854
imp 855 89
all 856
imp 857 89
imp 103 858
imp 851 859
all 860
+ 733 1
= 862 107
imp 863 89
all 864
imp 865 89
* 733 17
+ 867 1
= 868 143
imp 869 89
all 870
imp 871 89
imp 103 872
imp 866 873
all 874
all 875
spec 152 216 246
spec 876 216 877
spec 861 6 878
spec 847 1 879
spec 92 216 246
mp 836 880 881
mp 172 882 246
mp 800 832 883
mp 767 794 884
= 228 228
spec 761 17 246
refl 228
law 888
mp 886 887 889
intro 890
mp 763 885 891
mp 643 758 892
mp 597 637 893
= 228 225
= 588 1
imp 896 612
spec 105 228 246
spec 897 225 898
= 1 579
refl 225
law 901
subst 900 225 218 246 902
subst 896 218 225 903 246
mp 895 899 904
mp 593 894 905
mp 585 586 906
intro 907
imp 190 89
spec 214 1 246
spec 213 5 910
mp 909 911 246
mp 172 908 912
intro 913
dne 914
intro 915
intro 916
intro 917
gen 918
gen 919
gen 920
gen 921
gen 922
gen 923
mp 238 577 924
intro 925
= 1 5
imp 927 89
spec 196 1 246
spec 195 5 929
imp 116 89
= 8 107
imp 932 89
all 933
imp 934 89
imp 931 935
spec 192 5 246
spec 936 1 937
mp 186 938 246
mp 190 930 939
= 17 1
imp 941 116
spec 105 5 246
spec 942 1 943
refl 1
law 945
subst 927 1 5 246 946
mp 99 944 947
mp 103 246 948
intro 949
mp 928 940 950
intro 951
gen 952
gen 953
mp 215 926 954
intro 955
spec 184 1 246
= 0 1
imp 958 89
imp 206 959
spec 175 0 246
spec 960 1 961
mp 206 962 246
subst 927 1 0 246 946
mp 958 963 964
intro 965
mp 178 957 966
intro 967
gen 968
mp 208 956 969
intro 970
= 155 17
imp 972 89
all 973
imp 974 89
spec 167 5 246
= 249 17
imp 977 89
all 978
imp 979 89
imp 103 525
imp 980 981
= 217 17
imp 983 89
all 984
imp 985 89
imp 103 265
imp 986 987
all 988
spec 120 6 246
spec 989 1 990
spec 982 5 991
imp 941 89
imp 993 525
imp 116 994
spec 196 5 246
spec 995 1 996
mp 103 997 246
mp 173 998 246
mp 172 992 999
mp 190 1000 246
mp 975 976 1001
intro 1002
dne 1003
intro 1004
intro 1005
gen 1006
gen 1007
mp 201 971 1008
intro 1009
mp 178 957 246
= 217 107
imp 1012 89
all 1013
imp 1014 89
spec 1013 1 246
+ 216 5
= 1017 1
= 1 107
= 1 128
refl 130
law 1021
subst 1020 130 17 246 1022
refl 17
law 1024
subst 1019 17 130 1023 1025
= 1017 123
= 1 17
refl 5
law 1029
subst 1028 5 179 246 1030
+ 1 107
+ 51 1032
+ 107 179
+ 122 6
= 1 1035
= 1035 1
+ 107 202
+ 51 5
+ 122 1039
= 1040 1
+ 51 108
+ 122 5
+ 51 1043
= 1044 202
= 123 477
spec 15 107 246
spec 1046 1 1047
refl 1042
law 1049
subst 1045 108 1032 1048 1050
+ 122 202
+ 51 123
= 1052 1053
+ 218 8
+ 5 331
= 1055 1056
all 1057
spec 34 107 246
spec 1058 51 1059
spec 1054 1 1060
subst 1041 1042 1033 1051 1061
= 1035 123
= 6 1
+ 1 51
spec 15 1 246
spec 14 51 1066
+ 5 51
= 1 1068
= 1068 1
+ 1 0
s 1071
+ 5 0
s 1073
= 1074 179
add0 1
law 1076
refl 1072
law 1078
subst 1075 1071 1 1077 1079
addS 1 0
law 1081
subst 1070 1072 179 1080 1082
refl 1065
law 1084
subst 1069 1065 179 1083 1085
subst 1064 1065 202 1067 1086
refl 1034
law 1088
subst 1063 179 202 1087 1089
subst 1037 1038 1033 1062 1090
subst 1036 1034 1033 1091 1089
+ 51 107
+ 1093 1
+ 51 122
+ 1095 5
= 1096 1
+ 1095 1
= 1098 1053
+ 1039 1
+ 51 8
= 1100 1101
all 1102
spec 23 51 246
spec 1103 107 1104
spec 1099 1 1105
subst 1097 1042 1033 1051 1106
= 1017 13
= 216 1
+ 107 51
spec 1046 51 1047
+ 122 51
= 1 1112
= 1112 1
+ 107 0
s 1115
+ 122 0
s 1117
= 1118 179
add0 107
law 1120
refl 1116
law 1122
subst 1119 1115 107 1121 1123
addS 107 0
law 1125
subst 1114 1116 248 1124 1126
refl 1110
law 1128
subst 1113 1110 248 1127 1129
subst 1109 1110 1093 1111 1130
refl 249
law 1132
subst 1108 248 1093 1131 1133
subst 1018 1094 1033 1107 1134
subst 1018 1033 1034 1092 1135
subst 1027 179 5 1031 1136
subst 1018 130 17 1026 1137
mp 977 1016 1138
intro 1139
mp 1015 246 1140
intro 1141
gen 1142
mp 182 1011 1143
intro 1144
dne 1145
mp 980 246 1146
intro 1147
= 107 1
= 107 108
= 1 1115
+ 17 0
add0 17
law 1153
refl 1152
law 1155
subst 1151 1152 17 1154 1156
subst 1150 0 1 964 1157
subst 1149 25 5 246 1158
mp 37 246 1159
intro 1160
dne 1161
mp 980 246 1162
intro 1163
mp 178 1148 1164
intro 1165
dne 1166
mp 980 246 1167
intro 1168
gen 1169
mp 102 246 1170
intro 1171
dne 1172
intro 1173
intro 1174
gen 1175
gen 1176
mp 197 1010 1177
intro 1178
imp 172 89
= 8 154
imp 1181 89
all 1182
imp 1183 89
imp 1180 1184
all 1185
imp 192 1186
all 1187
imp 97 89
= 8 0
imp 1190 89
all 1191
imp 1192 89
imp 1189 1193
all 1194
ind 192
spec 97 1 246
mp 97 246 1197
intro 1198
dne 1199
intro 1200
gen 1201
mp 1195 1196 1202
= 25 248
imp 1204 89
all 1205
imp 1206 89
= 8 216
imp 1208 89
all 1209
imp 1210 89
spec 161 1 246
spec 160 17 1212
= 123 5
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1218 363
spec 1219 1 246
imp 1217 313
spec 161 17 246
spec 1221 1 1222
mp 116 1223 246
subst 265 179 5 1031 1224
mp 980 246 1225
intro 1226
mp 931 1220 1227
mp 935 1213 1228
subst 1211 179 5 1031 1229
mp 1207 246 1230
intro 1231
gen 1232
mp 182 1011 1233
intro 1234
dne 1235
mp 1184 246 1236
intro 1237
= 8 248
imp 1239 89
all 1240
imp 1241 89
spec 97 6 246
subst 1242 0 1 964 1243
mp 1184 246 1244
intro 1245
mp 178 1238 1246
intro 1247
dne 1248
intro 1249
gen 1250
intro 1251
gen 1252
mp 1188 1203 1253
mp 193 1179 1254
intro 1255
= 179 0
imp 1257 89
= 6 179
imp 1259 89
all 1260
imp 1261 89
imp 1258 1262
imp 184 1263
all 1264
= 0 0
imp 1266 89
= 0 179
imp 1268 89
all 1269
imp 1270 89
imp 1267 1271
ind 184
refl 0
law 1274
mp 1266 246 1275
intro 1276
dne 1277
intro 1278
mp 1272 1273 1279
= 179 179
spec 1260 1 246
refl 179
law 1283
mp 1281 1282 1284
intro 1285
intro 1286
intro 1287
gen 1288
mp 1265 1280 1289
mp 185 1256 1290
intro 1291
mp 172 992 246
spec 105 1 246
spec 104 5 1294
subst 1028 5 1 246 1030
mp 927 1295 1296
mp 190 1293 1297
mp 975 976 1298
intro 1299
intro 1300
gen 1301
gen 1302
mp 176 1292 1303
intro 1304
nz 1
law 1306
+ 5 179
= 1308 1073
+ 1 6
= 1310 1071
= 6 0
imp 1311 1312
+ 1 154
= 1314 13
= 154 5
imp 1315 1316
all 1317
spec 46 179 246
spec 1318 0 1319
spec 1313 5 1320
+ 17 6
= 1322 1
+ 154 5
= 1324 1
= 1 1152
add0 5
law 1327
refl 1073
law 1329
subst 1326 1073 5 1328 1330
subst 1325 5 1073 1331 246
+ 51 13
= 1 1324
+ 51 17
+ 1335 5
= 1336 1
+ 51 18
= 1338 202
= 25 42
spec 15 5 246
spec 1340 1 1341
refl 1101
law 1343
subst 1339 8 13 1342 1344
+ 1335 1
+ 51 25
= 1346 1347
spec 1103 5 1104
spec 1348 1 1349
subst 1337 1101 1333 1345 1350
= 1324 13
= 154 1
spec 1340 51 1341
+ 17 51
= 1 1355
= 1355 1
s 1152
= 1358 179
refl 1074
law 1360
subst 1359 1073 5 1328 1361
addS 5 0
law 1363
subst 1357 1074 6 1362 1364
refl 1068
law 1366
subst 1356 1068 6 1365 1367
subst 1353 1068 1039 1354 1368
refl 7
law 1370
subst 1352 6 1039 1369 1371
subst 1325 1100 1333 1351 1372
subst 1334 7 1333 1373 1371
+ 5 202
+ 17 1039
= 1376 1
+ 17 202
= 1378 1347
+ 107 8
+ 5 108
= 1380 1381
all 1382
spec 34 5 246
spec 1383 51 1384
spec 1379 1 1385
subst 1377 1101 1333 1345 1386
= 1322 25
refl 1308
law 1389
subst 1388 179 202 1087 1390
subst 1323 1375 1333 1387 1391
subst 1323 1333 7 1374 1392
subst 1323 7 1073 1332 1393
mp 1309 1321 1394
mp 1257 1307 1395
mp 89 246 1396
intro 1397
gen 1398
mp 165 246 1399
intro 1400
dne 1401
intro 1402
gen 1403
mp 168 1305 1404
intro 1405
spec 351 1 246
+ 248 5
= 1408 179
= 1 130
refl 25
law 1411
subst 1410 25 5 246 1412
subst 1028 5 25 1413 1030
= 1408 1
+ 51 42
s 25
s 130
= 1 1418
= 1418 1
+ 42 51
+ 5 107
+ 1422 51
= 1423 1
+ 1 1335
= 1375 1101
spec 34 1 246
spec 33 51 1427
spec 1426 17 1428
+ 1 1355
+ 5 1110
= 1431 8
= 108 1032
spec 15 17 246
spec 1433 51 1434
refl 1430
law 1436
subst 1432 1355 1335 1435 1437
+ 1422 1
= 1439 1381
spec 23 1 246
spec 22 17 1441
spec 1440 51 1442
subst 1424 1430 1425 1438 1443
subst 1424 1425 1416 1429 1444
s 42
= 1 1423
+ 42 0
s 1448
+ 1422 0
s 1450
= 1451 179
add0 42
law 1453
refl 1449
law 1455
subst 1452 1448 42 1454 1456
addS 42 0
law 1458
subst 1424 1449 1446 1457 1459
refl 1421
law 1461
subst 1447 1421 1446 1460 1462
= 1418 179
spec 1433 1 1434
refl 1417
law 1466
subst 1464 25 42 1465 1467
subst 1420 1446 1421 1463 1468
subst 1420 1421 1416 1445 1469
subst 1419 1417 1416 1470 1467
+ 1093 5
= 1472 1
+ 51 130
= 1474 202
refl 1347
law 1476
subst 1475 25 42 1465 1477
= 1094 1042
spec 1103 17 1104
spec 1479 1 1480
subst 1473 1347 1416 1478 1481
= 1408 13
= 248 1
= 1 1110
= 1110 1
= 1116 179
refl 1358
law 1488
subst 1487 1152 17 1154 1489
addS 17 0
law 1491
subst 1486 1358 154 1490 1492
refl 1355
law 1494
subst 1485 1355 154 1493 1495
subst 1484 1355 1335 1435 1496
refl 155
law 1498
subst 1483 154 1335 1497 1499
subst 1415 1346 1416 1482 1500
subst 1415 1416 1417 1471 1501
subst 1409 25 5 1414 1502
mp 156 1407 1503
intro 1504
mp 353 246 1505
intro 1506
gen 1507
mp 102 246 1508
intro 1509
dne 1510
intro 1511
gen 1512
gen 1513
mp 162 1406 1514
intro 1515
* 218 107
+ 1517 1
= 1518 141
imp 1519 89
all 1520
imp 1521 89
* 316 122
+ 1523 1
= 1524 1517
imp 1525 89
all 1526
imp 1527 89
* 5 107
* 122 1
+ 1529 1530
+ 1517 1531
= 1532 141
spec 1526 1531 246
* 17 122
+ 1535 64
+ 1523 1536
= 1537 526
+ 218 5
+ 316 17
= 1 1540
refl 1539
law 1542
subst 1541 1539 122 246 1543
subst 491 122 1539 1544 493
* 1540 5
+ 1535 1546
+ 1523 1547
* 1540 1
= 1548 1549
= 1 1043
refl 108
law 1552
subst 1551 108 17 246 1553
subst 1019 17 108 1554 1025
= 1548 1
* 107 218
+ 1529 1557
+ 555 1558
+ 64 1559
* 1539 108
* 1540 1043
= 1 1562
= 1562 1
+ 5 218
* 1565 1032
+ 17 316
+ 5 122
* 1567 1568
= 1569 1
+ 64 1529
+ 555 1557
+ 1571 1572
* 5 17
+ 1574 1535
* 5 316
* 122 316
+ 1576 1577
+ 1575 1578
= 1579 1
+ 1529 1572
+ 64 1581
+ 1535 1578
+ 1574 1583
+ 1574 1
= 1584 1585
+ 1576 1
+ 1535 1587
+ 1535 1
+ 1576 1589
= 1588 1590
+ 1557 8
+ 1557 1
+ 5 1593
= 1592 1594
all 1595
spec 34 1529 246
spec 1596 555 1597
spec 1591 1557 1598
refl 1582
law 1600
subst 1586 1581 1559 1599 1601
+ 1575 1
+ 1574 1589
= 1603 1604
* 17 107
+ 1606 5
+ 1607 1
+ 1606 8
= 1608 1609
all 1610
spec 23 64 246
spec 1611 1529 1612
spec 1605 1572 1613
subst 1580 1582 1560 1602 1614
* 5 1032
* 218 1032
+ 1616 1617
* 17 1568
* 316 1568
+ 1619 1620
= 1621 1
+ 1571 1617
+ 1575 1620
= 1624 1603
= 1620 1
* 218 1
+ 1627 1517
* 316 5
+ 1629 1523
= 1630 1
+ 555 1517
+ 1576 1523
= 1633 1587
* 316 1
* 1 316
= 1635 1636
spec 66 218 246
spec 1637 107 1638
refl 1632
law 1640
subst 1634 1517 1557 1639 1641
+ 1 1523
= 1630 1643
spec 1637 1 1638
refl 1628
law 1646
subst 1644 1627 555 1645 1647
subst 1631 1632 1572 1642 1648
* 316 8
+ 1629 1635
= 1650 1651
* 356 8
* 356 5
* 356 1
+ 1654 1655
= 1653 1656
all 1657
spec 74 218 246
spec 1658 1 1659
spec 1652 107 1660
subst 1626 1628 1572 1649 1661
refl 1623
law 1663
subst 1625 1617 1572 1662 1664
+ 1 1620
= 1621 1666
= 1619 1
+ 59 1529
+ 69 1535
+ 1 1535
= 1670 1671
* 1 17
= 70 1673
spec 66 5 246
spec 1674 1 1675
refl 1669
law 1677
subst 1672 59 64 1676 1678
* 107 8
* 107 1
+ 143 1681
= 1680 1682
all 1683
spec 74 5 246
spec 1684 1 1685
spec 72 107 1686
subst 1668 1669 1571 1679 1687
refl 1618
law 1689
subst 1667 1616 1571 1688 1690
subst 1622 1623 1573 1665 1691
* 1567 1
+ 70 1635
= 1693 1694
* 130 1
+ 1681 59
= 1696 1697
all 1698
spec 80 5 246
spec 1699 218 1700
spec 1695 1032 1701
subst 1570 1618 1573 1692 1702
subst 1570 1573 1560 1615 1703
* 1565 108
* 1567 1043
= 1706 1693
refl 1705
law 1708
subst 1707 108 1032 1048 1709
* 1 1043
= 1562 1711
+ 1 316
= 336 1713
spec 15 218 246
spec 1714 5 1715
refl 1561
law 1717
subst 1712 1539 1565 1716 1718
subst 1564 1705 1566 1710 1719
subst 1564 1566 1560 1704 1720
subst 1563 1561 1560 1721 1718
+ 555 1529
+ 64 1723
+ 1557 1724
+ 1576 1535
+ 1574 1726
+ 1577 1727
= 1728 1
+ 1557 1723
+ 64 1730
+ 1577 1726
+ 1574 1732
= 1733 1585
= 1732 1
+ 1557 1529
+ 555 1736
+ 1577 1535
+ 1576 1738
= 1739 1587
+ 1577 1
+ 1 1577
= 1741 1742
spec 15 1557 246
spec 1743 1529 1744
refl 1737
law 1746
subst 1740 1736 1558 1745 1747
+ 1577 1587
+ 1576 1741
= 1749 1750
* 218 356
+ 1752 8
+ 1752 1
+ 5 1754
= 1753 1755
all 1756
spec 34 1557 246
spec 1757 555 1758
spec 1751 1529 1759
subst 1735 1737 1559 1748 1760
refl 1731
law 1762
subst 1734 1730 1559 1761 1763
+ 1577 1585
+ 1574 1741
= 1765 1766
spec 1757 64 1758
spec 1767 1723 1768
subst 1729 1731 1560 1764 1769
* 1539 1
+ 1529 1771
+ 1557 1772
+ 1577 1547
= 1774 1741
= 1547 1
+ 64 555
+ 1529 1777
+ 1574 1576
+ 1535 1779
= 1780 1
+ 1529 555
+ 64 1782
+ 1535 1576
+ 1574 1784
= 1785 1585
= 1589 1671
spec 15 1529 246
spec 1787 555 1788
refl 1783
law 1790
subst 1786 1782 1723 1789 1791
+ 1535 1585
= 1793 1604
spec 1596 64 1597
spec 1794 555 1795
subst 1781 1783 1724 1792 1796
= 1547 1589
= 1546 1
* 1565 1
* 1567 5
= 1801 1
+ 59 1627
+ 69 1629
= 1804 1
+ 64 1627
+ 1574 1629
= 1807 1585
refl 1806
law 1809
subst 1808 1627 555 1645 1810
+ 1 1629
= 1804 1812
refl 1803
law 1814
subst 1813 59 64 1676 1815
subst 1805 1806 1777 1811 1816
spec 1695 1 1701
subst 1802 1803 1777 1817 1818
= 1546 64
refl 1771
law 1821
subst 1820 1539 1565 1716 1822
subst 1799 1800 1777 1819 1823
refl 1772
law 1825
subst 1798 1771 1777 1824 1826
subst 1776 1778 1724 1797 1827
refl 1773
law 1829
subst 1775 1772 1724 1828 1830
+ 1 1547
= 1548 1832
+ 1517 1772
refl 1834
law 1835
subst 1833 1517 1557 1639 1836
subst 1556 1773 1725 1831 1837
subst 1556 1725 1560 1770 1838
subst 1556 1560 1561 1722 1839
subst 1550 108 17 1555 1840
subst 1538 1539 122 1545 1841
mp 1533 1534 1842
intro 1843
mp 1528 246 1844
intro 1845
gen 1846
mp 111 246 1847
intro 1848
dne 1849
mp 1522 246 1850
intro 1851
gen 1852
mp 126 246 1853
intro 1854
dne 1855
intro 1856
intro 1857
gen 1858
gen 1859
gen 1860
gen 1861
mp 153 1516 1862
intro 1863
+ 218 107
+ 1865 1
= 1866 128
imp 1867 89
all 1868
imp 1869 89
+ 316 122
+ 1871 1
= 1872 1865
imp 1873 89
all 1874
imp 1875 89
+ 1865 8
= 1877 128
spec 1874 8 246
+ 1871 18
= 1880 1032
+ 1540 1
= 1880 1882
= 1880 1
+ 107 218
+ 5 1885
+ 1 1886
+ 1539 108
+ 1540 1043
= 1 1889
= 1889 1
+ 1565 1032
+ 1567 1568
= 1893 1
+ 1 1885
+ 5 1895
spec 1383 1 1384
spec 32 1885 1897
+ 218 1032
+ 5 1899
+ 316 1568
+ 17 1901
= 1902 25
= 1901 1
+ 1 1865
+ 5 1871
= 1906 8
spec 1714 107 1715
refl 1905
law 1909
subst 1907 1865 1885 1908 1910
+ 316 8
+ 5 336
= 1912 1913
+ 356 8
+ 356 1
+ 5 1916
= 1915 1917
all 1918
spec 34 218 246
spec 1919 1 1920
spec 1914 107 1921
subst 1904 1905 1895 1911 1922
refl 1900
law 1924
subst 1903 1899 1895 1923 1925
+ 1567 1
+ 17 336
= 1927 1928
+ 130 1
= 1930 1380
all 1931
spec 23 5 246
spec 1932 218 1933
spec 1929 1032 1934
subst 1894 1900 1896 1926 1935
subst 1894 1896 1887 1898 1936
+ 1565 108
+ 1567 1043
= 1939 1927
refl 1938
law 1941
subst 1940 108 1032 1048 1942
+ 1 1043
= 1889 1944
refl 1888
law 1946
subst 1945 1539 1565 1716 1947
subst 1891 1938 1892 1943 1948
subst 1891 1892 1887 1937 1949
subst 1890 1888 1887 1950 1947
+ 1885 13
+ 122 316
+ 5 17
+ 1953 1954
= 1955 1
+ 1 1565
+ 107 1957
+ 5 1567
+ 122 1959
= 1960 1
+ 107 1565
+ 1 1962
+ 122 1567
+ 5 1964
= 1965 8
+ 122 25
+ 17 123
= 1967 1968
spec 1058 5 1059
spec 1969 218 1970
refl 1963
law 1972
subst 1966 1962 1886 1971 1973
+ 122 8
+ 5 123
= 1975 1976
spec 1058 1 1059
spec 1977 1565 1978
subst 1961 1963 1887 1974 1979
+ 218 13
+ 107 1981
+ 316 1954
+ 122 1983
= 1984 123
= 1983 1
+ 1 1539
+ 5 1540
= 1988 8
refl 1987
law 1990
subst 1989 1539 1565 1716 1991
spec 1914 5 1921
subst 1986 1987 1957 1992 1993
refl 1982
law 1995
subst 1985 1981 1957 1994 1996
+ 1953 1
+ 122 336
= 1998 1999
+ 1539 1
= 2001 1055
all 2002
spec 23 107 246
spec 2003 218 2004
spec 2000 13 2005
subst 1956 1982 1958 1997 2006
subst 1956 1958 1887 1980 2007
+ 1885 8
+ 1953 18
= 2010 1998
refl 2009
law 2012
subst 2011 8 13 1342 2013
+ 1 18
= 1880 2015
refl 1877
law 2017
subst 2016 1865 1885 1908 2018
subst 1884 2009 1952 2014 2019
subst 1884 1952 1887 2008 2020
subst 1884 1887 1888 1951 2021
subst 1883 108 17 1555 2022
subst 1881 1539 122 1545 2023
mp 1878 1879 2024
intro 2025
mp 1876 246 2026
intro 2027
gen 2028
mp 111 246 2029
intro 2030
dne 2031
mp 1870 246 2032
intro 2033
gen 2034
mp 126 246 2035
intro 2036
dne 2037
intro 2038
intro 2039
gen 2040
gen 2041
gen 2042
gen 2043
mp 140 1864 2044
intro 2045
= 123 17
imp 2047 89
all 2048
imp 2049 89
= 1975 17
spec 333 8 246
+ 218 18
= 2053 1
= 2053 13
= 1 122
+ 218 17
= 1 2057
refl 1043
law 2059
subst 2058 1043 107 246 2060
refl 107
law 2062
subst 2056 107 1043 2061 2063
+ 1 1568
+ 1043 1
+ 2057 5
= 1 2067
= 2067 1
+ 1568 1
+ 17 218
+ 2071 5
= 2072 1
+ 5 477
spec 32 122 1897
+ 17 1539
= 2076 25
= 331 480
spec 15 122 246
spec 2078 1 2079
refl 1976
law 2081
subst 2077 123 477 2080 2082
+ 2071 1
+ 17 331
= 2084 2085
spec 1932 122 1933
spec 2086 1 2087
subst 2073 1976 2074 2083 2088
subst 2073 2074 2065 2075 2089
= 2067 13
spec 2078 5 2079
refl 2066
law 2093
subst 2091 1043 1568 2092 2094
subst 2069 2070 2065 2090 2095
subst 2068 2066 2065 2096 2094
+ 122 13
+ 218 1954
= 2099 1
+ 5 2057
= 2101 8
refl 1944
law 2103
subst 2102 1043 1568 2092 2104
all 1914
spec 34 122 246
spec 2106 1 2107
spec 1057 5 2108
subst 2100 1944 2065 2105 2109
= 2053 331
refl 1975
law 2112
subst 2111 8 13 1342 2113
subst 2054 2098 2065 2110 2114
subst 2054 2065 2066 2097 2115
subst 2055 1043 107 2064 2116
subst 2054 108 17 1555 2117
mp 2051 2052 2118
intro 2119
mp 335 246 2120
intro 2121
gen 2122
mp 111 246 2123
intro 2124
dne 2125
mp 2050 246 2126
intro 2127
gen 2128
mp 111 246 2129
intro 2130
dne 2131
intro 2132
intro 2133
gen 2134
gen 2135
gen 2136
mp 121 2046 2137
intro 2138
= 1073 1
spec 101 0 246
= 1152 1
subst 2142 5 1 246 1328
mp 2140 2141 2143
intro 2144
intro 2145
gen 2146
gen 2147
mp 106 2139 2148
intro 2149
spec 95 1 246
spec 3 1 246
mp 3 2151 2152
intro 2153
gen 2154
mp 98 2150 2155
intro 2156
= 1071 1
spec 90 0 246
mp 2158 2159 1077
intro 2160
gen 2161
mp 93 2157 2162
intro 2163
* 69 179
* 5 179
* 17 2166
= 2165 2167
imp 84 2168
all 2169
* 59 0
* 1 0
* 5 2172
= 2171 2173
ind 84
* 69 0
= 2176 1
* 5 0
* 17 0
= 2179 70
= 1 2178
mul0 1
law 2182
refl 2172
law 2184
subst 2181 2172 0 2183 2185
refl 2178
law 2187
subst 2180 0 2172 2186 2188
= 1 2179
mul0 5
law 2191
subst 2190 2178 0 2192 2188
subst 958 2178 2173 2189 2193
mul0 59
law 2195
subst 2177 0 2173 2194 2196
mp 2174 2175 2197
* 107 17
* 2199 6
= 2200 1
+ 82 69
* 2199 5
+ 2203 2199
= 2204 1
+ 83 69
* 107 69
+ 2207 2199
= 2208 1
+ 59 5
* 17 2210
+ 69 17
* 107 2212
= 2213 1681
* 17 6
= 1 2215
mulS 5 1
law 2217
refl 2166
law 2219
subst 2216 2166 2210 2218 2220
refl 2211
law 2222
subst 2214 2210 2166 2221 2223
= 1 2213
+ 69 1
* 107 2226
+ 2207 1681
= 2227 2228
* 122 8
* 122 5
+ 2231 1530
= 2230 2232
all 2233
spec 74 17 246
spec 2234 59 2235
spec 2229 5 2236
subst 2225 2211 2206 2237 2223
subst 2209 2211 2167 2224 2238
+ 1 2199
= 2204 2240
refl 2202
law 2242
subst 2241 82 83 246 2243
subst 2205 2206 2167 2239 2244
mulS 69 1
law 2246
subst 2201 2202 2167 2245 2247
intro 2248
gen 2249
mp 2170 2198 2250
gen 2251
gen 2252
mp 87 2164 2253
intro 2254
+ 107 17
* 2256 5
= 2257 1
* 1 18
* 5 2256
= 2260 1
+ 1673 64
+ 1529 1574
= 2263 1
+ 70 64
+ 143 1574
+ 143 1
= 2266 2267
spec 66 1 246
spec 65 5 2269
refl 2265
law 2271
subst 2268 64 59 2270 2272
+ 1 1574
= 2263 2274
spec 65 17 2269
refl 2262
law 2277
subst 2275 1673 70 2276 2278
subst 2264 2265 77 2273 2279
* 5 108
+ 1529 59
= 2281 2282
spec 74 1 246
spec 73 17 2284
spec 2283 5 2285
subst 2261 2262 77 2280 2286
* 2256 1
* 1 2256
= 2288 2289
spec 66 18 246
spec 2290 1 2291
subst 2258 2259 77 2287 2292
gen 2293
gen 2294
gen 2295
mp 81 2255 2296
intro 2297
* 17 1308
* 17 179
+ 69 2300
= 2299 2301
imp 72 2302
all 2303
* 5 1071
+ 59 2178
= 2305 2306
ind 72
* 17 1073
= 2309 1
= 69 1
+ 59 0
+ 69 0
= 2313 2226
refl 2312
law 2315
subst 2314 0 2178 2193 2316
= 1 2313
add0 59
law 2319
subst 2318 2312 59 2320 2316
subst 2311 2312 2306 2317 2321
= 2309 70
refl 2305
law 2324
subst 2323 1071 1 1077 2325
subst 2310 59 2306 2322 2326
mp 2307 2308 2327
* 107 1322
= 2329 1
* 17 9
s 18
* 107 2332
= 2333 1
+ 68 17
* 107 18
+ 2336 107
= 2337 1
+ 71 17
+ 2199 143
+ 2340 107
= 2341 1
+ 70 17
+ 69 2343
+ 143 107
+ 2199 2345
+ 2199 1
= 2346 2347
* 107 6
= 1 2349
mulS 17 1
law 2351
refl 2300
law 2353
subst 2350 2300 2343 2352 2354
refl 2344
law 2356
subst 2348 2343 2300 2355 2357
+ 2340 1
+ 2199 2267
= 2359 2360
+ 292 5
+ 2362 1
+ 292 8
= 2363 2364
all 2365
spec 23 69 246
spec 2366 70 2367
spec 2361 17 2368
subst 2342 2344 2301 2358 2369
= 2337 1032
refl 2335
law 2372
subst 2371 68 71 246 2373
subst 2338 2339 2301 2370 2374
mulS 17 8
law 2376
subst 2334 2335 2301 2375 2377
= 2329 1681
addS 5 1
law 2380
refl 2299
law 2382
subst 2379 1308 9 2381 2383
subst 2330 2331 2301 2378 2384
intro 2385
gen 2386
mp 2304 2328 2387
gen 2388
gen 2389
mp 75 2298 2390
intro 2391
* 179 5
= 2166 2393
imp 65 2394
all 2395
= 2172 48
ind 65
= 2178 1
* 0 5
= 1 2400
spec 49 1 246
refl 48
law 2403
subst 2401 48 0 2402 2404
subst 2399 0 48 2405 2183
mp 2397 2398 2406
= 2215 1
= 2212 1
+ 64 5
* 6 17
= 1 2411
spec 62 1 246
spec 61 5 2413
refl 2393
law 2415
subst 2412 2393 2410 2414 2416
= 2212 42
refl 2210
law 2419
subst 2418 59 64 246 2420
subst 2409 2410 2393 2417 2421
subst 2408 2210 2393 2422 2218
intro 2423
gen 2424
mp 2396 2407 2425
gen 2426
mp 67 2392 2427
intro 2428
* 6 179
+ 2166 179
= 2430 2431
imp 61 2432
all 2433
* 179 0
+ 2172 0
= 2435 2436
ind 61
* 6 0
= 2439 1
+ 2178 0
= 1 2441
add0 2172
law 2443
refl 2436
law 2445
subst 2442 2436 2172 2444 2446
subst 958 2172 2436 2447 2186
mul0 179
law 2449
subst 2440 0 2436 2448 2450
mp 2437 2438 2451
* 154 6
= 2453 1
+ 58 6
+ 371 154
= 2456 1
+ 60 6
+ 69 5
+ 2459 154
= 2460 1
+ 60 5
s 2462
+ 2459 17
s 2464
= 2465 1
+ 2210 1
s 2467
+ 2212 5
s 2469
= 2470 1
+ 2210 179
+ 2212 6
= 2473 1310
refl 2472
law 2475
subst 2474 2210 2166 2221 2476
= 1 2473
addS 2210 1
law 2479
subst 2478 2472 2468 2480 2476
subst 2471 2472 2431 2477 2481
= 2465 179
+ 2459 1
+ 2226 5
= 2484 2485
+ 2199 5
+ 2487 1
+ 2347 5
= 2488 2489
all 2490
spec 29 59 246
spec 2491 1 2492
spec 2486 5 2493
refl 2463
law 2495
subst 2483 2462 2467 2494 2496
subst 2466 2468 2431 2482 2497
addS 60 5
law 2499
subst 2461 2463 2431 2498 2500
= 2456 1314
refl 2455
law 2503
subst 2502 58 60 246 2504
subst 2457 2458 2431 2501 2505
mulS 6 1
law 2507
subst 2454 2455 2431 2506 2508
intro 2509
gen 2510
mp 2434 2452 2511
gen 2512
mp 63 2429 2513
intro 2514
* 51 179
= 2516 179
imp 56 2517
all 2518
* 51 0
= 2520 0
ind 56
mul0 51
law 2523
mp 2521 2522 2524
* 51 6
= 2526 1
+ 55 51
* 51 5
+ 2529 51
= 2530 1
+ 55 0
s 2532
+ 2529 0
s 2534
= 2535 1
s 55
s 2529
= 2538 179
refl 2537
law 2540
subst 2539 55 1 246 2541
= 2535 179
add0 55
law 2544
refl 2533
law 2546
subst 2543 2532 55 2545 2547
subst 2536 2537 179 2542 2548
addS 55 0
law 2550
subst 2531 2533 179 2549 2551
mulS 51 1
law 2553
subst 2527 2528 179 2552 2554
intro 2555
gen 2556
mp 2519 2525 2557
mp 57 2515 2558
intro 2559
* 5 51
= 2561 1
+ 2172 1
+ 2178 5
= 2564 1
= 2564 13
refl 2563
law 2567
subst 2566 2172 0 2183 2568
subst 2565 2 1 2152 2569
mulS 1 0
law 2571
subst 2562 2563 1 2570 2572
gen 2573
mp 54 2560 2574
intro 2575
* 0 179
= 2577 0
imp 49 2578
all 2579
* 0 0
= 2581 0
ind 49
mul0 0
law 2584
mp 2582 2583 2585
* 0 6
= 2587 1
+ 48 0
+ 2400 0
= 2590 1
add0 48
law 2592
subst 2591 48 0 246 2593
mulS 0 1
law 2595
subst 2588 2589 0 2594 2596
intro 2597
gen 2598
mp 2580 2586 2599
mp 50 2576 2600
intro 2601
= 108 25
= 107 17
imp 2603 2604
= 123 8
= 122 5
imp 2606 2607
all 2608
spec 40 17 246
spec 2609 5 2610
spec 2605 1 2611
= 130 1
= 1422 1
spec 14 5 1066
subst 2614 13 8 2615 246
subst 2613 42 8 2616 1465
mp 36 2612 2617
intro 2618
gen 2619
gen 2620
gen 2621
mp 47 2602 2622
intro 2623
+ 17 179
= 2625 1308
imp 2626 37
imp 38 2627
all 2628
= 1073 1071
imp 2630 99
ind 38
subst 2142 1071 1 1077 246
subst 941 1073 1 2633 1331
intro 2634
mp 2631 2632 2635
= 1417 9
inj 25 8
law 2638
+ 107 6
= 2640 1
subst 2641 1308 9 2381 246
= 1 2640
addS 17 1
law 2644
refl 2625
law 2646
subst 2643 2625 1417 2645 2647
subst 1420 2625 9 2642 2648
mp 2637 2639 2649
mp 36 246 2650
intro 2651
intro 2652
gen 2653
mp 2629 2636 2654
gen 2655
gen 2656
mp 41 2624 2657
intro 2658
+ 107 18
= 2660 1
+ 2256 5
= 2662 1
+ 1954 1
+ 17 107
+ 2665 1
+ 17 108
= 2666 2667
spec 1932 17 1933
spec 2668 1 2669
= 2662 13
spec 1433 5 1434
refl 19
law 2673
subst 2671 18 1954 2672 2674
subst 2663 2664 31 2670 2675
= 1 2662
+ 2256 1
+ 107 25
= 2678 2679
= 2066 1975
all 2681
spec 23 17 246
spec 2682 5 2683
spec 2680 1 2684
subst 2677 19 20 2685 2674
subst 2661 19 31 2676 2686
gen 2687
gen 2688
gen 2689
mp 35 2659 2690
intro 2691
+ 17 13
+ 130 17
= 1 2694
spec 2682 1 2683
spec 1931 5 2696
refl 26
law 2698
subst 2695 26 2693 2697 2699
= 2660 108
refl 20
law 2702
subst 2701 8 13 1342 2703
subst 2661 2693 26 2700 2704
subst 2663 20 26 2705 2685
gen 2706
gen 2707
gen 2708
mp 30 2692 2709
intro 2710
+ 18 179
+ 17 1308
= 2712 2713
imp 21 2714
all 2715
+ 8 0
+ 5 1071
= 2717 2718
ind 21
+ 18 0
= 2721 1
= 18 25
= 1 1073
refl 1071
law 2725
subst 2724 1071 1 1077 2726
refl 8
law 2728
subst 2723 1 1071 2727 2729
add0 8
law 2731
subst 2722 8 2718 2730 2732
mp 2719 2720 2733
+ 2256 6
= 2735 1
s 19
s 2662
= 2738 1
s 20
s 2660
= 2741 1
+ 17 9
+ 107 2332
= 2744 108
= 1 1322
subst 2746 1308 9 2381 1390
refl 2743
law 2748
subst 2745 9 1308 2747 2749
= 1 2744
addS 17 8
law 2752
subst 2751 2743 2740 2753 2749
subst 2742 2743 2713 2750 2754
= 2738 179
refl 2737
law 2757
subst 2756 19 20 246 2758
subst 2739 2740 2713 2755 2759
addS 18 1
law 2761
subst 2736 2737 2713 2760 2762
intro 2763
gen 2764
mp 2716 2734 2765
gen 2766
gen 2767
mp 24 2711 2768
intro 2769
+ 179 5
= 1308 2771
imp 14 2772
all 2773
= 1071 2
ind 14
+ 0 5
= 1 2777
refl 2
law 2779
subst 2778 2 1 2152 2780
subst 2140 1 2 2781 1077
mp 2775 2776 2782
= 2332 1
s 13
+ 6 17
= 1 2786
spec 11 1 246
spec 10 5 2788
refl 2771
law 2790
subst 2787 2771 2785 2789 2791
= 2332 179
refl 9
law 2794
subst 2793 8 13 246 2795
subst 2784 2785 2771 2792 2796
subst 1323 9 2771 2797 2381
intro 2798
gen 2799
mp 2774 2783 2800
gen 2801
mp 16 2770 2802
intro 2803
+ 6 179
s 1308
= 2805 2806
imp 10 2807
all 2808
+ 179 0
= 2810 1072
ind 10
+ 6 0
= 2813 1
subst 1259 1 1071 2727 1284
add0 179
law 2816
subst 2814 179 1072 2815 2817
mp 2811 2812 2818
+ 154 6
= 2820 1
s 7
s 1324
= 2823 1
s 9
s 2332
= 2826 179
refl 2825
law 2828
subst 2827 9 1308 2747 2829
= 2823 179
refl 2822
law 2832
subst 2831 7 9 246 2833
subst 2824 2825 2806 2830 2834
addS 6 1
law 2836
subst 2821 2822 2806 2835 2837
intro 2838
gen 2839
mp 2809 2819 2840
gen 2841
mp 12 2804 2842
intro 2843
+ 0 179
= 2845 179
imp 3 2846
all 2847
+ 0 0
= 2849 0
ind 3
add0 0
law 2852
mp 2850 2851 2853
+ 0 6
= 2855 1
s 2
s 2777
= 2858 179
refl 2857
law 2860
subst 2859 2 1 246 2861
addS 0 1
law 2863
subst 2856 2857 179 2862 2864
intro 2865
gen 2866
mp 2848 2854 2867
mp 4 2844 2868"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n4) + n5) = n0) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = n1)) ∧ (((n1 * n2) + n3) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n4) + n5) = n0)) → ((n2 = n4) ∧ (n3 = n5)))))))))) :=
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
