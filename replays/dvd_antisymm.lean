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
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
* 3 1
= 9 0
imp 10 5
all 11
imp 12 5
= 3 1
imp 13 14
imp 8 15
all 16
all 17"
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
* 122 17
+ 128 1
* 107 5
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
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 5 0
imp 201 89
hyp
= 8 107
imp 204 89
all 205
imp 206 89
= 17 1
imp 207 208
imp 116 209
spec 173 5 203
spec 210 1 211
* 107 1
= 213 5
imp 214 89
all 215
imp 216 89
imp 148 116
imp 217 218
spec 193 5 203
spec 219 1 220
mp 190 221 203
mp 148 222 203
mp 103 212 223
= 59 17
imp 225 89
all 226
imp 227 89
spec 193 1 203
spec 192 5 229
mp 228 230 203
mp 202 231 203
mp 170 224 232
mp 99 203 233
intro 234
= 1 5
= 1 17
refl 5
law 238
subst 237 5 0 203 239
subst 99 0 5 240 203
intro 241
= 48 17
imp 243 89
all 244
imp 245 89
spec 199 5 203
= 59 107
imp 248 89
all 249
imp 250 89
subst 251 1 0 203 203
mp 246 247 252
mp 201 242 253
refl 1
law 255
subst 236 1 5 254 256
mp 99 203 257
intro 258
mp 148 235 259
intro 260
dne 261
mp 99 203 262
intro 263
subst 236 1 0 203 256
subst 208 0 1 265 203
intro 266
spec 199 1 203
subst 228 5 0 203 203
mp 198 268 269
mp 147 267 270
mp 99 203 271
intro 272
mp 202 264 273
intro 274
dne 275
intro 276
intro 277
gen 278
gen 279
intro 280
spec 49 1 203
* 0 5
= 1 283
refl 48
law 285
subst 284 48 5 203 286
subst 208 48 0 282 287
mp 201 203 288
intro 289
gen 290
mp 197 203 291
intro 292
dne 293
intro 294
gen 295
mp 200 281 296
intro 297
+ 130 1
= 299 17
imp 300 89
all 301
imp 302 89
= 108 130
imp 304 89
all 305
imp 306 89
= 123 128
imp 308 89
all 309
imp 310 89
= 129 5
imp 312 89
all 313
imp 314 89
= 123 5
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
v n5
+ 322 1
= 323 17
imp 324 89
all 325
imp 326 89
= 323 5
imp 328 89
all 329
imp 330 89
imp 103 331
imp 327 332
all 333
spec 120 17 203
spec 334 70 335
spec 321 5 336
* 122 5
= 123 338
imp 339 89
all 340
imp 341 89
imp 179 342
spec 185 17 203
spec 343 1 344
= 0 1
imp 346 89
imp 347 179
imp 97 348
spec 165 0 203
spec 349 1 350
spec 97 1 203
mp 97 351 352
refl 0
law 354
subst 147 0 1 203 355
mp 147 203 356
intro 357
mp 347 353 358
mp 179 345 359
mp 307 337 360
= 130 1
imp 362 315
spec 105 70 203
spec 363 5 364
mp 187 365 203
mp 303 361 366
intro 367
* 17 0
mul0 17
law 370
= 130 213
refl 70
law 373
subst 372 1 0 203 374
subst 362 369 0 371 375
= 1 130
subst 377 70 5 203 374
subst 208 70 0 376 378
mp 201 203 379
intro 380
mp 148 368 381
mp 112 203 382
intro 383
gen 384
mp 189 203 385
intro 386
dne 387
intro 388
intro 389
gen 390
gen 391
mp 194 298 392
intro 393
* 17 51
+ 395 1
= 396 69
imp 397 89
all 398
imp 399 89
= 25 395
imp 401 89
all 402
imp 403 89
* 107 51
= 108 405
imp 406 89
all 407
imp 408 89
+ 405 1
= 410 5
imp 411 89
all 412
imp 413 89
imp 414 116
imp 409 415
= 123 17
imp 417 89
all 418
imp 419 89
imp 103 319
imp 420 421
all 422
* 5 51
spec 120 5 203
spec 423 424 425
spec 416 59 426
= 5 424
imp 208 116
spec 105 5 203
spec 429 424 430
= 1 395
spec 53 5 203
refl 424
law 434
subst 432 424 5 433 435
mp 428 431 436
mp 404 427 437
= 25 17
imp 439 89
all 440
imp 441 89
= 108 107
imp 443 89
all 444
imp 445 89
= 410 130
imp 447 89
all 448
imp 449 89
imp 179 450
imp 446 451
= 123 122
imp 453 89
all 454
imp 455 89
= 129 338
imp 457 89
all 458
imp 459 89
imp 103 460
imp 456 461
all 462
= 323 107
imp 464 89
all 465
imp 466 89
* 322 17
+ 468 1
= 469 130
imp 470 89
all 471
imp 472 89
imp 103 473
imp 467 474
all 475
all 476
spec 139 5 203
spec 477 5 478
spec 463 51 479
spec 452 1 480
spec 92 5 203
mp 442 481 482
mp 179 483 203
mp 400 438 484
intro 485
gen 486
gen 487
mp 186 394 488
intro 489
= 158 17
imp 491 89
all 492
imp 493 89
spec 145 5 203
s 107
+ 496 1
= 497 17
imp 498 89
all 499
imp 500 89
= 497 5
imp 502 89
all 503
imp 504 89
imp 103 505
imp 501 506
s 122
+ 508 1
= 509 17
imp 510 89
all 511
imp 512 89
= 509 5
imp 514 89
all 515
imp 516 89
imp 103 517
imp 513 518
all 519
spec 120 6 203
spec 520 1 521
spec 507 5 522
imp 208 89
imp 524 505
imp 116 525
spec 165 5 203
spec 526 1 527
mp 103 528 203
mp 156 529 203
mp 162 523 530
mp 170 531 203
mp 494 495 532
intro 533
dne 534
intro 535
intro 536
gen 537
gen 538
mp 174 490 539
intro 540
spec 154 1 203
mp 148 542 203
= 509 107
imp 544 89
all 545
imp 546 89
spec 545 1 203
+ 508 5
= 549 1
+ 107 5
= 1 107
+ 122 17
= 1 553
refl 551
law 555
subst 554 551 17 203 556
refl 17
law 558
subst 552 17 551 557 559
= 549 123
subst 237 5 149 203 239
+ 1 107
+ 51 563
+ 107 149
+ 122 6
= 1 566
= 566 1
+ 107 175
+ 51 5
+ 122 570
= 571 1
+ 51 108
+ 122 5
+ 51 574
= 575 175
+ 1 122
= 123 577
spec 15 107 203
spec 578 1 579
refl 573
law 581
subst 576 108 563 580 582
+ 122 175
+ 51 123
= 584 585
+ 322 8
+ 5 323
= 587 588
all 589
spec 34 107 203
spec 590 51 591
spec 586 1 592
subst 572 573 564 583 593
= 566 123
= 6 1
+ 1 51
spec 15 1 203
spec 14 51 598
+ 5 51
= 1 600
= 600 1
+ 1 0
s 603
+ 5 0
s 605
= 606 149
add0 1
law 608
refl 604
law 610
subst 607 603 1 609 611
addS 1 0
law 613
subst 602 604 149 612 614
refl 597
law 616
subst 601 597 149 615 617
subst 596 597 175 599 618
refl 565
law 620
subst 595 149 175 619 621
subst 568 569 564 594 622
subst 567 565 564 623 621
+ 51 107
+ 625 1
+ 51 122
+ 627 5
= 628 1
+ 627 1
= 630 585
+ 570 1
+ 51 8
= 632 633
all 634
spec 23 51 203
spec 635 107 636
spec 631 1 637
subst 629 573 564 583 638
= 549 13
= 508 1
+ 107 51
spec 578 51 579
+ 122 51
= 1 644
= 644 1
+ 107 0
s 647
+ 122 0
s 649
= 650 149
add0 107
law 652
refl 648
law 654
subst 651 647 107 653 655
addS 107 0
law 657
subst 646 648 496 656 658
refl 642
law 660
subst 645 642 496 659 661
subst 641 642 625 643 662
refl 497
law 664
subst 640 496 625 663 665
subst 550 626 564 639 666
subst 550 564 565 624 667
subst 561 149 5 562 668
subst 550 551 17 560 669
mp 498 548 670
intro 671
mp 547 203 672
intro 673
gen 674
mp 152 543 675
intro 676
dne 677
mp 501 203 678
intro 679
= 107 1
= 107 108
= 1 647
+ 17 0
add0 17
law 685
refl 684
law 687
subst 683 684 17 686 688
subst 682 0 1 265 689
subst 681 25 5 203 690
mp 37 203 691
intro 692
dne 693
mp 501 203 694
intro 695
mp 148 680 696
intro 697
dne 698
mp 501 203 699
intro 700
gen 701
mp 102 203 702
intro 703
dne 704
intro 705
intro 706
gen 707
gen 708
mp 166 541 709
intro 710
= 149 0
imp 712 89
= 6 149
imp 714 89
all 715
imp 716 89
imp 713 717
imp 154 718
all 719
= 0 0
imp 721 89
= 0 149
imp 723 89
all 724
imp 725 89
imp 722 726
ind 154
mp 721 203 355
intro 729
dne 730
intro 731
mp 727 728 732
= 149 149
spec 715 1 203
refl 149
law 736
mp 734 735 737
intro 738
intro 739
intro 740
gen 741
mp 720 733 742
mp 155 711 743
intro 744
nz 1
law 746
+ 5 149
= 748 605
+ 1 6
= 750 603
= 6 0
imp 751 752
+ 1 157
= 754 13
= 157 5
imp 755 756
all 757
spec 46 149 203
spec 758 0 759
spec 753 5 760
+ 17 6
= 762 1
+ 157 5
= 764 1
= 1 684
add0 5
law 767
refl 605
law 769
subst 766 605 5 768 770
subst 765 5 605 771 203
+ 51 13
= 1 764
+ 51 17
+ 775 5
= 776 1
+ 51 18
= 778 175
= 25 42
spec 15 5 203
spec 780 1 781
refl 633
law 783
subst 779 8 13 782 784
+ 775 1
+ 51 25
= 786 787
spec 635 5 636
spec 788 1 789
subst 777 633 773 785 790
= 764 13
= 157 1
spec 780 51 781
+ 17 51
= 1 795
= 795 1
s 684
= 798 149
refl 606
law 800
subst 799 605 5 768 801
addS 5 0
law 803
subst 797 606 6 802 804
refl 600
law 806
subst 796 600 6 805 807
subst 793 600 570 794 808
refl 7
law 810
subst 792 6 570 809 811
subst 765 632 773 791 812
subst 774 7 773 813 811
+ 5 175
+ 17 570
= 816 1
+ 17 175
= 818 787
+ 107 8
+ 5 108
= 820 821
all 822
spec 34 5 203
spec 823 51 824
spec 819 1 825
subst 817 633 773 785 826
= 762 25
refl 748
law 829
subst 828 149 175 619 830
subst 763 815 773 827 831
subst 763 773 7 814 832
subst 763 7 605 772 833
mp 749 761 834
mp 712 747 835
mp 89 203 836
intro 837
gen 838
mp 143 203 839
intro 840
dne 841
intro 842
gen 843
mp 146 745 844
intro 845
* 322 107
+ 847 1
= 848 128
imp 849 89
all 850
imp 851 89
v n6
* 853 122
+ 854 1
= 855 847
imp 856 89
all 857
imp 858 89
* 5 107
* 122 1
+ 860 861
+ 847 862
= 863 128
spec 857 862 203
* 17 122
+ 866 64
+ 854 867
* 1 107
= 868 869
+ 322 5
= 1 322
+ 853 17
= 1 873
refl 871
law 875
subst 874 871 122 203 876
refl 122
law 878
subst 872 122 871 877 879
* 873 5
+ 866 881
+ 854 882
* 873 1
= 883 884
= 1 574
refl 108
law 887
subst 886 108 17 203 888
subst 552 17 108 889 559
= 883 1
* 1 322
* 107 322
+ 860 893
+ 892 894
+ 64 895
* 871 108
* 873 574
= 1 898
= 898 1
+ 5 322
* 901 563
+ 17 853
+ 5 122
* 903 904
= 905 1
+ 64 860
+ 892 893
+ 907 908
* 5 17
+ 910 866
* 5 853
* 122 853
+ 912 913
+ 911 914
= 915 1
+ 860 908
+ 64 917
+ 866 914
+ 910 919
+ 910 1
= 920 921
+ 912 1
+ 866 923
+ 866 1
+ 912 925
= 924 926
+ 893 8
+ 893 1
+ 5 929
= 928 930
all 931
spec 34 860 203
spec 932 892 933
spec 927 893 934
refl 918
law 936
subst 922 917 895 935 937
+ 911 1
+ 910 925
= 939 940
* 17 107
+ 942 5
+ 943 1
+ 942 8
= 944 945
all 946
spec 23 64 203
spec 947 860 948
spec 941 908 949
subst 916 918 896 938 950
* 5 563
* 322 563
+ 952 953
* 17 904
* 853 904
+ 955 956
= 957 1
+ 907 953
+ 911 956
= 960 939
= 956 1
* 322 1
+ 963 847
* 853 5
+ 965 854
= 966 1
+ 892 847
+ 912 854
= 969 923
* 853 1
* 1 853
= 971 972
spec 66 322 203
spec 973 107 974
refl 968
law 976
subst 970 847 893 975 977
+ 1 854
= 966 979
spec 973 1 974
refl 964
law 982
subst 980 963 892 981 983
subst 967 968 908 978 984
* 853 8
+ 965 971
= 986 987
v n7
* 989 8
* 989 5
* 989 1
+ 991 992
= 990 993
all 994
spec 74 322 203
spec 995 1 996
spec 988 107 997
subst 962 964 908 985 998
refl 959
law 1000
subst 961 953 908 999 1001
+ 1 956
= 957 1003
= 955 1
+ 59 860
+ 69 866
+ 1 866
= 1007 1008
* 1 17
= 70 1010
spec 66 5 203
spec 1011 1 1012
refl 1006
law 1014
subst 1009 59 64 1013 1015
* 107 8
+ 130 213
= 1017 1018
all 1019
spec 74 5 203
spec 1020 1 1021
spec 72 107 1022
subst 1005 1006 907 1016 1023
refl 954
law 1025
subst 1004 952 907 1024 1026
subst 958 959 909 1002 1027
* 903 1
+ 70 971
= 1029 1030
* 551 1
+ 213 59
= 1032 1033
all 1034
spec 80 5 203
spec 1035 322 1036
spec 1031 563 1037
subst 906 954 909 1028 1038
subst 906 909 896 951 1039
* 901 108
* 903 574
= 1042 1029
refl 1041
law 1044
subst 1043 108 563 580 1045
* 1 574
= 898 1047
+ 853 1
+ 1 853
= 1049 1050
spec 15 322 203
spec 1051 5 1052
refl 897
law 1054
subst 1048 871 901 1053 1055
subst 900 1041 902 1046 1056
subst 900 902 896 1040 1057
subst 899 897 896 1058 1055
+ 892 860
+ 64 1060
+ 893 1061
+ 912 866
+ 910 1063
+ 913 1064
= 1065 1
+ 893 1060
+ 64 1067
+ 913 1063
+ 910 1069
= 1070 921
= 1069 1
+ 893 860
+ 892 1073
+ 913 866
+ 912 1075
= 1076 923
+ 913 1
+ 1 913
= 1078 1079
spec 15 893 203
spec 1080 860 1081
refl 1074
law 1083
subst 1077 1073 894 1082 1084
+ 913 923
+ 912 1078
= 1086 1087
* 322 989
+ 1089 8
+ 1089 1
+ 5 1091
= 1090 1092
all 1093
spec 34 893 203
spec 1094 892 1095
spec 1088 860 1096
subst 1072 1074 895 1085 1097
refl 1068
law 1099
subst 1071 1067 895 1098 1100
+ 913 921
+ 910 1078
= 1102 1103
spec 1094 64 1095
spec 1104 1060 1105
subst 1066 1068 896 1101 1106
* 871 1
+ 860 1108
+ 893 1109
+ 913 882
= 1111 1078
= 882 1
+ 64 892
+ 860 1114
+ 910 912
+ 866 1116
= 1117 1
+ 860 892
+ 64 1119
+ 866 912
+ 910 1121
= 1122 921
= 925 1008
spec 15 860 203
spec 1124 892 1125
refl 1120
law 1127
subst 1123 1119 1060 1126 1128
+ 866 921
= 1130 940
spec 932 64 933
spec 1131 892 1132
subst 1118 1120 1061 1129 1133
= 882 925
= 881 1
* 901 1
* 903 5
= 1138 1
+ 59 963
+ 69 965
= 1141 1
+ 64 963
+ 910 965
= 1144 921
refl 1143
law 1146
subst 1145 963 892 981 1147
+ 1 965
= 1141 1149
refl 1140
law 1151
subst 1150 59 64 1013 1152
subst 1142 1143 1114 1148 1153
spec 1031 1 1037
subst 1139 1140 1114 1154 1155
= 881 64
refl 1108
law 1158
subst 1157 871 901 1053 1159
subst 1136 1137 1114 1156 1160
refl 1109
law 1162
subst 1135 1108 1114 1161 1163
subst 1113 1115 1061 1134 1164
refl 1110
law 1166
subst 1112 1109 1061 1165 1167
+ 1 882
= 883 1169
+ 847 1109
refl 1171
law 1172
subst 1170 847 893 975 1173
subst 891 1110 1062 1168 1174
subst 891 1062 896 1107 1175
subst 891 896 897 1059 1176
subst 885 108 17 890 1177
subst 870 871 122 880 1178
mp 864 865 1179
intro 1180
mp 859 203 1181
intro 1182
gen 1183
mp 111 203 1184
intro 1185
dne 1186
mp 852 203 1187
intro 1188
gen 1189
mp 126 203 1190
intro 1191
dne 1192
intro 1193
intro 1194
gen 1195
gen 1196
gen 1197
gen 1198
mp 140 846 1199
intro 1200
+ 122 8
= 1202 17
spec 465 8 203
+ 322 18
= 1205 1
= 1205 13
= 1 122
+ 322 17
= 1 1209
refl 574
law 1211
subst 1210 574 107 203 1212
refl 107
law 1214
subst 1208 107 574 1213 1215
+ 1 904
+ 574 1
+ 1209 5
= 1 1219
= 1219 1
+ 904 1
+ 17 322
+ 1223 5
= 1224 1
+ 5 577
spec 823 1 824
spec 32 122 1227
+ 5 123
+ 17 871
= 1230 25
+ 1 322
= 323 1232
spec 15 122 203
spec 1233 1 1234
refl 1229
law 1236
subst 1231 123 577 1235 1237
+ 1223 1
+ 17 323
= 1239 1240
+ 551 1
= 1242 820
all 1243
spec 23 5 203
spec 1244 122 1245
spec 1241 1 1246
subst 1225 1229 1226 1238 1247
subst 1225 1226 1217 1228 1248
= 1219 13
spec 1233 5 1234
refl 1218
law 1252
subst 1250 574 904 1251 1253
subst 1221 1222 1217 1249 1254
subst 1220 1218 1217 1255 1253
+ 122 13
+ 5 17
+ 322 1258
= 1259 1
+ 1 574
+ 5 1209
= 1262 8
refl 1261
law 1264
subst 1263 574 904 1251 1265
+ 853 8
+ 5 1049
= 1267 1268
all 1269
spec 34 122 203
spec 1270 1 1271
spec 589 5 1272
subst 1260 1261 1217 1266 1273
= 1205 323
refl 1202
law 1276
subst 1275 8 13 782 1277
subst 1206 1257 1217 1274 1278
subst 1206 1217 1218 1256 1279
subst 1207 574 107 1216 1280
subst 1206 108 17 890 1281
mp 1203 1204 1282
intro 1283
mp 467 203 1284
intro 1285
gen 1286
mp 111 203 1287
intro 1288
dne 1289
mp 420 203 1290
intro 1291
gen 1292
mp 111 203 1293
intro 1294
dne 1295
intro 1296
intro 1297
gen 1298
gen 1299
gen 1300
mp 121 1201 1301
intro 1302
= 605 1
spec 101 0 203
= 684 1
subst 1306 5 1 203 768
mp 1304 1305 1307
intro 1308
intro 1309
gen 1310
gen 1311
mp 106 1303 1312
intro 1313
spec 95 1 203
spec 3 1 203
mp 3 1315 1316
intro 1317
gen 1318
mp 98 1314 1319
intro 1320
= 603 1
spec 90 0 203
mp 1322 1323 609
intro 1324
gen 1325
mp 93 1321 1326
intro 1327
* 69 149
* 5 149
* 17 1330
= 1329 1331
imp 84 1332
all 1333
* 59 0
* 1 0
* 5 1336
= 1335 1337
ind 84
* 69 0
= 1340 1
* 5 0
= 369 70
= 1 1342
mul0 1
law 1345
refl 1336
law 1347
subst 1344 1336 0 1346 1348
refl 1342
law 1350
subst 1343 0 1336 1349 1351
= 1 369
mul0 5
law 1354
subst 1353 1342 0 1355 1351
subst 346 1342 1337 1352 1356
mul0 59
law 1358
subst 1341 0 1337 1357 1359
mp 1338 1339 1360
* 107 17
* 1362 6
= 1363 1
+ 82 69
* 1362 5
+ 1366 1362
= 1367 1
+ 83 69
* 107 69
+ 1370 1362
= 1371 1
+ 59 5
* 17 1373
+ 69 17
* 107 1375
= 1376 213
* 17 6
= 1 1378
mulS 5 1
law 1380
refl 1330
law 1382
subst 1379 1330 1373 1381 1383
refl 1374
law 1385
subst 1377 1373 1330 1384 1386
= 1 1376
+ 69 1
* 107 1389
+ 1370 213
= 1390 1391
* 122 8
+ 338 861
= 1393 1394
all 1395
spec 74 17 203
spec 1396 59 1397
spec 1392 5 1398
subst 1388 1374 1369 1399 1386
subst 1372 1374 1331 1387 1400
+ 1 1362
= 1367 1402
refl 1365
law 1404
subst 1403 82 83 203 1405
subst 1368 1369 1331 1401 1406
mulS 69 1
law 1408
subst 1364 1365 1331 1407 1409
intro 1410
gen 1411
mp 1334 1361 1412
gen 1413
gen 1414
mp 87 1328 1415
intro 1416
+ 107 17
* 1418 5
= 1419 1
* 1 18
* 5 1418
= 1422 1
+ 1010 64
+ 860 910
= 1425 1
+ 70 64
+ 130 910
= 1428 299
spec 66 1 203
spec 65 5 1430
refl 1427
law 1432
subst 1429 64 59 1431 1433
+ 1 910
= 1425 1435
spec 65 17 1430
refl 1424
law 1438
subst 1436 1010 70 1437 1439
subst 1426 1427 77 1434 1440
* 5 108
+ 860 59
= 1442 1443
spec 74 1 203
spec 73 17 1445
spec 1444 5 1446
subst 1423 1424 77 1441 1447
* 1418 1
* 1 1418
= 1449 1450
spec 66 18 203
spec 1451 1 1452
subst 1420 1421 77 1448 1453
gen 1454
gen 1455
gen 1456
mp 81 1417 1457
intro 1458
* 17 748
* 17 149
+ 69 1461
= 1460 1462
imp 72 1463
all 1464
* 5 603
+ 59 1342
= 1466 1467
ind 72
* 17 605
= 1470 1
= 69 1
+ 59 0
+ 69 0
= 1474 1389
refl 1473
law 1476
subst 1475 0 1342 1356 1477
= 1 1474
add0 59
law 1480
subst 1479 1473 59 1481 1477
subst 1472 1473 1467 1478 1482
= 1470 70
refl 1466
law 1485
subst 1484 603 1 609 1486
subst 1471 59 1467 1483 1487
mp 1468 1469 1488
* 107 762
= 1490 1
* 17 9
s 18
* 107 1493
= 1494 1
+ 68 17
* 107 18
+ 1497 107
= 1498 1
+ 71 17
+ 1362 130
+ 1501 107
= 1502 1
+ 70 17
+ 69 1504
+ 130 107
+ 1362 1506
+ 1362 1
= 1507 1508
* 107 6
= 1 1510
mulS 17 1
law 1512
refl 1461
law 1514
subst 1511 1461 1504 1513 1515
refl 1505
law 1517
subst 1509 1504 1461 1516 1518
+ 1501 1
+ 1362 299
= 1520 1521
* 122 107
+ 1523 5
+ 1524 1
+ 1523 8
= 1525 1526
all 1527
spec 23 69 203
spec 1528 70 1529
spec 1522 17 1530
subst 1503 1505 1462 1519 1531
= 1498 563
refl 1496
law 1534
subst 1533 68 71 203 1535
subst 1499 1500 1462 1532 1536
mulS 17 8
law 1538
subst 1495 1496 1462 1537 1539
= 1490 213
addS 5 1
law 1542
refl 1460
law 1544
subst 1541 748 9 1543 1545
subst 1491 1492 1462 1540 1546
intro 1547
gen 1548
mp 1465 1489 1549
gen 1550
gen 1551
mp 75 1459 1552
intro 1553
* 149 5
= 1330 1555
imp 65 1556
all 1557
= 1336 48
ind 65
= 1342 1
subst 284 48 0 282 286
subst 1561 0 48 1562 1346
mp 1559 1560 1563
= 1378 1
= 1375 1
+ 64 5
* 6 17
= 1 1568
spec 62 1 203
spec 61 5 1570
refl 1555
law 1572
subst 1569 1555 1567 1571 1573
= 1375 42
refl 1373
law 1576
subst 1575 59 64 203 1577
subst 1566 1567 1555 1574 1578
subst 1565 1373 1555 1579 1381
intro 1580
gen 1581
mp 1558 1564 1582
gen 1583
mp 67 1554 1584
intro 1585
* 6 149
+ 1330 149
= 1587 1588
imp 61 1589
all 1590
* 149 0
+ 1336 0
= 1592 1593
ind 61
* 6 0
= 1596 1
+ 1342 0
= 1 1598
add0 1336
law 1600
refl 1593
law 1602
subst 1599 1593 1336 1601 1603
subst 346 1336 1593 1604 1349
mul0 149
law 1606
subst 1597 0 1593 1605 1607
mp 1594 1595 1608
* 157 6
= 1610 1
+ 58 6
* 157 5
+ 1613 157
= 1614 1
+ 60 6
+ 69 5
+ 1617 157
= 1618 1
+ 60 5
s 1620
+ 1617 17
s 1622
= 1623 1
+ 1373 1
s 1625
+ 1375 5
s 1627
= 1628 1
+ 1373 149
+ 1375 6
= 1631 750
refl 1630
law 1633
subst 1632 1373 1330 1384 1634
= 1 1631
addS 1373 1
law 1637
subst 1636 1630 1626 1638 1634
subst 1629 1630 1588 1635 1639
= 1623 149
+ 1617 1
+ 1389 5
= 1642 1643
+ 1362 5
+ 1645 1
+ 1508 5
= 1646 1647
all 1648
spec 29 59 203
spec 1649 1 1650
spec 1644 5 1651
refl 1621
law 1653
subst 1641 1620 1625 1652 1654
subst 1624 1626 1588 1640 1655
addS 60 5
law 1657
subst 1619 1621 1588 1656 1658
= 1614 754
refl 1612
law 1661
subst 1660 58 60 203 1662
subst 1615 1616 1588 1659 1663
mulS 6 1
law 1665
subst 1611 1612 1588 1664 1666
intro 1667
gen 1668
mp 1591 1609 1669
gen 1670
mp 63 1586 1671
intro 1672
* 51 149
= 1674 149
imp 56 1675
all 1676
* 51 0
= 1678 0
ind 56
mul0 51
law 1681
mp 1679 1680 1682
* 51 6
= 1684 1
+ 55 51
* 51 5
+ 1687 51
= 1688 1
+ 55 0
s 1690
+ 1687 0
s 1692
= 1693 1
s 55
s 1687
= 1696 149
refl 1695
law 1698
subst 1697 55 1 203 1699
= 1693 149
add0 55
law 1702
refl 1691
law 1704
subst 1701 1690 55 1703 1705
subst 1694 1695 149 1700 1706
addS 55 0
law 1708
subst 1689 1691 149 1707 1709
mulS 51 1
law 1711
subst 1685 1686 149 1710 1712
intro 1713
gen 1714
mp 1677 1683 1715
mp 57 1673 1716
intro 1717
= 424 1
+ 1336 1
+ 1342 5
= 1721 1
= 1721 13
refl 1720
law 1724
subst 1723 1336 0 1346 1725
subst 1722 2 1 1316 1726
mulS 1 0
law 1728
subst 1719 1720 1 1727 1729
gen 1730
mp 54 1718 1731
intro 1732
* 0 149
= 1734 0
imp 49 1735
all 1736
* 0 0
= 1738 0
ind 49
mul0 0
law 1741
mp 1739 1740 1742
* 0 6
= 1744 1
+ 48 0
+ 283 0
= 1747 1
add0 48
law 1749
subst 1748 48 0 203 1750
mulS 0 1
law 1752
subst 1745 1746 0 1751 1753
intro 1754
gen 1755
mp 1737 1743 1756
mp 50 1733 1757
intro 1758
= 108 25
= 107 17
imp 1760 1761
= 123 8
= 122 5
imp 1763 1764
all 1765
spec 40 17 203
spec 1766 5 1767
spec 1762 1 1768
= 551 1
+ 5 107
= 1771 1
spec 14 5 598
subst 1772 13 8 1773 203
= 108 563
spec 15 17 203
spec 1775 1 1776
subst 1770 42 8 1774 1777
mp 36 1769 1778
intro 1779
gen 1780
gen 1781
gen 1782
mp 47 1759 1783
intro 1784
+ 17 149
= 1786 748
imp 1787 37
imp 38 1788
all 1789
= 605 603
imp 1791 99
ind 38
subst 1306 603 1 609 203
subst 208 605 1 1794 771
intro 1795
mp 1792 1793 1796
s 25
= 1798 9
inj 25 8
law 1800
s 551
= 1802 1
+ 107 6
= 1804 1
subst 1805 748 9 1543 203
= 1 1804
addS 17 1
law 1808
refl 1786
law 1810
subst 1807 1786 1798 1809 1811
subst 1803 1786 9 1806 1812
mp 1799 1801 1813
mp 36 203 1814
intro 1815
intro 1816
gen 1817
mp 1790 1797 1818
gen 1819
gen 1820
mp 41 1785 1821
intro 1822
+ 107 18
= 1824 1
+ 1418 5
= 1826 1
+ 1258 1
+ 17 107
+ 1829 1
+ 17 108
= 1830 1831
spec 1244 17 1245
spec 1832 1 1833
= 1826 13
spec 1775 5 1776
refl 19
law 1837
subst 1835 18 1258 1836 1838
subst 1827 1828 31 1834 1839
= 1 1826
+ 1418 1
+ 107 25
= 1842 1843
= 1218 1202
all 1845
spec 23 17 203
spec 1846 5 1847
spec 1844 1 1848
subst 1841 19 20 1849 1838
subst 1825 19 31 1840 1850
gen 1851
gen 1852
gen 1853
mp 35 1823 1854
intro 1855
+ 17 13
+ 551 17
= 1 1858
spec 1846 1 1847
spec 1243 5 1860
refl 26
law 1862
subst 1859 26 1857 1861 1863
= 1824 108
refl 20
law 1866
subst 1865 8 13 782 1867
subst 1825 1857 26 1864 1868
subst 1827 20 26 1869 1849
gen 1870
gen 1871
gen 1872
mp 30 1856 1873
intro 1874
+ 18 149
+ 17 748
= 1876 1877
imp 21 1878
all 1879
+ 8 0
+ 5 603
= 1881 1882
ind 21
+ 18 0
= 1885 1
= 18 25
= 1 605
refl 603
law 1889
subst 1888 603 1 609 1890
refl 8
law 1892
subst 1887 1 603 1891 1893
add0 8
law 1895
subst 1886 8 1882 1894 1896
mp 1883 1884 1897
+ 1418 6
= 1899 1
s 19
s 1826
= 1902 1
s 20
s 1824
= 1905 1
+ 17 9
+ 107 1493
= 1908 108
= 1 762
subst 1910 748 9 1543 830
refl 1907
law 1912
subst 1909 9 748 1911 1913
= 1 1908
addS 17 8
law 1916
subst 1915 1907 1904 1917 1913
subst 1906 1907 1877 1914 1918
= 1902 149
refl 1901
law 1921
subst 1920 19 20 203 1922
subst 1903 1904 1877 1919 1923
addS 18 1
law 1925
subst 1900 1901 1877 1924 1926
intro 1927
gen 1928
mp 1880 1898 1929
gen 1930
gen 1931
mp 24 1875 1932
intro 1933
+ 149 5
= 748 1935
imp 14 1936
all 1937
= 603 2
ind 14
+ 0 5
= 1 1941
refl 2
law 1943
subst 1942 2 1 1316 1944
subst 1304 1 2 1945 609
mp 1939 1940 1946
= 1493 1
s 13
+ 6 17
= 1 1950
spec 11 1 203
spec 10 5 1952
refl 1935
law 1954
subst 1951 1935 1949 1953 1955
= 1493 149
refl 9
law 1958
subst 1957 8 13 203 1959
subst 1948 1949 1935 1956 1960
subst 763 9 1935 1961 1543
intro 1962
gen 1963
mp 1938 1947 1964
gen 1965
mp 16 1934 1966
intro 1967
+ 6 149
s 748
= 1969 1970
imp 10 1971
all 1972
+ 149 0
= 1974 604
ind 10
+ 6 0
= 1977 1
subst 714 1 603 1891 737
add0 149
law 1980
subst 1978 149 604 1979 1981
mp 1975 1976 1982
+ 157 6
= 1984 1
s 7
s 764
= 1987 1
s 9
s 1493
= 1990 149
refl 1989
law 1992
subst 1991 9 748 1911 1993
= 1987 149
refl 1986
law 1996
subst 1995 7 9 203 1997
subst 1988 1989 1970 1994 1998
addS 6 1
law 2000
subst 1985 1986 1970 1999 2001
intro 2002
gen 2003
mp 1973 1983 2004
gen 2005
mp 12 1968 2006
intro 2007
+ 0 149
= 2009 149
imp 3 2010
all 2011
+ 0 0
= 2013 0
ind 3
add0 0
law 2016
mp 2014 2015 2017
+ 0 6
= 2019 1
s 2
s 1941
= 2022 149
refl 2021
law 2024
subst 2023 2 1 203 2025
addS 0 1
law 2027
subst 2020 2021 149 2026 2028
intro 2029
gen 2030
mp 2012 2018 2031
mp 4 2008 2032"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n0 = n1))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n0 = n1))))) :=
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
