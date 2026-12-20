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
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
= 1 9
imp 10 5
+ 0 1
= 12 3
imp 13 5
all 14
imp 15 5
imp 11 16
imp 8 17
all 18
all 19"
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
= 8 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 2 5
imp 82 77
all 83
imp 84 77
all 85
= 5 1
= 25 5
imp 88 77
all 89
imp 90 77
imp 87 91
all 92
all 93
v n3
+ 95 1
= 96 17
imp 97 77
all 98
imp 99 77
= 96 5
imp 101 77
all 102
imp 103 77
imp 91 104
imp 100 105
all 106
all 107
all 108
v n4
+ 110 1
= 111 95
imp 112 77
all 113
imp 114 77
* 110 17
+ 116 1
* 95 5
= 117 118
imp 119 77
all 120
imp 121 77
imp 91 122
imp 115 123
all 124
all 125
all 126
all 127
= 1 0
imp 129 77
s 1
= 5 131
imp 132 77
all 133
imp 134 77
imp 130 135
all 136
imp 87 77
s 17
+ 139 1
= 140 5
imp 141 77
all 142
imp 143 77
imp 138 144
imp 91 145
all 146
all 147
+ 39 1
= 149 5
imp 150 77
all 151
imp 152 77
= 25 57
imp 154 77
all 155
imp 156 77
imp 153 157
all 158
all 159
= 58 5
imp 161 77
all 162
hyp
+ 118 1
= 165 17
imp 166 77
all 167
imp 168 77
= 96 118
imp 170 77
all 171
imp 172 77
= 111 116
imp 174 77
all 175
imp 176 77
= 117 5
imp 178 77
all 179
imp 180 77
= 111 5
imp 182 77
all 183
imp 184 77
imp 181 185
imp 177 186
v n5
+ 188 1
= 189 17
imp 190 77
all 191
imp 192 77
= 189 5
imp 194 77
all 195
imp 196 77
imp 91 197
imp 193 198
all 199
spec 108 17 164
spec 200 58 201
spec 187 5 202
* 110 5
= 111 204
imp 205 77
all 206
imp 207 77
imp 153 208
spec 159 17 164
spec 209 1 210
= 0 1
imp 212 77
imp 213 153
imp 85 214
spec 147 0 164
spec 215 1 216
spec 85 1 164
mp 85 217 218
refl 0
law 220
subst 129 0 1 164 221
mp 129 164 222
intro 223
mp 213 219 224
mp 153 211 225
mp 173 203 226
= 118 1
imp 228 181
spec 93 58 164
spec 229 5 230
mp 161 231 164
mp 169 227 232
intro 233
= 5 0
= 17 1
* 17 0
mul0 17
law 238
* 95 1
= 118 240
refl 58
law 242
subst 241 1 0 164 243
subst 228 237 0 239 244
= 1 118
subst 246 58 5 164 243
subst 236 58 0 245 247
mp 235 164 248
intro 249
mp 130 234 250
mp 100 164 251
intro 252
gen 253
mp 163 164 254
intro 255
dne 256
intro 257
intro 258
gen 259
gen 260
intro 261
* 17 39
+ 263 1
= 264 57
imp 265 77
all 266
imp 267 77
= 25 263
imp 269 77
all 270
imp 271 77
* 95 39
= 96 273
imp 274 77
all 275
imp 276 77
+ 273 1
= 278 5
imp 279 77
all 280
imp 281 77
imp 282 104
imp 277 283
= 111 17
imp 285 77
all 286
imp 287 77
imp 91 185
imp 288 289
all 290
* 5 39
spec 108 5 164
spec 291 292 293
spec 284 47 294
= 5 292
imp 236 104
spec 93 5 164
spec 297 292 298
= 1 263
spec 41 5 164
refl 292
law 302
subst 300 292 5 301 303
mp 296 299 304
mp 272 295 305
= 25 17
imp 307 77
all 308
imp 309 77
= 96 95
imp 311 77
all 312
imp 313 77
= 278 118
imp 315 77
all 316
imp 317 77
imp 153 318
imp 314 319
= 111 110
imp 321 77
all 322
imp 323 77
= 117 204
imp 325 77
all 326
imp 327 77
imp 91 328
imp 324 329
all 330
= 189 95
imp 332 77
all 333
imp 334 77
* 188 17
+ 336 1
= 337 118
imp 338 77
all 339
imp 340 77
imp 91 341
imp 335 342
all 343
all 344
spec 127 5 164
spec 345 5 346
spec 331 39 347
spec 320 1 348
spec 80 5 164
mp 310 349 350
mp 153 351 164
mp 268 306 352
intro 353
gen 354
gen 355
mp 160 262 356
intro 357
s 95
+ 359 1
= 360 17
imp 361 77
all 362
imp 363 77
spec 136 1 164
mp 130 365 164
s 110
+ 367 1
= 368 95
imp 369 77
all 370
imp 371 77
spec 370 1 164
+ 367 5
= 374 1
+ 95 5
= 1 95
+ 110 17
= 1 378
refl 376
law 380
subst 379 376 17 164 381
refl 17
law 383
subst 377 17 376 382 384
= 374 111
= 1 17
refl 5
law 388
subst 387 5 131 164 389
+ 1 95
+ 39 391
+ 95 131
+ 110 6
= 1 394
= 394 1
+ 95 149
+ 39 5
+ 110 398
= 399 1
+ 39 96
+ 110 5
+ 39 402
= 403 149
+ 1 110
= 111 405
spec 15 95 164
spec 406 1 407
refl 401
law 409
subst 404 96 391 408 410
+ 110 149
+ 39 111
= 412 413
+ 188 8
+ 5 189
= 415 416
all 417
spec 34 95 164
spec 418 39 419
spec 414 1 420
subst 400 401 392 411 421
= 394 111
= 6 1
+ 1 39
spec 15 1 164
spec 14 39 426
+ 5 39
= 1 428
= 428 1
+ 1 0
s 431
+ 5 0
s 433
= 434 131
add0 1
law 436
refl 432
law 438
subst 435 431 1 437 439
addS 1 0
law 441
subst 430 432 131 440 442
refl 425
law 444
subst 429 425 131 443 445
subst 424 425 149 427 446
refl 393
law 448
subst 423 131 149 447 449
subst 396 397 392 422 450
subst 395 393 392 451 449
+ 39 95
+ 453 1
+ 39 110
+ 455 5
= 456 1
+ 455 1
= 458 413
+ 398 1
+ 39 8
= 460 461
all 462
spec 23 39 164
spec 463 95 464
spec 459 1 465
subst 457 401 392 411 466
= 374 13
= 367 1
+ 95 39
spec 406 39 407
+ 110 39
= 1 472
= 472 1
+ 95 0
s 475
+ 110 0
s 477
= 478 131
add0 95
law 480
refl 476
law 482
subst 479 475 95 481 483
addS 95 0
law 485
subst 474 476 359 484 486
refl 470
law 488
subst 473 470 359 487 489
subst 469 470 453 471 490
refl 360
law 492
subst 468 359 453 491 493
subst 375 454 392 467 494
subst 375 392 393 452 495
subst 386 131 5 390 496
subst 375 376 17 385 497
mp 361 373 498
intro 499
mp 372 164 500
intro 501
gen 502
mp 134 366 503
intro 504
dne 505
mp 364 164 506
intro 507
= 17 5
= 95 1
= 95 96
= 1 5
refl 1
law 513
subst 512 1 0 164 514
= 1 475
+ 17 0
add0 17
law 518
refl 517
law 520
subst 516 517 17 519 521
subst 511 0 1 515 522
subst 510 25 5 164 523
mp 509 164 524
intro 525
dne 526
mp 364 164 527
intro 528
mp 130 508 529
intro 530
dne 531
mp 364 164 532
intro 533
gen 534
mp 90 164 535
intro 536
dne 537
intro 538
intro 539
gen 540
gen 541
mp 148 358 542
intro 543
= 131 0
imp 545 77
= 6 131
imp 547 77
all 548
imp 549 77
imp 546 550
imp 136 551
all 552
= 0 0
imp 554 77
= 0 131
imp 556 77
all 557
imp 558 77
imp 555 559
ind 136
mp 554 164 221
intro 562
dne 563
intro 564
mp 560 561 565
= 131 131
spec 548 1 164
refl 131
law 569
mp 567 568 570
intro 571
intro 572
intro 573
gen 574
mp 553 566 575
mp 137 544 576
intro 577
* 188 95
+ 579 1
= 580 116
imp 581 77
all 582
imp 583 77
v n6
* 585 110
+ 586 1
= 587 579
imp 588 77
all 589
imp 590 77
* 5 95
* 110 1
+ 592 593
+ 579 594
= 595 116
spec 589 594 164
* 17 110
+ 598 52
+ 586 599
* 1 95
= 600 601
+ 188 5
= 1 188
+ 585 17
= 1 605
refl 603
law 607
subst 606 603 110 164 608
refl 110
law 610
subst 604 110 603 609 611
* 605 5
+ 598 613
+ 586 614
* 605 1
= 615 616
= 1 402
refl 96
law 619
subst 618 96 17 164 620
subst 377 17 96 621 384
= 615 1
* 1 188
* 95 188
+ 592 625
+ 624 626
+ 52 627
* 603 96
* 605 402
= 1 630
= 630 1
+ 5 188
* 633 391
+ 17 585
+ 5 110
* 635 636
= 637 1
+ 52 592
+ 624 625
+ 639 640
* 5 17
+ 642 598
* 5 585
* 110 585
+ 644 645
+ 643 646
= 647 1
+ 592 640
+ 52 649
+ 598 646
+ 642 651
+ 642 1
= 652 653
+ 644 1
+ 598 655
+ 598 1
+ 644 657
= 656 658
+ 625 8
+ 625 1
+ 5 661
= 660 662
all 663
spec 34 592 164
spec 664 624 665
spec 659 625 666
refl 650
law 668
subst 654 649 627 667 669
+ 643 1
+ 642 657
= 671 672
* 17 95
+ 674 5
+ 675 1
+ 674 8
= 676 677
all 678
spec 23 52 164
spec 679 592 680
spec 673 640 681
subst 648 650 628 670 682
* 5 391
* 188 391
+ 684 685
* 17 636
* 585 636
+ 687 688
= 689 1
+ 639 685
+ 643 688
= 692 671
= 688 1
* 188 1
+ 695 579
* 585 5
+ 697 586
= 698 1
+ 624 579
+ 644 586
= 701 655
* 585 1
* 1 585
= 703 704
spec 54 188 164
spec 705 95 706
refl 700
law 708
subst 702 579 625 707 709
+ 1 586
= 698 711
spec 705 1 706
refl 696
law 714
subst 712 695 624 713 715
subst 699 700 640 710 716
* 585 8
+ 697 703
= 718 719
v n7
* 721 8
* 721 5
* 721 1
+ 723 724
= 722 725
all 726
spec 62 188 164
spec 727 1 728
spec 720 95 729
subst 694 696 640 717 730
refl 691
law 732
subst 693 685 640 731 733
+ 1 688
= 689 735
= 687 1
+ 47 592
+ 57 598
+ 1 598
= 739 740
* 1 17
= 58 742
spec 54 5 164
spec 743 1 744
refl 738
law 746
subst 741 47 52 745 747
* 95 8
+ 118 240
= 749 750
all 751
spec 62 5 164
spec 752 1 753
spec 60 95 754
subst 737 738 639 748 755
refl 686
law 757
subst 736 684 639 756 758
subst 690 691 641 734 759
* 635 1
+ 58 703
= 761 762
* 376 1
+ 240 47
= 764 765
all 766
spec 68 5 164
spec 767 188 768
spec 763 391 769
subst 638 686 641 760 770
subst 638 641 628 683 771
* 633 96
* 635 402
= 774 761
refl 773
law 776
subst 775 96 391 408 777
* 1 402
= 630 779
+ 585 1
+ 1 585
= 781 782
spec 15 188 164
spec 783 5 784
refl 629
law 786
subst 780 603 633 785 787
subst 632 773 634 778 788
subst 632 634 628 772 789
subst 631 629 628 790 787
+ 624 592
+ 52 792
+ 625 793
+ 644 598
+ 642 795
+ 645 796
= 797 1
+ 625 792
+ 52 799
+ 645 795
+ 642 801
= 802 653
= 801 1
+ 625 592
+ 624 805
+ 645 598
+ 644 807
= 808 655
+ 645 1
+ 1 645
= 810 811
spec 15 625 164
spec 812 592 813
refl 806
law 815
subst 809 805 626 814 816
+ 645 655
+ 644 810
= 818 819
* 188 721
+ 821 8
+ 821 1
+ 5 823
= 822 824
all 825
spec 34 625 164
spec 826 624 827
spec 820 592 828
subst 804 806 627 817 829
refl 800
law 831
subst 803 799 627 830 832
+ 645 653
+ 642 810
= 834 835
spec 826 52 827
spec 836 792 837
subst 798 800 628 833 838
* 603 1
+ 592 840
+ 625 841
+ 645 614
= 843 810
= 614 1
+ 52 624
+ 592 846
+ 642 644
+ 598 848
= 849 1
+ 592 624
+ 52 851
+ 598 644
+ 642 853
= 854 653
= 657 740
spec 15 592 164
spec 856 624 857
refl 852
law 859
subst 855 851 792 858 860
+ 598 653
= 862 672
spec 664 52 665
spec 863 624 864
subst 850 852 793 861 865
= 614 657
= 613 1
* 633 1
* 635 5
= 870 1
+ 47 695
+ 57 697
= 873 1
+ 52 695
+ 642 697
= 876 653
refl 875
law 878
subst 877 695 624 713 879
+ 1 697
= 873 881
refl 872
law 883
subst 882 47 52 745 884
subst 874 875 846 880 885
spec 763 1 769
subst 871 872 846 886 887
= 613 52
refl 840
law 890
subst 889 603 633 785 891
subst 868 869 846 888 892
refl 841
law 894
subst 867 840 846 893 895
subst 845 847 793 866 896
refl 842
law 898
subst 844 841 793 897 899
+ 1 614
= 615 901
+ 579 841
refl 903
law 904
subst 902 579 625 707 905
subst 623 842 794 900 906
subst 623 794 628 839 907
subst 623 628 629 791 908
subst 617 96 17 622 909
subst 602 603 110 612 910
mp 596 597 911
intro 912
mp 591 164 913
intro 914
gen 915
mp 99 164 916
intro 917
dne 918
mp 584 164 919
intro 920
gen 921
mp 114 164 922
intro 923
dne 924
intro 925
intro 926
gen 927
gen 928
gen 929
gen 930
mp 128 578 931
intro 932
+ 110 8
= 934 17
spec 333 8 164
+ 188 18
= 937 1
= 937 13
= 1 110
+ 188 17
= 1 941
refl 402
law 943
subst 942 402 95 164 944
refl 95
law 946
subst 940 95 402 945 947
+ 1 636
+ 402 1
+ 941 5
= 1 951
= 951 1
+ 636 1
+ 17 188
+ 955 5
= 956 1
+ 5 405
+ 95 8
+ 5 96
= 959 960
all 961
spec 34 5 164
spec 962 1 963
spec 32 110 964
+ 5 111
+ 17 603
= 967 25
+ 1 188
= 189 969
spec 15 110 164
spec 970 1 971
refl 966
law 973
subst 968 111 405 972 974
+ 955 1
+ 17 189
= 976 977
+ 376 1
= 979 959
all 980
spec 23 5 164
spec 981 110 982
spec 978 1 983
subst 957 966 958 975 984
subst 957 958 949 965 985
= 951 13
spec 970 5 971
refl 950
law 989
subst 987 402 636 988 990
subst 953 954 949 986 991
subst 952 950 949 992 990
+ 110 13
+ 5 17
+ 188 995
= 996 1
+ 1 402
+ 5 941
= 999 8
refl 998
law 1001
subst 1000 402 636 988 1002
+ 585 8
+ 5 781
= 1004 1005
all 1006
spec 34 110 164
spec 1007 1 1008
spec 417 5 1009
subst 997 998 949 1003 1010
= 937 189
+ 1 17
= 25 1013
spec 15 5 164
spec 1014 1 1015
refl 934
law 1017
subst 1012 8 13 1016 1018
subst 938 994 949 1011 1019
subst 938 949 950 993 1020
subst 939 402 95 948 1021
subst 938 96 17 622 1022
mp 935 936 1023
intro 1024
mp 335 164 1025
intro 1026
gen 1027
mp 99 164 1028
intro 1029
dne 1030
mp 288 164 1031
intro 1032
gen 1033
mp 99 164 1034
intro 1035
dne 1036
intro 1037
intro 1038
gen 1039
gen 1040
gen 1041
mp 109 933 1042
intro 1043
= 433 1
spec 89 0 164
= 517 1
add0 5
law 1048
subst 1047 5 1 164 1049
mp 1045 1046 1050
intro 1051
intro 1052
gen 1053
gen 1054
mp 94 1044 1055
intro 1056
spec 83 1 164
spec 3 1 164
mp 3 1058 1059
intro 1060
gen 1061
mp 86 1057 1062
intro 1063
= 431 1
spec 78 0 164
mp 1065 1066 437
intro 1067
gen 1068
mp 81 1064 1069
intro 1070
* 57 131
* 5 131
* 17 1073
= 1072 1074
imp 72 1075
all 1076
* 47 0
* 1 0
* 5 1079
= 1078 1080
ind 72
* 57 0
= 1083 1
* 5 0
= 237 58
= 1 1085
mul0 1
law 1088
refl 1079
law 1090
subst 1087 1079 0 1089 1091
refl 1085
law 1093
subst 1086 0 1079 1092 1094
= 1 237
mul0 5
law 1097
subst 1096 1085 0 1098 1094
subst 212 1085 1080 1095 1099
mul0 47
law 1101
subst 1084 0 1080 1100 1102
mp 1081 1082 1103
* 95 17
* 1105 6
= 1106 1
+ 70 57
* 1105 5
+ 1109 1105
= 1110 1
+ 71 57
* 95 57
+ 1113 1105
= 1114 1
+ 47 5
* 17 1116
+ 57 17
* 95 1118
= 1119 240
* 17 6
= 1 1121
mulS 5 1
law 1123
refl 1073
law 1125
subst 1122 1073 1116 1124 1126
refl 1117
law 1128
subst 1120 1116 1073 1127 1129
= 1 1119
+ 57 1
* 95 1132
+ 1113 240
= 1133 1134
* 110 8
+ 204 593
= 1136 1137
all 1138
spec 62 17 164
spec 1139 47 1140
spec 1135 5 1141
subst 1131 1117 1112 1142 1129
subst 1115 1117 1074 1130 1143
+ 1 1105
= 1110 1145
refl 1108
law 1147
subst 1146 70 71 164 1148
subst 1111 1112 1074 1144 1149
mulS 57 1
law 1151
subst 1107 1108 1074 1150 1152
intro 1153
gen 1154
mp 1077 1104 1155
gen 1156
gen 1157
mp 75 1071 1158
intro 1159
+ 95 17
* 1161 5
= 1162 1
* 1 18
* 5 1161
= 1165 1
+ 742 52
+ 592 642
= 1168 1
+ 58 52
+ 118 642
= 1171 165
spec 54 1 164
spec 53 5 1173
refl 1170
law 1175
subst 1172 52 47 1174 1176
+ 1 642
= 1168 1178
spec 53 17 1173
refl 1167
law 1181
subst 1179 742 58 1180 1182
subst 1169 1170 65 1177 1183
* 5 96
+ 592 47
= 1185 1186
spec 62 1 164
spec 61 17 1188
spec 1187 5 1189
subst 1166 1167 65 1184 1190
* 1161 1
* 1 1161
= 1192 1193
spec 54 18 164
spec 1194 1 1195
subst 1163 1164 65 1191 1196
gen 1197
gen 1198
gen 1199
mp 69 1160 1200
intro 1201
+ 5 131
* 17 1203
* 17 131
+ 57 1205
= 1204 1206
imp 60 1207
all 1208
* 5 431
+ 47 1085
= 1210 1211
ind 60
* 17 433
= 1214 1
= 57 1
+ 47 0
+ 57 0
= 1218 1132
refl 1217
law 1220
subst 1219 0 1085 1099 1221
= 1 1218
add0 47
law 1224
subst 1223 1217 47 1225 1221
subst 1216 1217 1211 1222 1226
= 1214 58
refl 1210
law 1229
subst 1228 431 1 437 1230
subst 1215 47 1211 1227 1231
mp 1212 1213 1232
+ 17 6
* 95 1234
= 1235 1
* 17 9
s 18
* 95 1238
= 1239 1
+ 56 17
* 95 18
+ 1242 95
= 1243 1
+ 59 17
+ 1105 118
+ 1246 95
= 1247 1
+ 58 17
+ 57 1249
+ 118 95
+ 1105 1251
+ 1105 1
= 1252 1253
* 95 6
= 1 1255
mulS 17 1
law 1257
refl 1205
law 1259
subst 1256 1205 1249 1258 1260
refl 1250
law 1262
subst 1254 1249 1205 1261 1263
+ 1246 1
+ 1105 165
= 1265 1266
* 110 95
+ 1268 5
+ 1269 1
+ 1268 8
= 1270 1271
all 1272
spec 23 57 164
spec 1273 58 1274
spec 1267 17 1275
subst 1248 1250 1206 1264 1276
= 1243 391
refl 1241
law 1279
subst 1278 56 59 164 1280
subst 1244 1245 1206 1277 1281
mulS 17 8
law 1283
subst 1240 1241 1206 1282 1284
= 1235 240
addS 5 1
law 1287
refl 1204
law 1289
subst 1286 1203 9 1288 1290
subst 1236 1237 1206 1285 1291
intro 1292
gen 1293
mp 1209 1233 1294
gen 1295
gen 1296
mp 63 1202 1297
intro 1298
* 131 5
= 1073 1300
imp 53 1301
all 1302
= 1079 36
ind 53
= 1085 1
* 0 5
= 1 1307
spec 37 1 164
refl 36
law 1310
subst 1308 36 0 1309 1311
subst 1306 0 36 1312 1089
mp 1304 1305 1313
= 1121 1
= 1118 1
+ 52 5
* 6 17
= 1 1318
spec 50 1 164
spec 49 5 1320
refl 1300
law 1322
subst 1319 1300 1317 1321 1323
= 1118 1013
refl 1116
law 1326
subst 1325 47 52 164 1327
subst 1316 1317 1300 1324 1328
subst 1315 1116 1300 1329 1124
intro 1330
gen 1331
mp 1303 1314 1332
gen 1333
mp 55 1299 1334
intro 1335
* 6 131
+ 1073 131
= 1337 1338
imp 49 1339
all 1340
* 131 0
+ 1079 0
= 1342 1343
ind 49
* 6 0
= 1346 1
+ 1085 0
= 1 1348
add0 1079
law 1350
refl 1343
law 1352
subst 1349 1343 1079 1351 1353
subst 212 1079 1343 1354 1092
mul0 131
law 1356
subst 1347 0 1343 1355 1357
mp 1344 1345 1358
* 139 6
= 1360 1
+ 46 6
* 139 5
+ 1363 139
= 1364 1
+ 48 6
+ 57 5
+ 1367 139
= 1368 1
+ 48 5
s 1370
+ 1367 17
s 1372
= 1373 1
+ 1116 1
s 1375
+ 1118 5
s 1377
= 1378 1
+ 1116 131
+ 1118 6
+ 1 6
= 1381 1382
refl 1380
law 1384
subst 1383 1116 1073 1127 1385
= 1 1381
addS 1116 1
law 1388
subst 1387 1380 1376 1389 1385
subst 1379 1380 1338 1386 1390
= 1373 131
+ 1367 1
+ 1132 5
= 1393 1394
+ 1105 5
+ 1396 1
+ 1253 5
= 1397 1398
all 1399
spec 29 47 164
spec 1400 1 1401
spec 1395 5 1402
refl 1371
law 1404
subst 1392 1370 1375 1403 1405
subst 1374 1376 1338 1391 1406
addS 48 5
law 1408
subst 1369 1371 1338 1407 1409
+ 1 139
= 1364 1411
refl 1362
law 1413
subst 1412 46 48 164 1414
subst 1365 1366 1338 1410 1415
mulS 6 1
law 1417
subst 1361 1362 1338 1416 1418
intro 1419
gen 1420
mp 1341 1359 1421
gen 1422
mp 51 1336 1423
intro 1424
* 39 131
= 1426 131
imp 44 1427
all 1428
* 39 0
= 1430 0
ind 44
mul0 39
law 1433
mp 1431 1432 1434
* 39 6
= 1436 1
+ 43 39
* 39 5
+ 1439 39
= 1440 1
+ 43 0
s 1442
+ 1439 0
s 1444
= 1445 1
s 43
s 1439
= 1448 131
refl 1447
law 1450
subst 1449 43 1 164 1451
= 1445 131
add0 43
law 1454
refl 1443
law 1456
subst 1453 1442 43 1455 1457
subst 1446 1447 131 1452 1458
addS 43 0
law 1460
subst 1441 1443 131 1459 1461
mulS 39 1
law 1463
subst 1437 1438 131 1462 1464
intro 1465
gen 1466
mp 1429 1435 1467
mp 45 1425 1468
intro 1469
= 292 1
+ 1079 1
+ 1085 5
= 1473 1
= 1473 13
refl 1472
law 1476
subst 1475 1079 0 1089 1477
subst 1474 2 1 1059 1478
mulS 1 0
law 1480
subst 1471 1472 1 1479 1481
gen 1482
mp 42 1470 1483
intro 1484
* 0 131
= 1486 0
imp 37 1487
all 1488
* 0 0
= 1490 0
ind 37
mul0 0
law 1493
mp 1491 1492 1494
* 0 6
= 1496 1
+ 36 0
+ 1307 0
= 1499 1
add0 36
law 1501
subst 1500 36 0 164 1502
mulS 0 1
law 1504
subst 1497 1498 0 1503 1505
intro 1506
gen 1507
mp 1489 1495 1508
mp 38 1485 1509
intro 1510
+ 95 18
= 1512 1
+ 1161 5
= 1514 1
+ 995 1
+ 17 95
+ 1517 1
+ 17 96
= 1518 1519
spec 981 17 982
spec 1520 1 1521
= 1514 13
= 96 391
spec 15 17 164
spec 1524 5 1525
refl 19
law 1527
subst 1523 18 995 1526 1528
subst 1515 1516 31 1522 1529
= 1 1514
+ 1161 1
+ 95 25
= 1532 1533
= 950 934
all 1535
spec 23 17 164
spec 1536 5 1537
spec 1534 1 1538
subst 1531 19 20 1539 1528
subst 1513 19 31 1530 1540
gen 1541
gen 1542
gen 1543
mp 35 1511 1544
intro 1545
+ 17 13
+ 376 17
= 1 1548
spec 1536 1 1537
spec 980 5 1550
refl 26
law 1552
subst 1549 26 1547 1551 1553
= 1512 96
refl 20
law 1556
subst 1555 8 13 1016 1557
subst 1513 1547 26 1554 1558
subst 1515 20 26 1559 1539
gen 1560
gen 1561
gen 1562
mp 30 1546 1563
intro 1564
+ 18 131
+ 17 1203
= 1566 1567
imp 21 1568
all 1569
+ 8 0
+ 5 431
= 1571 1572
ind 21
+ 18 0
= 1575 1
= 18 25
= 1 433
refl 431
law 1579
subst 1578 431 1 437 1580
refl 8
law 1582
subst 1577 1 431 1581 1583
add0 8
law 1585
subst 1576 8 1572 1584 1586
mp 1573 1574 1587
+ 1161 6
= 1589 1
s 19
s 1514
= 1592 1
s 20
s 1512
= 1595 1
+ 17 9
+ 95 1238
= 1598 96
= 1 1234
refl 1203
law 1601
subst 1600 1203 9 1288 1602
refl 1597
law 1604
subst 1599 9 1203 1603 1605
= 1 1598
addS 17 8
law 1608
subst 1607 1597 1594 1609 1605
subst 1596 1597 1567 1606 1610
= 1592 131
refl 1591
law 1613
subst 1612 19 20 164 1614
subst 1593 1594 1567 1611 1615
addS 18 1
law 1617
subst 1590 1591 1567 1616 1618
intro 1619
gen 1620
mp 1570 1588 1621
gen 1622
gen 1623
mp 24 1565 1624
intro 1625
+ 131 5
= 1203 1627
imp 14 1628
all 1629
= 431 2
ind 14
+ 0 5
= 1 1633
refl 2
law 1635
subst 1634 2 1 1059 1636
subst 1045 1 2 1637 437
mp 1631 1632 1638
= 1234 1
= 1238 1
s 13
+ 6 17
= 1 1643
spec 11 1 164
spec 10 5 1645
refl 1627
law 1647
subst 1644 1627 1642 1646 1648
= 1238 131
refl 9
law 1651
subst 1650 8 13 164 1652
subst 1641 1642 1627 1649 1653
subst 1640 9 1627 1654 1288
intro 1655
gen 1656
mp 1630 1639 1657
gen 1658
mp 16 1626 1659
intro 1660
+ 6 131
s 1203
= 1662 1663
imp 10 1664
all 1665
+ 131 0
= 1667 432
ind 10
+ 6 0
= 1670 1
subst 547 1 431 1581 570
add0 131
law 1673
subst 1671 131 432 1672 1674
mp 1668 1669 1675
+ 139 6
= 1677 1
s 7
+ 139 5
s 1680
= 1681 1
s 9
s 1238
= 1684 131
refl 1683
law 1686
subst 1685 9 1203 1603 1687
= 1681 131
refl 1679
law 1690
subst 1689 7 9 164 1691
subst 1682 1683 1663 1688 1692
addS 6 1
law 1694
subst 1678 1679 1663 1693 1695
intro 1696
gen 1697
mp 1666 1676 1698
gen 1699
mp 12 1661 1700
intro 1701
+ 0 131
= 1703 131
imp 3 1704
all 1705
+ 0 0
= 1707 0
ind 3
add0 0
law 1710
mp 1708 1709 1711
+ 0 6
= 1713 1
s 2
s 1633
= 1716 131
refl 1715
law 1718
subst 1717 2 1 164 1719
addS 0 1
law 1721
subst 1714 1715 131 1720 1722
intro 1723
gen 1724
mp 1706 1712 1725
mp 4 1702 1726"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) :=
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
