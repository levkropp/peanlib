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
z
= 0 1
v n0
v n1
= 3 4
imp 2 5
s 1
+ 7 3
v n3
= 8 9
bot
imp 10 11
all 12
imp 13 11
s 4
+ 15 3
= 16 9
imp 17 11
all 18
imp 19 11
* 9 3
+ 21 4
= 22 0
imp 23 11
all 24
imp 25 11
imp 26 11
imp 20 27
imp 28 11
imp 14 29
imp 30 11
imp 6 31
imp 32 11
= 3 1
imp 33 34
all 35
* 0 3
= 37 4
imp 38 11
all 39
imp 40 11
imp 36 41
all 42
all 43"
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
imp 216 193
all 217
= 212 6
imp 219 80
all 220
imp 221 80
all 222
s 108
= 7 224
imp 225 80
all 226
imp 227 80
* 224 1
+ 229 5
= 230 17
imp 231 80
all 232
imp 233 80
imp 234 80
imp 228 235
imp 236 80
imp 237 80
all 238
imp 239 80
all 240
all 241
= 7 108
imp 243 80
all 244
imp 245 80
+ 66 1
= 247 108
imp 248 80
imp 246 249
imp 250 80
imp 251 80
all 252
imp 253 80
imp 254 80
all 255
imp 256 80
imp 216 257
all 258
all 259
= 17 0
= 1 108
imp 261 262
= 212 108
imp 264 80
all 265
imp 266 80
* 108 1
+ 268 5
= 269 123
imp 270 80
all 271
imp 272 80
imp 273 80
imp 246 274
imp 275 80
imp 267 276
imp 277 80
imp 263 278
imp 279 80
imp 251 280
all 281
all 282
all 283
all 284
= 5 0
= 1 17
imp 286 287
= 212 17
imp 289 80
all 290
imp 291 80
= 7 17
imp 293 80
all 294
imp 295 80
+ 67 5
= 297 108
imp 298 80
all 299
imp 300 80
imp 301 80
imp 296 302
imp 303 80
imp 292 304
imp 305 80
imp 288 306
imp 307 80
imp 308 80
all 309
imp 310 80
all 311
all 312
= 8 0
imp 314 80
all 315
imp 316 80
imp 317 187
all 318
= 268 17
imp 320 80
all 321
imp 322 80
= 268 18
imp 324 80
all 325
imp 326 80
= 268 5
imp 328 80
all 329
imp 330 80
imp 327 331
imp 323 332
all 333
all 334
all 335
imp 327 323
imp 331 337
all 338
all 339
all 340
+ 17 144
+ 0 268
= 342 343
imp 344 80
all 345
imp 346 80
imp 347 80
all 348
imp 349 80
= 67 5
imp 351 80
all 352
imp 353 80
imp 350 354
all 355
all 356
* 123 5
+ 108 358
* 123 1
+ 17 360
= 359 361
imp 362 80
all 363
imp 364 80
imp 365 80
all 366
imp 367 80
+ 17 358
+ 108 360
= 369 370
imp 371 80
all 372
imp 373 80
imp 374 80
all 375
imp 376 80
imp 368 377
all 378
all 379
all 380
imp 261 286
= 7 123
imp 383 80
all 384
imp 385 80
* 108 17
+ 387 1
= 388 123
imp 389 80
imp 386 390
imp 391 80
imp 392 80
all 393
imp 394 80
imp 267 395
imp 396 80
imp 382 397
imp 398 80
imp 251 399
all 400
all 401
all 402
all 403
imp 286 187
imp 292 254
imp 406 80
imp 405 407
imp 408 80
imp 409 80
all 410
imp 411 80
all 412
all 413
imp 196 296
all 415
all 416
s 123
+ 418 1
v n5
s 420
= 419 421
imp 422 80
all 423
imp 424 80
* 418 5
+ 426 108
= 427 420
* 418 1
+ 429 17
= 430 420
imp 431 200
imp 428 432
imp 425 433
all 434
all 435
all 436
all 437
all 438
all 439
+ 224 1
= 441 420
imp 442 80
all 443
imp 444 80
* 123 108
+ 446 17
= 447 420
imp 448 80
imp 445 449
imp 450 80
= 7 420
imp 452 80
all 453
imp 454 80
+ 358 1
= 456 420
imp 457 80
imp 455 458
imp 459 80
= 108 5
= 17 1
imp 462 80
imp 461 463
imp 464 80
imp 460 465
imp 451 466
all 467
all 468
all 469
all 470
all 471
all 472
imp 280 251
imp 399 474
imp 267 475
all 476
all 477
all 478
all 479
imp 280 248
imp 399 481
all 482
all 483
all 484
all 485
+ 123 268
= 342 487
imp 488 80
all 489
imp 490 80
imp 491 80
all 492
imp 493 80
imp 308 494
all 495
all 496
all 497
= 25 66
imp 499 80
all 500
imp 501 80
imp 216 502
all 503
all 504
imp 188 104
imp 354 506
all 507
all 508
+ 17 123
* 420 5
+ 510 511
+ 17 108
* 420 1
+ 513 514
= 512 515
imp 516 80
all 517
imp 518 80
imp 519 80
all 520
imp 521 80
+ 123 511
+ 108 514
= 523 524
imp 525 80
all 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 522 531
all 532
all 533
all 534
all 535
imp 531 522
all 537
all 538
all 539
all 540
imp 354 350
all 542
all 543
+ 108 17
+ 545 360
= 359 546
imp 547 80
all 548
imp 549 80
imp 550 80
all 551
imp 552 80
imp 553 331
imp 331 553
imp 555 80
imp 554 556
imp 557 80
all 558
all 559
all 560
+ 513 1
= 562 5
imp 563 80
all 564
imp 565 80
imp 182 566
imp 368 567
all 568
all 569
all 570
+ 5 108
= 165 572
imp 573 80
all 574
imp 575 80
imp 576 104
imp 368 577
all 578
all 579
all 580
= 165 108
imp 582 80
all 583
imp 584 80
imp 246 100
imp 585 586
imp 368 587
all 588
all 589
all 590
+ 108 511
+ 17 514
= 592 593
imp 594 80
all 595
imp 596 80
imp 597 80
all 598
imp 599 80
= 523 593
imp 601 80
all 602
imp 603 80
imp 604 80
all 605
imp 606 80
imp 600 607
imp 531 608
all 609
all 610
all 611
all 612
+ 17 268
= 342 614
imp 615 80
all 616
imp 617 80
imp 618 80
all 619
imp 620 80
all 621
all 622
* 0 5
+ 108 624
+ 17 48
= 625 626
imp 627 80
all 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 100
imp 100 633
imp 635 80
imp 634 636
imp 637 80
all 638
all 639
= 123 0
= 5 108
imp 641 642
= 212 420
imp 644 80
all 645
imp 646 80
= 165 420
imp 648 80
all 649
imp 650 80
+ 514 17
= 652 123
imp 653 80
all 654
imp 655 80
imp 656 80
imp 651 657
imp 658 80
imp 647 659
imp 660 80
imp 643 661
imp 662 80
imp 641 287
+ 514 5
= 665 108
imp 666 80
all 667
imp 668 80
imp 669 80
imp 455 670
imp 671 80
imp 647 672
imp 673 80
imp 664 674
imp 675 80
v n6
* 677 5
+ 420 678
* 677 1
+ 123 680
= 679 681
imp 682 80
all 683
imp 684 80
imp 685 80
all 686
imp 687 80
imp 688 100
imp 100 688
imp 690 80
imp 689 691
imp 692 80
imp 676 693
imp 663 694
all 695
all 696
all 697
all 698
all 699
imp 261 642
+ 268 17
= 702 123
imp 703 80
all 704
imp 705 80
imp 706 80
imp 585 707
imp 708 80
imp 267 709
imp 710 80
imp 701 711
imp 712 80
imp 280 100
imp 713 714
all 715
all 716
all 717
all 718
= 297 0
imp 720 80
all 721
imp 722 80
imp 723 80
imp 296 724
imp 725 80
imp 292 726
imp 727 80
imp 405 728
imp 729 80
imp 730 187
all 731
all 732
= 67 108
imp 734 80
all 735
imp 736 80
imp 187 737
imp 737 187
imp 739 80
imp 738 740
imp 741 80
imp 308 742
all 743
all 744
all 745
= 1 5
imp 261 747
= 269 17
imp 749 80
all 750
imp 751 80
imp 752 80
imp 246 753
imp 754 80
imp 267 755
imp 756 80
imp 748 757
imp 758 80
imp 759 80
all 760
hyp
spec 312 1 762
spec 311 5 763
imp 187 323
imp 323 187
imp 766 80
imp 765 767
= 108 0
imp 769 287
= 212 123
imp 771 80
all 772
imp 773 80
+ 360 5
= 775 108
imp 776 80
all 777
imp 778 80
imp 779 80
imp 386 780
imp 781 80
imp 774 782
imp 783 80
imp 770 784
imp 785 80
= 360 108
imp 787 80
all 788
imp 789 80
imp 187 790
imp 790 187
imp 792 80
imp 791 793
imp 794 80
imp 786 795
imp 286 262
= 297 123
imp 798 80
all 799
imp 800 80
imp 801 80
imp 296 802
imp 803 80
imp 292 804
imp 805 80
imp 797 806
imp 807 80
= 67 123
imp 809 80
all 810
imp 811 80
imp 187 812
imp 812 187
imp 814 80
imp 813 815
imp 816 80
imp 808 817
all 818
spec 745 5 762
spec 819 17 820
spec 796 1 821
mp 759 822 762
mp 765 762 762
intro 824
intro 825
mp 768 823 826
intro 827
dne 828
imp 786 187
spec 830 1 762
mp 759 831 762
mp 187 829 832
mp 323 762 833
intro 834
gen 835
mp 761 764 836
intro 837
dne 838
intro 839
gen 840
gen 841
intro 842
+ 123 144
= 844 343
imp 845 80
all 846
imp 847 80
imp 848 80
all 849
imp 850 80
+ 0 360
= 369 852
imp 853 80
all 854
imp 855 80
imp 856 80
all 857
imp 858 80
imp 859 331
spec 356 5 762
spec 860 17 861
+ 420 358
= 863 361
imp 864 80
all 865
imp 866 80
imp 867 80
all 868
imp 869 80
+ 17 511
= 871 524
imp 872 80
all 873
imp 874 80
imp 875 80
all 876
imp 877 80
imp 600 878
all 879
spec 380 5 762
spec 880 1 881
spec 378 17 882
+ 420 360
= 369 884
imp 885 80
all 886
imp 887 80
imp 888 80
all 889
imp 890 80
imp 280 891
= 1 123
imp 286 893
= 297 420
imp 895 80
all 896
imp 897 80
imp 898 80
imp 296 899
imp 900 80
imp 292 901
imp 902 80
imp 894 903
imp 904 80
+ 677 268
= 342 906
imp 907 80
all 908
imp 909 80
imp 910 80
all 911
imp 912 80
imp 905 913
all 914
spec 497 17 762
spec 915 5 916
spec 892 1 917
mp 308 918 762
mp 494 883 919
subst 870 1 0 762 920
mp 851 862 921
intro 922
mp 738 762 923
imp 261 187
= 269 0
imp 926 80
all 927
imp 928 80
imp 929 80
imp 246 930
imp 931 80
imp 267 932
imp 933 80
imp 925 934
imp 935 80
imp 936 80
all 937
imp 730 80
all 939
imp 940 80
spec 312 0 762
spec 941 5 942
imp 769 187
= 775 0
imp 945 80
all 946
imp 947 80
imp 948 80
imp 386 949
imp 950 80
imp 774 951
imp 952 80
imp 944 953
imp 954 80
imp 955 187
spec 732 17 762
spec 956 1 957
mp 936 958 762
= 863 852
imp 960 80
all 961
imp 962 80
imp 963 80
all 964
imp 965 80
imp 966 100
imp 100 966
imp 968 80
imp 967 969
= 17 123
imp 769 971
= 441 123
imp 973 80
all 974
imp 975 80
+ 360 108
= 977 420
imp 978 80
all 979
imp 980 80
imp 981 80
imp 976 982
imp 983 80
imp 774 984
imp 985 80
imp 972 986
imp 987 80
+ 677 511
+ 0 514
= 989 990
imp 991 80
all 992
imp 993 80
imp 994 80
all 995
imp 996 80
imp 997 462
imp 462 997
imp 999 80
imp 998 1000
imp 1001 80
imp 955 1002
imp 988 1003
= 5 420
imp 641 1005
= 652 677
imp 1007 80
all 1008
imp 1009 80
imp 1010 80
imp 651 1011
imp 1012 80
imp 647 1013
imp 1014 80
imp 1006 1015
imp 1016 80
imp 641 187
= 665 0
imp 1019 80
all 1020
imp 1021 80
imp 1022 80
imp 455 1023
imp 1024 80
imp 647 1025
imp 1026 80
imp 1018 1027
imp 1028 80
v n7
+ 1030 678
+ 0 680
= 1031 1032
imp 1033 80
all 1034
imp 1035 80
imp 1036 80
all 1037
imp 1038 80
imp 1039 100
imp 100 1039
imp 1041 80
imp 1040 1042
imp 1043 80
imp 1029 1044
imp 1017 1045
all 1046
= 420 0
= 5 677
imp 1048 1049
= 212 677
imp 1051 80
all 1052
imp 1053 80
= 165 677
imp 1055 80
all 1056
imp 1057 80
+ 680 17
= 1059 1030
imp 1060 80
all 1061
imp 1062 80
imp 1063 80
imp 1058 1064
imp 1065 80
imp 1054 1066
imp 1067 80
imp 1050 1068
imp 1069 80
imp 1048 287
= 7 677
imp 1072 80
all 1073
imp 1074 80
+ 680 5
= 1076 108
imp 1077 80
all 1078
imp 1079 80
imp 1080 80
imp 1075 1081
imp 1082 80
imp 1054 1083
imp 1084 80
imp 1071 1085
imp 1086 80
v n8
* 1030 5
+ 1088 1089
* 1030 1
+ 123 1091
= 1090 1092
imp 1093 80
all 1094
imp 1095 80
imp 1096 80
all 1097
imp 1098 80
imp 1099 100
imp 100 1099
imp 1101 80
imp 1100 1102
imp 1103 80
imp 1087 1104
imp 1070 1105
all 1106
all 1107
= 677 0
imp 1109 642
= 212 1030
imp 1111 80
all 1112
imp 1113 80
= 165 1030
imp 1115 80
all 1116
imp 1117 80
+ 1091 17
= 1119 123
imp 1120 80
all 1121
imp 1122 80
imp 1123 80
imp 1118 1124
imp 1125 80
imp 1114 1126
imp 1127 80
imp 1110 1128
imp 1129 80
imp 1109 287
= 7 1030
imp 1132 80
all 1133
imp 1134 80
+ 1091 5
= 1136 108
imp 1137 80
all 1138
imp 1139 80
imp 1140 80
imp 1135 1141
imp 1142 80
imp 1114 1143
imp 1144 80
imp 1131 1145
imp 1146 80
* 1088 5
+ 420 1148
* 1088 1
+ 123 1150
= 1149 1151
imp 1152 80
all 1153
imp 1154 80
imp 1155 80
all 1156
imp 1157 80
imp 1158 100
imp 100 1158
imp 1160 80
imp 1159 1161
imp 1162 80
imp 1147 1163
imp 1130 1164
all 1165
all 1166
all 1167
spec 699 17 762
spec 1168 108 1169
spec 1108 0 1170
spec 1047 5 1171
spec 1004 1 1172
mp 713 1173 762
mp 936 1174 762
mp 967 762 762
intro 1176
intro 1177
mp 970 1175 1178
intro 1179
dne 1180
= 268 123
imp 1182 80
all 1183
imp 1184 80
= 360 5
imp 1186 80
all 1187
imp 1188 80
= 871 990
imp 1190 80
all 1191
imp 1192 80
imp 1193 80
all 1194
imp 1195 80
imp 1189 1196
spec 543 17 762
spec 1197 108 1198
mp 1185 1199 762
mp 966 1181 1200
subst 462 1 0 959 1201
mp 286 762 1202
intro 1203
gen 1204
mp 938 943 1205
intro 1206
dne 1207
intro 1208
mp 739 924 1209
intro 1210
intro 1211
gen 1212
gen 1213
gen 1214
mp 746 843 1215
intro 1216
= 0 0
imp 286 1218
+ 67 0
= 1220 0
imp 1221 80
all 1222
imp 1223 80
imp 1224 80
imp 292 1225
imp 1226 80
imp 292 1227
imp 1228 80
imp 1219 1229
imp 1230 80
= 702 0
imp 1232 80
all 1233
imp 1234 80
imp 1235 80
imp 585 1236
imp 1237 80
imp 267 1238
imp 1239 80
imp 382 1240
imp 1241 80
imp 936 100
imp 1242 1243
imp 769 286
= 165 123
imp 1246 80
all 1247
imp 1248 80
+ 360 17
= 1250 0
imp 1251 80
all 1252
imp 1253 80
imp 1254 80
imp 1249 1255
imp 1256 80
imp 774 1257
imp 1258 80
imp 1245 1259
imp 1260 80
imp 955 100
imp 1261 1262
all 1263
all 1244
all 1265
spec 718 0 762
spec 1266 5 1267
spec 1264 1 1268
spec 1244 0 1269
mp 730 1270 762
refl 0
law 1272
intro 1273
mp 1219 762 1274
mp 292 762 762
* 5 0
+ 1277 0
= 1278 0
spec 1222 0 762
* 17 0
+ 1281 0
= 1282 1
+ 0 0
add0 0
law 1285
+ 1 0
= 1282 1287
mul0 5
law 1289
refl 1278
law 1291
subst 1288 1277 0 1290 1292
subst 1283 1284 0 1286 1293
mp 1279 1280 1294
intro 1295
mp 1224 1276 1296
intro 1297
intro 1298
mp 1228 1275 1299
intro 1300
mp 1231 1271 1301
intro 1302
gen 1303
gen 1304
mp 733 1217 1305
intro 1306
imp 261 80
imp 976 704
imp 1309 80
= 1250 420
imp 1311 80
all 1312
imp 1313 80
imp 1314 80
imp 1249 1315
imp 1316 80
= 108 17
imp 445 1312
imp 1319 80
imp 1318 80
imp 100 1321
= 419 420
imp 1323 80
all 1324
imp 1325 80
+ 358 108
= 1327 420
imp 1328 80
imp 1326 1329
imp 1330 80
+ 421 1
= 1332 677
imp 1333 80
all 1334
imp 1335 80
* 420 17
+ 1337 123
= 1338 677
imp 1339 80
imp 1336 1340
imp 1341 80
+ 511 1
= 1343 677
imp 1344 80
imp 1075 1345
imp 1346 80
= 123 1
imp 1348 80
imp 37 1349
imp 1350 80
imp 1347 1351
imp 1342 1352
s 677
+ 1354 1
= 1355 1030
imp 1356 80
all 1357
imp 1358 80
* 677 108
+ 1360 420
= 1361 1030
imp 1362 80
imp 1359 1363
imp 1364 80
+ 678 1
= 1366 1030
imp 1367 80
imp 1135 1368
imp 1369 80
= 420 1
imp 1371 80
imp 461 1372
imp 1373 80
imp 1370 1374
imp 1365 1375
all 1376
= 441 1088
imp 1378 80
all 1379
imp 1380 80
* 1030 123
+ 1382 17
= 1383 1088
imp 1384 80
imp 1381 1385
imp 1386 80
= 7 1088
imp 1388 80
all 1389
imp 1390 80
+ 1089 1
= 1392 1088
imp 1393 80
imp 1391 1394
imp 1395 80
= 123 5
imp 1397 463
imp 1398 80
imp 1396 1399
imp 1387 1400
all 1401
all 1402
v n9
= 441 1404
imp 1405 80
all 1406
imp 1407 80
* 1088 108
+ 1409 17
= 1410 1404
imp 1411 80
imp 1408 1412
imp 1413 80
= 7 1404
imp 1415 80
all 1416
imp 1417 80
+ 1148 1
= 1419 1404
imp 1420 80
imp 1418 1421
imp 1422 80
imp 1423 465
imp 1414 1424
all 1425
all 1426
all 1427
v n10
= 447 1429
imp 1430 80
imp 445 1431
imp 1432 80
= 456 1429
imp 1434 80
imp 455 1435
imp 1436 80
imp 1437 465
imp 1433 1438
all 1439
all 1440
all 1441
all 1442
spec 472 420 762
spec 1443 123 1444
spec 1428 5 1445
spec 1403 108 1446
spec 1377 1 1447
spec 1353 17 1448
mp 1331 1449 762
mp 1320 1450 762
mp 1318 762 762
intro 1452
intro 1453
mp 1322 1451 1454
intro 1455
dne 1456
intro 1457
mp 445 762 762
mp 1311 1459 762
intro 1460
mp 1320 1458 1461
mp 1318 762 1462
intro 1463
gen 1464
mp 1313 762 1465
intro 1466
dne 1467
intro 1468
mp 1314 762 762
intro 1470
intro 1471
mp 1316 762 1472
intro 1473
dne 1474
mp 1314 1469 1475
intro 1476
mp 1249 762 762
intro 1478
intro 1479
mp 1316 762 1480
intro 1481
dne 1482
mp 1249 1477 1483
intro 1484
= 5 123
imp 769 1486
imp 774 1317
imp 1488 80
imp 1487 1489
mp 1488 762 762
intro 1491
intro 1492
mp 1490 762 1493
intro 1494
dne 1495
= 0 108
imp 1497 80
= 2 123
imp 1499 80
all 1500
imp 1501 80
= 0 1
imp 1503 80
imp 1504 216
imp 93 1505
spec 206 0 762
spec 1506 108 1507
spec 93 108 762
mp 1502 1508 1509
subst 187 0 108 762 1273
mp 769 762 1511
intro 1512
mp 1498 1510 1513
mp 774 1496 1514
mp 1317 1485 1515
intro 1516
mp 976 762 762
mp 703 1518 762
intro 1519
mp 1310 1517 1520
mp 37 762 1521
intro 1522
gen 1523
mp 705 762 1524
intro 1525
dne 1526
intro 1527
mp 706 762 762
intro 1529
intro 1530
mp 708 762 1531
intro 1532
dne 1533
mp 706 1528 1534
intro 1535
mp 585 762 762
intro 1537
intro 1538
mp 708 762 1539
intro 1540
dne 1541
mp 585 1536 1542
intro 1543
mp 710 762 762
intro 1545
intro 1546
mp 712 762 1547
intro 1548
dne 1549
= 0 17
imp 1551 80
= 2 108
imp 1553 80
all 1554
imp 1555 80
spec 1506 17 1507
spec 93 17 762
mp 1556 1557 1558
subst 187 0 17 762 1273
mp 261 762 1560
intro 1561
mp 1552 1559 1562
mp 267 1550 1563
mp 709 1544 1564
mp 100 762 1565
intro 1566
mp 263 762 762
intro 1568
intro 1569
mp 279 762 1570
intro 1571
dne 1572
mp 261 1573 762
refl 1
law 1575
subst 747 1 108 1574 1576
mp 701 762 762
intro 1578
intro 1579
mp 712 762 1580
intro 1581
dne 1582
mp 261 1583 762
subst 462 108 1 1577 1584
mp 100 762 1585
intro 1586
mp 1308 1567 1587
intro 1588
dne 1589
intro 1590
intro 1591
gen 1592
gen 1593
gen 1594
gen 1595
mp 719 1307 1596
intro 1597
imp 641 80
+ 108 678
+ 17 680
= 1600 1601
imp 1602 80
all 1603
imp 1604 80
imp 1605 80
all 1606
imp 1607 80
+ 123 1089
+ 17 1091
= 1609 1610
imp 1611 80
all 1612
imp 1613 80
imp 1614 80
all 1615
imp 1616 80
= 441 677
imp 1618 80
all 1619
imp 1620 80
imp 1075 462
imp 1621 1622
imp 1617 1623
+ 108 1148
+ 17 1150
= 1625 1626
imp 1627 80
all 1628
imp 1629 80
imp 1630 80
all 1631
imp 1632 80
imp 1135 100
imp 1118 1634
imp 1633 1635
all 1636
spec 590 123 762
spec 1637 5 1638
spec 1624 1 1639
= 679 1601
imp 1641 80
all 1642
imp 1643 80
imp 1644 80
all 1645
imp 1646 80
+ 420 680
= 1600 1648
imp 1649 80
all 1650
imp 1651 80
imp 1652 80
all 1653
imp 1654 80
+ 677 1091
= 1609 1656
imp 1657 80
all 1658
imp 1659 80
imp 1660 80
all 1661
imp 1662 80
+ 677 1089
= 1664 1610
imp 1665 80
all 1666
imp 1667 80
imp 1668 80
all 1669
imp 1670 80
imp 1671 1617
imp 1663 1672
+ 108 1150
= 1149 1674
imp 1675 80
all 1676
imp 1677 80
imp 1678 80
all 1679
imp 1680 80
= 1149 1626
imp 1682 80
all 1683
imp 1684 80
imp 1685 80
all 1686
imp 1687 80
imp 1633 1688
imp 1681 1689
all 1690
* 1404 5
+ 123 1692
* 1404 1
+ 108 1694
= 1693 1695
imp 1696 80
all 1697
imp 1698 80
imp 1699 80
all 1700
imp 1701 80
+ 108 1692
+ 17 1694
= 1703 1704
imp 1705 80
all 1706
imp 1707 80
imp 1708 80
all 1709
imp 1710 80
= 1693 1704
imp 1712 80
all 1713
imp 1714 80
imp 1715 80
all 1716
imp 1717 80
imp 1711 1718
imp 1702 1719
all 1720
all 1721
spec 612 123 762
spec 1722 5 1723
spec 1691 108 1724
spec 1673 1 1725
imp 1048 893
= 1076 420
imp 1728 80
all 1729
imp 1730 80
imp 1731 80
imp 1075 1732
imp 1733 80
imp 1054 1734
imp 1735 80
imp 1727 1736
imp 1737 80
+ 17 1089
= 1739 1656
imp 1740 80
all 1741
imp 1742 80
imp 1743 80
all 1744
imp 1745 80
imp 1738 1746
= 1 420
imp 286 1748
= 297 677
imp 1750 80
all 1751
imp 1752 80
imp 1753 80
imp 296 1754
imp 1755 80
imp 292 1756
imp 1757 80
imp 1749 1758
imp 1759 80
+ 1030 268
= 342 1761
imp 1762 80
all 1763
imp 1764 80
imp 1765 80
all 1766
imp 1767 80
imp 1760 1768
all 1769
spec 497 108 762
spec 1770 123 1771
spec 1747 5 1772
mp 663 1773 762
mp 1655 1726 1774
+ 123 678
= 1776 1601
imp 1777 80
all 1778
imp 1779 80
imp 1780 80
all 1781
imp 1782 80
+ 420 1091
= 1664 1784
imp 1785 80
all 1786
imp 1787 80
imp 1788 80
all 1789
imp 1790 80
+ 420 1089
= 1792 1610
imp 1793 80
all 1794
imp 1795 80
imp 1796 80
all 1797
imp 1798 80
imp 1799 1671
imp 1791 1800
+ 1030 1148
= 1802 1674
imp 1803 80
all 1804
imp 1805 80
imp 1806 80
all 1807
imp 1808 80
= 1802 1626
imp 1810 80
all 1811
imp 1812 80
imp 1813 80
all 1814
imp 1815 80
imp 1633 1816
imp 1809 1817
all 1818
spec 1722 108 1723
spec 1819 17 1820
spec 1801 1 1821
mp 688 1822 762
+ 17 678
= 1824 681
imp 1825 80
all 1826
imp 1827 80
imp 1828 80
all 1829
imp 1830 80
+ 108 1089
= 1832 1610
imp 1833 80
all 1834
imp 1835 80
imp 1836 80
all 1837
imp 1838 80
+ 108 1091
= 1739 1840
imp 1841 80
all 1842
imp 1843 80
imp 1844 80
all 1845
imp 1846 80
imp 1839 1847
+ 17 1148
= 1849 1674
imp 1850 80
all 1851
imp 1852 80
imp 1853 80
all 1854
imp 1855 80
imp 1633 1856
all 1857
spec 380 123 762
spec 1858 1 1859
spec 1848 17 1860
imp 1048 262
= 1076 123
imp 1863 80
all 1864
imp 1865 80
imp 1866 80
imp 1075 1867
imp 1868 80
imp 1054 1869
imp 1870 80
imp 1862 1871
imp 1872 80
= 1739 1784
imp 1874 80
all 1875
imp 1876 80
imp 1877 80
all 1878
imp 1879 80
imp 1873 1880
spec 915 123 916
spec 1881 1 1882
mp 676 1883 762
mp 1831 1861 1884
mp 1783 1823 1885
mp 1647 1775 1886
mp 1608 1640 1887
mp 660 762 762
intro 1889
intro 1890
mp 662 762 1891
intro 1892
dne 1893
= 0 123
imp 1895 80
= 2 420
imp 1897 80
all 1898
imp 1899 80
spec 1506 123 1507
spec 93 123 762
mp 1900 1901 1902
subst 187 0 123 762 1273
mp 641 762 1904
intro 1905
mp 1896 1903 1906
mp 647 1894 1907
mp 651 762 762
intro 1909
intro 1910
mp 658 1908 1911
intro 1912
dne 1913
mp 651 1888 1914
mp 673 762 762
intro 1916
intro 1917
mp 675 762 1918
intro 1919
dne 1920
mp 647 1921 1907
mp 455 762 762
intro 1923
intro 1924
mp 671 1922 1925
intro 1926
dne 1927
mp 455 1915 1928
mp 100 762 1929
intro 1930
mp 664 762 762
intro 1932
intro 1933
mp 675 762 1934
intro 1935
dne 1936
mp 641 1937 762
subst 747 1 17 1938 1576
+ 420 624
+ 123 48
= 1940 1941
imp 1942 80
all 1943
imp 1944 80
imp 1945 80
all 1946
imp 1947 80
imp 1948 1318
imp 1318 1948
imp 1950 80
imp 1949 1951
+ 677 624
= 1953 626
imp 1954 80
all 1955
imp 1956 80
imp 1957 80
all 1958
imp 1959 80
imp 1960 1348
imp 1348 1960
imp 1962 80
imp 1961 1963
imp 1964 80
spec 639 108 762
spec 1965 17 1966
mp 1949 762 762
intro 1968
intro 1969
mp 1952 1967 1970
intro 1971
dne 1972
+ 677 66
+ 420 67
= 1974 1975
imp 1976 80
all 1977
imp 1978 80
imp 1979 80
all 1980
imp 1981 80
subst 1982 123 0 762 762
mp 1948 1973 1983
subst 1348 17 1 1939 1984
mp 643 762 762
intro 1986
intro 1987
mp 662 762 1988
intro 1989
dne 1990
mp 641 1991 762
subst 462 108 1 1985 1992
mp 100 762 1993
intro 1994
mp 1599 1931 1995
intro 1996
dne 1997
intro 1998
mp 689 762 1999
= 1600 681
imp 2001 80
all 2002
imp 2003 80
imp 2004 80
all 2005
imp 2006 80
+ 108 680
= 679 2008
imp 2009 80
all 2010
imp 2011 80
imp 2012 80
all 2013
imp 2014 80
= 1664 1092
imp 2016 80
all 2017
imp 2018 80
imp 2019 80
all 2020
imp 2021 80
imp 1617 1671
imp 2022 2023
spec 1819 5 1820
spec 2024 17 2025
= 1739 1092
imp 2027 80
all 2028
imp 2029 80
imp 2030 80
all 2031
imp 2032 80
imp 1617 2033
spec 1858 5 1859
spec 2034 108 2035
mp 1655 2036 1774
mp 2015 2026 2037
refl 5
law 2039
subst 287 5 1 762 2040
subst 1880 1 5 2041 1884
mp 2007 2038 2042
intro 2043
mp 690 2000 2044
intro 2045
intro 2046
intro 2047
gen 2048
gen 2049
gen 2050
gen 2051
gen 2052
mp 700 1598 2053
intro 2054
* 0 17
+ 123 2056
= 2057 1
= 625 1
+ 17 0
add0 17
law 2061
= 625 109
spec 49 1 762
refl 626
law 2065
subst 2063 48 0 2064 2066
subst 2059 2060 17 2062 2067
subst 2058 626 17 2068 762
= 1 2057
+ 108 0
add0 108
law 2072
= 2057 124
spec 49 5 762
refl 625
law 2076
subst 2074 624 0 2075 2077
subst 2058 2071 108 2073 2078
subst 2070 625 108 2079 2077
subst 1348 625 17 2069 2080
mp 1318 762 2081
intro 2082
gen 2083
mp 629 762 2084
intro 2085
dne 2086
mp 37 762 2087
intro 2088
gen 2089
mp 632 762 2090
intro 2091
dne 2092
intro 2093
mp 634 762 2094
+ 123 624
= 2096 626
imp 2097 80
all 2098
imp 2099 80
imp 2100 80
all 2101
imp 2102 80
+ 17 624
= 2104 626
imp 2105 80
all 2106
imp 2107 80
imp 2108 80
all 2109
imp 2110 80
spec 622 0 762
spec 2111 5 2112
subst 2103 5 1 762 2113
intro 2114
mp 635 2095 2115
intro 2116
gen 2117
gen 2118
mp 640 2055 2119
intro 2120
+ 5 1281
+ 5 67
= 2122 2123
imp 2124 80
all 2125
imp 2126 80
spec 619 0 762
+ 1 1277
= 2129 2129
spec 2125 0 762
refl 2129
law 2132
mp 2130 2131 2133
intro 2134
mp 2127 2128 2135
intro 2136
gen 2137
gen 2138
mp 623 2121 2139
intro 2140
= 1792 1092
imp 2142 80
all 2143
imp 2144 80
imp 2145 80
all 2146
+ 420 1150
= 1802 2148
imp 2149 80
all 2150
imp 2151 80
imp 2152 80
all 2153
imp 2154 80
+ 1088 1692
+ 677 1694
= 2156 2157
imp 2158 80
all 2159
imp 2160 80
imp 2161 80
all 2162
imp 2163 80
* 1088 129
+ 1030 2165
= 2166 2148
imp 2167 80
all 2168
imp 2169 80
spec 2162 131 762
* 1030 131
+ 677 2172
* 1030 25
+ 123 2174
= 2173 2175
spec 2168 25 762
= 2166 1
* 1030 108
+ 677 2179
+ 2180 1089
* 1088 123
+ 1030 2182
* 1088 17
+ 2183 2184
= 2185 1
* 1030 17
+ 420 2187
+ 2188 1089
+ 677 1409
+ 2190 2184
= 2191 1
+ 1792 2187
+ 677 2184
+ 2194 1409
= 2195 1
+ 1092 2187
+ 1149 1409
= 2198 1
* 1 1030
* 17 1030
+ 2201 123
+ 2200 2202
* 1088 131
+ 420 2204
= 1 2205
= 2205 1
+ 2200 2201
+ 123 2208
* 5 1088
* 108 1088
+ 2210 2211
+ 420 2212
= 2213 1
+ 123 2201
+ 2200 2215
+ 420 2211
+ 2210 2217
+ 2210 1
= 2218 2219
+ 420 1
+ 1 420
= 2221 2222
spec 15 123 762
spec 2223 2201 2224
refl 2216
law 2226
subst 2220 2215 2202 2225 2227
+ 420 2219
+ 2210 2221
= 2229 2230
+ 677 8
+ 677 1
+ 5 2233
= 2232 2234
all 2235
spec 34 123 762
spec 2236 2200 2237
spec 2231 2201 2238
subst 2214 2216 2203 2228 2239
= 2205 2221
= 2204 1
* 1030 42
* 1088 572
= 2244 1
+ 1091 2187
+ 1148 1409
= 2247 1
+ 2200 2187
+ 2210 1409
= 2250 2219
* 1 1088
= 1150 2252
spec 63 1030 762
spec 2253 17 2254
refl 2249
law 2256
subst 2251 2187 2201 2255 2257
+ 1 1409
= 2247 2259
spec 2253 1 2254
refl 2246
law 2262
subst 2260 1091 2200 2261 2263
subst 2248 2249 2208 2258 2264
* 1088 8
+ 1148 1150
= 2266 2267
* 1404 8
+ 1692 1694
= 2269 2270
all 2271
spec 71 1030 762
spec 2272 1 2273
spec 2268 17 2274
subst 2245 2246 2208 2265 2275
= 2204 1150
+ 1 108
= 109 2278
spec 15 17 762
spec 2279 1 2280
refl 2174
law 2282
subst 2277 25 42 2281 2283
subst 2242 2243 2208 2276 2284
refl 2175
law 2286
subst 2241 2174 2208 2285 2287
subst 2207 2209 2203 2240 2288
subst 2206 2175 2203 2289 2287
+ 2200 123
+ 2291 2201
+ 2210 420
+ 2293 2211
= 2294 1
+ 2293 1
= 2296 2230
* 17 1404
+ 2298 5
+ 2299 1
+ 2298 8
= 2300 2301
all 2302
spec 23 2200 762
spec 2303 123 2304
spec 2297 2201 2305
subst 2295 2216 2203 2228 2306
+ 2291 2187
+ 2293 1409
= 2309 2296
refl 2308
law 2311
subst 2310 2187 2201 2255 2312
= 2198 2259
= 1149 1
+ 123 2200
spec 2223 2200 2224
= 1149 2221
refl 1092
law 2319
subst 2318 1091 2200 2261 2320
subst 2315 2316 2291 2317 2321
refl 2197
law 2323
subst 2314 1092 2291 2322 2324
subst 2199 2308 2292 2313 2325
subst 2199 2292 2203 2307 2326
subst 2199 2203 2175 2290 2327
= 2195 2259
refl 2193
law 2330
subst 2329 1792 1092 762 2331
subst 2196 2197 2175 2328 2332
* 5 1030
+ 2201 420
+ 2334 2335
= 1 2195
+ 2334 420
+ 2338 2201
* 17 1088
+ 2340 677
+ 2341 2211
= 2342 1
+ 420 2201
+ 2334 2344
+ 677 2211
+ 2340 2346
+ 2340 1
= 2347 2348
+ 1 677
= 2233 2350
spec 15 420 762
spec 2351 2201 2352
refl 2345
law 2354
subst 2349 2344 2335 2353 2355
+ 2341 1
+ 2340 2233
= 2357 2358
* 108 1404
+ 2360 5
+ 2361 1
+ 2360 8
= 2362 2363
all 2364
spec 23 2334 762
spec 2365 420 2366
spec 2359 2201 2367
subst 2343 2345 2336 2356 2368
+ 2338 2187
+ 2341 1409
= 2371 2357
refl 2370
law 2373
subst 2372 2187 2201 2255 2374
= 2194 1
+ 420 2334
spec 2351 2334 2352
= 2194 2233
spec 2253 5 2254
refl 1792
law 2381
subst 2379 1089 2334 2380 2382
subst 2376 2377 2338 2378 2383
subst 2329 1792 2338 2384 2331
subst 2196 2370 2339 2375 2385
subst 2196 2339 2336 2369 2386
subst 2337 2193 2336 2387 2331
+ 2335 2334
+ 2211 677
+ 2390 2340
= 2391 1
+ 2201 2338
+ 2211 2348
+ 2211 1
+ 2340 2395
= 2394 2396
* 123 1404
+ 2398 8
+ 2398 1
+ 5 2400
= 2399 2401
all 2402
spec 34 2201 762
spec 2403 2334 2404
spec 2397 420 2405
+ 2201 2377
+ 677 2340
+ 2211 2408
= 2409 2395
refl 2407
law 2411
subst 2410 2377 2338 2378 2412
+ 2390 1
+ 2211 2233
= 2414 2415
+ 2398 5
+ 2417 1
= 2418 2399
all 2419
spec 23 2201 762
spec 2420 420 2421
spec 2416 2334 2422
subst 2392 2407 2393 2413 2423
subst 2392 2393 2336 2406 2424
+ 2335 1089
+ 2390 2184
= 2427 2414
refl 2426
law 2429
subst 2428 1089 2334 2380 2430
+ 1 2184
= 2191 2432
= 2190 1
= 2190 2233
refl 2188
law 2436
subst 2435 2187 2201 2255 2437
subst 2434 2344 2335 2353 2438
refl 2189
law 2440
subst 2433 2188 2335 2439 2441
subst 2192 2426 2389 2431 2442
subst 2192 2389 2336 2425 2443
subst 2192 2336 2193 2388 2444
subst 2192 2193 2175 2333 2445
= 2185 2432
refl 2181
law 2448
subst 2447 2180 2188 762 2449
subst 2186 2189 2175 2446 2450
* 108 1030
+ 2452 677
+ 2334 2453
= 1 2185
+ 2453 2334
* 123 1088
+ 2457 1030
+ 2458 2340
= 2459 1
+ 2334 677
+ 2452 2461
+ 2457 2348
+ 2457 1
+ 2340 2464
= 2463 2465
* 420 1404
+ 2467 8
+ 2467 1
+ 5 2469
= 2468 2470
all 2471
spec 34 2452 762
spec 2472 2334 2473
spec 2466 677 2474
+ 677 2334
+ 2452 2476
+ 1030 2340
+ 2457 2478
= 2479 2464
+ 1030 1
+ 1 1030
= 2481 2482
spec 15 677 762
spec 2483 2334 2484
refl 2477
law 2486
subst 2480 2476 2461 2485 2487
+ 2458 1
+ 2457 2481
= 2489 2490
+ 2467 5
+ 2492 1
= 2493 2468
all 2494
spec 23 2452 762
spec 2495 677 2496
spec 2491 2334 2497
subst 2460 2477 2462 2488 2498
subst 2460 2462 2454 2475 2499
+ 2453 1089
+ 2458 2184
= 2502 2489
refl 2501
law 2504
subst 2503 1089 2334 2380 2505
= 2183 1
+ 677 2452
spec 2483 2452 2484
= 2183 2481
spec 2253 108 2254
refl 2180
law 2512
subst 2510 2179 2452 2511 2513
subst 2507 2508 2453 2509 2514
subst 2447 2180 2453 2515 2449
subst 2186 2501 2456 2506 2516
subst 2186 2456 2454 2500 2517
subst 2455 2181 2454 2518 2449
+ 2334 2452
+ 677 2520
+ 2340 2457
+ 1030 2522
= 2523 1
+ 2334 2508
+ 1030 2457
+ 2340 2526
= 2527 2348
refl 2525
law 2529
subst 2528 2508 2453 2509 2530
+ 1030 2348
+ 2340 2481
= 2532 2533
+ 1088 8
+ 1088 1
+ 5 2536
= 2535 2537
all 2538
spec 34 677 762
spec 2539 2334 2540
spec 2534 2452 2541
subst 2524 2525 2454 2531 2542
= 2166 2481
= 2165 1
* 1030 572
* 1088 510
= 2547 1
+ 1089 2179
+ 2184 2182
= 2550 1
+ 2334 2179
+ 2340 2182
= 2553 2348
refl 2552
law 2555
subst 2554 2179 2452 2511 2556
+ 1 2182
= 2550 2558
refl 2549
law 2560
subst 2559 1089 2334 2380 2561
subst 2551 2552 2520 2557 2562
* 1088 25
+ 2184 1150
= 2564 2565
spec 2272 5 2273
spec 2566 108 2567
subst 2548 2549 2520 2563 2568
= 2165 1150
+ 1 123
= 124 2571
spec 15 108 762
spec 2572 5 2573
refl 2172
law 2575
subst 2570 131 572 2574 2576
subst 2545 2546 2520 2569 2577
refl 2173
law 2579
subst 2544 2172 2520 2578 2580
subst 2178 2521 2454 2543 2581
subst 2178 2454 2181 2519 2582
subst 2178 2181 2175 2451 2583
mp 2176 2177 2584
intro 2585
mp 2170 2171 2586
intro 2587
mp 2164 762 2588
intro 2589
gen 2590
mp 2144 762 2591
intro 2592
dne 2593
mp 2155 762 2594
intro 2595
gen 2596
mp 2147 762 2597
intro 2598
dne 2599
mp 2022 762 2600
intro 2601
gen 2602
mp 527 762 2603
intro 2604
dne 2605
mp 2015 762 2606
intro 2607
gen 2608
mp 530 762 2609
intro 2610
dne 2611
intro 2612
intro 2613
gen 2614
gen 2615
gen 2616
gen 2617
mp 613 2141 2618
intro 2619
= 8 108
imp 2621 80
all 2622
imp 2623 80
imp 2624 462
imp 117 2625
spec 210 5 762
spec 2626 1 2627
+ 5 123
= 441 2629
imp 2630 80
all 2631
imp 2632 80
imp 2633 117
imp 607 2634
+ 5 420
= 165 2636
imp 2637 80
all 2638
imp 2639 80
imp 2640 104
imp 1608 2641
all 2642
spec 580 17 762
spec 2643 5 2644
spec 2635 1 2645
mp 368 2646 762
= 109 572
imp 2648 80
all 2649
imp 2650 80
= 124 5
imp 2652 80
all 2653
imp 2654 80
= 441 5
imp 2656 80
all 2657
imp 2658 80
imp 2655 2659
imp 976 2660
= 419 17
imp 2662 80
all 2663
imp 2664 80
= 419 5
imp 2666 80
all 2667
imp 2668 80
imp 104 2669
imp 2665 2670
all 2671
spec 121 6 762
spec 2672 17 2673
spec 2661 42 2674
mp 585 2675 762
= 25 42
spec 2649 1 762
mp 2677 2678 2281
intro 2679
mp 2651 2676 2680
mp 576 2647 2681
mp 104 2628 2682
= 7 513
imp 2684 80
all 2685
imp 2686 80
= 165 2629
imp 2688 80
all 2689
imp 2690 80
imp 2691 104
imp 600 2692
spec 2643 1 2644
spec 2693 5 2694
+ 123 514
= 871 2696
imp 2697 80
all 2698
imp 2699 80
imp 2700 80
all 2701
imp 2702 80
imp 607 2703
= 1824 2008
imp 2705 80
all 2706
imp 2707 80
imp 2708 80
all 2709
imp 2710 80
imp 1608 2711
all 2712
spec 380 17 762
spec 2713 5 2714
spec 2704 1 2715
mp 368 2716 762
mp 377 2695 2717
= 109 513
imp 2719 80
all 2720
imp 2721 80
imp 2655 182
imp 1249 2723
+ 5 17
= 441 17
imp 2726 80
all 2727
imp 2728 80
imp 104 2659
imp 2729 2730
all 2731
spec 121 189 762
spec 2732 17 2733
spec 2724 2725 2734
mp 246 2735 762
= 18 2725
spec 2720 5 762
spec 2279 5 2280
mp 2737 2738 2739
intro 2740
mp 2722 2736 2741
mp 2687 2718 2742
mp 200 2683 2743
intro 2744
intro 2745
intro 2746
gen 2747
gen 2748
gen 2749
mp 591 2620 2750
intro 2751
= 165 17
imp 2753 80
all 2754
imp 2755 80
spec 177 5 762
+ 572 1
= 2758 17
imp 2759 80
all 2760
imp 2761 80
= 441 510
imp 2763 80
all 2764
imp 2765 80
+ 510 1
= 2767 5
imp 2768 80
all 2769
imp 2770 80
imp 2771 2659
imp 2766 2772
spec 2672 42 2673
spec 2773 5 2774
mp 576 2775 762
imp 182 2771
imp 600 2777
+ 17 420
+ 2779 1
= 2780 5
imp 2781 80
all 2782
imp 2783 80
imp 182 2784
imp 1608 2785
all 2786
spec 570 17 762
spec 2787 1 2788
spec 2778 5 2789
mp 377 2790 2717
imp 117 80
imp 2792 246
spec 416 5 762
spec 2793 1 2794
mp 196 2795 762
mp 296 2791 2796
mp 2762 2776 2797
mp 2756 2757 2798
intro 2799
dne 2800
intro 2801
intro 2802
gen 2803
gen 2804
gen 2805
mp 581 2752 2806
intro 2807
= 25 164
imp 2809 80
all 2810
imp 2811 80
= 109 224
imp 2813 80
all 2814
imp 2815 80
imp 2659 117
imp 2816 2817
= 124 17
imp 2819 80
all 2820
imp 2821 80
imp 104 2655
imp 2822 2823
all 2824
spec 121 5 762
spec 2825 6 2826
spec 2818 1 2827
spec 98 5 762
mp 2812 2828 2829
mp 182 2830 762
+ 108 123
+ 2832 1
= 2833 17
imp 2834 80
all 2835
imp 2836 80
= 155 17
imp 2838 80
all 2839
imp 2840 80
= 2833 131
imp 2842 80
all 2843
imp 2844 80
+ 123 420
+ 2846 1
= 2847 129
imp 2848 80
all 2849
imp 2850 80
= 130 5
imp 2852 80
all 2853
imp 2854 80
= 2847 5
imp 2856 80
all 2857
imp 2858 80
imp 2855 2859
imp 2851 2860
+ 420 677
+ 2862 1
= 2863 17
imp 2864 80
all 2865
imp 2866 80
= 2863 5
imp 2868 80
all 2869
imp 2870 80
imp 104 2871
imp 2867 2872
all 2873
spec 121 513 762
spec 2874 25 2875
spec 2861 5 2876
= 109 108
imp 2878 80
all 2879
imp 2880 80
= 124 123
imp 2882 80
all 2883
imp 2884 80
= 2221 5
imp 2886 80
all 2887
imp 2888 80
+ 123 5
= 2847 2890
imp 2891 80
all 2892
imp 2893 80
imp 2889 2894
imp 2885 2895
= 2221 420
imp 2897 80
all 2898
imp 2899 80
+ 420 17
+ 2901 1
+ 420 5
= 2902 2903
imp 2904 80
all 2905
imp 2906 80
imp 104 2907
imp 2900 2908
all 2909
= 2233 108
imp 2911 80
all 2912
imp 2913 80
+ 677 17
+ 2915 1
= 2916 131
imp 2917 80
all 2918
imp 2919 80
imp 104 2920
imp 2914 2921
all 2922
all 2923
spec 140 17 762
spec 2924 17 2925
spec 2910 108 2926
spec 2896 1 2927
spec 88 17 762
mp 2881 2928 2929
= 514 5
imp 2931 80
all 2932
imp 2933 80
imp 188 2889
imp 2934 2935
spec 508 108 762
spec 2936 1 2937
+ 129 514
= 523 2939
imp 2940 80
all 2941
imp 2942 80
imp 2943 80
all 2944
imp 2945 80
imp 2946 1189
imp 1189 2946
imp 2948 80
imp 2947 2949
+ 2901 680
= 679 2951
imp 2952 80
all 2953
imp 2954 80
imp 2955 80
all 2956
imp 2957 80
imp 2958 2934
imp 2934 2958
imp 2960 80
imp 2959 2961
imp 2962 80
+ 545 1091
= 1832 2964
imp 2965 80
all 2966
imp 2967 80
imp 2968 80
all 2969
imp 2970 80
= 680 5
imp 2972 80
all 2973
imp 2974 80
imp 2971 2975
imp 2975 2971
imp 2977 80
imp 2976 2978
imp 2979 80
all 2980
spec 560 108 762
spec 2981 17 2982
spec 2963 1 2983
mp 2947 762 762
intro 2985
intro 2986
mp 2950 2984 2987
intro 2988
dne 2989
= 1 131
refl 25
law 2992
subst 2991 25 5 762 2993
subst 1647 5 25 2994 762
mp 2946 2990 2995
mp 1189 2938 2996
mp 188 2997 762
mp 2655 2930 2998
mp 2845 2877 2999
= 131 1
imp 3001 2855
spec 106 25 762
spec 3002 5 3003
mp 101 3004 762
mp 2841 3000 3005
intro 3006
= 108 1
imp 3008 80
imp 2669 3009
spec 185 17 762
spec 3010 5 3011
mp 2729 3012 762
= 2071 1
= 2071 109
subst 747 1 0 762 1576
refl 2060
law 3017
subst 3015 0 1 3016 3018
subst 3014 25 5 762 3019
= 1 2071
subst 3021 2060 17 2062 3018
subst 3008 2060 5 3020 3022
mp 37 3013 3023
intro 3024
mp 188 3007 3025
mp 2837 762 3026
intro 3027
gen 3028
mp 103 2831 3029
intro 3030
dne 3031
intro 3032
intro 3033
gen 3034
gen 3035
gen 3036
mp 571 2808 3037
intro 3038
imp 1196 1189
spec 356 17 762
spec 3040 1 3041
+ 545 358
+ 2071 360
= 3043 3044
imp 3045 80
all 3046
imp 3047 80
imp 3048 80
all 3049
imp 3050 80
+ 513 511
+ 2060 514
= 3052 3053
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
all 3058
imp 3059 80
= 592 990
imp 3061 80
all 3062
imp 3063 80
imp 3064 80
all 3065
imp 3066 80
imp 3060 3067
+ 510 678
+ 513 680
= 3069 3070
imp 3071 80
all 3072
imp 3073 80
imp 3074 80
all 3075
imp 3076 80
= 1776 2008
imp 3078 80
all 3079
imp 3080 80
imp 3081 80
all 3082
imp 3083 80
imp 3077 3084
all 3085
+ 510 1089
+ 513 1091
= 3087 3088
imp 3089 80
all 3090
imp 3091 80
imp 3092 80
all 3093
imp 3094 80
= 1609 1840
imp 3096 80
all 3097
imp 3098 80
imp 3099 80
all 3100
imp 3101 80
imp 3095 3102
all 3103
all 3104
spec 535 17 762
spec 3105 1 3106
spec 3086 0 3107
spec 3068 5 3108
+ 123 108
+ 3110 511
= 3111 593
imp 3112 80
all 3113
imp 3114 80
imp 3115 80
all 3116
imp 3117 80
+ 5 0
= 1 2060
add0 5
law 3121
refl 3119
law 3123
subst 3120 3119 5 3122 3124
refl 8
law 3126
spec 2704 8 2715
mp 553 3128 762
subst 2703 8 8 3127 3129
subst 3118 5 3119 3125 3130
mp 3051 3109 3131
mp 859 3042 3132
intro 3133
mp 554 762 3134
= 3043 370
imp 3136 80
all 3137
imp 3138 80
imp 3139 80
all 3140
imp 3141 80
+ 3110 514
= 871 3143
imp 3144 80
all 3145
imp 3146 80
imp 3147 80
all 3148
imp 3149 80
imp 3118 3150
spec 2713 8 2714
spec 3151 5 3152
+ 123 0
+ 3154 514
= 871 3155
imp 3156 80
all 3157
imp 3158 80
imp 3159 80
all 3160
imp 3161 80
imp 3067 3060
imp 3084 3077
all 3164
imp 3102 3095
all 3166
all 3167
spec 540 17 762
spec 3168 1 3169
spec 3165 0 3170
spec 3163 5 3171
spec 1197 1 1198
mp 331 3173 762
mp 859 3172 3174
subst 3162 8 8 3127 3175
subst 3118 3119 5 3122 3176
mp 3142 3153 3177
intro 3178
mp 555 3135 3179
intro 3180
gen 3181
gen 3182
gen 3183
mp 561 3039 3184
intro 3185
= 359 852
imp 3187 80
all 3188
imp 3189 80
imp 3190 80
all 3191
imp 3192 80
* 108 0
+ 17 3194
= 3195 343
imp 3196 80
all 3197
imp 3198 80
spec 3191 0 762
+ 0 67
= 2122 3201
spec 3197 1 762
= 3195 1
= 144 1
* 1 17
+ 0 144
= 1 3207
= 3207 1
+ 0 3206
spec 3 3206 762
= 3207 2
* 1 108
= 268 3213
spec 63 17 762
spec 3214 1 3215
refl 3201
law 3217
subst 3212 67 3206 3216 3218
subst 3209 3210 3206 3211 3219
subst 3208 3201 3206 3220 3218
subst 3205 3206 3201 3221 3216
= 1 144
refl 67
law 3224
subst 3223 67 5 762 3225
subst 462 67 3201 3222 3226
= 3195 25
mul0 17
law 3229
refl 2122
law 3231
subst 3228 1281 0 3230 3232
subst 3204 3119 5 3122 3233
subst 3204 5 3201 3227 3234
mp 3202 3203 3235
intro 3236
mp 3199 3200 3237
intro 3238
mp 3193 762 3239
intro 3240
gen 3241
mp 353 762 3242
intro 3243
dne 3244
intro 3245
gen 3246
gen 3247
mp 544 3186 3248
intro 3249
+ 108 420
+ 3251 678
+ 2832 680
= 3252 3253
imp 3254 80
all 3255
imp 3256 80
imp 3257 80
all 3258
imp 3259 80
+ 123 677
+ 3261 1089
+ 2846 1091
= 3262 3263
imp 3264 80
all 3265
imp 3266 80
imp 3267 80
all 3268
imp 3269 80
* 677 17
+ 3251 3271
= 3272 3253
imp 3273 80
all 3274
imp 3275 80
spec 3268 5 762
spec 3274 1 762
= 3272 1
+ 17 523
+ 420 3271
+ 108 3281
= 3282 1
+ 17 524
+ 108 1776
= 3285 1
* 1 420
+ 3287 513
+ 2832 678
= 1 3289
= 3289 1
+ 513 3287
* 5 677
+ 2832 3293
= 3294 1
+ 3287 108
+ 17 3296
+ 3293 1
+ 108 3298
+ 3293 109
= 3299 3300
+ 123 8
+ 5 124
= 3302 3303
all 3304
spec 34 17 762
spec 3305 3287 3306
spec 3301 108 3307
+ 108 3287
+ 17 3309
+ 123 3293
+ 108 3311
= 3312 109
spec 2572 3287 2573
refl 3310
law 3315
subst 3313 3309 3296 3314 3316
+ 108 124
= 2833 3318
+ 2890 1
= 3320 3302
all 3321
spec 23 17 762
spec 3322 108 3323
spec 3319 3287 3324
subst 3295 3310 3297 3317 3325
subst 3295 3297 3288 3308 3326
= 3289 2833
* 1 677
= 680 3329
spec 63 420 762
spec 3330 1 3331
refl 515
law 3333
subst 3328 514 3287 3332 3334
subst 3291 3292 3288 3327 3335
subst 3290 515 3288 3336 3334
= 3285 109
= 1776 1
= 1776 124
refl 524
law 3341
subst 3340 514 3287 3332 3342
subst 3339 3309 3296 3314 3343
refl 3284
law 3345
subst 3338 524 3296 3344 3346
subst 3286 3297 3288 3308 3347
subst 3286 3288 515 3337 3348
= 3282 109
refl 3280
law 3351
subst 3350 523 524 762 3352
subst 3283 3284 515 3349 3353
* 5 420
+ 3355 510
= 1 3282
+ 3355 123
+ 17 3358
* 17 677
+ 3360 1
+ 108 3361
+ 3360 109
= 3362 3363
spec 3305 3355 3306
spec 3364 123 3365
= 3281 1
+ 123 3355
spec 2223 3355 2224
= 3281 2221
spec 3330 5 3331
refl 523
law 3372
subst 3370 511 3355 3371 3373
subst 3367 3368 3358 3369 3374
subst 3350 523 3358 3375 3352
subst 3283 3359 3356 3366 3376
subst 3357 3280 3356 3377 3352
+ 510 3355
+ 3251 3360
= 3380 1
+ 17 3368
+ 420 3360
+ 108 3383
= 3384 109
refl 3382
law 3386
subst 3385 3368 3358 3369 3387
+ 3251 1
+ 108 2221
= 3389 3390
spec 3322 123 3323
spec 3391 3355 3392
subst 3381 3382 3359 3388 3393
subst 3381 3359 3356 3366 3394
= 3272 3389
refl 512
law 3397
subst 3396 511 3355 3371 3398
subst 3279 3379 3356 3395 3399
subst 3279 3356 3280 3378 3400
subst 3279 3280 515 3354 3401
mp 516 3278 3402
intro 3403
mp 3276 3277 3404
intro 3405
mp 3270 762 3406
intro 3407
gen 3408
mp 527 762 3409
intro 3410
dne 3411
mp 3260 762 3412
intro 3413
gen 3414
mp 530 762 3415
intro 3416
dne 3417
intro 3418
gen 3419
gen 3420
gen 3421
gen 3422
mp 541 3250 3423
intro 3424
= 3281 681
imp 3426 80
all 3427
imp 3428 80
spec 1789 5 762
spec 3427 1 762
= 3280 3284
+ 1 3281
+ 1 1776
= 3433 3434
= 3281 1776
imp 3435 3436
+ 1 2180
= 3438 13
= 2180 5
imp 3439 3440
all 3441
spec 46 523 762
spec 3442 524 3443
spec 3437 17 3444
= 1 3285
subst 3446 3284 3288 3348 3346
subst 3291 3288 3284 3447 3336
subst 3279 515 3284 3448 762
= 1 3272
subst 3450 512 3356 3400 3398
subst 3283 3356 512 3451 3377
subst 3283 512 3284 3449 3452
mp 3432 3445 3453
mp 525 3431 3454
intro 3455
mp 3429 3430 3456
intro 3457
mp 1791 762 3458
intro 3459
gen 3460
mp 518 762 3461
intro 3462
dne 3463
mp 688 762 3464
intro 3465
gen 3466
mp 521 762 3467
intro 3468
dne 3469
intro 3470
gen 3471
gen 3472
gen 3473
gen 3474
mp 536 3425 3475
intro 3476
+ 144 1
= 3478 17
imp 3479 80
all 3480
imp 3481 80
= 109 144
imp 3483 80
all 3484
imp 3485 80
= 124 142
imp 3487 80
all 3488
imp 3489 80
= 143 5
imp 3491 80
all 3492
imp 3493 80
imp 3494 2655
imp 3490 3495
= 2221 17
imp 3497 80
all 3498
imp 3499 80
imp 104 2889
imp 3500 3501
all 3502
spec 121 17 762
spec 3503 67 3504
spec 3496 5 3505
= 124 358
imp 3507 80
all 3508
imp 3509 80
imp 216 3510
spec 504 17 762
spec 3511 1 3512
spec 1506 1 1507
spec 93 1 762
mp 93 3514 3515
subst 187 0 1 762 1273
mp 187 762 3517
intro 3518
mp 1504 3516 3519
mp 216 3513 3520
mp 3486 3506 3521
imp 3205 3494
spec 106 67 762
spec 3523 5 3524
mp 351 3525 762
mp 3482 3522 3526
intro 3527
= 144 268
subst 3529 1 0 762 3225
subst 3205 1281 0 3230 3530
subst 462 67 0 3531 3226
mp 286 762 3532
intro 3533
mp 188 3528 3534
mp 113 762 3535
intro 3536
gen 3537
mp 353 762 3538
intro 3539
dne 3540
intro 3541
intro 3542
gen 3543
gen 3544
mp 509 3477 3545
intro 3546
* 17 51
+ 3548 1
= 3549 66
imp 3550 80
all 3551
imp 3552 80
= 25 3548
imp 3554 80
all 3555
imp 3556 80
* 108 51
= 109 3558
imp 3559 80
all 3560
imp 3561 80
+ 3558 1
= 3563 5
imp 3564 80
all 3565
imp 3566 80
imp 3567 117
imp 3562 3568
* 5 51
spec 2825 3570 2826
spec 3569 56 3571
= 5 3570
imp 462 117
spec 106 5 762
spec 3574 3570 3575
= 1 3548
spec 53 5 762
refl 3570
law 3579
subst 3577 3570 5 3578 3580
mp 3573 3576 3581
mp 3557 3572 3582
= 25 17
imp 3584 80
all 3585
imp 3586 80
= 3563 144
imp 3588 80
all 3589
imp 3590 80
imp 216 3591
imp 2881 3592
= 143 358
imp 3594 80
all 3595
imp 3596 80
imp 104 3597
imp 2885 3598
all 3599
= 2221 108
imp 3601 80
all 3602
imp 3603 80
+ 1337 1
= 3605 144
imp 3606 80
all 3607
imp 3608 80
imp 104 3609
imp 3604 3610
all 3611
all 3612
spec 153 5 762
spec 3613 5 3614
spec 3600 51 3615
spec 3593 1 3616
spec 88 5 762
mp 3587 3617 3618
mp 216 3619 762
mp 3553 3583 3620
intro 3621
gen 3622
gen 3623
mp 505 3547 3624
intro 3625
= 3478 123
imp 3627 80
imp 386 3628
imp 3629 80
imp 3630 80
all 3631
imp 3632 80
imp 267 3633
imp 3634 80
imp 925 3635
imp 3636 80
imp 3637 80
all 3638
= 247 420
imp 3640 80
imp 246 3641
imp 3642 80
imp 3643 80
all 3644
imp 3645 80
imp 292 3646
imp 3647 80
imp 405 3648
imp 3649 80
imp 3650 80
all 3651
imp 3652 80
spec 413 17 762
spec 3653 5 3654
= 359 884
imp 3656 80
all 3657
imp 3658 80
imp 3659 80
all 3660
imp 3661 80
spec 3660 1 762
+ 108 1281
= 2123 3664
spec 489 0 762
= 342 1
+ 144 17
= 3668 1
+ 123 3194
= 1 3670
= 3670 1
= 3670 124
refl 3664
law 3674
subst 3673 1281 0 3230 3675
subst 3672 2071 108 2073 3676
subst 3671 3664 108 3677 3675
= 143 420
imp 3679 80
imp 455 3680
imp 3681 80
imp 3682 80
all 3683
imp 3684 80
imp 774 3685
imp 3686 80
imp 1245 3687
imp 3688 80
imp 769 893
= 775 420
imp 3691 80
all 3692
imp 3693 80
imp 3694 80
imp 386 3695
imp 3696 80
imp 774 3697
imp 3698 80
imp 3690 3699
imp 3700 80
imp 3701 3627
imp 3689 3702
imp 641 286
= 3605 677
imp 3705 80
imp 1075 3706
imp 3707 80
imp 3708 80
all 3709
imp 3710 80
imp 647 3711
imp 3712 80
imp 3704 3713
imp 3714 80
imp 641 1748
= 665 677
imp 3717 80
all 3718
imp 3719 80
imp 3720 80
imp 455 3721
imp 3722 80
imp 647 3723
imp 3724 80
imp 3716 3725
imp 3726 80
imp 3727 457
imp 3715 3728
all 3729
= 388 1030
imp 3731 80
imp 386 3732
imp 3733 80
imp 3734 80
all 3735
imp 3736 80
imp 267 3737
imp 3738 80
imp 382 3739
imp 3740 80
= 1 677
imp 261 3742
= 269 1030
imp 3744 80
all 3745
imp 3746 80
imp 3747 80
imp 246 3748
imp 3749 80
imp 267 3750
imp 3751 80
imp 3743 3752
imp 3753 80
= 247 677
imp 3754 3755
imp 3741 3756
all 3757
all 3758
spec 485 108 762
spec 3759 17 3760
spec 3730 1 3761
spec 3703 5 3762
mp 3637 3763 762
mp 713 3764 762
subst 3669 108 3664 3678 3765
+ 3206 5
= 1 3668
= 3668 42
refl 297
law 3770
subst 3769 67 3206 3216 3771
subst 3768 297 3767 3772 3771
+ 5 3206
spec 15 5 762
spec 2677 3206 3775
= 342 25
refl 2123
law 3778
subst 3777 67 3206 3216 3779
subst 3667 3774 3767 3776 3780
subst 3667 3767 297 3773 3781
subst 3667 297 3664 3766 3782
mp 3665 3666 3783
intro 3784
mp 491 3663 3785
intro 3786
mp 3662 762 3787
intro 3788
gen 3789
mp 3639 3655 3790
intro 3791
dne 3792
intro 3793
gen 3794
gen 3795
gen 3796
mp 498 3626 3797
intro 3798
imp 769 261
+ 446 1
= 3801 420
imp 3802 80
imp 455 3803
imp 3804 80
imp 3805 80
all 3806
imp 3807 80
imp 774 3808
imp 3809 80
imp 3800 3810
imp 3811 80
imp 3701 392
imp 3812 3813
imp 774 3814
imp 3727 460
imp 3715 3816
imp 647 3817
all 3818
imp 3755 80
imp 246 3820
imp 3821 80
imp 3754 3822
imp 3741 3823
imp 267 3824
all 3825
all 3826
spec 479 108 762
spec 3827 17 3828
spec 3819 5 3829
spec 3815 1 3830
mp 267 3831 1563
mp 399 3832 762
mp 280 3833 762
mp 248 762 762
intro 3835
intro 3836
mp 250 3834 3837
intro 3838
dne 3839
mp 248 762 3840
intro 3841
+ 387 5
= 3843 1
spec 3 1 762
= 3843 13
= 387 1
= 387 3206
refl 66
law 3849
subst 3848 17 0 762 3850
subst 3847 624 0 2075 3851
refl 247
law 3853
subst 3846 66 0 3852 3854
subst 3844 2 1 3845 3855
subst 3844 1 108 1574 3856
mp 248 762 3857
intro 3858
mp 1308 3842 3859
intro 3860
dne 3861
intro 3862
intro 3863
gen 3864
gen 3865
gen 3866
gen 3867
mp 486 3799 3868
intro 3869
mp 396 762 762
intro 3871
intro 3872
mp 398 762 3873
intro 3874
dne 3875
mp 267 3876 762
= 3843 123
imp 3878 80
imp 1249 3879
imp 3880 80
* 420 123
+ 3882 1
= 3883 677
imp 3884 80
imp 1075 3885
imp 3886 80
= 5 17
imp 3888 80
imp 3008 3889
+ 446 5
= 3891 420
imp 3892 80
imp 651 3893
imp 3894 80
+ 3882 17
= 3896 677
imp 3897 80
imp 1621 3898
imp 3899 80
imp 1347 1399
imp 3900 3901
= 419 1030
imp 3903 80
all 3904
imp 3905 80
* 677 420
+ 3907 108
= 3908 1030
imp 3909 80
imp 3906 3910
imp 3911 80
= 420 5
imp 3913 3009
imp 3914 80
imp 1370 3915
imp 3912 3916
all 3917
* 1030 677
+ 3919 17
= 3920 1088
imp 3921 80
imp 1381 3922
imp 3923 80
= 677 5
imp 3925 463
imp 3926 80
imp 1396 3927
imp 3924 3928
all 3929
all 3930
spec 1428 108 1445
spec 3931 5 3932
spec 3918 1 3933
spec 3902 17 3934
mp 3895 3935 762
mp 1320 3936 762
mp 3888 762 762
intro 3938
intro 3939
mp 3890 3937 3940
intro 3941
dne 3942
subst 3887 5 17 3943 762
intro 3944
mp 1320 3945 1461
mp 451 762 3946
intro 3947
gen 3948
mp 1313 762 3949
intro 3950
dne 3951
intro 3952
mp 1314 3953 1475
intro 3954
mp 1249 3955 1483
intro 3956
mp 774 1496 762
mp 1317 3957 3958
intro 3959
mp 389 762 762
intro 3961
intro 3962
mp 391 762 3963
intro 3964
dne 3965
mp 389 3960 3966
intro 3967
mp 386 762 762
intro 3969
intro 3970
mp 391 762 3971
intro 3972
dne 3973
mp 386 3968 3974
intro 3975
mp 392 3976 762
mp 3881 762 3977
intro 3978
gen 3979
mp 394 3877 3980
intro 3981
dne 3982
intro 3983
intro 3984
intro 3985
gen 3986
gen 3987
gen 3988
gen 3989
mp 480 3870 3990
intro 3991
= 420 189
imp 3993 80
all 3994
spec 217 123 762
= 212 224
imp 3997 80
all 3998
imp 3999 80
= 212 418
imp 4001 80
all 4002
imp 4003 80
imp 2669 216
imp 4004 4005
imp 104 216
imp 292 4007
all 4008
spec 121 51 762
spec 4009 164 4010
spec 4006 123 4011
imp 93 222
spec 171 0 762
spec 4013 17 4014
mp 1556 4015 1558
mp 4000 4012 4016
intro 1459
intro 4018
mp 450 762 4019
intro 4020
dne 4021
mp 445 4017 4022
mp 647 3996 4023
= 123 17
imp 461 80
imp 4025 4026
imp 4027 80
= 419 6
imp 4029 80
all 4030
imp 4031 80
* 189 123
+ 4033 108
= 4034 677
imp 4035 80
imp 4032 4036
imp 4037 80
* 189 17
+ 4039 5
= 4040 677
imp 4041 80
imp 169 4042
imp 4043 80
= 109 420
imp 4045 80
all 4046
imp 4047 80
= 2233 5
imp 4049 80
all 4050
imp 4051 80
= 8 677
imp 4053 80
all 4054
imp 4055 80
imp 4056 1371
imp 4052 4057
spec 210 123 762
spec 4058 17 4059
= 441 164
imp 4061 80
all 4062
imp 4063 80
* 6 108
+ 4065 17
= 4066 1030
+ 55 123
= 4068 1030
= 8 123
imp 4070 80
all 4071
imp 4072 80
imp 4069 4073
imp 4067 4074
imp 4064 4075
= 419 224
imp 4077 80
all 4078
imp 4079 80
* 164 5
+ 4081 108
= 4082 1088
* 164 1
+ 4084 420
= 4085 1088
imp 4086 200
imp 4083 4087
imp 4080 4088
all 4089
= 1332 418
imp 4091 80
all 4092
imp 4093 80
* 224 5
+ 4095 123
= 4096 1404
+ 229 17
= 4098 1404
imp 4099 200
imp 4097 4100
imp 4094 4101
all 4102
all 4103
= 427 1429
= 430 1429
imp 4106 200
imp 4105 4107
imp 425 4108
all 4109
all 4110
all 4111
v n11
= 427 4113
= 430 4113
imp 4115 200
imp 4114 4116
imp 425 4117
all 4118
all 4119
all 4120
all 4121
spec 439 677 762
spec 4122 1 4123
spec 4112 5 4124
spec 4104 108 4125
spec 4090 17 4126
spec 4076 123 4127
mp 169 4128 762
mp 4041 4129 762
mp 4035 4130 762
mp 3604 4060 4131
= 1332 164
imp 4133 80
all 4134
imp 4135 80
* 6 420
+ 4137 123
= 4138 1030
+ 55 17
= 4140 1030
imp 4141 4056
imp 4139 4142
imp 4136 4143
= 1355 224
imp 4145 80
all 4146
imp 4147 80
+ 4081 420
= 4149 1088
+ 4084 108
= 4151 1088
imp 4152 200
imp 4150 4153
imp 4148 4154
all 4155
s 1030
+ 4157 1
= 4158 418
imp 4159 80
all 4160
imp 4161 80
+ 4095 677
= 4163 1404
imp 4164 4100
imp 4162 4165
all 4166
all 4167
spec 4112 108 4124
spec 4168 5 4169
spec 4156 123 4170
spec 4144 17 4171
mp 4032 4172 762
mp 4035 4173 762
mp 4041 4174 762
mp 4048 4132 4175
mp 4025 762 4176
+ 4033 5
= 4034 4178
= 2571 42
imp 4180 4025
= 2222 13
imp 4182 3913
all 4183
spec 46 108 762
spec 4184 5 4185
spec 4181 4033 4186
= 4138 1
= 1030 1
= 4066 4140
refl 123
law 4191
subst 1748 123 17 4176 4192
refl 4040
law 4194
subst 4190 17 123 4193 4195
= 1 4066
subst 4197 4040 677 762 4195
subst 4189 4040 4178 4196 4198
subst 4188 677 4178 4199 762
mp 4179 4187 4200
mp 461 4177 4201
intro 4202
intro 4203
mp 4041 762 762
intro 4205
intro 4206
mp 4043 762 4207
intro 4208
dne 4209
mp 4041 4204 4210
intro 4211
mp 169 762 762
intro 4213
intro 4214
mp 4043 762 4215
intro 4216
dne 4217
mp 169 4212 4218
intro 4219
+ 3213 17
= 4221 1030
imp 4222 80
imp 2659 4223
imp 4224 80
subst 4225 420 189 762 762
mp 4044 4220 4226
intro 4227
mp 4035 762 762
intro 4229
intro 4230
mp 4037 762 4231
intro 4232
dne 4233
mp 4035 4228 4234
intro 4235
mp 4032 762 762
intro 4237
intro 4238
mp 4037 762 4239
intro 4240
dne 4241
mp 4032 4236 4242
intro 4243
= 1332 5
imp 4245 80
all 4246
imp 4247 80
+ 3287 123
= 4249 1030
imp 4250 80
imp 4248 4251
imp 4252 80
subst 4253 420 189 762 762
mp 4038 4244 4254
mp 4028 762 4255
intro 4256
gen 4257
mp 3995 4024 4258
intro 4259
dne 4260
intro 4261
intro 4262
gen 4263
gen 4264
gen 4265
gen 4266
gen 4267
gen 4268
mp 473 3992 4269
intro 4270
* 421 17
+ 4272 123
s 4273
+ 4274 1
= 4275 4273
imp 4276 80
all 4277
imp 4278 80
spec 177 427 762
* 421 5
+ 4281 108
+ 4282 1
= 4283 4273
imp 4284 80
all 4285
imp 4286 80
= 4275 4282
imp 4288 80
all 4289
imp 4290 80
* 1354 108
+ 4292 420
s 4293
+ 4294 1
* 1354 17
+ 4296 123
= 4295 4297
imp 4298 80
all 4299
imp 4300 80
+ 4297 1
= 4302 5
imp 4303 80
all 4304
imp 4305 80
= 4295 5
imp 4307 80
all 4308
imp 4309 80
imp 4306 4310
imp 4301 4311
* 4157 123
+ 4313 677
s 4314
+ 4315 1
= 4316 17
imp 4317 80
all 4318
imp 4319 80
= 4316 5
imp 4321 80
all 4322
imp 4323 80
imp 104 4324
imp 4320 4325
all 4326
s 427
spec 121 4328 762
spec 4327 430 4329
spec 4312 427 4330
+ 4272 421
+ 4332 1
= 4333 4282
imp 4334 80
all 4335
imp 4336 80
= 4275 4332
imp 4338 80
all 4339
imp 4340 80
+ 4292 1354
= 4295 4342
imp 4343 80
all 4344
imp 4345 80
+ 4342 1
= 4347 5
imp 4348 80
all 4349
imp 4350 80
imp 4351 4310
imp 4346 4352
+ 426 418
spec 4327 4354 4329
spec 4353 430 4355
+ 4272 418
+ 4357 1
= 4358 4332
imp 4359 80
all 4360
imp 4361 80
= 4275 4357
imp 4363 80
all 4364
imp 4365 80
+ 4292 421
= 4295 4367
imp 4368 80
all 4369
imp 4370 80
+ 4367 1
= 4372 5
imp 4373 80
all 4374
imp 4375 80
imp 4376 4310
imp 4371 4377
+ 426 224
spec 4327 4379 4329
spec 4378 4354 4380
= 4328 4379
= 4274 1
imp 4383 4310
spec 106 4328 762
spec 4384 4379 4385
= 1 4357
addS 426 108
law 4388
refl 4379
law 4390
subst 4387 4379 4328 4389 4391
mp 4382 4386 4392
mp 4366 4381 4393
+ 4272 1
= 4395 4272
imp 4396 80
all 4397
imp 4398 80
+ 4292 1
= 4400 4292
imp 4401 80
all 4402
imp 4403 80
+ 4292 5
= 4372 4405
imp 4406 80
all 4407
imp 4408 80
imp 4248 4409
imp 4404 4410
+ 4313 1
= 4412 4313
imp 4413 80
all 4414
imp 4415 80
+ 4313 17
+ 4417 1
+ 4313 5
= 4418 4419
imp 4420 80
all 4421
imp 4422 80
imp 104 4423
imp 4416 4424
all 4425
s 1088
* 4427 420
+ 4428 1
= 4429 108
imp 4430 80
all 4431
imp 4432 80
+ 4428 17
+ 4434 1
= 4435 131
imp 4436 80
all 4437
imp 4438 80
imp 104 4439
imp 4433 4440
all 4441
all 4442
spec 140 426 762
spec 4443 426 4444
spec 4426 224 4445
spec 4411 418 4446
spec 88 426 762
mp 4399 4447 4448
mp 425 4449 762
mp 4362 4394 4450
mp 4341 4356 4451
+ 4281 1
= 4453 4282
imp 4454 80
all 4455
imp 4456 80
= 4333 4281
imp 4458 80
all 4459
imp 4460 80
= 4347 4296
imp 4462 80
all 4463
imp 4464 80
+ 4296 1
= 4466 5
imp 4467 80
all 4468
imp 4469 80
imp 4470 4351
imp 4465 4471
+ 4313 4157
+ 4473 1
= 4474 17
imp 4475 80
all 4476
imp 4477 80
= 4474 5
imp 4479 80
all 4480
imp 4481 80
imp 104 4482
imp 4478 4483
all 4484
spec 121 4354 762
spec 4485 429 4486
spec 4472 430 4487
* 421 164
+ 4489 1
= 4490 4281
imp 4491 80
all 4492
imp 4493 80
= 4333 4489
imp 4495 80
all 4496
imp 4497 80
* 1354 224
= 4347 4499
imp 4500 80
all 4501
imp 4502 80
+ 4499 1
= 4504 5
imp 4505 80
all 4506
imp 4507 80
imp 4508 4351
imp 4503 4509
* 418 6
spec 4485 4511 4486
spec 4510 429 4512
= 4354 4511
= 4332 1
imp 4515 4351
spec 106 4354 762
spec 4516 4511 4517
= 1 4489
mulS 418 5
law 4520
refl 4511
law 4522
subst 4519 4511 4354 4521 4523
mp 4514 4518 4524
mp 4498 4513 4525
= 1332 421
imp 4527 80
all 4528
imp 4529 80
= 1355 1354
imp 4531 80
all 4532
imp 4533 80
* 1354 5
= 4504 4535
imp 4536 80
all 4537
imp 4538 80
imp 2659 4539
imp 4534 4540
= 4158 4157
imp 4542 80
all 4543
imp 4544 80
* 4157 17
+ 4546 1
* 4157 5
= 4547 4548
imp 4549 80
all 4550
imp 4551 80
imp 104 4552
imp 4545 4553
all 4554
+ 4427 1
= 4556 108
imp 4557 80
all 4558
imp 4559 80
* 4427 17
+ 4561 1
= 4562 144
imp 4563 80
all 4564
imp 4565 80
imp 104 4566
imp 4560 4567
all 4568
all 4569
spec 153 418 762
spec 4570 418 4571
spec 4555 6 4572
spec 4541 1 4573
spec 88 418 762
mp 4530 4574 4575
mp 182 4576 762
mp 4494 4526 4577
mp 4461 4488 4578
= 430 430
spec 4455 17 762
refl 430
law 4582
mp 4580 4581 4583
intro 4584
mp 4457 4579 4585
mp 4337 4452 4586
mp 4291 4331 4587
= 430 427
= 4282 1
imp 4590 4306
spec 106 430 762
spec 4591 427 4592
= 1 4273
refl 427
law 4595
subst 4594 427 420 762 4596
subst 4590 420 427 4597 762
mp 4589 4593 4598
mp 4287 4588 4599
mp 4279 4280 4600
intro 4601
imp 200 80
spec 416 1 762
spec 415 5 4604
mp 4603 4605 762
mp 182 4602 4606
intro 4607
dne 4608
intro 4609
intro 4610
intro 4611
gen 4612
gen 4613
gen 4614
gen 4615
gen 4616
gen 4617
mp 440 4271 4618
intro 4619
imp 747 80
spec 206 1 762
spec 205 5 4622
imp 2792 2624
spec 202 5 762
spec 4624 1 4625
mp 196 4626 762
mp 200 4623 4627
spec 3574 1 3575
subst 747 1 5 762 1576
mp 100 4629 4630
mp 104 762 4631
intro 4632
mp 4621 4628 4633
intro 4634
gen 4635
gen 4636
mp 417 4620 4637
intro 4638
= 247 123
imp 4640 80
imp 246 4641
imp 4642 80
imp 4643 80
all 4644
imp 4645 80
imp 4646 80
all 4647
imp 4648 80
imp 216 4649
spec 259 5 762
spec 4650 1 4651
mp 216 4652 3520
imp 3639 80
imp 460 80
all 4655
imp 4656 80
imp 774 4657
imp 4658 80
imp 944 4659
imp 4660 80
imp 4661 80
all 4662
imp 4663 80
spec 4662 5 762
imp 392 3812
imp 460 3715
all 4667
imp 3822 3741
all 4669
all 4670
spec 403 108 762
spec 4671 17 4672
spec 4668 5 4673
spec 4666 1 4674
mp 251 4675 762
mp 399 4665 4676
intro 4677
mp 4664 762 4678
intro 4679
gen 4680
mp 253 762 4681
intro 4682
dne 4683
mp 4654 762 4684
intro 4685
gen 4686
mp 256 4653 4687
intro 4688
dne 4689
mp 412 762 4690
intro 4691
imp 187 1218
+ 1277 1
= 4694 17
imp 4695 80
imp 296 4696
imp 4697 80
imp 4698 80
all 4699
imp 4700 80
imp 216 4701
imp 4702 80
imp 4693 4703
imp 4704 80
spec 410 0 762
mp 4693 762 1274
imp 216 1504
spec 185 0 762
spec 4708 1 4709
mp 216 4710 762
mp 1503 4711 3016
intro 4712
dne 4713
intro 4714
mp 4702 4707 4715
intro 4716
mp 4705 4706 4717
intro 4718
mp 412 762 4719
intro 4720
mp 188 4692 4721
intro 4722
dne 4723
gen 4724
gen 4725
mp 414 4639 4726
intro 4727
spec 4708 17 4709
= 212 164
imp 4730 80
all 4731
imp 4732 80
imp 182 216
imp 4733 4734
spec 4009 189 4010
spec 4735 17 4736
spec 4013 1 4014
mp 93 4738 3515
mp 222 4737 4739
mp 246 762 762
intro 4741
intro 4742
mp 250 762 4743
intro 4744
dne 4745
mp 246 4740 4746
mp 267 4729 4747
refl 17
law 4749
subst 262 17 0 762 4750
mp 1551 4748 4751
intro 4752
dne 4753
intro 4754
mp 382 762 4755
spec 393 1 762
mp 251 4757 762
intro 4758
intro 4759
mp 396 4756 4760
intro 4761
intro 4762
gen 4763
gen 4764
gen 4765
gen 4766
mp 404 4728 4767
intro 4768
= 592 2696
imp 4770 80
all 4771
imp 4772 80
imp 4773 80
all 4774
imp 4775 80
= 1776 1648
imp 4777 80
all 4778
imp 4779 80
imp 4780 80
all 4781
imp 4782 80
spec 4781 1 762
= 361 359
spec 4771 5 762
+ 123 1337
= 1 4787
refl 359
law 4789
subst 4788 359 361 762 4790
mp 4785 4786 4791
intro 4792
mp 4773 4784 4793
intro 4794
mp 4783 762 4795
intro 4796
gen 4797
mp 364 762 4798
intro 4799
dne 4800
mp 4776 762 4801
intro 4802
gen 4803
mp 367 762 4804
intro 4805
dne 4806
intro 4807
gen 4808
gen 4809
gen 4810
mp 381 4769 4811
intro 4812
+ 108 142
= 360 4814
imp 4815 80
all 4816
imp 4817 80
= 360 142
imp 4819 80
all 4820
imp 4821 80
= 514 2890
imp 4823 80
all 4824
imp 4825 80
= 514 123
imp 4827 80
all 4828
imp 4829 80
imp 4826 4830
imp 2934 4831
= 680 18
imp 4833 80
all 4834
imp 4835 80
= 680 17
imp 4837 80
all 4838
imp 4839 80
imp 4836 4840
imp 2975 4841
all 4842
spec 340 108 762
spec 4843 17 4844
spec 4832 144 4845
= 144 144
spec 4820 5 762
refl 144
law 4849
mp 4847 4848 4850
intro 4851
mp 4822 4846 4852
= 268 342
spec 4816 1 762
= 358 1
= 1 4814
refl 342
law 4858
subst 4857 342 343 762 4859
+ 0 358
= 1 4861
= 4861 1
+ 0 3213
spec 3 3213 762
= 4861 2
* 1 123
= 360 4867
spec 63 108 762
spec 4868 1 4869
refl 343
law 4871
subst 4866 268 3213 4870 4872
subst 4863 4864 3213 4865 4873
subst 4862 343 3213 4874 4872
subst 4856 3213 343 4875 4870
subst 4856 343 342 4860 4876
mp 4854 4855 4877
intro 4878
mp 4818 4853 4879
mp 790 762 4880
intro 4881
gen 4882
mp 346 762 4883
intro 4884
dne 4885
mp 323 762 4886
intro 4887
gen 4888
mp 349 762 4889
intro 4890
dne 4891
intro 4892
gen 4893
gen 4894
mp 357 4813 4895
intro 4896
= 268 2725
imp 4898 80
all 4899
imp 4900 80
= 360 17
imp 4902 80
all 4903
imp 4904 80
= 360 18
imp 4906 80
all 4907
imp 4908 80
imp 4909 1189
imp 4905 4910
= 514 17
imp 4912 80
all 4913
imp 4914 80
= 514 18
imp 4916 80
all 4917
imp 4918 80
imp 4919 2934
imp 4915 4920
all 4921
spec 335 17 762
spec 4922 1 4923
spec 4911 5 4924
mp 331 4925 762
spec 2677 1 3775
subst 1189 8 13 4927 762
mp 4901 4926 4928
intro 4929
intro 4930
gen 4931
gen 4932
gen 4933
mp 341 4897 4934
intro 4935
= 360 545
imp 4937 80
all 4938
= 514 108
imp 4940 80
all 4941
imp 4942 80
+ 3110 1
= 4944 123
imp 4945 80
all 4946
imp 4947 80
spec 83 123 762
subst 2975 0 17 4751 4949
intro 4950
= 109 0
imp 4952 80
all 4953
imp 4954 80
spec 318 17 762
+ 0 123
= 2833 4957
imp 4958 80
all 4959
imp 4960 80
+ 0 5
= 3320 4962
imp 4963 80
all 4964
imp 4965 80
= 124 0
imp 4967 80
all 4968
imp 4969 80
imp 4966 4970
+ 2903 1
= 4972 18
imp 4973 80
all 4974
imp 4975 80
imp 4976 3500
all 4977
spec 162 17 762
spec 4978 0 4979
spec 4971 108 4980
= 4944 4957
imp 4982 80
all 4983
imp 4984 80
= 2833 3110
imp 4986 80
all 4987
imp 4988 80
+ 420 123
= 2847 4990
imp 4991 80
all 4992
imp 4993 80
+ 4990 1
= 4995 5
imp 4996 80
all 4997
imp 4998 80
imp 4999 2859
imp 4994 5000
+ 0 108
spec 2874 545 2875
spec 5001 5002 5003
= 513 545
= 2832 1
imp 5006 2859
spec 106 513 762
spec 5007 545 5008
= 1 3110
spec 2572 17 2573
refl 545
law 5012
subst 5010 545 513 5011 5013
mp 5005 5009 5014
mp 4989 5004 5015
= 124 4957
imp 5017 80
all 5018
imp 5019 80
= 4995 420
imp 5021 80
all 5022
imp 5023 80
imp 2889 4999
imp 5024 5025
+ 677 420
+ 5027 1
= 5028 17
imp 5029 80
all 5030
imp 5031 80
= 5028 5
imp 5033 80
all 5034
imp 5035 80
imp 104 5036
imp 5032 5037
all 5038
spec 121 545 762
spec 5039 108 5040
spec 5026 5002 5041
mp 4948 5042 762
= 108 5002
imp 1348 2889
spec 106 108 762
spec 5045 5002 5046
= 1 4957
spec 3 108 762
refl 5002
law 5050
subst 5048 5002 108 5049 5051
mp 5044 5047 5052
mp 5020 5043 5053
mp 4985 5016 5054
mp 4961 4981 5055
mp 4955 4956 5056
mp 261 4951 5057
intro 5058
= 1343 123
imp 5060 80
all 5061
imp 5062 80
= 4944 511
imp 5064 80
all 5065
imp 5066 80
= 4995 3271
imp 5068 80
all 5069
imp 5070 80
+ 3271 1
= 5072 5
imp 5073 80
all 5074
imp 5075 80
imp 5076 4999
imp 5071 5077
spec 5039 360 5040
spec 5078 108 5079
= 545 360
= 3110 1
imp 5082 4999
spec 106 545 762
spec 5083 360 5084
= 1 511
refl 360
law 5087
subst 5086 360 545 762 5088
mp 5081 5085 5089
mp 5067 5080 5090
= 3605 123
imp 5092 80
all 5093
imp 5094 80
= 1343 1337
imp 5096 80
all 5097
imp 5098 80
= 5072 1360
imp 5100 80
all 5101
imp 5102 80
+ 1360 1
= 5104 5
imp 5105 80
all 5106
imp 5107 80
imp 5108 5076
imp 5103 5109
+ 2179 1
= 5111 17
imp 5112 80
all 5113
imp 5114 80
= 5111 5
imp 5116 80
all 5117
imp 5118 80
imp 104 5119
imp 5115 5120
all 5121
spec 121 360 762
spec 5122 358 5123
spec 5110 108 5124
= 2233 677
imp 5126 80
all 5127
imp 5128 80
= 5072 678
imp 5130 80
all 5131
imp 5132 80
imp 104 5133
imp 5129 5134
= 2481 1030
imp 5136 80
all 5137
imp 5138 80
+ 2187 1
= 5140 1089
imp 5141 80
all 5142
imp 5143 80
imp 104 5144
imp 5139 5145
all 5146
= 2536 108
imp 5148 80
all 5149
imp 5150 80
+ 2184 1
= 5152 144
imp 5153 80
all 5154
imp 5155 80
imp 104 5156
imp 5151 5157
all 5158
all 5159
spec 153 123 762
spec 5160 123 5161
spec 5147 1 5162
spec 5135 5 5163
spec 88 123 762
mp 2900 5164 5165
mp 200 5166 4627
mp 5099 5125 5167
= 358 108
= 1337 1
imp 5170 5108
spec 106 358 762
spec 5171 108 5172
mp 5169 5173 762
mp 5095 5168 5174
mp 5063 5091 5175
mp 4948 5059 5176
mp 4943 762 5177
intro 5178
= 680 123
imp 5180 80
all 5181
imp 5182 80
spec 5181 1 762
= 2696 3110
+ 1 678
= 5186 2571
= 678 123
imp 5187 5188
+ 1 2187
= 5190 13
= 2187 5
imp 5191 5192
all 5193
spec 46 514 762
spec 5194 108 5195
spec 5189 123 5196
= 679 1
+ 1337 514
+ 1360 678
= 5200 1
* 420 25
* 677 131
= 5203 1
= 5203 680
refl 5202
law 5206
subst 5205 25 5 762 5207
subst 5204 511 3110 762 5208
= 1 5203
* 677 109
+ 1360 680
= 5211 5212
* 1030 8
+ 1089 1091
= 5214 5215
all 5216
spec 71 420 762
spec 5217 17 5218
spec 5213 1 5219
subst 5210 5202 5199 5220 5207
subst 5201 5202 3110 5209 5221
= 679 5186
= 1 1360
refl 1337
law 5225
subst 5224 1337 123 762 5226
refl 2696
law 5228
subst 5223 123 1337 5227 5229
subst 5198 5199 3110 5222 5230
mp 5185 5197 5231
mp 4940 5184 5232
intro 5233
mp 5183 762 5234
intro 5235
gen 5236
mp 103 762 5237
intro 5238
dne 5239
mp 4943 762 5240
intro 5241
mp 196 5179 5242
intro 5243
dne 5244
mp 4943 762 5245
intro 5246
gen 5247
mp 4939 762 5248
intro 5249
dne 5250
mp 4905 762 5251
intro 5252
gen 5253
mp 322 762 5254
intro 5255
dne 5256
intro 5257
intro 5258
gen 5259
gen 5260
gen 5261
mp 336 4936 5262
intro 5263
spec 210 1 762
spec 209 0 5265
mp 317 5266 762
mp 93 5267 3515
intro 5268
gen 5269
mp 319 5264 5270
intro 5271
imp 280 80
all 5273
imp 5274 80
imp 3701 80
all 5276
imp 5277 80
spec 5276 1 762
imp 392 3701
imp 460 3727
all 5281
imp 3822 3754
all 5283
all 5284
spec 284 108 762
spec 5285 17 5286
spec 5282 5 5287
spec 5280 1 5288
mp 251 5289 762
mp 280 5279 5290
intro 5291
mp 5278 762 5292
intro 5293
gen 5294
mp 253 762 5295
intro 5296
dne 5297
mp 5275 762 5298
intro 5299
gen 5300
mp 256 4653 5301
intro 5302
dne 5303
mp 311 762 5304
intro 5305
= 5 5
imp 187 5307
+ 56 17
= 5309 17
imp 5310 80
all 5311
imp 5312 80
imp 5313 80
imp 182 5314
imp 5315 80
imp 216 5316
imp 5317 80
imp 5308 5318
imp 5319 80
spec 309 5 762
intro 2040
mp 5308 762 5322
mp 5317 5323 4715
intro 5324
mp 5320 5321 5325
intro 5326
mp 311 762 5327
intro 5328
mp 188 5306 5329
intro 5330
dne 5331
gen 5332
gen 5333
mp 313 5272 5334
intro 5335
mp 263 762 4755
mp 246 762 4746
spec 271 5 762
mp 250 762 3837
intro 5340
dne 5341
mp 248 5339 5342
intro 5343
mp 273 5338 5344
intro 5345
intro 5346
mp 277 5337 5347
intro 5348
intro 5349
gen 5350
gen 5351
gen 5352
gen 5353
mp 285 5336 5354
intro 5355
spec 217 1 762
mp 216 5357 762
imp 3633 80
all 5359
imp 5360 80
imp 3646 80
all 5362
imp 5363 80
subst 287 5 189 762 2040
= 7 164
imp 5366 80
all 5367
imp 5368 80
+ 4084 5
= 5370 123
imp 5371 80
all 5372
imp 5373 80
imp 5374 80
imp 5369 5375
imp 5376 80
imp 5377 80
all 5378
spec 241 1 762
spec 240 17 5380
= 7 418
imp 5382 80
all 5383
imp 5384 80
+ 4095 1
= 5386 420
imp 5387 80
imp 5385 5388
imp 5389 80
imp 5390 80
all 5391
imp 5392 80
imp 5393 80
all 5394
imp 5395 80
= 7 421
imp 5397 80
all 5398
imp 5399 80
+ 426 1
= 5401 677
imp 5402 80
imp 5400 5403
imp 5404 80
imp 5405 80
all 5406
imp 5407 80
imp 5408 80
all 5409
imp 5410 80
spec 5409 1 762
= 165 224
imp 5413 80
all 5414
imp 5415 80
imp 5416 5372
imp 5417 80
spec 5391 5 762
mp 5416 762 762
mp 5371 5420 762
intro 5421
mp 5418 5419 5422
intro 5423
mp 5393 5412 5424
intro 5425
mp 5411 762 5426
intro 5427
gen 5428
mp 5373 762 5429
intro 5430
dne 5431
intro 5432
mp 5374 762 762
intro 5434
intro 5435
mp 5376 762 5436
intro 5437
dne 5438
mp 5374 5433 5439
intro 5440
mp 5369 762 762
intro 5442
intro 5443
mp 5376 762 5444
intro 5445
dne 5446
mp 5369 5441 5447
intro 5448
mp 5377 5449 762
mp 5396 762 5450
intro 5451
gen 5452
mp 5379 5381 5453
intro 5454
dne 5455
subst 5364 189 5 5365 5456
mp 5361 762 5457
intro 5458
gen 5459
mp 192 5358 5460
intro 5461
dne 5462
intro 5463
gen 5464
gen 5465
mp 260 5356 5466
intro 5467
= 230 164
imp 5469 80
all 5470
imp 5471 80
imp 5472 80
imp 228 5473
imp 5474 80
imp 5475 80
all 5476
imp 5477 80
imp 240 5478
all 5479
= 5370 0
imp 5481 80
all 5482
imp 5483 80
imp 5484 80
imp 5369 5485
imp 5486 80
imp 5487 80
all 5488
imp 5489 80
ind 240
+ 55 0
= 5492 0
imp 5493 80
all 5494
imp 5495 80
imp 5496 80
imp 222 5497
imp 5498 80
spec 5488 0 762
spec 222 1 762
mp 222 762 5501
* 189 0
+ 5503 0
= 5504 0
spec 5494 0 762
* 6 0
+ 5507 0
= 5508 1
mul0 189
law 5510
add0 5503
law 5512
subst 5509 5503 0 5511 5513
mp 5505 5506 5514
intro 5515
mp 5496 5502 5516
intro 5517
mp 5499 5500 5518
intro 5519
mp 5490 5491 5520
+ 429 5
= 5522 224
imp 5523 80
all 5524
imp 5525 80
imp 5526 80
imp 5385 5527
imp 5528 80
imp 5529 80
all 5530
imp 5531 80
mp 234 762 762
intro 5533
intro 5534
mp 236 762 5535
intro 5536
dne 5537
* 421 1
+ 5539 5
= 5540 418
imp 5541 80
all 5542
imp 5543 80
imp 5544 80
imp 5400 5545
imp 5546 80
imp 5547 80
all 5548
imp 5549 80
= 6 224
imp 5551 80
s 164
+ 5553 1
= 5554 418
imp 5555 80
all 5556
imp 5557 80
+ 429 164
= 5559 224
imp 5560 80
all 5561
imp 5562 80
imp 5563 80
imp 5558 5564
imp 5565 80
spec 5548 6 762
= 165 418
imp 5568 80
all 5569
imp 5570 80
= 164 1
imp 5572 80
s 224
+ 5574 1
= 5575 5
imp 5576 80
all 5577
imp 5578 80
imp 5573 5579
imp 2659 5580
spec 206 6 762
spec 5581 224 5582
mp 5571 5583 762
mp 5552 5584 762
mp 5558 762 5585
+ 229 6
= 5587 164
spec 5561 1 762
+ 426 164
= 5590 1
s 230
+ 426 17
s 5593
= 5594 189
refl 5592
law 5596
subst 5595 230 17 762 5597
addS 229 5
law 5599
subst 5591 5592 164 5598 5600
mp 5588 5589 5601
intro 5602
mp 5563 5586 5603
intro 5604
mp 5566 5567 5605
intro 5606
mp 5550 762 5607
intro 5608
+ 429 0
= 5610 224
imp 5611 80
all 5612
imp 5613 80
imp 5614 80
imp 4004 5615
imp 5616 80
spec 5548 0 762
spec 222 108 762
mp 4004 762 5619
* 224 189
+ 5621 0
= 5622 164
spec 5612 189 762
+ 4511 0
= 5625 1
+ 229 224
= 4354 1
+ 61 1
+ 61 164
= 5629 5630
= 1 418
= 1 164
refl 6
law 5634
subst 5633 6 224 762 5635
refl 224
law 5637
subst 5632 224 6 5636 5638
+ 55 6
refl 5640
law 5641
subst 5631 6 224 5639 5642
subst 5628 5587 164 5601 5643
mulS 224 1
law 5645
add0 5621
law 5647
subst 5626 5621 5627 5646 5648
subst 5626 5627 164 5644 5649
mp 5623 5624 5650
intro 5651
mp 5614 5620 5652
intro 5653
mp 5617 5618 5654
intro 5655
mp 5550 762 5656
intro 5657
mp 5552 5609 5658
intro 5659
dne 5660
mp 5550 762 5661
intro 5662
gen 5663
mp 233 5538 5664
intro 5665
dne 5666
intro 5667
mp 228 762 762
intro 5669
intro 5670
mp 236 762 5671
intro 5672
dne 5673
mp 228 5668 5674
mp 5532 762 5675
intro 5676
gen 5677
mp 239 762 5678
intro 5679
dne 5680
intro 5681
gen 5682
mp 5480 5521 5683
gen 5684
mp 242 5468 5685
intro 5686
gen 4739
mp 223 5687 5688
intro 5689
spec 194 1 762
mp 188 5691 4713
intro 5692
gen 5693
mp 218 5690 5694
intro 5695
spec 2672 1 2673
spec 2731 5 5697
imp 463 2659
imp 117 5699
spec 206 5 762
spec 5700 1 5701
mp 104 5702 762
mp 183 5703 762
mp 182 5698 5704
mp 200 5705 762
mp 2756 2757 5706
intro 5707
dne 5708
intro 5709
intro 5710
gen 5711
gen 5712
mp 211 5696 5713
intro 5714
mp 188 5691 762
= 419 108
imp 5717 80
all 5718
imp 5719 80
spec 5718 1 762
+ 418 5
= 5722 1
= 1 129
refl 131
law 5725
subst 5724 131 17 762 5726
subst 262 17 131 5727 4750
= 5722 124
+ 51 2278
+ 108 189
+ 123 6
= 1 5732
= 5732 1
+ 108 212
+ 51 5
+ 123 5736
= 5737 1
+ 51 109
+ 51 2890
= 5740 212
spec 2572 1 2573
refl 5739
law 5743
subst 5741 109 2278 5742 5744
+ 123 212
+ 51 124
= 5746 5747
+ 420 8
+ 5 2221
= 5749 5750
all 5751
spec 34 108 762
spec 5752 51 5753
spec 5748 1 5754
subst 5738 5739 5730 5745 5755
= 5732 124
= 6 1
+ 1 51
spec 15 1 762
spec 14 51 5760
+ 5 51
= 1 5762
= 5762 1
s 1287
s 3119
= 5766 189
add0 1
law 5768
refl 5765
law 5770
subst 5767 1287 1 5769 5771
addS 1 0
law 5773
subst 5764 5765 189 5772 5774
refl 5759
law 5776
subst 5763 5759 189 5775 5777
subst 5758 5759 212 5761 5778
refl 5731
law 5780
subst 5757 189 212 5779 5781
subst 5734 5735 5730 5756 5782
subst 5733 5731 5730 5783 5781
+ 51 108
+ 5785 1
+ 51 123
+ 5787 5
= 5788 1
+ 5787 1
= 5790 5747
+ 5736 1
+ 51 8
= 5792 5793
all 5794
spec 23 51 762
spec 5795 108 5796
spec 5791 1 5797
subst 5789 5739 5730 5745 5798
= 5722 13
= 418 1
+ 108 51
spec 2572 51 2573
+ 123 51
= 1 5804
= 5804 1
s 2071
s 3154
= 5808 189
refl 5807
law 5810
subst 5809 2071 108 2073 5811
addS 108 0
law 5813
subst 5806 5807 224 5812 5814
refl 5802
law 5816
subst 5805 5802 224 5815 5817
subst 5801 5802 5785 5803 5818
refl 441
law 5820
subst 5800 224 5785 5819 5821
subst 5723 5786 5730 5799 5822
subst 5723 5730 5731 5784 5823
subst 5729 189 5 5365 5824
subst 5723 131 17 5728 5825
mp 2726 5721 5826
intro 5827
mp 5720 762 5828
intro 5829
gen 5830
mp 192 5716 5831
intro 5832
dne 5833
mp 2729 762 5834
intro 5835
= 108 109
subst 5837 0 1 3016 3022
subst 3008 25 5 762 5838
mp 37 762 5839
intro 5840
dne 5841
mp 2729 762 5842
intro 5843
mp 188 5836 5844
intro 5845
dne 5846
mp 2729 762 5847
intro 5848
gen 5849
mp 103 762 5850
intro 5851
dne 5852
intro 5853
intro 5854
gen 5855
gen 5856
mp 207 5715 5857
intro 5858
imp 182 80
= 8 164
imp 5861 80
all 5862
imp 5863 80
imp 5860 5864
all 5865
imp 202 5866
all 5867
imp 93 80
imp 5869 317
all 5870
ind 202
mp 93 762 3515
intro 5873
dne 5874
intro 5875
gen 5876
mp 5871 5872 5877
= 25 224
imp 5879 80
all 5880
imp 5881 80
= 8 418
imp 5883 80
all 5884
imp 5885 80
spec 171 1 762
spec 170 17 5887
imp 2655 80
imp 5889 4073
spec 5890 1 762
imp 2655 4032
spec 171 17 762
spec 5892 1 5893
mp 117 5894 762
subst 2669 189 5 5365 5895
mp 2729 762 5896
intro 5897
mp 2792 5891 5898
mp 2624 5888 5899
subst 5886 189 5 5365 5900
mp 5882 762 5901
intro 5902
gen 5903
mp 192 5716 5904
intro 5905
dne 5906
mp 5864 762 5907
intro 5908
= 8 224
imp 5910 80
all 5911
imp 5912 80
spec 93 6 762
subst 5913 0 1 3016 5914
mp 5864 762 5915
intro 5916
mp 188 5909 5917
intro 5918
dne 5919
intro 5920
gen 5921
intro 5922
gen 5923
mp 5868 5878 5924
mp 203 5859 5925
intro 5926
= 189 0
imp 5928 80
= 6 189
imp 5930 80
all 5931
imp 5932 80
imp 5929 5933
imp 194 5934
all 5935
imp 1218 80
= 0 189
imp 5938 80
all 5939
imp 5940 80
imp 5937 5941
ind 194
mp 1218 762 1273
intro 5944
dne 5945
intro 5946
mp 5942 5943 5947
= 189 189
spec 5931 1 762
refl 189
law 5951
mp 5949 5950 5952
intro 5953
intro 5954
intro 5955
gen 5956
mp 5936 5948 5957
mp 195 5927 5958
intro 5959
mp 182 5698 762
spec 106 1 762
spec 105 5 5962
mp 747 5963 2041
mp 200 5961 5964
mp 2756 2757 5965
intro 5966
intro 5967
gen 5968
gen 5969
mp 186 5960 5970
intro 5971
nz 1
law 5973
+ 5 189
= 5975 3119
+ 1 6
= 5977 1287
= 6 0
imp 5978 5979
+ 1 164
= 5981 13
= 164 5
imp 5982 5983
all 5984
spec 46 189 762
spec 5985 0 5986
spec 5980 5 5987
+ 17 6
= 5989 1
+ 164 5
= 5991 1
subst 5992 5 3119 3125 762
+ 51 13
= 1 5991
+ 51 17
+ 5996 5
= 5997 1
+ 51 18
= 5999 212
refl 5793
law 6001
subst 6000 8 13 4927 6002
+ 5996 1
+ 51 25
= 6004 6005
spec 5795 5 5796
spec 6006 1 6007
subst 5998 5793 5994 6003 6008
= 5991 13
spec 2677 51 3775
+ 17 51
= 1 6012
= 6012 1
s 2060
= 6015 189
refl 5766
law 6017
subst 6016 3119 5 3122 6018
addS 5 0
law 6020
subst 6014 5766 6 6019 6021
refl 5762
law 6023
subst 6013 5762 6 6022 6024
subst 5572 5762 5736 6011 6025
refl 7
law 6027
subst 6010 6 5736 6026 6028
subst 5992 5792 5994 6009 6029
subst 5995 7 5994 6030 6028
+ 5 212
+ 17 5736
= 6033 1
+ 17 212
= 6035 6005
+ 108 8
+ 5 109
= 6037 6038
all 6039
spec 34 5 762
spec 6040 51 6041
spec 6036 1 6042
subst 6034 5793 5994 6003 6043
= 5989 25
refl 5975
law 6046
subst 6045 189 212 5779 6047
subst 5990 6032 5994 6044 6048
subst 5990 5994 7 6031 6049
subst 5990 7 3119 5993 6050
mp 5976 5988 6051
mp 5928 5974 6052
mp 80 762 6053
intro 6054
gen 6055
mp 175 762 6056
intro 6057
dne 6058
intro 6059
gen 6060
mp 178 5972 6061
intro 6062
spec 4062 1 762
+ 224 5
= 6065 189
subst 287 5 25 2994 2040
= 6065 1
+ 51 42
s 25
s 131
= 1 6071
= 6071 1
+ 42 51
+ 572 51
= 6075 1
+ 1 5996
= 6032 5793
spec 34 1 762
spec 33 51 6079
spec 6078 17 6080
+ 1 6012
+ 5 5802
= 6083 8
spec 2279 51 2280
refl 6082
law 6086
subst 6084 6012 5996 6085 6087
= 2758 6038
spec 23 1 762
spec 22 17 6090
spec 6089 51 6091
subst 6076 6082 6077 6088 6092
subst 6076 6077 6069 6081 6093
s 42
= 1 6075
+ 42 0
s 6097
+ 572 0
s 6099
= 6100 189
add0 42
law 6102
refl 6098
law 6104
subst 6101 6097 42 6103 6105
addS 42 0
law 6107
subst 6076 6098 6095 6106 6108
refl 6074
law 6110
subst 6096 6074 6095 6109 6111
= 6071 189
refl 6070
law 6114
subst 6113 25 42 2281 6115
subst 6073 6095 6074 6112 6116
subst 6073 6074 6069 6094 6117
subst 6072 6070 6069 6118 6115
+ 5785 5
= 6120 1
+ 51 131
= 6122 212
refl 6005
law 6124
subst 6123 25 42 2281 6125
= 5786 5739
spec 5795 17 5796
spec 6127 1 6128
subst 6121 6005 6069 6126 6129
= 6065 13
= 224 1
= 1 5802
= 5802 1
= 5807 189
refl 6015
law 6136
subst 6135 2060 17 2062 6137
addS 17 0
law 6139
subst 6134 6015 164 6138 6140
refl 6012
law 6142
subst 6133 6012 164 6141 6143
subst 6132 6012 5996 6085 6144
refl 165
law 6146
subst 6131 164 5996 6145 6147
subst 6068 6004 6069 6130 6148
subst 6068 6069 6070 6119 6149
subst 6066 25 5 6067 6150
mp 166 6064 6151
intro 6152
mp 4064 762 6153
intro 6154
gen 6155
mp 103 762 6156
intro 6157
dne 6158
intro 6159
gen 6160
gen 6161
mp 172 6063 6162
intro 6163
spec 126 1 762
+ 109 5
= 6166 18
= 3320 109
= 2890 108
imp 6168 6169
= 2902 8
= 2901 5
imp 6171 6172
all 6173
spec 40 109 762
spec 6174 17 6175
spec 6170 5 6176
+ 2890 17
= 6178 1
+ 1 572
+ 129 5
= 1 6181
= 6181 1
+ 510 5
= 6184 1
+ 5 2278
spec 6040 1 6041
spec 32 108 6187
+ 17 2890
= 6189 25
refl 6038
law 6191
subst 6190 109 2278 5742 6192
+ 17 124
= 2767 6194
= 155 6037
all 6196
spec 23 5 762
spec 6197 108 6198
spec 6195 1 6199
subst 6185 6038 6186 6193 6200
subst 6185 6186 6180 6188 6201
= 6181 13
refl 155
law 6204
subst 6203 131 572 2574 6205
subst 6183 2758 6180 6202 6206
subst 6182 155 6180 6207 6205
+ 2278 5
+ 2629 17
= 6210 1
+ 1 131
+ 5 129
= 6213 8
refl 6212
law 6215
subst 6214 131 572 2574 6216
+ 2629 1
= 6218 3303
spec 22 108 6090
spec 6219 5 6220
subst 6211 6212 6180 6217 6221
= 6178 42
refl 6166
law 6224
subst 6223 109 2278 5742 6225
subst 6179 6209 6180 6222 6226
subst 6179 6180 155 6208 6227
subst 6179 155 18 762 6228
mp 6167 6177 6229
mp 110 6165 6230
intro 6231
mp 128 762 6232
intro 6233
gen 6234
mp 158 762 6235
intro 6236
dne 6237
intro 6238
gen 6239
gen 6240
gen 6241
mp 163 6164 6242
intro 6243
* 420 108
+ 6245 1
= 6246 142
imp 6247 80
all 6248
imp 6249 80
* 677 123
+ 6251 1
= 6252 6245
imp 6253 80
all 6254
imp 6255 80
* 5 108
+ 6257 360
+ 6245 6258
= 6259 142
spec 6254 6258 762
* 17 123
+ 6262 61
+ 6251 6263
= 6264 3213
= 1 2915
refl 2903
law 6267
subst 6266 2903 123 762 6268
subst 1748 123 2903 6269 4192
* 2915 5
+ 6262 6271
+ 6251 6272
* 2915 1
= 6273 6274
= 1 2890
refl 109
law 6277
subst 6276 109 17 762 6278
subst 262 17 109 6279 4750
= 6273 1
* 108 420
+ 6257 6282
+ 3287 6283
+ 61 6284
* 2903 109
* 2915 2890
= 1 6287
= 6287 1
* 2636 2278
+ 17 677
* 6291 2629
= 6292 1
+ 61 6257
+ 3287 6282
+ 6294 6295
* 5 17
+ 6297 6262
* 123 677
+ 3293 6299
+ 6298 6300
= 6301 1
+ 6257 6295
+ 61 6303
+ 6262 6300
+ 6297 6305
+ 6297 1
= 6306 6307
+ 6262 3298
+ 6262 1
+ 3293 6310
= 6309 6311
+ 6282 8
+ 6282 1
+ 5 6314
= 6313 6315
all 6316
spec 34 6257 762
spec 6317 3287 6318
spec 6312 6282 6319
refl 6304
law 6321
subst 6308 6303 6284 6320 6322
+ 6298 1
+ 6297 6310
= 6324 6325
* 17 108
+ 6327 5
+ 6328 1
+ 6327 8
= 6329 6330
all 6331
spec 23 61 762
spec 6332 6257 6333
spec 6326 6295 6334
subst 6302 6304 6285 6323 6335
* 5 2278
* 420 2278
+ 6337 6338
* 17 2629
* 677 2629
+ 6340 6341
= 6342 1
+ 6294 6338
+ 6298 6341
= 6345 6324
= 6341 1
+ 514 6245
+ 678 6251
= 6349 1
+ 3287 6245
+ 3293 6251
= 6352 3298
spec 3330 108 3331
refl 6351
law 6355
subst 6353 6245 6282 6354 6356
+ 1 6251
= 6349 6358
refl 6348
law 6360
subst 6359 514 3287 3332 6361
subst 6350 6351 6295 6357 6362
* 677 8
+ 678 680
= 6364 6365
spec 5217 1 5218
spec 6366 108 6367
subst 6347 6348 6295 6363 6368
refl 6344
law 6370
subst 6346 6338 6295 6369 6371
+ 1 6341
= 6342 6373
= 6340 1
+ 56 6257
+ 66 6262
+ 1 6262
= 6377 6378
= 67 3206
spec 63 5 762
spec 6380 1 6381
refl 6376
law 6383
subst 6379 56 61 6382 6384
* 108 8
+ 144 268
= 6386 6387
all 6388
spec 71 5 762
spec 6389 1 6390
spec 69 108 6391
subst 6375 6376 6294 6385 6392
refl 6339
law 6394
subst 6374 6337 6294 6393 6395
subst 6343 6344 6296 6372 6396
* 6291 1
+ 67 680
= 6398 6399
* 131 1
+ 268 56
= 6401 6402
all 6403
spec 77 5 762
spec 6404 420 6405
spec 6400 2278 6406
subst 6293 6339 6296 6397 6407
subst 6293 6296 6285 6336 6408
* 2636 109
* 6291 2890
= 6411 6398
refl 6410
law 6413
subst 6412 109 2278 5742 6414
* 1 2890
= 6287 6416
spec 2351 5 2352
refl 6286
law 6419
subst 6417 2903 2636 6418 6420
subst 6289 6410 6290 6415 6421
subst 6289 6290 6285 6409 6422
subst 6288 6286 6285 6423 6420
+ 3287 6257
+ 61 6425
+ 6282 6426
+ 3293 6262
+ 6297 6428
+ 6299 6429
= 6430 1
+ 6282 6425
+ 61 6432
+ 6299 6428
+ 6297 6434
= 6435 6307
= 6434 1
+ 6282 6257
+ 3287 6438
+ 6299 6262
+ 3293 6440
= 6441 3298
+ 6299 1
+ 1 6299
= 6443 6444
spec 15 6282 762
spec 6445 6257 6446
refl 6439
law 6448
subst 6442 6438 6283 6447 6449
+ 6299 3298
+ 3293 6443
= 6451 6452
* 420 1030
+ 6454 8
+ 6454 1
+ 5 6456
= 6455 6457
all 6458
spec 34 6282 762
spec 6459 3287 6460
spec 6453 6257 6461
subst 6437 6439 6284 6450 6462
refl 6433
law 6464
subst 6436 6432 6284 6463 6465
+ 6299 6307
+ 6297 6443
= 6467 6468
spec 6459 61 6460
spec 6469 6425 6470
subst 6431 6433 6285 6466 6471
* 2903 1
+ 6257 6473
+ 6282 6474
+ 6299 6272
= 6476 6443
= 6272 1
+ 61 3287
+ 6257 6479
+ 6297 3293
+ 6262 6481
= 6482 1
+ 6257 3287
+ 61 6484
+ 6262 3293
+ 6297 6486
= 6487 6307
= 6310 6378
spec 15 6257 762
spec 6489 3287 6490
refl 6485
law 6492
subst 6488 6484 6425 6491 6493
+ 6262 6307
= 6495 6325
spec 6317 61 6318
spec 6496 3287 6497
subst 6483 6485 6426 6494 6498
= 6272 6310
= 6271 1
* 2636 1
* 6291 5
= 6503 1
+ 56 514
+ 66 678
= 6506 1
+ 61 514
+ 6297 678
= 6509 6307
refl 6508
law 6511
subst 6510 514 3287 3332 6512
= 6506 5186
refl 6505
law 6515
subst 6514 56 61 6382 6516
subst 6507 6508 6479 6513 6517
spec 6400 1 6406
subst 6504 6505 6479 6518 6519
= 6271 61
refl 6473
law 6522
subst 6521 2903 2636 6418 6523
subst 6501 6502 6479 6520 6524
refl 6474
law 6526
subst 6500 6473 6479 6525 6527
subst 6478 6480 6426 6499 6528
refl 6475
law 6530
subst 6477 6474 6426 6529 6531
+ 1 6272
= 6273 6533
+ 6245 6474
refl 6535
law 6536
subst 6534 6245 6282 6354 6537
subst 6281 6475 6427 6532 6538
subst 6281 6427 6285 6472 6539
subst 6281 6285 6286 6424 6540
subst 6275 109 17 6280 6541
subst 6265 2903 123 6270 6542
mp 6260 6261 6543
intro 6544
mp 6256 762 6545
intro 6546
gen 6547
mp 112 762 6548
intro 6549
dne 6550
mp 6250 762 6551
intro 6552
gen 6553
mp 127 762 6554
intro 6555
dne 6556
intro 6557
intro 6558
gen 6559
gen 6560
gen 6561
gen 6562
mp 154 6244 6563
intro 6564
+ 420 108
+ 6566 1
= 6567 129
imp 6568 80
all 6569
imp 6570 80
+ 677 123
+ 6572 1
= 6573 6566
imp 6574 80
all 6575
imp 6576 80
+ 6566 8
= 6578 129
spec 6575 8 762
+ 6572 18
= 6581 2278
= 6581 2916
= 6581 1
+ 5 3251
+ 1 6585
+ 2903 109
+ 2915 2890
= 1 6588
= 6588 1
+ 2636 2278
+ 6291 2629
= 6592 1
+ 1 3251
+ 5 6594
spec 32 3251 6187
+ 420 2278
+ 5 6597
+ 677 2629
+ 17 6599
= 6600 25
= 6599 1
+ 1 6566
+ 5 6572
= 6604 8
spec 2351 108 2352
refl 6603
law 6607
subst 6605 6566 3251 6606 6608
+ 1030 8
+ 5 2481
= 6610 6611
all 6612
spec 34 420 762
spec 6613 1 6614
spec 2235 108 6615
subst 6602 6603 6594 6609 6616
refl 6598
law 6618
subst 6601 6597 6594 6617 6619
+ 6291 1
+ 17 2233
= 6621 6622
spec 6197 420 6198
spec 6623 2278 6624
subst 6593 6598 6595 6620 6625
subst 6593 6595 6586 6596 6626
+ 2636 109
+ 6291 2890
= 6629 6621
refl 6628
law 6631
subst 6630 109 2278 5742 6632
+ 1 2890
= 6588 6634
refl 6587
law 6636
subst 6635 2903 2636 6418 6637
subst 6590 6628 6591 6633 6638
subst 6590 6591 6586 6627 6639
subst 6589 6587 6586 6640 6637
+ 3251 13
+ 3261 2725
= 6643 1
+ 1 2636
+ 108 6645
+ 5 6291
+ 123 6647
= 6648 1
+ 108 2636
+ 1 6650
+ 123 6291
+ 5 6652
= 6653 8
+ 123 25
= 6655 6194
spec 5752 5 5753
spec 6656 420 6657
refl 6651
law 6659
subst 6654 6650 6585 6658 6660
spec 5752 1 5753
spec 3304 2636 6662
subst 6649 6651 6586 6661 6663
+ 420 13
+ 108 6665
+ 677 2725
+ 123 6667
= 6668 124
= 6667 1
+ 1 2903
+ 5 2915
= 6672 8
refl 6671
law 6674
subst 6673 2903 2636 6418 6675
spec 2235 5 6615
subst 6670 6671 6645 6676 6677
refl 6666
law 6679
subst 6669 6665 6645 6678 6680
+ 3261 1
+ 123 2233
= 6682 6683
= 4972 5749
all 6685
spec 23 108 762
spec 6686 420 6687
spec 6684 13 6688
subst 6644 6666 6646 6681 6689
subst 6644 6646 6586 6664 6690
+ 3251 8
+ 3261 18
= 6693 6682
refl 6692
law 6695
subst 6694 8 13 4927 6696
+ 1 18
= 6581 6698
refl 6578
law 6700
subst 6699 6566 3251 6606 6701
subst 6584 6692 6642 6697 6702
subst 6584 6642 6586 6691 6703
subst 6584 6586 6587 6641 6704
subst 6583 109 17 6280 6705
subst 6582 2903 123 6270 6706
mp 6579 6580 6707
intro 6708
mp 6577 762 6709
intro 6710
gen 6711
mp 112 762 6712
intro 6713
dne 6714
mp 6571 762 6715
intro 6716
gen 6717
mp 127 762 6718
intro 6719
dne 6720
intro 6721
intro 6722
gen 6723
gen 6724
gen 6725
gen 6726
mp 141 6565 6727
intro 6728
= 3302 17
spec 3602 8 762
+ 420 18
= 6732 1
= 6732 13
= 1 2901
refl 2890
law 6736
subst 6735 2890 108 762 6737
refl 108
law 6739
subst 893 108 2890 6738 6740
+ 1 2629
+ 2901 5
= 1 6743
= 6743 1
+ 2779 5
= 6746 1
+ 5 2571
spec 32 123 6187
+ 17 2903
= 6750 25
spec 2223 1 2224
refl 3303
law 6753
subst 6751 124 2571 6752 6754
+ 17 2221
= 2780 6756
spec 6197 123 6198
spec 6757 1 6758
subst 6747 3303 6748 6755 6759
subst 6747 6748 6742 6749 6760
= 6743 13
spec 2223 5 2224
refl 3320
law 6764
subst 6762 2890 2629 6763 6765
subst 6745 6218 6742 6761 6766
subst 6744 3320 6742 6767 6765
+ 123 13
+ 420 2725
= 6770 1
+ 5 2901
= 6772 8
refl 6634
law 6774
subst 6773 2890 2629 6763 6775
spec 2236 1 2237
spec 5751 5 6777
subst 6771 6634 6742 6776 6778
= 6732 2221
refl 3302
law 6781
subst 6780 8 13 4927 6782
subst 6733 6769 6742 6779 6783
subst 6733 6742 3320 6768 6784
subst 6734 2890 108 6741 6785
subst 6733 109 17 6280 6786
mp 6730 6731 6787
intro 6788
mp 3604 762 6789
intro 6790
gen 6791
mp 112 762 6792
intro 6793
dne 6794
mp 2822 762 6795
intro 6796
gen 6797
mp 112 762 6798
intro 6799
dne 6800
intro 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 122 6729 6806
intro 6807
= 3119 1
spec 102 0 762
= 2060 1
subst 6811 5 1 762 3122
mp 6809 6810 6812
intro 6813
intro 6814
gen 6815
gen 6816
mp 107 6808 6817
intro 6818
= 5759 189
spec 96 51 762
= 1 6
subst 6822 189 212 5779 5952
subst 5764 212 189 6823 5761
mp 6820 6821 6824
intro 6825
gen 6826
mp 99 6819 6827
intro 6828
spec 91 1 762
mp 3 6830 3845
intro 6831
gen 6832
mp 94 6829 6833
intro 6834
= 1287 1
spec 86 0 762
mp 6836 6837 5769
intro 6838
gen 6839
mp 89 6835 6840
intro 6841
* 1 0
= 6843 0
spec 81 0 762
mul0 1
law 6846
mp 6844 6845 6847
intro 6848
gen 6849
mp 84 6842 6850
intro 6851
* 545 5
= 6853 1
* 1 18
* 5 545
= 6856 1
+ 3206 61
+ 6257 6297
= 6859 1
+ 67 61
+ 144 6297
= 6862 3478
spec 63 1 762
spec 62 5 6864
refl 6861
law 6866
subst 6863 61 56 6865 6867
+ 1 6297
= 6859 6869
spec 62 17 6864
refl 6858
law 6872
subst 6870 3206 67 6871 6873
subst 6860 6861 74 6868 6874
* 5 109
+ 6257 56
= 6876 6877
spec 71 1 762
spec 70 17 6879
spec 6878 5 6880
subst 6857 6858 74 6875 6881
* 545 1
* 1 545
= 6883 6884
spec 63 18 762
spec 6885 1 6886
subst 6854 6855 74 6882 6887
gen 6888
gen 6889
gen 6890
mp 78 6852 6891
intro 6892
* 17 5975
* 17 189
+ 66 6895
= 6894 6896
imp 69 6897
all 6898
* 5 1287
+ 56 1277
= 6900 6901
ind 69
* 17 3119
= 6904 1
= 66 1
+ 56 0
+ 66 0
= 6908 247
= 1 1281
refl 1277
law 6911
subst 6910 1277 0 1290 6912
refl 6907
law 6914
subst 6909 0 1277 6913 6915
= 1 6908
add0 56
law 6918
subst 6917 6907 56 6919 6915
subst 6906 6907 6901 6916 6920
= 6904 67
refl 6900
law 6923
subst 6922 1287 1 5769 6924
subst 6905 56 6901 6921 6925
mp 6902 6903 6926
* 108 5989
= 6928 1
* 17 9
s 18
* 108 6931
= 6932 1
+ 65 17
* 108 18
+ 6935 108
= 6936 1
+ 68 17
+ 387 144
+ 6939 108
= 6940 1
+ 67 17
+ 66 6942
+ 144 108
+ 387 6944
= 6945 388
* 108 6
= 1 6947
mulS 17 1
law 6949
refl 6895
law 6951
subst 6948 6895 6942 6950 6952
refl 6943
law 6954
subst 6946 6942 6895 6953 6955
+ 6939 1
+ 387 3478
= 6957 6958
+ 3891 1
+ 446 8
= 6960 6961
all 6962
spec 23 66 762
spec 6963 67 6964
spec 6959 17 6965
subst 6941 6943 6896 6956 6966
= 6936 2278
refl 6934
law 6969
subst 6968 65 68 762 6970
subst 6937 6938 6896 6967 6971
mulS 17 8
law 6973
subst 6933 6934 6896 6972 6974
= 6928 268
addS 5 1
law 6977
refl 6894
law 6979
subst 6976 5975 9 6978 6980
subst 6929 6930 6896 6975 6981
intro 6982
gen 6983
mp 6899 6927 6984
gen 6985
gen 6986
mp 72 6893 6987
intro 6988
* 5 189
* 189 5
= 6990 6991
imp 62 6992
all 6993
= 6843 48
ind 62
= 1277 1
= 1 624
refl 48
law 6999
subst 6998 48 0 2064 7000
subst 6997 0 48 7001 6847
mp 6995 6996 7002
* 17 6
= 7004 1
+ 56 5
+ 66 17
= 7007 1
+ 61 5
* 6 17
= 1 7010
spec 59 1 762
spec 58 5 7012
refl 6991
law 7014
subst 7011 6991 7009 7013 7015
= 7007 42
refl 7006
law 7018
subst 7017 56 61 762 7019
subst 7008 7009 6991 7016 7020
mulS 5 1
law 7022
subst 7005 7006 6991 7021 7023
intro 7024
gen 7025
mp 6994 7003 7026
gen 7027
mp 64 6989 7028
intro 7029
* 6 189
+ 6990 189
= 7031 7032
imp 58 7033
all 7034
+ 6843 0
= 5503 7036
ind 58
= 5507 1
= 1 1278
add0 6843
law 7041
refl 7036
law 7043
subst 7040 7036 6843 7042 7044
= 1 1277
refl 6843
law 7047
subst 7046 6843 0 6847 7048
subst 1503 6843 7036 7045 7049
subst 7039 0 7036 7050 5511
mp 7037 7038 7051
* 164 6
= 7053 1
+ 4081 164
= 7055 1
+ 57 6
+ 66 5
+ 7058 164
= 7059 1
+ 57 5
s 7061
+ 7058 17
s 7063
= 7064 1
+ 7006 1
s 7066
+ 7007 5
s 7068
= 7069 1
+ 7006 189
+ 7007 6
= 7072 5977
= 1 7004
refl 6990
law 7075
subst 7074 6990 7006 7023 7076
refl 7071
law 7078
subst 7073 7006 6990 7077 7079
= 1 7072
addS 7006 1
law 7082
subst 7081 7071 7067 7083 7079
subst 7070 7071 7032 7080 7084
= 7064 189
+ 7058 1
+ 247 5
= 7087 7088
+ 3843 1
+ 388 5
= 7090 7091
all 7092
spec 29 56 762
spec 7093 1 7094
spec 7089 5 7095
refl 7062
law 7097
subst 7086 7061 7066 7096 7098
subst 7065 7067 7032 7085 7099
addS 57 5
law 7101
subst 7060 7062 7032 7100 7102
= 7055 5981
subst 7104 55 57 762 5642
subst 7056 7057 7032 7103 7105
mulS 6 1
law 7107
subst 7054 5640 7032 7106 7108
intro 7109
gen 7110
mp 7035 7052 7111
gen 7112
mp 60 7030 7113
intro 7114
= 3570 1
+ 6843 1
+ 1277 5
= 7118 1
= 7118 13
refl 7117
law 7121
subst 7120 6843 0 6847 7122
subst 7119 2 1 3845 7123
mulS 1 0
law 7125
subst 7116 7117 1 7124 7126
gen 7127
mp 54 7115 7128
intro 7129
* 0 189
= 7131 0
imp 49 7132
all 7133
* 0 0
= 7135 0
ind 49
mul0 0
law 7138
mp 7136 7137 7139
* 0 6
= 7141 1
+ 48 0
+ 624 0
= 7144 1
add0 48
law 7146
subst 7145 48 0 762 7147
mulS 0 1
law 7149
subst 7142 7143 0 7148 7150
intro 7151
gen 7152
mp 7134 7140 7153
mp 50 7130 7154
intro 7155
= 109 25
imp 7157 1318
= 124 8
imp 7159 1397
all 7160
spec 40 17 762
spec 7161 5 7162
spec 7158 1 7163
= 572 1
spec 14 5 5760
subst 7165 13 8 7166 762
subst 3001 42 8 7167 2281
mp 36 7164 7168
intro 7169
gen 7170
gen 7171
gen 7172
mp 47 7156 7173
intro 7174
+ 17 189
= 7176 5975
imp 7177 37
imp 38 7178
all 7179
= 3119 1287
imp 7181 100
ind 38
subst 6811 1287 1 5769 762
subst 462 3119 1 7184 3125
intro 7185
mp 7182 7183 7186
= 6070 9
inj 25 8
law 7189
+ 108 6
= 7191 1
subst 7192 5975 9 6978 762
= 1 7191
addS 17 1
law 7195
refl 7176
law 7197
subst 7194 7176 6070 7196 7198
subst 6073 7176 9 7193 7199
mp 7188 7190 7200
mp 36 762 7201
intro 7202
intro 7203
gen 7204
mp 7180 7187 7205
gen 7206
gen 7207
mp 41 7175 7208
intro 7209
+ 108 18
= 7211 1
+ 545 5
= 7213 1
+ 2725 1
+ 17 109
= 562 7216
spec 6197 17 6198
spec 7217 1 7218
= 7213 13
refl 19
law 7221
subst 7220 18 2725 2739 7222
subst 7214 7215 31 7219 7223
= 1 7213
+ 545 1
+ 108 25
= 7226 7227
spec 3322 5 3323
spec 7228 1 7229
subst 7225 19 20 7230 7222
subst 7212 19 31 7224 7231
gen 7232
gen 7233
gen 7234
mp 35 7210 7235
intro 7236
+ 17 13
+ 131 17
= 1 7239
spec 3322 1 3323
spec 6196 5 7241
refl 26
law 7243
subst 7240 26 7238 7242 7244
= 7211 109
refl 20
law 7247
subst 7246 8 13 4927 7248
subst 7212 7238 26 7245 7249
subst 7214 20 26 7250 7230
gen 7251
gen 7252
gen 7253
mp 30 7237 7254
intro 7255
+ 18 189
+ 17 5975
= 7257 7258
imp 21 7259
all 7260
+ 8 0
+ 5 1287
= 7262 7263
ind 21
+ 18 0
= 7266 1
= 18 25
= 1 3119
refl 1287
law 7270
subst 7269 1287 1 5769 7271
subst 7268 1 1287 7272 3127
add0 8
law 7274
subst 7267 8 7263 7273 7275
mp 7264 7265 7276
+ 545 6
= 7278 1
s 19
s 7213
= 7281 1
s 20
s 7211
= 7284 1
+ 17 9
+ 108 6931
= 7287 109
= 1 5989
subst 7289 5975 9 6978 6047
refl 7286
law 7291
subst 7288 9 5975 7290 7292
= 1 7287
addS 17 8
law 7295
subst 7294 7286 7283 7296 7292
subst 7285 7286 7258 7293 7297
= 7281 189
refl 7280
law 7300
subst 7299 19 20 762 7301
subst 7282 7283 7258 7298 7302
addS 18 1
law 7304
subst 7279 7280 7258 7303 7305
intro 7306
gen 7307
mp 7261 7277 7308
gen 7309
gen 7310
mp 24 7256 7311
intro 7312
+ 189 5
= 5975 7314
imp 14 7315
all 7316
= 1287 2
ind 14
= 1 4962
refl 2
law 7321
subst 7320 2 1 3845 7322
subst 6809 1 2 7323 5769
mp 7318 7319 7324
= 6931 1
s 13
+ 6 17
= 1 7328
spec 11 1 762
spec 10 5 7330
refl 7314
law 7332
subst 7329 7314 7327 7331 7333
= 6931 189
refl 9
law 7336
subst 7335 8 13 762 7337
subst 7326 7327 7314 7334 7338
subst 5990 9 7314 7339 6978
intro 7340
gen 7341
mp 7317 7325 7342
gen 7343
mp 16 7313 7344
intro 7345
+ 6 189
s 5975
= 7347 7348
imp 10 7349
all 7350
+ 189 0
= 7352 5765
ind 10
+ 6 0
= 7355 1
subst 5930 1 1287 7272 5952
add0 189
law 7358
subst 7356 189 5765 7357 7359
mp 7353 7354 7360
+ 164 6
= 7362 1
s 7
s 5991
= 7365 1
s 9
s 6931
= 7368 189
refl 7367
law 7370
subst 7369 9 5975 7290 7371
= 7365 189
refl 7364
law 7374
subst 7373 7 9 762 7375
subst 7366 7367 7348 7372 7376
addS 6 1
law 7378
subst 7363 7364 7348 7377 7379
intro 7380
gen 7381
mp 7351 7361 7382
gen 7383
mp 12 7346 7384
intro 7385
+ 0 189
= 7387 189
imp 3 7388
all 7389
= 1284 0
ind 3
mp 7391 7392 1286
+ 0 6
= 7394 1
s 2
s 4962
= 7397 189
refl 7396
law 7399
subst 7398 2 1 762 7400
addS 0 1
law 7402
subst 7395 7396 189 7401 7403
intro 7404
gen 7405
mp 7390 7393 7406
mp 4 7386 7407"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → (n2 = 0))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) :=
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
