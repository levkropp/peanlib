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
  peanis_table% "v n1
v n0
* 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 4
imp 9 10
all 11"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
= 59 51
imp 214 89
all 215
imp 216 89
hyp
spec 212 1 218
spec 211 51 219
mp 217 220 218
spec 92 1 218
mp 92 221 222
intro 223
gen 224
intro 225
= 5 0
imp 227 89
= 8 112
imp 229 89
all 230
imp 231 89
= 17 1
imp 232 233
imp 121 234
spec 178 5 218
spec 235 1 236
* 112 1
= 238 5
imp 239 89
all 240
imp 241 89
imp 153 121
imp 242 243
spec 198 5 218
spec 244 1 245
mp 195 246 218
mp 153 247 218
mp 108 237 248
spec 198 1 218
spec 197 5 250
mp 209 251 218
mp 228 252 218
mp 175 249 253
mp 104 218 254
intro 255
= 1 5
= 1 17
refl 5
law 259
subst 258 5 0 218 260
subst 104 0 5 261 218
intro 262
= 48 17
imp 264 89
all 265
imp 266 89
spec 204 5 218
= 59 112
imp 269 89
all 270
imp 271 89
subst 272 1 0 218 218
mp 267 268 273
mp 227 263 274
refl 1
law 276
subst 257 1 5 275 277
mp 104 218 278
intro 279
mp 153 256 280
intro 281
dne 282
mp 104 218 283
intro 284
subst 257 1 0 218 277
subst 233 0 1 286 218
intro 287
spec 204 1 218
subst 209 5 0 218 218
mp 203 289 290
mp 152 288 291
mp 104 218 292
intro 293
mp 228 285 294
intro 295
dne 296
intro 297
intro 298
gen 299
gen 300
mp 213 226 301
intro 302
spec 49 1 218
* 0 5
= 1 305
refl 48
law 307
subst 306 48 5 218 308
subst 233 48 0 304 309
mp 227 218 310
intro 311
gen 312
mp 202 218 313
intro 314
dne 315
intro 316
gen 317
mp 205 303 318
intro 319
+ 135 1
= 321 17
imp 322 89
all 323
imp 324 89
= 113 135
imp 326 89
all 327
imp 328 89
= 128 133
imp 330 89
all 331
imp 332 89
= 134 5
imp 334 89
all 335
imp 336 89
= 128 5
imp 338 89
all 339
imp 340 89
imp 337 341
imp 333 342
v n5
+ 344 1
= 345 17
imp 346 89
all 347
imp 348 89
= 345 5
imp 350 89
all 351
imp 352 89
imp 108 353
imp 349 354
all 355
spec 125 17 218
spec 356 70 357
spec 343 5 358
* 127 5
= 128 360
imp 361 89
all 362
imp 363 89
imp 184 364
spec 190 17 218
spec 365 1 366
= 0 1
imp 368 89
imp 369 184
imp 102 370
spec 170 0 218
spec 371 1 372
spec 102 1 218
mp 102 373 374
refl 0
law 376
subst 152 0 1 218 377
mp 152 218 378
intro 379
mp 369 375 380
mp 184 367 381
mp 329 359 382
= 135 1
imp 384 337
spec 110 70 218
spec 385 5 386
mp 192 387 218
mp 325 383 388
intro 389
* 17 0
mul0 17
law 392
= 135 238
refl 70
law 395
subst 394 1 0 218 396
subst 384 391 0 393 397
= 1 135
subst 399 70 5 218 396
subst 233 70 0 398 400
mp 227 218 401
intro 402
mp 153 390 403
mp 117 218 404
intro 405
gen 406
mp 194 218 407
intro 408
dne 409
intro 410
intro 411
gen 412
gen 413
mp 199 320 414
intro 415
* 17 51
+ 417 1
= 418 69
imp 419 89
all 420
imp 421 89
= 25 417
imp 423 89
all 424
imp 425 89
* 112 51
= 113 427
imp 428 89
all 429
imp 430 89
+ 427 1
= 432 5
imp 433 89
all 434
imp 435 89
imp 436 121
imp 431 437
= 128 17
imp 439 89
all 440
imp 441 89
imp 108 341
imp 442 443
all 444
* 5 51
spec 125 5 218
spec 445 446 447
spec 438 59 448
= 5 446
imp 233 121
spec 110 5 218
spec 451 446 452
= 1 417
spec 53 5 218
refl 446
law 456
subst 454 446 5 455 457
mp 450 453 458
mp 426 449 459
= 25 17
imp 461 89
all 462
imp 463 89
= 113 112
imp 465 89
all 466
imp 467 89
= 432 135
imp 469 89
all 470
imp 471 89
imp 184 472
imp 468 473
= 128 127
imp 475 89
all 476
imp 477 89
= 134 360
imp 479 89
all 480
imp 481 89
imp 108 482
imp 478 483
all 484
= 345 112
imp 486 89
all 487
imp 488 89
* 344 17
+ 490 1
= 491 135
imp 492 89
all 493
imp 494 89
imp 108 495
imp 489 496
all 497
all 498
spec 144 5 218
spec 499 5 500
spec 485 51 501
spec 474 1 502
spec 97 5 218
mp 464 503 504
mp 184 505 218
mp 422 460 506
intro 507
gen 508
gen 509
mp 191 416 510
intro 511
= 163 17
imp 513 89
all 514
imp 515 89
spec 150 5 218
s 112
+ 518 1
= 519 17
imp 520 89
all 521
imp 522 89
= 519 5
imp 524 89
all 525
imp 526 89
imp 108 527
imp 523 528
s 127
+ 530 1
= 531 17
imp 532 89
all 533
imp 534 89
= 531 5
imp 536 89
all 537
imp 538 89
imp 108 539
imp 535 540
all 541
spec 125 6 218
spec 542 1 543
spec 529 5 544
imp 233 89
imp 546 527
imp 121 547
spec 170 5 218
spec 548 1 549
mp 108 550 218
mp 161 551 218
mp 167 545 552
mp 175 553 218
mp 516 517 554
intro 555
dne 556
intro 557
intro 558
gen 559
gen 560
mp 179 512 561
intro 562
spec 159 1 218
mp 153 564 218
= 531 112
imp 566 89
all 567
imp 568 89
spec 567 1 218
+ 530 5
= 571 1
+ 112 5
= 1 112
+ 127 17
= 1 575
refl 573
law 577
subst 576 573 17 218 578
refl 17
law 580
subst 574 17 573 579 581
= 571 128
subst 258 5 154 218 260
+ 1 112
+ 51 585
+ 112 154
+ 127 6
= 1 588
= 588 1
+ 112 180
+ 51 5
+ 127 592
= 593 1
+ 51 113
+ 127 5
+ 51 596
= 597 180
+ 1 127
= 128 599
spec 15 112 218
spec 600 1 601
refl 595
law 603
subst 598 113 585 602 604
+ 127 180
+ 51 128
= 606 607
+ 344 8
+ 5 345
= 609 610
all 611
spec 34 112 218
spec 612 51 613
spec 608 1 614
subst 594 595 586 605 615
= 588 128
= 6 1
+ 1 51
spec 15 1 218
spec 14 51 620
+ 5 51
= 1 622
= 622 1
+ 1 0
s 625
+ 5 0
s 627
= 628 154
add0 1
law 630
refl 626
law 632
subst 629 625 1 631 633
addS 1 0
law 635
subst 624 626 154 634 636
refl 619
law 638
subst 623 619 154 637 639
subst 618 619 180 621 640
refl 587
law 642
subst 617 154 180 641 643
subst 590 591 586 616 644
subst 589 587 586 645 643
+ 51 112
+ 647 1
+ 51 127
+ 649 5
= 650 1
+ 649 1
= 652 607
+ 592 1
+ 51 8
= 654 655
all 656
spec 23 51 218
spec 657 112 658
spec 653 1 659
subst 651 595 586 605 660
= 571 13
= 530 1
+ 112 51
spec 600 51 601
+ 127 51
= 1 666
= 666 1
+ 112 0
s 669
+ 127 0
s 671
= 672 154
add0 112
law 674
refl 670
law 676
subst 673 669 112 675 677
addS 112 0
law 679
subst 668 670 518 678 680
refl 664
law 682
subst 667 664 518 681 683
subst 663 664 647 665 684
refl 519
law 686
subst 662 518 647 685 687
subst 572 648 586 661 688
subst 572 586 587 646 689
subst 583 154 5 584 690
subst 572 573 17 582 691
mp 520 570 692
intro 693
mp 569 218 694
intro 695
gen 696
mp 157 565 697
intro 698
dne 699
mp 523 218 700
intro 701
= 112 1
= 112 113
= 1 669
+ 17 0
add0 17
law 707
refl 706
law 709
subst 705 706 17 708 710
subst 704 0 1 286 711
subst 703 25 5 218 712
mp 37 218 713
intro 714
dne 715
mp 523 218 716
intro 717
mp 153 702 718
intro 719
dne 720
mp 523 218 721
intro 722
gen 723
mp 107 218 724
intro 725
dne 726
intro 727
intro 728
gen 729
gen 730
mp 171 563 731
intro 732
= 154 0
imp 734 89
= 6 154
imp 736 89
all 737
imp 738 89
imp 735 739
imp 159 740
all 741
= 0 0
imp 743 89
= 0 154
imp 745 89
all 746
imp 747 89
imp 744 748
ind 159
mp 743 218 377
intro 751
dne 752
intro 753
mp 749 750 754
= 154 154
spec 737 1 218
refl 154
law 758
mp 756 757 759
intro 760
intro 761
intro 762
gen 763
mp 742 755 764
mp 160 733 765
intro 766
nz 1
law 768
+ 5 154
= 770 627
+ 1 6
= 772 625
= 6 0
imp 773 774
+ 1 162
= 776 13
= 162 5
imp 777 778
all 779
spec 46 154 218
spec 780 0 781
spec 775 5 782
+ 17 6
= 784 1
+ 162 5
= 786 1
= 1 706
add0 5
law 789
refl 627
law 791
subst 788 627 5 790 792
subst 787 5 627 793 218
+ 51 13
= 1 786
+ 51 17
+ 797 5
= 798 1
+ 51 18
= 800 180
= 25 42
spec 15 5 218
spec 802 1 803
refl 655
law 805
subst 801 8 13 804 806
+ 797 1
+ 51 25
= 808 809
spec 657 5 658
spec 810 1 811
subst 799 655 795 807 812
= 786 13
= 162 1
spec 802 51 803
+ 17 51
= 1 817
= 817 1
s 706
= 820 154
refl 628
law 822
subst 821 627 5 790 823
addS 5 0
law 825
subst 819 628 6 824 826
refl 622
law 828
subst 818 622 6 827 829
subst 815 622 592 816 830
refl 7
law 832
subst 814 6 592 831 833
subst 787 654 795 813 834
subst 796 7 795 835 833
+ 5 180
+ 17 592
= 838 1
+ 17 180
= 840 809
+ 112 8
+ 5 113
= 842 843
all 844
spec 34 5 218
spec 845 51 846
spec 841 1 847
subst 839 655 795 807 848
= 784 25
refl 770
law 851
subst 850 154 180 641 852
subst 785 837 795 849 853
subst 785 795 7 836 854
subst 785 7 627 794 855
mp 771 783 856
mp 734 769 857
mp 89 218 858
intro 859
gen 860
mp 148 218 861
intro 862
dne 863
intro 864
gen 865
mp 151 767 866
intro 867
* 344 112
+ 869 1
= 870 133
imp 871 89
all 872
imp 873 89
v n6
* 875 127
+ 876 1
= 877 869
imp 878 89
all 879
imp 880 89
* 5 112
* 127 1
+ 882 883
+ 869 884
= 885 133
spec 879 884 218
* 17 127
+ 888 64
+ 876 889
* 1 112
= 890 891
+ 344 5
= 1 344
+ 875 17
= 1 895
refl 893
law 897
subst 896 893 127 218 898
refl 127
law 900
subst 894 127 893 899 901
* 895 5
+ 888 903
+ 876 904
* 895 1
= 905 906
= 1 596
refl 113
law 909
subst 908 113 17 218 910
subst 574 17 113 911 581
= 905 1
* 1 344
* 112 344
+ 882 915
+ 914 916
+ 64 917
* 893 113
* 895 596
= 1 920
= 920 1
+ 5 344
* 923 585
+ 17 875
+ 5 127
* 925 926
= 927 1
+ 64 882
+ 914 915
+ 929 930
* 5 17
+ 932 888
* 5 875
* 127 875
+ 934 935
+ 933 936
= 937 1
+ 882 930
+ 64 939
+ 888 936
+ 932 941
+ 932 1
= 942 943
+ 934 1
+ 888 945
+ 888 1
+ 934 947
= 946 948
+ 915 8
+ 915 1
+ 5 951
= 950 952
all 953
spec 34 882 218
spec 954 914 955
spec 949 915 956
refl 940
law 958
subst 944 939 917 957 959
+ 933 1
+ 932 947
= 961 962
* 17 112
+ 964 5
+ 965 1
+ 964 8
= 966 967
all 968
spec 23 64 218
spec 969 882 970
spec 963 930 971
subst 938 940 918 960 972
* 5 585
* 344 585
+ 974 975
* 17 926
* 875 926
+ 977 978
= 979 1
+ 929 975
+ 933 978
= 982 961
= 978 1
* 344 1
+ 985 869
* 875 5
+ 987 876
= 988 1
+ 914 869
+ 934 876
= 991 945
* 875 1
* 1 875
= 993 994
spec 66 344 218
spec 995 112 996
refl 990
law 998
subst 992 869 915 997 999
+ 1 876
= 988 1001
spec 995 1 996
refl 986
law 1004
subst 1002 985 914 1003 1005
subst 989 990 930 1000 1006
* 875 8
+ 987 993
= 1008 1009
v n7
* 1011 8
* 1011 5
* 1011 1
+ 1013 1014
= 1012 1015
all 1016
spec 74 344 218
spec 1017 1 1018
spec 1010 112 1019
subst 984 986 930 1007 1020
refl 981
law 1022
subst 983 975 930 1021 1023
+ 1 978
= 979 1025
= 977 1
+ 59 882
+ 69 888
+ 1 888
= 1029 1030
* 1 17
= 70 1032
spec 66 5 218
spec 1033 1 1034
refl 1028
law 1036
subst 1031 59 64 1035 1037
* 112 8
+ 135 238
= 1039 1040
all 1041
spec 74 5 218
spec 1042 1 1043
spec 72 112 1044
subst 1027 1028 929 1038 1045
refl 976
law 1047
subst 1026 974 929 1046 1048
subst 980 981 931 1024 1049
* 925 1
+ 70 993
= 1051 1052
* 573 1
+ 238 59
= 1054 1055
all 1056
spec 80 5 218
spec 1057 344 1058
spec 1053 585 1059
subst 928 976 931 1050 1060
subst 928 931 918 973 1061
* 923 113
* 925 596
= 1064 1051
refl 1063
law 1066
subst 1065 113 585 602 1067
* 1 596
= 920 1069
+ 875 1
+ 1 875
= 1071 1072
spec 15 344 218
spec 1073 5 1074
refl 919
law 1076
subst 1070 893 923 1075 1077
subst 922 1063 924 1068 1078
subst 922 924 918 1062 1079
subst 921 919 918 1080 1077
+ 914 882
+ 64 1082
+ 915 1083
+ 934 888
+ 932 1085
+ 935 1086
= 1087 1
+ 915 1082
+ 64 1089
+ 935 1085
+ 932 1091
= 1092 943
= 1091 1
+ 915 882
+ 914 1095
+ 935 888
+ 934 1097
= 1098 945
+ 935 1
+ 1 935
= 1100 1101
spec 15 915 218
spec 1102 882 1103
refl 1096
law 1105
subst 1099 1095 916 1104 1106
+ 935 945
+ 934 1100
= 1108 1109
* 344 1011
+ 1111 8
+ 1111 1
+ 5 1113
= 1112 1114
all 1115
spec 34 915 218
spec 1116 914 1117
spec 1110 882 1118
subst 1094 1096 917 1107 1119
refl 1090
law 1121
subst 1093 1089 917 1120 1122
+ 935 943
+ 932 1100
= 1124 1125
spec 1116 64 1117
spec 1126 1082 1127
subst 1088 1090 918 1123 1128
* 893 1
+ 882 1130
+ 915 1131
+ 935 904
= 1133 1100
= 904 1
+ 64 914
+ 882 1136
+ 932 934
+ 888 1138
= 1139 1
+ 882 914
+ 64 1141
+ 888 934
+ 932 1143
= 1144 943
= 947 1030
spec 15 882 218
spec 1146 914 1147
refl 1142
law 1149
subst 1145 1141 1082 1148 1150
+ 888 943
= 1152 962
spec 954 64 955
spec 1153 914 1154
subst 1140 1142 1083 1151 1155
= 904 947
= 903 1
* 923 1
* 925 5
= 1160 1
+ 59 985
+ 69 987
= 1163 1
+ 64 985
+ 932 987
= 1166 943
refl 1165
law 1168
subst 1167 985 914 1003 1169
+ 1 987
= 1163 1171
refl 1162
law 1173
subst 1172 59 64 1035 1174
subst 1164 1165 1136 1170 1175
spec 1053 1 1059
subst 1161 1162 1136 1176 1177
= 903 64
refl 1130
law 1180
subst 1179 893 923 1075 1181
subst 1158 1159 1136 1178 1182
refl 1131
law 1184
subst 1157 1130 1136 1183 1185
subst 1135 1137 1083 1156 1186
refl 1132
law 1188
subst 1134 1131 1083 1187 1189
+ 1 904
= 905 1191
+ 869 1131
refl 1193
law 1194
subst 1192 869 915 997 1195
subst 913 1132 1084 1190 1196
subst 913 1084 918 1129 1197
subst 913 918 919 1081 1198
subst 907 113 17 912 1199
subst 892 893 127 902 1200
mp 886 887 1201
intro 1202
mp 881 218 1203
intro 1204
gen 1205
mp 116 218 1206
intro 1207
dne 1208
mp 874 218 1209
intro 1210
gen 1211
mp 131 218 1212
intro 1213
dne 1214
intro 1215
intro 1216
gen 1217
gen 1218
gen 1219
gen 1220
mp 145 868 1221
intro 1222
+ 127 8
= 1224 17
spec 487 8 218
+ 344 18
= 1227 1
= 1227 13
= 1 127
+ 344 17
= 1 1231
refl 596
law 1233
subst 1232 596 112 218 1234
refl 112
law 1236
subst 1230 112 596 1235 1237
+ 1 926
+ 596 1
+ 1231 5
= 1 1241
= 1241 1
+ 926 1
+ 17 344
+ 1245 5
= 1246 1
+ 5 599
spec 845 1 846
spec 32 127 1249
+ 5 128
+ 17 893
= 1252 25
+ 1 344
= 345 1254
spec 15 127 218
spec 1255 1 1256
refl 1251
law 1258
subst 1253 128 599 1257 1259
+ 1245 1
+ 17 345
= 1261 1262
+ 573 1
= 1264 842
all 1265
spec 23 5 218
spec 1266 127 1267
spec 1263 1 1268
subst 1247 1251 1248 1260 1269
subst 1247 1248 1239 1250 1270
= 1241 13
spec 1255 5 1256
refl 1240
law 1274
subst 1272 596 926 1273 1275
subst 1243 1244 1239 1271 1276
subst 1242 1240 1239 1277 1275
+ 127 13
+ 5 17
+ 344 1280
= 1281 1
+ 1 596
+ 5 1231
= 1284 8
refl 1283
law 1286
subst 1285 596 926 1273 1287
+ 875 8
+ 5 1071
= 1289 1290
all 1291
spec 34 127 218
spec 1292 1 1293
spec 611 5 1294
subst 1282 1283 1239 1288 1295
= 1227 345
refl 1224
law 1298
subst 1297 8 13 804 1299
subst 1228 1279 1239 1296 1300
subst 1228 1239 1240 1278 1301
subst 1229 596 112 1238 1302
subst 1228 113 17 912 1303
mp 1225 1226 1304
intro 1305
mp 489 218 1306
intro 1307
gen 1308
mp 116 218 1309
intro 1310
dne 1311
mp 442 218 1312
intro 1313
gen 1314
mp 116 218 1315
intro 1316
dne 1317
intro 1318
intro 1319
gen 1320
gen 1321
gen 1322
mp 126 1223 1323
intro 1324
= 627 1
spec 106 0 218
= 706 1
subst 1328 5 1 218 790
mp 1326 1327 1329
intro 1330
intro 1331
gen 1332
gen 1333
mp 111 1325 1334
intro 1335
spec 100 1 218
spec 3 1 218
mp 3 1337 1338
intro 1339
gen 1340
mp 103 1336 1341
intro 1342
= 625 1
spec 95 0 218
mp 1344 1345 631
intro 1346
gen 1347
mp 98 1343 1348
intro 1349
spec 90 1 218
spec 56 1 218
mp 56 1351 1352
intro 1353
gen 1354
mp 93 1350 1355
intro 1356
* 69 154
* 5 154
* 17 1359
= 1358 1360
imp 84 1361
all 1362
* 59 0
* 1 0
* 5 1365
= 1364 1366
ind 84
* 69 0
= 1369 1
* 5 0
= 391 70
= 1 1371
mul0 1
law 1374
refl 1365
law 1376
subst 1373 1365 0 1375 1377
refl 1371
law 1379
subst 1372 0 1365 1378 1380
= 1 391
mul0 5
law 1383
subst 1382 1371 0 1384 1380
subst 368 1371 1366 1381 1385
mul0 59
law 1387
subst 1370 0 1366 1386 1388
mp 1367 1368 1389
* 112 17
* 1391 6
= 1392 1
+ 82 69
* 1391 5
+ 1395 1391
= 1396 1
+ 83 69
* 112 69
+ 1399 1391
= 1400 1
+ 59 5
* 17 1402
+ 69 17
* 112 1404
= 1405 238
* 17 6
= 1 1407
mulS 5 1
law 1409
refl 1359
law 1411
subst 1408 1359 1402 1410 1412
refl 1403
law 1414
subst 1406 1402 1359 1413 1415
= 1 1405
+ 69 1
* 112 1418
+ 1399 238
= 1419 1420
* 127 8
+ 360 883
= 1422 1423
all 1424
spec 74 17 218
spec 1425 59 1426
spec 1421 5 1427
subst 1417 1403 1398 1428 1415
subst 1401 1403 1360 1416 1429
+ 1 1391
= 1396 1431
refl 1394
law 1433
subst 1432 82 83 218 1434
subst 1397 1398 1360 1430 1435
mulS 69 1
law 1437
subst 1393 1394 1360 1436 1438
intro 1439
gen 1440
mp 1363 1390 1441
gen 1442
gen 1443
mp 87 1357 1444
intro 1445
+ 112 17
* 1447 5
= 1448 1
* 1 18
* 5 1447
= 1451 1
+ 1032 64
+ 882 932
= 1454 1
+ 70 64
+ 135 932
= 1457 321
spec 66 1 218
spec 65 5 1459
refl 1456
law 1461
subst 1458 64 59 1460 1462
+ 1 932
= 1454 1464
spec 65 17 1459
refl 1453
law 1467
subst 1465 1032 70 1466 1468
subst 1455 1456 77 1463 1469
* 5 113
+ 882 59
= 1471 1472
spec 74 1 218
spec 73 17 1474
spec 1473 5 1475
subst 1452 1453 77 1470 1476
* 1447 1
* 1 1447
= 1478 1479
spec 66 18 218
spec 1480 1 1481
subst 1449 1450 77 1477 1482
gen 1483
gen 1484
gen 1485
mp 81 1446 1486
intro 1487
* 17 770
* 17 154
+ 69 1490
= 1489 1491
imp 72 1492
all 1493
* 5 625
+ 59 1371
= 1495 1496
ind 72
* 17 627
= 1499 1
= 69 1
+ 59 0
+ 69 0
= 1503 1418
refl 1502
law 1505
subst 1504 0 1371 1385 1506
= 1 1503
add0 59
law 1509
subst 1508 1502 59 1510 1506
subst 1501 1502 1496 1507 1511
= 1499 70
refl 1495
law 1514
subst 1513 625 1 631 1515
subst 1500 59 1496 1512 1516
mp 1497 1498 1517
* 112 784
= 1519 1
* 17 9
s 18
* 112 1522
= 1523 1
+ 68 17
* 112 18
+ 1526 112
= 1527 1
+ 71 17
+ 1391 135
+ 1530 112
= 1531 1
+ 70 17
+ 69 1533
+ 135 112
+ 1391 1535
+ 1391 1
= 1536 1537
* 112 6
= 1 1539
mulS 17 1
law 1541
refl 1490
law 1543
subst 1540 1490 1533 1542 1544
refl 1534
law 1546
subst 1538 1533 1490 1545 1547
+ 1530 1
+ 1391 321
= 1549 1550
* 127 112
+ 1552 5
+ 1553 1
+ 1552 8
= 1554 1555
all 1556
spec 23 69 218
spec 1557 70 1558
spec 1551 17 1559
subst 1532 1534 1491 1548 1560
= 1527 585
refl 1525
law 1563
subst 1562 68 71 218 1564
subst 1528 1529 1491 1561 1565
mulS 17 8
law 1567
subst 1524 1525 1491 1566 1568
= 1519 238
addS 5 1
law 1571
refl 1489
law 1573
subst 1570 770 9 1572 1574
subst 1520 1521 1491 1569 1575
intro 1576
gen 1577
mp 1494 1518 1578
gen 1579
gen 1580
mp 75 1488 1581
intro 1582
* 154 5
= 1359 1584
imp 65 1585
all 1586
= 1365 48
ind 65
= 1371 1
subst 306 48 0 304 308
subst 1590 0 48 1591 1375
mp 1588 1589 1592
= 1407 1
= 1404 1
+ 64 5
* 6 17
= 1 1597
spec 62 1 218
spec 61 5 1599
refl 1584
law 1601
subst 1598 1584 1596 1600 1602
= 1404 42
refl 1402
law 1605
subst 1604 59 64 218 1606
subst 1595 1596 1584 1603 1607
subst 1594 1402 1584 1608 1410
intro 1609
gen 1610
mp 1587 1593 1611
gen 1612
mp 67 1583 1613
intro 1614
* 6 154
+ 1359 154
= 1616 1617
imp 61 1618
all 1619
* 154 0
+ 1365 0
= 1621 1622
ind 61
* 6 0
= 1625 1
+ 1371 0
= 1 1627
add0 1365
law 1629
refl 1622
law 1631
subst 1628 1622 1365 1630 1632
subst 368 1365 1622 1633 1378
mul0 154
law 1635
subst 1626 0 1622 1634 1636
mp 1623 1624 1637
* 162 6
= 1639 1
+ 58 6
* 162 5
+ 1642 162
= 1643 1
+ 60 6
+ 69 5
+ 1646 162
= 1647 1
+ 60 5
s 1649
+ 1646 17
s 1651
= 1652 1
+ 1402 1
s 1654
+ 1404 5
s 1656
= 1657 1
+ 1402 154
+ 1404 6
= 1660 772
refl 1659
law 1662
subst 1661 1402 1359 1413 1663
= 1 1660
addS 1402 1
law 1666
subst 1665 1659 1655 1667 1663
subst 1658 1659 1617 1664 1668
= 1652 154
+ 1646 1
+ 1418 5
= 1671 1672
+ 1391 5
+ 1674 1
+ 1537 5
= 1675 1676
all 1677
spec 29 59 218
spec 1678 1 1679
spec 1673 5 1680
refl 1650
law 1682
subst 1670 1649 1654 1681 1683
subst 1653 1655 1617 1669 1684
addS 60 5
law 1686
subst 1648 1650 1617 1685 1687
= 1643 776
refl 1641
law 1690
subst 1689 58 60 218 1691
subst 1644 1645 1617 1688 1692
mulS 6 1
law 1694
subst 1640 1641 1617 1693 1695
intro 1696
gen 1697
mp 1620 1638 1698
gen 1699
mp 63 1615 1700
intro 1701
* 51 154
= 1703 154
imp 56 1704
all 1705
* 51 0
= 1707 0
ind 56
mul0 51
law 1710
mp 1708 1709 1711
* 51 6
= 1713 1
+ 55 51
* 51 5
+ 1716 51
= 1717 1
+ 55 0
s 1719
+ 1716 0
s 1721
= 1722 1
s 55
s 1716
= 1725 154
refl 1724
law 1727
subst 1726 55 1 218 1728
= 1722 154
add0 55
law 1731
refl 1720
law 1733
subst 1730 1719 55 1732 1734
subst 1723 1724 154 1729 1735
addS 55 0
law 1737
subst 1718 1720 154 1736 1738
mulS 51 1
law 1740
subst 1714 1715 154 1739 1741
intro 1742
gen 1743
mp 1706 1712 1744
mp 57 1702 1745
intro 1746
= 446 1
+ 1365 1
+ 1371 5
= 1750 1
= 1750 13
refl 1749
law 1753
subst 1752 1365 0 1375 1754
subst 1751 2 1 1338 1755
mulS 1 0
law 1757
subst 1748 1749 1 1756 1758
gen 1759
mp 54 1747 1760
intro 1761
* 0 154
= 1763 0
imp 49 1764
all 1765
* 0 0
= 1767 0
ind 49
mul0 0
law 1770
mp 1768 1769 1771
* 0 6
= 1773 1
+ 48 0
+ 305 0
= 1776 1
add0 48
law 1778
subst 1777 48 0 218 1779
mulS 0 1
law 1781
subst 1774 1775 0 1780 1782
intro 1783
gen 1784
mp 1766 1772 1785
mp 50 1762 1786
intro 1787
= 113 25
= 112 17
imp 1789 1790
= 128 8
= 127 5
imp 1792 1793
all 1794
spec 40 17 218
spec 1795 5 1796
spec 1791 1 1797
= 573 1
+ 5 112
= 1800 1
spec 14 5 620
subst 1801 13 8 1802 218
= 113 585
spec 15 17 218
spec 1804 1 1805
subst 1799 42 8 1803 1806
mp 36 1798 1807
intro 1808
gen 1809
gen 1810
gen 1811
mp 47 1788 1812
intro 1813
+ 17 154
= 1815 770
imp 1816 37
imp 38 1817
all 1818
= 627 625
imp 1820 104
ind 38
subst 1328 625 1 631 218
subst 233 627 1 1823 793
intro 1824
mp 1821 1822 1825
s 25
= 1827 9
inj 25 8
law 1829
s 573
= 1831 1
+ 112 6
= 1833 1
subst 1834 770 9 1572 218
= 1 1833
addS 17 1
law 1837
refl 1815
law 1839
subst 1836 1815 1827 1838 1840
subst 1832 1815 9 1835 1841
mp 1828 1830 1842
mp 36 218 1843
intro 1844
intro 1845
gen 1846
mp 1819 1826 1847
gen 1848
gen 1849
mp 41 1814 1850
intro 1851
+ 112 18
= 1853 1
+ 1447 5
= 1855 1
+ 1280 1
+ 17 112
+ 1858 1
+ 17 113
= 1859 1860
spec 1266 17 1267
spec 1861 1 1862
= 1855 13
spec 1804 5 1805
refl 19
law 1866
subst 1864 18 1280 1865 1867
subst 1856 1857 31 1863 1868
= 1 1855
+ 1447 1
+ 112 25
= 1871 1872
= 1240 1224
all 1874
spec 23 17 218
spec 1875 5 1876
spec 1873 1 1877
subst 1870 19 20 1878 1867
subst 1854 19 31 1869 1879
gen 1880
gen 1881
gen 1882
mp 35 1852 1883
intro 1884
+ 17 13
+ 573 17
= 1 1887
spec 1875 1 1876
spec 1265 5 1889
refl 26
law 1891
subst 1888 26 1886 1890 1892
= 1853 113
refl 20
law 1895
subst 1894 8 13 804 1896
subst 1854 1886 26 1893 1897
subst 1856 20 26 1898 1878
gen 1899
gen 1900
gen 1901
mp 30 1885 1902
intro 1903
+ 18 154
+ 17 770
= 1905 1906
imp 21 1907
all 1908
+ 8 0
+ 5 625
= 1910 1911
ind 21
+ 18 0
= 1914 1
= 18 25
= 1 627
refl 625
law 1918
subst 1917 625 1 631 1919
refl 8
law 1921
subst 1916 1 625 1920 1922
add0 8
law 1924
subst 1915 8 1911 1923 1925
mp 1912 1913 1926
+ 1447 6
= 1928 1
s 19
s 1855
= 1931 1
s 20
s 1853
= 1934 1
+ 17 9
+ 112 1522
= 1937 113
= 1 784
subst 1939 770 9 1572 852
refl 1936
law 1941
subst 1938 9 770 1940 1942
= 1 1937
addS 17 8
law 1945
subst 1944 1936 1933 1946 1942
subst 1935 1936 1906 1943 1947
= 1931 154
refl 1930
law 1950
subst 1949 19 20 218 1951
subst 1932 1933 1906 1948 1952
addS 18 1
law 1954
subst 1929 1930 1906 1953 1955
intro 1956
gen 1957
mp 1909 1927 1958
gen 1959
gen 1960
mp 24 1904 1961
intro 1962
+ 154 5
= 770 1964
imp 14 1965
all 1966
= 625 2
ind 14
+ 0 5
= 1 1970
refl 2
law 1972
subst 1971 2 1 1338 1973
subst 1326 1 2 1974 631
mp 1968 1969 1975
= 1522 1
s 13
+ 6 17
= 1 1979
spec 11 1 218
spec 10 5 1981
refl 1964
law 1983
subst 1980 1964 1978 1982 1984
= 1522 154
refl 9
law 1987
subst 1986 8 13 218 1988
subst 1977 1978 1964 1985 1989
subst 785 9 1964 1990 1572
intro 1991
gen 1992
mp 1967 1976 1993
gen 1994
mp 16 1963 1995
intro 1996
+ 6 154
s 770
= 1998 1999
imp 10 2000
all 2001
+ 154 0
= 2003 626
ind 10
+ 6 0
= 2006 1
subst 736 1 625 1920 759
add0 154
law 2009
subst 2007 154 626 2008 2010
mp 2004 2005 2011
+ 162 6
= 2013 1
s 7
s 786
= 2016 1
s 9
s 1522
= 2019 154
refl 2018
law 2021
subst 2020 9 770 1940 2022
= 2016 154
refl 2015
law 2025
subst 2024 7 9 218 2026
subst 2017 2018 1999 2023 2027
addS 6 1
law 2029
subst 2014 2015 1999 2028 2030
intro 2031
gen 2032
mp 2002 2012 2033
gen 2034
mp 12 1997 2035
intro 2036
+ 0 154
= 2038 154
imp 3 2039
all 2040
+ 0 0
= 2042 0
ind 3
add0 0
law 2045
mp 2043 2044 2046
+ 0 6
= 2048 1
s 2
s 1970
= 2051 154
refl 2050
law 2053
subst 2052 2 1 218 2054
addS 0 1
law 2056
subst 2049 2050 154 2055 2057
intro 2058
gen 2059
mp 2041 2047 2060
mp 4 2037 2061"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ 0)) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ 0))) → (n0 = (Nat.succ 0)))) :=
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
