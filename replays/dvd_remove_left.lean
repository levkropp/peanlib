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
v n0
* 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 3 9
= 2 10
imp 11 5
all 12
imp 13 5
= 2 9
imp 15 5
all 16
imp 17 5
imp 14 18
imp 8 19
all 20
all 21
all 22"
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
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
hyp
* 114 1
= 199 17
imp 200 76
all 201
imp 202 76
+ 99 17
= 199 204
imp 205 76
all 206
v n5
* 208 1
= 209 99
imp 210 76
all 211
imp 212 76
+ 114 99
+ 214 1
= 215 114
imp 216 76
all 217
imp 218 76
= 17 0
v n6
* 221 1
= 222 5
imp 223 76
all 224
imp 225 76
= 1 99
refl 17
law 228
subst 227 17 0 198 229
spec 79 114 198
subst 226 0 17 230 231
intro 232
= 100 0
imp 234 76
all 235
imp 236 76
spec 192 17 198
+ 99 114
+ 239 1
+ 0 114
= 240 241
imp 242 76
all 243
imp 244 76
+ 114 5
+ 246 1
+ 0 5
= 247 248
imp 249 76
all 250
imp 251 76
= 115 0
imp 253 76
all 254
imp 255 76
imp 252 256
+ 208 5
+ 258 1
= 259 18
imp 260 76
all 261
imp 262 76
+ 208 1
= 264 17
imp 265 76
all 266
imp 267 76
imp 263 268
all 269
spec 141 17 198
spec 270 0 271
spec 257 99 272
= 215 241
imp 274 76
all 275
imp 276 76
= 240 214
imp 278 76
all 279
imp 280 76
+ 114 208
+ 282 1
+ 208 114
= 283 284
imp 285 76
all 286
imp 287 76
+ 284 1
= 289 5
imp 290 76
all 291
imp 292 76
= 283 5
imp 294 76
all 295
imp 296 76
imp 293 297
imp 288 298
+ 0 99
+ 208 221
+ 301 1
= 302 17
imp 303 76
all 304
imp 305 76
= 302 5
imp 307 76
all 308
imp 309 76
imp 95 310
imp 306 311
all 312
+ 17 99
spec 112 314 198
spec 313 204 315
spec 299 300 316
= 314 204
= 239 1
imp 319 297
spec 97 314 198
spec 320 204 321
= 1 214
+ 1 114
= 115 324
spec 15 99 198
spec 325 17 326
refl 204
law 328
subst 323 204 314 327 329
mp 318 322 330
mp 281 317 331
= 115 241
imp 333 76
all 334
imp 335 76
= 289 208
imp 337 76
all 338
imp 339 76
= 264 5
imp 341 76
all 342
imp 343 76
imp 344 293
imp 340 345
+ 221 208
+ 347 1
= 348 17
imp 349 76
all 350
imp 351 76
= 348 5
imp 353 76
all 354
imp 355 76
imp 95 356
imp 352 357
all 358
spec 112 204 198
spec 359 99 360
spec 346 300 361
mp 219 362 198
= 99 300
= 114 1
imp 365 344
spec 97 99 198
spec 366 300 367
= 1 241
spec 3 99 198
refl 300
law 371
subst 369 300 99 370 372
mp 364 368 373
mp 336 363 374
mp 277 332 375
mp 245 273 376
mp 237 238 377
mp 220 233 378
intro 379
* 208 5
+ 381 1
= 382 114
imp 383 76
all 384
imp 385 76
= 215 381
imp 387 76
all 388
imp 389 76
* 221 17
= 289 391
imp 392 76
all 393
imp 394 76
+ 391 1
= 396 5
imp 397 76
all 398
imp 399 76
imp 400 293
imp 395 401
spec 359 199 360
spec 402 99 403
= 204 199
= 214 1
imp 406 293
spec 97 204 198
spec 407 199 408
= 1 381
refl 199
law 411
subst 410 199 204 198 412
mp 405 409 413
mp 390 404 414
* 208 17
+ 416 1
= 417 114
imp 418 76
all 419
imp 420 76
= 382 416
imp 422 76
all 423
imp 424 76
* 221 99
= 396 426
imp 427 76
all 428
imp 429 76
+ 426 1
= 431 5
imp 432 76
all 433
imp 434 76
imp 435 400
imp 430 436
v n7
* 438 99
+ 439 1
= 440 17
imp 441 76
all 442
imp 443 76
= 440 5
imp 445 76
all 446
imp 447 76
imp 95 448
imp 444 449
all 450
* 114 5
spec 112 199 198
spec 451 452 453
spec 437 99 454
= 264 208
imp 456 76
all 457
imp 458 76
+ 221 1
= 460 221
imp 461 76
all 462
imp 463 76
* 221 5
= 396 465
imp 466 76
all 467
imp 468 76
imp 95 469
imp 464 470
+ 438 1
= 472 438
imp 473 76
all 474
imp 475 76
* 438 17
+ 477 1
* 438 5
= 478 479
imp 480 76
all 481
imp 482 76
imp 95 483
imp 476 484
all 485
v n8
+ 487 1
= 488 99
imp 489 76
all 490
imp 491 76
* 487 17
+ 493 1
= 494 122
imp 495 76
all 496
imp 497 76
imp 95 498
imp 492 499
all 500
all 501
spec 131 114 198
spec 502 114 503
spec 486 1 504
spec 471 5 505
spec 84 114 198
mp 459 506 507
imp 108 76
= 8 99
imp 510 76
all 511
imp 512 76
imp 509 513
spec 173 5 198
spec 514 1 515
mp 167 516 198
mp 171 508 517
mp 425 455 518
= 452 99
= 416 1
imp 521 435
spec 97 452 198
spec 522 99 523
mp 520 524 198
mp 421 519 525
mp 386 415 526
mp 219 380 527
mp 213 198 528
intro 529
= 222 114
imp 531 76
all 532
imp 533 76
spec 532 1 198
+ 114 209
= 536 214
+ 1 465
= 538 324
= 465 114
imp 539 540
+ 1 477
= 542 13
= 477 5
imp 543 544
all 545
spec 46 209 198
spec 546 99 547
spec 541 114 548
+ 208 465
= 550 1
+ 416 209
+ 426 465
= 553 1
* 208 25
* 221 133
= 556 1
= 556 222
refl 555
law 559
subst 558 25 5 198 560
subst 557 381 214 198 561
= 1 556
* 221 100
+ 426 222
= 564 565
* 438 8
* 438 1
+ 479 568
= 567 569
all 570
spec 67 208 198
spec 571 17 572
spec 566 1 573
subst 563 555 552 574 560
subst 554 555 214 562 575
= 550 538
= 1 426
refl 416
law 579
subst 578 416 114 198 580
refl 536
law 582
subst 577 114 416 581 583
subst 551 552 214 576 584
mp 537 549 585
mp 210 535 586
intro 587
mp 534 198 588
intro 589
gen 590
mp 94 198 591
intro 592
dne 593
mp 213 198 594
intro 595
mp 167 530 596
intro 597
dne 598
mp 213 198 599
intro 600
gen 601
mp 207 198 602
intro 603
dne 604
mp 203 198 605
intro 606
gen 607
mp 197 198 608
intro 609
dne 610
intro 611
intro 612
gen 613
gen 614
gen 615
intro 616
spec 186 1 198
spec 185 0 618
mp 191 619 198
spec 89 1 198
mp 89 620 621
intro 622
gen 623
mp 193 617 624
intro 625
= 144 17
imp 627 76
all 628
imp 629 76
spec 156 5 198
s 99
+ 632 1
= 633 17
imp 634 76
all 635
imp 636 76
= 633 5
imp 638 76
all 639
imp 640 76
imp 95 641
imp 637 642
s 114
+ 644 1
= 645 17
imp 646 76
all 647
imp 648 76
= 645 5
imp 650 76
all 651
imp 652 76
imp 95 653
imp 649 654
all 655
spec 112 6 198
spec 656 1 657
spec 643 5 658
= 17 1
imp 660 76
imp 661 641
imp 108 662
spec 182 5 198
spec 663 1 664
mp 95 665 198
mp 175 666 198
mp 179 659 667
mp 171 668 198
mp 630 631 669
intro 670
dne 671
intro 672
intro 673
gen 674
gen 675
mp 187 626 676
intro 677
spec 165 1 198
mp 159 679 198
= 645 99
imp 681 76
all 682
imp 683 76
spec 682 1 198
+ 644 5
= 686 1
+ 114 17
= 1 688
refl 133
law 690
subst 689 133 17 198 691
subst 227 17 133 692 229
= 686 115
= 1 17
refl 5
law 696
subst 695 5 160 198 697
s 0
+ 1 99
+ 699 700
+ 99 160
+ 114 6
= 1 703
= 703 1
+ 699 1
+ 99 706
+ 699 5
+ 114 708
= 709 1
+ 699 100
+ 699 246
= 712 706
spec 325 1 326
refl 711
law 715
subst 713 100 700 714 716
+ 114 706
+ 699 115
= 718 719
+ 208 8
+ 5 264
= 721 722
all 723
spec 34 99 198
spec 724 699 725
spec 720 1 726
subst 710 711 701 717 727
= 703 115
= 6 1
+ 1 699
spec 15 1 198
spec 14 699 732
+ 5 699
= 1 734
= 734 1
+ 1 0
s 737
+ 5 0
s 739
= 740 160
add0 1
law 742
refl 738
law 744
subst 741 737 1 743 745
addS 1 0
law 747
subst 736 738 160 746 748
refl 731
law 750
subst 735 731 160 749 751
subst 730 731 706 733 752
refl 702
law 754
subst 729 160 706 753 755
subst 705 707 701 728 756
subst 704 702 701 757 755
+ 699 99
+ 759 1
+ 699 114
+ 761 5
= 762 1
+ 761 1
= 764 719
+ 708 1
+ 699 8
= 766 767
all 768
spec 23 699 198
spec 769 99 770
spec 765 1 771
subst 763 711 701 717 772
= 686 13
= 644 1
+ 99 699
spec 325 699 326
+ 114 699
= 1 778
= 778 1
+ 99 0
s 781
+ 114 0
s 783
= 784 160
add0 99
law 786
refl 782
law 788
subst 785 781 99 787 789
addS 99 0
law 791
subst 780 782 632 790 792
refl 776
law 794
subst 779 776 632 793 795
subst 775 776 759 777 796
refl 633
law 798
subst 774 632 759 797 799
subst 687 760 701 773 800
subst 687 701 702 758 801
subst 694 160 5 698 802
subst 687 133 17 693 803
mp 634 685 804
intro 805
mp 684 198 806
intro 807
gen 808
mp 163 680 809
intro 810
dne 811
mp 637 198 812
intro 813
= 99 1
= 99 100
= 1 5
refl 1
law 818
subst 817 1 0 198 819
= 1 781
+ 17 0
add0 17
law 823
refl 822
law 825
subst 821 822 17 824 826
subst 816 0 1 820 827
subst 815 25 5 198 828
mp 37 198 829
intro 830
dne 831
mp 637 198 832
intro 833
mp 159 814 834
intro 835
dne 836
mp 637 198 837
intro 838
gen 839
mp 94 198 840
intro 841
dne 842
intro 843
intro 844
gen 845
gen 846
mp 183 678 847
intro 848
imp 179 76
= 8 143
imp 851 76
all 852
imp 853 76
imp 850 854
all 855
imp 173 856
all 857
imp 89 76
imp 859 191
all 860
ind 173
mp 89 198 621
intro 863
dne 864
intro 865
gen 866
mp 861 862 867
= 25 632
imp 869 76
all 870
imp 871 76
= 8 644
imp 873 76
all 874
imp 875 76
spec 150 1 198
spec 149 17 877
= 115 5
imp 879 76
all 880
imp 881 76
imp 882 76
= 8 114
imp 884 76
all 885
imp 886 76
imp 883 887
spec 888 1 198
= 645 6
imp 890 76
all 891
imp 892 76
imp 882 893
spec 150 17 198
spec 894 1 895
mp 108 896 198
subst 653 160 5 698 897
mp 637 198 898
intro 899
mp 509 889 900
mp 513 878 901
subst 876 160 5 698 902
mp 872 198 903
intro 904
gen 905
mp 163 680 906
intro 907
dne 908
mp 854 198 909
intro 910
= 8 632
imp 912 76
all 913
imp 914 76
spec 89 6 198
subst 915 0 1 820 916
mp 854 198 917
intro 918
mp 159 911 919
intro 920
dne 921
intro 922
gen 923
intro 924
gen 925
mp 858 868 926
mp 174 849 927
intro 928
= 160 0
imp 930 76
= 6 160
imp 932 76
all 933
imp 934 76
imp 931 935
imp 165 936
all 937
= 0 0
imp 939 76
= 0 160
imp 941 76
all 942
imp 943 76
imp 940 944
ind 165
refl 0
law 947
mp 939 198 948
intro 949
dne 950
intro 951
mp 945 946 952
= 160 160
spec 933 1 198
refl 160
law 956
mp 954 955 957
intro 958
intro 959
intro 960
gen 961
mp 938 953 962
mp 166 929 963
intro 964
nz 1
law 966
+ 5 160
= 968 739
+ 1 6
= 970 737
= 6 0
imp 971 972
+ 1 143
= 974 13
= 143 5
imp 975 976
all 977
spec 46 160 198
spec 978 0 979
spec 973 5 980
+ 17 6
= 982 1
+ 143 5
= 984 1
= 1 822
add0 5
law 987
refl 739
law 989
subst 986 739 5 988 990
subst 985 5 739 991 198
+ 699 13
= 1 984
+ 699 17
+ 995 5
= 996 1
+ 699 18
= 998 706
= 25 42
spec 15 5 198
spec 1000 1 1001
refl 767
law 1003
subst 999 8 13 1002 1004
+ 995 1
+ 699 25
= 1006 1007
spec 769 5 770
spec 1008 1 1009
subst 997 767 993 1005 1010
= 984 13
= 143 1
spec 1000 699 1001
+ 17 699
= 1 1015
= 1015 1
s 822
= 1018 160
refl 740
law 1020
subst 1019 739 5 988 1021
addS 5 0
law 1023
subst 1017 740 6 1022 1024
refl 734
law 1026
subst 1016 734 6 1025 1027
subst 1013 734 708 1014 1028
refl 7
law 1030
subst 1012 6 708 1029 1031
subst 985 766 993 1011 1032
subst 994 7 993 1033 1031
+ 5 706
+ 17 708
= 1036 1
+ 17 706
= 1038 1007
+ 99 8
+ 5 100
= 1040 1041
all 1042
spec 34 5 198
spec 1043 699 1044
spec 1039 1 1045
subst 1037 767 993 1005 1046
= 982 25
refl 968
law 1049
subst 1048 160 706 753 1050
subst 983 1035 993 1047 1051
subst 983 993 7 1034 1052
subst 983 7 739 992 1053
mp 969 981 1054
mp 930 967 1055
mp 76 198 1056
intro 1057
gen 1058
mp 154 198 1059
intro 1060
dne 1061
intro 1062
gen 1063
mp 157 965 1064
intro 1065
= 633 143
imp 1067 76
all 1068
imp 1069 76
spec 1068 1 198
+ 632 5
= 1072 160
= 1 133
refl 25
law 1075
subst 1074 25 5 198 1076
subst 695 5 25 1077 697
= 1072 1
+ 699 42
s 25
s 133
= 1 1082
= 1082 1
+ 42 699
+ 5 99
+ 1086 699
= 1087 1
+ 1 995
= 1035 767
spec 34 1 198
spec 33 699 1091
spec 1090 17 1092
+ 1 1015
+ 5 776
= 1095 8
= 100 700
spec 15 17 198
spec 1097 699 1098
refl 1094
law 1100
subst 1096 1015 995 1099 1101
+ 1086 1
= 1103 1041
spec 23 1 198
spec 22 17 1105
spec 1104 699 1106
subst 1088 1094 1089 1102 1107
subst 1088 1089 1080 1093 1108
s 42
= 1 1087
+ 42 0
s 1112
+ 1086 0
s 1114
= 1115 160
add0 42
law 1117
refl 1113
law 1119
subst 1116 1112 42 1118 1120
addS 42 0
law 1122
subst 1088 1113 1110 1121 1123
refl 1085
law 1125
subst 1111 1085 1110 1124 1126
= 1082 160
spec 1097 1 1098
refl 1081
law 1130
subst 1128 25 42 1129 1131
subst 1084 1110 1085 1127 1132
subst 1084 1085 1080 1109 1133
subst 1083 1081 1080 1134 1131
+ 759 5
= 1136 1
+ 699 133
= 1138 706
refl 1007
law 1140
subst 1139 25 42 1129 1141
= 760 711
spec 769 17 770
spec 1143 1 1144
subst 1137 1007 1080 1142 1145
= 1072 13
= 632 1
= 1 776
= 776 1
= 782 160
refl 1018
law 1152
subst 1151 822 17 824 1153
addS 17 0
law 1155
subst 1150 1018 143 1154 1156
refl 1015
law 1158
subst 1149 1015 143 1157 1159
subst 1148 1015 995 1099 1160
refl 144
law 1162
subst 1147 143 995 1161 1163
subst 1079 1006 1080 1146 1164
subst 1079 1080 1081 1135 1165
subst 1073 25 5 1078 1166
mp 145 1071 1167
intro 1168
mp 1070 198 1169
intro 1170
gen 1171
mp 94 198 1172
intro 1173
dne 1174
intro 1175
gen 1176
gen 1177
mp 151 1066 1178
intro 1179
spec 117 1 198
+ 100 5
= 1182 18
= 247 100
= 246 99
imp 1184 1185
+ 208 17
+ 1187 1
= 1188 8
= 1187 5
imp 1189 1190
all 1191
spec 40 100 198
spec 1192 17 1193
spec 1186 5 1194
+ 246 17
= 1196 1
+ 1 1086
+ 688 5
= 1 1199
= 1199 1
+ 17 114
+ 1202 5
= 1203 1
+ 5 700
spec 1043 1 1044
spec 32 99 1206
+ 17 246
= 1208 25
refl 1041
law 1210
subst 1209 100 700 714 1211
+ 1202 1
+ 17 115
= 1213 1214
= 134 1040
all 1216
spec 23 5 198
spec 1217 99 1218
spec 1215 1 1219
subst 1204 1041 1205 1212 1220
subst 1204 1205 1198 1207 1221
= 1199 13
spec 325 5 326
refl 134
law 1225
subst 1223 133 1086 1224 1226
subst 1201 1103 1198 1222 1227
subst 1200 134 1198 1228 1226
+ 700 5
+ 5 114
+ 1231 17
= 1232 1
+ 1 133
+ 5 688
= 1235 8
refl 1234
law 1237
subst 1236 133 1086 1224 1238
+ 1231 1
+ 5 115
= 1240 1241
spec 22 99 1105
spec 1242 5 1243
subst 1233 1234 1198 1239 1244
= 1196 42
refl 1182
law 1247
subst 1246 100 700 714 1248
subst 1197 1230 1198 1245 1249
subst 1197 1198 134 1229 1250
subst 1197 134 18 198 1251
mp 1183 1195 1252
mp 101 1181 1253
intro 1254
mp 119 198 1255
intro 1256
gen 1257
mp 137 198 1258
intro 1259
dne 1260
intro 1261
gen 1262
gen 1263
gen 1264
mp 142 1180 1265
intro 1266
* 208 99
+ 1268 1
= 1269 120
imp 1270 76
all 1271
imp 1272 76
* 221 114
+ 1274 1
= 1275 1268
imp 1276 76
all 1277
imp 1278 76
* 5 99
+ 1280 199
+ 1268 1281
= 1282 120
spec 1277 1281 198
* 17 114
+ 1285 57
+ 1274 1286
* 1 99
= 1287 1288
= 1 208
+ 221 17
= 1 1291
refl 258
law 1293
subst 1292 258 114 198 1294
refl 114
law 1296
subst 1290 114 258 1295 1297
* 1291 5
+ 1285 1299
+ 1274 1300
* 1291 1
= 1301 1302
= 1 246
refl 100
law 1305
subst 1304 100 17 198 1306
subst 227 17 100 1307 229
= 1301 1
* 1 208
* 99 208
+ 1280 1311
+ 1310 1312
+ 57 1313
* 258 100
* 1291 246
= 1 1316
= 1316 1
+ 5 208
* 1319 700
+ 17 221
* 1321 1231
= 1322 1
+ 57 1280
+ 1310 1311
+ 1324 1325
* 5 17
+ 1327 1285
* 5 221
* 114 221
+ 1329 1330
+ 1328 1331
= 1332 1
+ 1280 1325
+ 57 1334
+ 1285 1331
+ 1327 1336
+ 1327 1
= 1337 1338
+ 1329 1
+ 1285 1340
+ 1285 1
+ 1329 1342
= 1341 1343
+ 1311 8
+ 1311 1
+ 5 1346
= 1345 1347
all 1348
spec 34 1280 198
spec 1349 1310 1350
spec 1344 1311 1351
refl 1335
law 1353
subst 1339 1334 1313 1352 1354
+ 1328 1
+ 1327 1342
= 1356 1357
* 17 99
+ 1359 5
+ 1360 1
+ 1359 8
= 1361 1362
all 1363
spec 23 57 198
spec 1364 1280 1365
spec 1358 1325 1366
subst 1333 1335 1314 1355 1367
* 5 700
* 208 700
+ 1369 1370
* 17 1231
* 221 1231
+ 1372 1373
= 1374 1
+ 1324 1370
+ 1328 1373
= 1377 1356
= 1373 1
+ 209 1268
+ 465 1274
= 1381 1
+ 1310 1268
+ 1329 1274
= 1384 1340
* 1 221
= 222 1386
spec 59 208 198
spec 1387 99 1388
refl 1383
law 1390
subst 1385 1268 1311 1389 1391
+ 1 1274
= 1381 1393
spec 1387 1 1388
refl 1380
law 1396
subst 1394 209 1310 1395 1397
subst 1382 1383 1325 1392 1398
* 221 8
+ 465 222
= 1400 1401
spec 571 1 572
spec 1402 99 1403
subst 1379 1380 1325 1399 1404
refl 1376
law 1406
subst 1378 1370 1325 1405 1407
+ 1 1373
= 1374 1409
= 1372 1
+ 52 1280
+ 62 1285
+ 1 1285
= 1413 1414
* 1 17
= 63 1416
spec 59 5 198
spec 1417 1 1418
refl 1412
law 1420
subst 1415 52 57 1419 1421
* 99 8
+ 122 194
= 1423 1424
all 1425
spec 67 5 198
spec 1426 1 1427
spec 65 99 1428
subst 1411 1412 1324 1422 1429
refl 1371
law 1431
subst 1410 1369 1324 1430 1432
subst 1375 1376 1326 1408 1433
* 1321 1
+ 63 222
= 1435 1436
* 133 1
+ 194 52
= 1438 1439
all 1440
spec 73 5 198
spec 1441 208 1442
spec 1437 700 1443
subst 1323 1371 1326 1434 1444
subst 1323 1326 1314 1368 1445
* 1319 100
* 1321 246
= 1448 1435
refl 1447
law 1450
subst 1449 100 700 714 1451
* 1 246
= 1316 1453
+ 1 221
= 460 1455
spec 15 208 198
spec 1456 5 1457
refl 1315
law 1459
subst 1454 258 1319 1458 1460
subst 1318 1447 1320 1452 1461
subst 1318 1320 1314 1446 1462
subst 1317 1315 1314 1463 1460
+ 1310 1280
+ 57 1465
+ 1311 1466
+ 1329 1285
+ 1327 1468
+ 1330 1469
= 1470 1
+ 1311 1465
+ 57 1472
+ 1330 1468
+ 1327 1474
= 1475 1338
= 1474 1
+ 1311 1280
+ 1310 1478
+ 1330 1285
+ 1329 1480
= 1481 1340
+ 1330 1
+ 1 1330
= 1483 1484
spec 15 1311 198
spec 1485 1280 1486
refl 1479
law 1488
subst 1482 1478 1312 1487 1489
+ 1330 1340
+ 1329 1483
= 1491 1492
* 208 438
+ 1494 8
+ 1494 1
+ 5 1496
= 1495 1497
all 1498
spec 34 1311 198
spec 1499 1310 1500
spec 1493 1280 1501
subst 1477 1479 1313 1490 1502
refl 1473
law 1504
subst 1476 1472 1313 1503 1505
+ 1330 1338
+ 1327 1483
= 1507 1508
spec 1499 57 1500
spec 1509 1465 1510
subst 1471 1473 1314 1506 1511
* 258 1
+ 1280 1513
+ 1311 1514
+ 1330 1300
= 1516 1483
= 1300 1
+ 57 1310
+ 1280 1519
+ 1327 1329
+ 1285 1521
= 1522 1
+ 1280 1310
+ 57 1524
+ 1285 1329
+ 1327 1526
= 1527 1338
= 1342 1414
spec 15 1280 198
spec 1529 1310 1530
refl 1525
law 1532
subst 1528 1524 1465 1531 1533
+ 1285 1338
= 1535 1357
spec 1349 57 1350
spec 1536 1310 1537
subst 1523 1525 1466 1534 1538
= 1300 1342
= 1299 1
* 1319 1
* 1321 5
= 1543 1
+ 52 209
+ 62 465
= 1546 1
+ 57 209
+ 1327 465
= 1549 1338
refl 1548
law 1551
subst 1550 209 1310 1395 1552
= 1546 538
refl 1545
law 1555
subst 1554 52 57 1419 1556
subst 1547 1548 1519 1553 1557
spec 1437 1 1443
subst 1544 1545 1519 1558 1559
= 1299 57
refl 1513
law 1562
subst 1561 258 1319 1458 1563
subst 1541 1542 1519 1560 1564
refl 1514
law 1566
subst 1540 1513 1519 1565 1567
subst 1518 1520 1466 1539 1568
refl 1515
law 1570
subst 1517 1514 1466 1569 1571
+ 1 1300
= 1301 1573
+ 1268 1514
refl 1575
law 1576
subst 1574 1268 1311 1389 1577
subst 1309 1515 1467 1572 1578
subst 1309 1467 1314 1512 1579
subst 1309 1314 1315 1464 1580
subst 1303 100 17 1308 1581
subst 1289 258 114 1298 1582
mp 1283 1284 1583
intro 1584
mp 1279 198 1585
intro 1586
gen 1587
mp 103 198 1588
intro 1589
dne 1590
mp 1273 198 1591
intro 1592
gen 1593
mp 118 198 1594
intro 1595
dne 1596
intro 1597
intro 1598
gen 1599
gen 1600
gen 1601
gen 1602
mp 132 1267 1603
intro 1604
= 115 17
imp 1606 76
all 1607
imp 1608 76
= 264 99
imp 1610 76
all 1611
imp 1612 76
+ 114 8
= 1614 17
spec 1611 8 198
+ 208 18
= 1617 1
= 1617 13
= 1 114
= 1 1187
refl 246
law 1622
subst 1621 246 99 198 1623
refl 99
law 1625
subst 1620 99 246 1624 1626
+ 1 1231
+ 1187 5
= 1 1629
= 1629 1
+ 17 208
+ 1632 5
= 1633 1
+ 5 324
spec 32 114 1206
+ 17 258
= 1637 25
+ 1 208
= 264 1639
spec 15 114 198
spec 1640 1 1641
refl 1241
law 1643
subst 1638 115 324 1642 1644
+ 1632 1
+ 17 264
= 1646 1647
spec 1217 114 1218
spec 1648 1 1649
subst 1634 1241 1635 1645 1650
subst 1634 1635 1628 1636 1651
= 1629 13
spec 1640 5 1641
refl 247
law 1655
subst 1653 246 1231 1654 1656
subst 1631 1240 1628 1652 1657
subst 1630 247 1628 1658 1656
+ 114 13
+ 5 17
+ 208 1661
= 1662 1
+ 1 246
+ 5 1187
= 1665 8
refl 1664
law 1667
subst 1666 246 1231 1654 1668
+ 221 8
+ 5 460
= 1670 1671
all 1672
spec 34 114 198
spec 1673 1 1674
spec 723 5 1675
subst 1663 1664 1628 1669 1676
= 1617 264
refl 1614
law 1679
subst 1678 8 13 1002 1680
subst 1618 1660 1628 1677 1681
subst 1618 1628 247 1659 1682
subst 1619 246 99 1627 1683
subst 1618 100 17 1308 1684
mp 1615 1616 1685
intro 1686
mp 1613 198 1687
intro 1688
gen 1689
mp 103 198 1690
intro 1691
dne 1692
mp 1609 198 1693
intro 1694
gen 1695
mp 103 198 1696
intro 1697
dne 1698
intro 1699
intro 1700
gen 1701
gen 1702
gen 1703
mp 113 1605 1704
intro 1705
= 739 1
spec 93 0 198
= 822 1
subst 1709 5 1 198 988
mp 1707 1708 1710
intro 1711
intro 1712
gen 1713
gen 1714
mp 98 1706 1715
intro 1716
spec 87 1 198
spec 3 1 198
mp 3 1718 1719
intro 1720
gen 1721
mp 90 1717 1722
intro 1723
= 737 1
spec 82 0 198
mp 1725 1726 743
intro 1727
gen 1728
mp 85 1724 1729
intro 1730
* 1 0
= 1732 0
spec 77 0 198
mul0 1
law 1735
mp 1733 1734 1736
intro 1737
gen 1738
mp 80 1731 1739
intro 1740
* 204 5
= 1742 1
* 1 18
* 5 204
= 1745 1
+ 1416 57
+ 1280 1327
= 1748 1
+ 63 57
+ 122 1327
+ 122 1
= 1751 1752
spec 59 1 198
spec 58 5 1754
refl 1750
law 1756
subst 1753 57 52 1755 1757
+ 1 1327
= 1748 1759
spec 58 17 1754
refl 1747
law 1762
subst 1760 1416 63 1761 1763
subst 1749 1750 70 1758 1764
* 5 100
+ 1280 52
= 1766 1767
spec 67 1 198
spec 66 17 1769
spec 1768 5 1770
subst 1746 1747 70 1765 1771
* 204 1
* 1 204
= 1773 1774
spec 59 18 198
spec 1775 1 1776
subst 1743 1744 70 1772 1777
gen 1778
gen 1779
gen 1780
mp 74 1741 1781
intro 1782
* 17 968
* 17 160
+ 62 1785
= 1784 1786
imp 65 1787
all 1788
* 5 737
* 5 0
+ 52 1791
= 1790 1792
ind 65
* 17 739
= 1795 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1799 1800
* 17 0
= 1 1802
mul0 5
law 1804
refl 1791
law 1806
subst 1803 1791 0 1805 1807
refl 1798
law 1809
subst 1801 0 1791 1808 1810
= 1 1799
add0 52
law 1813
subst 1812 1798 52 1814 1810
subst 1797 1798 1792 1811 1815
= 1795 63
refl 1790
law 1818
subst 1817 737 1 743 1819
subst 1796 52 1792 1816 1820
mp 1793 1794 1821
* 99 982
= 1823 1
* 17 9
s 18
* 99 1826
= 1827 1
+ 61 17
* 99 18
+ 1830 99
= 1831 1
+ 64 17
* 99 17
+ 1834 122
+ 1835 99
= 1836 1
+ 63 17
+ 62 1838
+ 122 99
+ 1834 1840
+ 1834 1
= 1841 1842
* 99 6
= 1 1844
mulS 17 1
law 1846
refl 1785
law 1848
subst 1845 1785 1838 1847 1849
refl 1839
law 1851
subst 1843 1838 1785 1850 1852
+ 1835 1
+ 1834 1752
= 1854 1855
* 114 99
+ 1857 5
+ 1858 1
+ 1857 8
= 1859 1860
all 1861
spec 23 62 198
spec 1862 63 1863
spec 1856 17 1864
subst 1837 1839 1786 1853 1865
= 1831 700
refl 1829
law 1868
subst 1867 61 64 198 1869
subst 1832 1833 1786 1866 1870
mulS 17 8
law 1872
subst 1828 1829 1786 1871 1873
= 1823 194
addS 5 1
law 1876
refl 1784
law 1878
subst 1875 968 9 1877 1879
subst 1824 1825 1786 1874 1880
intro 1881
gen 1882
mp 1789 1822 1883
gen 1884
gen 1885
mp 68 1783 1886
intro 1887
* 5 160
* 160 5
= 1889 1890
imp 58 1891
all 1892
= 1732 48
ind 58
= 1791 1
* 0 5
= 1 1897
spec 49 1 198
refl 48
law 1900
subst 1898 48 0 1899 1901
subst 1896 0 48 1902 1736
mp 1894 1895 1903
* 17 6
= 1905 1
+ 52 5
+ 62 17
= 1908 1
+ 57 5
* 6 17
= 1 1911
spec 55 1 198
spec 54 5 1913
refl 1890
law 1915
subst 1912 1890 1910 1914 1916
= 1908 42
refl 1907
law 1919
subst 1918 52 57 198 1920
subst 1909 1910 1890 1917 1921
mulS 5 1
law 1923
subst 1906 1907 1890 1922 1924
intro 1925
gen 1926
mp 1893 1904 1927
gen 1928
mp 60 1888 1929
intro 1930
* 6 160
+ 1889 160
= 1932 1933
imp 54 1934
all 1935
* 160 0
+ 1732 0
= 1937 1938
ind 54
* 6 0
= 1941 1
= 0 1
+ 1791 0
= 1 1944
add0 1732
law 1946
refl 1938
law 1948
subst 1945 1938 1732 1947 1949
= 1 1791
refl 1732
law 1952
subst 1951 1732 0 1736 1953
subst 1943 1732 1938 1950 1954
mul0 160
law 1956
subst 1942 0 1938 1955 1957
mp 1939 1940 1958
* 143 6
= 1960 1
+ 51 6
* 143 5
+ 1963 143
= 1964 1
+ 53 6
+ 62 5
+ 1967 143
= 1968 1
+ 53 5
s 1970
+ 1967 17
s 1972
= 1973 1
+ 1907 1
s 1975
+ 1908 5
s 1977
= 1978 1
+ 1907 160
+ 1908 6
= 1981 970
= 1 1905
refl 1889
law 1984
subst 1983 1889 1907 1924 1985
refl 1980
law 1987
subst 1982 1907 1889 1986 1988
= 1 1981
addS 1907 1
law 1991
subst 1990 1980 1976 1992 1988
subst 1979 1980 1933 1989 1993
= 1973 160
+ 1967 1
+ 1800 5
= 1996 1997
+ 1834 5
+ 1999 1
+ 1842 5
= 2000 2001
all 2002
spec 29 52 198
spec 2003 1 2004
spec 1998 5 2005
refl 1971
law 2007
subst 1995 1970 1975 2006 2008
subst 1974 1976 1933 1994 2009
addS 53 5
law 2011
subst 1969 1971 1933 2010 2012
= 1964 974
refl 1962
law 2015
subst 2014 51 53 198 2016
subst 1965 1966 1933 2013 2017
mulS 6 1
law 2019
subst 1961 1962 1933 2018 2020
intro 2021
gen 2022
mp 1936 1959 2023
gen 2024
mp 56 1931 2025
intro 2026
* 0 160
= 2028 0
imp 49 2029
all 2030
* 0 0
= 2032 0
ind 49
mul0 0
law 2035
mp 2033 2034 2036
* 0 6
= 2038 1
+ 48 0
+ 1897 0
= 2041 1
add0 48
law 2043
subst 2042 48 0 198 2044
mulS 0 1
law 2046
subst 2039 2040 0 2045 2047
intro 2048
gen 2049
mp 2031 2037 2050
mp 50 2027 2051
intro 2052
= 100 25
= 99 17
imp 2054 2055
= 115 8
= 114 5
imp 2057 2058
all 2059
spec 40 17 198
spec 2060 5 2061
spec 2056 1 2062
= 133 1
= 1086 1
spec 14 5 732
subst 2065 13 8 2066 198
subst 2064 42 8 2067 1129
mp 36 2063 2068
intro 2069
gen 2070
gen 2071
gen 2072
mp 47 2053 2073
intro 2074
+ 17 160
= 2076 968
imp 2077 37
imp 38 2078
all 2079
= 739 737
imp 2081 91
ind 38
subst 1709 737 1 743 198
subst 660 739 1 2084 991
intro 2085
mp 2082 2083 2086
= 1081 9
inj 25 8
law 2089
+ 99 6
= 2091 1
subst 2092 968 9 1877 198
= 1 2091
addS 17 1
law 2095
refl 2076
law 2097
subst 2094 2076 1081 2096 2098
subst 1084 2076 9 2093 2099
mp 2088 2090 2100
mp 36 198 2101
intro 2102
intro 2103
gen 2104
mp 2080 2087 2105
gen 2106
gen 2107
mp 41 2075 2108
intro 2109
+ 99 18
= 2111 1
+ 204 5
= 2113 1
+ 1661 1
+ 314 1
+ 17 100
= 2116 2117
spec 1217 17 1218
spec 2118 1 2119
= 2113 13
spec 1097 5 1098
refl 19
law 2123
subst 2121 18 1661 2122 2124
subst 2114 2115 31 2120 2125
= 1 2113
+ 204 1
+ 99 25
= 2128 2129
= 247 1614
all 2131
spec 23 17 198
spec 2132 5 2133
spec 2130 1 2134
subst 2127 19 20 2135 2124
subst 2112 19 31 2126 2136
gen 2137
gen 2138
gen 2139
mp 35 2110 2140
intro 2141
+ 17 13
+ 133 17
= 1 2144
spec 2132 1 2133
spec 1216 5 2146
refl 26
law 2148
subst 2145 26 2143 2147 2149
= 2111 100
refl 20
law 2152
subst 2151 8 13 1002 2153
subst 2112 2143 26 2150 2154
subst 2114 20 26 2155 2135
gen 2156
gen 2157
gen 2158
mp 30 2142 2159
intro 2160
+ 18 160
+ 17 968
= 2162 2163
imp 21 2164
all 2165
+ 8 0
+ 5 737
= 2167 2168
ind 21
+ 18 0
= 2171 1
= 18 25
= 1 739
refl 737
law 2175
subst 2174 737 1 743 2176
refl 8
law 2178
subst 2173 1 737 2177 2179
add0 8
law 2181
subst 2172 8 2168 2180 2182
mp 2169 2170 2183
+ 204 6
= 2185 1
s 19
s 2113
= 2188 1
s 20
s 2111
= 2191 1
+ 17 9
+ 99 1826
= 2194 100
= 1 982
subst 2196 968 9 1877 1050
refl 2193
law 2198
subst 2195 9 968 2197 2199
= 1 2194
addS 17 8
law 2202
subst 2201 2193 2190 2203 2199
subst 2192 2193 2163 2200 2204
= 2188 160
refl 2187
law 2207
subst 2206 19 20 198 2208
subst 2189 2190 2163 2205 2209
addS 18 1
law 2211
subst 2186 2187 2163 2210 2212
intro 2213
gen 2214
mp 2166 2184 2215
gen 2216
gen 2217
mp 24 2161 2218
intro 2219
+ 160 5
= 968 2221
imp 14 2222
all 2223
= 737 2
ind 14
= 1 248
refl 2
law 2228
subst 2227 2 1 1719 2229
subst 1707 1 2 2230 743
mp 2225 2226 2231
= 1826 1
s 13
+ 6 17
= 1 2235
spec 11 1 198
spec 10 5 2237
refl 2221
law 2239
subst 2236 2221 2234 2238 2240
= 1826 160
refl 9
law 2243
subst 2242 8 13 198 2244
subst 2233 2234 2221 2241 2245
subst 983 9 2221 2246 1877
intro 2247
gen 2248
mp 2224 2232 2249
gen 2250
mp 16 2220 2251
intro 2252
+ 6 160
s 968
= 2254 2255
imp 10 2256
all 2257
+ 160 0
= 2259 738
ind 10
+ 6 0
= 2262 1
subst 932 1 737 2177 957
add0 160
law 2265
subst 2263 160 738 2264 2266
mp 2260 2261 2267
+ 143 6
= 2269 1
s 7
s 984
= 2272 1
s 9
s 1826
= 2275 160
refl 2274
law 2277
subst 2276 9 968 2197 2278
= 2272 160
refl 2271
law 2281
subst 2280 7 9 198 2282
subst 2273 2274 2255 2279 2283
addS 6 1
law 2285
subst 2270 2271 2255 2284 2286
intro 2287
gen 2288
mp 2258 2268 2289
gen 2290
mp 12 2253 2291
intro 2292
+ 0 160
= 2294 160
imp 3 2295
all 2296
+ 0 0
= 2298 0
ind 3
add0 0
law 2301
mp 2299 2300 2302
+ 0 6
= 2304 1
s 2
s 248
= 2307 160
refl 2306
law 2309
subst 2308 2 1 198 2310
addS 0 1
law 2312
subst 2305 2306 160 2311 2313
intro 2314
gen 2315
mp 2297 2303 2316
mp 4 2293 2317"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, ((n0 * n3) = (n1 + n2))) → (∃ n3 : Nat, ((n0 * n3) = n2))))))) :=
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
