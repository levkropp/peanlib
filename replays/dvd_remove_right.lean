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
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 3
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
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
+ 5 17
= 194 212
imp 213 76
all 214
imp 215 76
* 114 1
= 217 17
imp 218 76
all 219
imp 220 76
= 217 18
imp 222 76
all 223
imp 224 76
= 217 5
imp 226 76
all 227
imp 228 76
imp 225 229
imp 221 230
v n5
* 232 1
= 233 17
imp 234 76
all 235
imp 236 76
= 233 18
imp 238 76
all 239
imp 240 76
= 233 5
imp 242 76
all 243
imp 244 76
imp 241 245
imp 237 246
all 247
hyp
spec 210 17 249
spec 248 1 250
spec 231 5 251
mp 206 252 249
= 25 42
spec 15 5 249
spec 254 1 255
subst 229 8 13 256 249
mp 216 253 257
intro 258
intro 259
gen 260
gen 261
gen 262
intro 263
+ 99 17
= 217 265
imp 266 76
all 267
= 233 99
imp 269 76
all 270
imp 271 76
+ 114 99
+ 273 1
= 274 114
imp 275 76
all 276
imp 277 76
= 17 0
v n6
* 280 1
= 281 5
imp 282 76
all 283
imp 284 76
= 1 99
refl 17
law 287
subst 286 17 0 249 288
spec 79 114 249
subst 285 0 17 289 290
intro 291
= 100 0
imp 293 76
all 294
imp 295 76
spec 192 17 249
+ 99 114
+ 298 1
+ 0 114
= 299 300
imp 301 76
all 302
imp 303 76
+ 114 5
+ 305 1
+ 0 5
= 306 307
imp 308 76
all 309
imp 310 76
= 115 0
imp 312 76
all 313
imp 314 76
imp 311 315
+ 232 5
+ 317 1
= 318 18
imp 319 76
all 320
imp 321 76
+ 232 1
= 323 17
imp 324 76
all 325
imp 326 76
imp 322 327
all 328
spec 141 17 249
spec 329 0 330
spec 316 99 331
= 274 300
imp 333 76
all 334
imp 335 76
= 299 273
imp 337 76
all 338
imp 339 76
+ 114 232
+ 341 1
+ 232 114
= 342 343
imp 344 76
all 345
imp 346 76
+ 343 1
= 348 5
imp 349 76
all 350
imp 351 76
= 342 5
imp 353 76
all 354
imp 355 76
imp 352 356
imp 347 357
+ 0 99
+ 232 280
+ 360 1
= 361 17
imp 362 76
all 363
imp 364 76
= 361 5
imp 366 76
all 367
imp 368 76
imp 95 369
imp 365 370
all 371
+ 17 99
spec 112 373 249
spec 372 265 374
spec 358 359 375
= 373 265
= 298 1
imp 378 356
spec 97 373 249
spec 379 265 380
= 1 273
+ 1 114
= 115 383
spec 15 99 249
spec 384 17 385
refl 265
law 387
subst 382 265 373 386 388
mp 377 381 389
mp 340 376 390
= 115 300
imp 392 76
all 393
imp 394 76
= 348 232
imp 396 76
all 397
imp 398 76
= 323 5
imp 400 76
all 401
imp 402 76
imp 403 352
imp 399 404
+ 280 232
+ 406 1
= 407 17
imp 408 76
all 409
imp 410 76
= 407 5
imp 412 76
all 413
imp 414 76
imp 95 415
imp 411 416
all 417
spec 112 265 249
spec 418 99 419
spec 405 359 420
mp 278 421 249
= 99 359
= 114 1
imp 424 403
spec 97 99 249
spec 425 359 426
= 1 300
spec 3 99 249
refl 359
law 430
subst 428 359 99 429 431
mp 423 427 432
mp 395 422 433
mp 336 391 434
mp 304 332 435
mp 296 297 436
mp 279 292 437
intro 438
* 232 5
+ 440 1
= 441 114
imp 442 76
all 443
imp 444 76
= 274 440
imp 446 76
all 447
imp 448 76
* 280 17
= 348 450
imp 451 76
all 452
imp 453 76
+ 450 1
= 455 5
imp 456 76
all 457
imp 458 76
imp 459 352
imp 454 460
spec 418 217 419
spec 461 99 462
= 265 217
= 273 1
imp 465 352
spec 97 265 249
spec 466 217 467
= 1 440
refl 217
law 470
subst 469 217 265 249 471
mp 464 468 472
mp 449 463 473
* 232 17
+ 475 1
= 476 114
imp 477 76
all 478
imp 479 76
= 441 475
imp 481 76
all 482
imp 483 76
* 280 99
= 455 485
imp 486 76
all 487
imp 488 76
+ 485 1
= 490 5
imp 491 76
all 492
imp 493 76
imp 494 459
imp 489 495
v n7
* 497 99
+ 498 1
= 499 17
imp 500 76
all 501
imp 502 76
= 499 5
imp 504 76
all 505
imp 506 76
imp 95 507
imp 503 508
all 509
* 114 5
spec 112 217 249
spec 510 511 512
spec 496 99 513
= 323 232
imp 515 76
all 516
imp 517 76
+ 280 1
= 519 280
imp 520 76
all 521
imp 522 76
* 280 5
= 455 524
imp 525 76
all 526
imp 527 76
imp 95 528
imp 523 529
+ 497 1
= 531 497
imp 532 76
all 533
imp 534 76
* 497 17
+ 536 1
* 497 5
= 537 538
imp 539 76
all 540
imp 541 76
imp 95 542
imp 535 543
all 544
v n8
+ 546 1
= 547 99
imp 548 76
all 549
imp 550 76
* 546 17
+ 552 1
= 553 122
imp 554 76
all 555
imp 556 76
imp 95 557
imp 551 558
all 559
all 560
spec 131 114 249
spec 561 114 562
spec 545 1 563
spec 530 5 564
spec 84 114 249
mp 518 565 566
imp 108 76
= 8 99
imp 569 76
all 570
imp 571 76
imp 568 572
spec 173 5 249
spec 573 1 574
mp 167 575 249
mp 171 567 576
mp 484 514 577
= 511 99
= 475 1
imp 580 494
spec 97 511 249
spec 581 99 582
mp 579 583 249
mp 480 578 584
mp 445 474 585
mp 278 439 586
mp 272 249 587
intro 588
= 281 114
imp 590 76
all 591
imp 592 76
spec 591 1 249
+ 114 233
= 595 273
+ 1 524
= 597 383
= 524 114
imp 598 599
+ 1 536
= 601 13
= 536 5
imp 602 603
all 604
spec 46 233 249
spec 605 99 606
spec 600 114 607
+ 232 524
= 609 1
+ 475 233
+ 485 524
= 612 1
* 232 25
* 280 133
= 615 1
= 615 281
refl 614
law 618
subst 617 25 5 249 619
subst 616 440 273 249 620
= 1 615
* 280 100
+ 485 281
= 623 624
* 497 8
* 497 1
+ 538 627
= 626 628
all 629
spec 67 232 249
spec 630 17 631
spec 625 1 632
subst 622 614 611 633 619
subst 613 614 273 621 634
= 609 597
= 1 485
refl 475
law 638
subst 637 475 114 249 639
refl 595
law 641
subst 636 114 475 640 642
subst 610 611 273 635 643
mp 596 608 644
mp 269 594 645
intro 646
mp 593 249 647
intro 648
gen 649
mp 94 249 650
intro 651
dne 652
mp 272 249 653
intro 654
mp 167 589 655
intro 656
dne 657
mp 272 249 658
intro 659
gen 660
mp 268 249 661
intro 662
dne 663
mp 221 249 664
intro 665
gen 666
mp 197 249 667
intro 668
dne 669
intro 670
intro 671
gen 672
gen 673
gen 674
mp 211 264 675
intro 676
spec 186 1 249
spec 185 0 678
mp 191 679 249
spec 89 1 249
mp 89 680 681
intro 682
gen 683
mp 193 677 684
intro 685
= 144 17
imp 687 76
all 688
imp 689 76
spec 156 5 249
s 99
+ 692 1
= 693 17
imp 694 76
all 695
imp 696 76
= 693 5
imp 698 76
all 699
imp 700 76
imp 95 701
imp 697 702
s 114
+ 704 1
= 705 17
imp 706 76
all 707
imp 708 76
= 705 5
imp 710 76
all 711
imp 712 76
imp 95 713
imp 709 714
all 715
spec 112 6 249
spec 716 1 717
spec 703 5 718
= 17 1
imp 720 76
imp 721 701
imp 108 722
spec 182 5 249
spec 723 1 724
mp 95 725 249
mp 175 726 249
mp 179 719 727
mp 171 728 249
mp 690 691 729
intro 730
dne 731
intro 732
intro 733
gen 734
gen 735
mp 187 686 736
intro 737
spec 165 1 249
mp 159 739 249
= 705 99
imp 741 76
all 742
imp 743 76
spec 742 1 249
+ 704 5
= 746 1
+ 114 17
= 1 748
refl 133
law 750
subst 749 133 17 249 751
subst 286 17 133 752 288
= 746 115
= 1 17
refl 5
law 756
subst 755 5 160 249 757
s 0
+ 1 99
+ 759 760
+ 99 160
+ 114 6
= 1 763
= 763 1
+ 759 1
+ 99 766
+ 759 5
+ 114 768
= 769 1
+ 759 100
+ 759 305
= 772 766
spec 384 1 385
refl 771
law 775
subst 773 100 760 774 776
+ 114 766
+ 759 115
= 778 779
+ 232 8
+ 5 323
= 781 782
all 783
spec 34 99 249
spec 784 759 785
spec 780 1 786
subst 770 771 761 777 787
= 763 115
= 6 1
+ 1 759
spec 15 1 249
spec 14 759 792
+ 5 759
= 1 794
= 794 1
+ 1 0
s 797
+ 5 0
s 799
= 800 160
add0 1
law 802
refl 798
law 804
subst 801 797 1 803 805
addS 1 0
law 807
subst 796 798 160 806 808
refl 791
law 810
subst 795 791 160 809 811
subst 790 791 766 793 812
refl 762
law 814
subst 789 160 766 813 815
subst 765 767 761 788 816
subst 764 762 761 817 815
+ 759 99
+ 819 1
+ 759 114
+ 821 5
= 822 1
+ 821 1
= 824 779
+ 768 1
+ 759 8
= 826 827
all 828
spec 23 759 249
spec 829 99 830
spec 825 1 831
subst 823 771 761 777 832
= 746 13
= 704 1
+ 99 759
spec 384 759 385
+ 114 759
= 1 838
= 838 1
+ 99 0
s 841
+ 114 0
s 843
= 844 160
add0 99
law 846
refl 842
law 848
subst 845 841 99 847 849
addS 99 0
law 851
subst 840 842 692 850 852
refl 836
law 854
subst 839 836 692 853 855
subst 835 836 819 837 856
refl 693
law 858
subst 834 692 819 857 859
subst 747 820 761 833 860
subst 747 761 762 818 861
subst 754 160 5 758 862
subst 747 133 17 753 863
mp 694 745 864
intro 865
mp 744 249 866
intro 867
gen 868
mp 163 740 869
intro 870
dne 871
mp 697 249 872
intro 873
= 99 1
= 99 100
= 1 5
refl 1
law 878
subst 877 1 0 249 879
= 1 841
+ 17 0
add0 17
law 883
refl 882
law 885
subst 881 882 17 884 886
subst 876 0 1 880 887
subst 875 25 5 249 888
mp 37 249 889
intro 890
dne 891
mp 697 249 892
intro 893
mp 159 874 894
intro 895
dne 896
mp 697 249 897
intro 898
gen 899
mp 94 249 900
intro 901
dne 902
intro 903
intro 904
gen 905
gen 906
mp 183 738 907
intro 908
imp 179 76
= 8 143
imp 911 76
all 912
imp 913 76
imp 910 914
all 915
imp 173 916
all 917
imp 89 76
imp 919 191
all 920
ind 173
mp 89 249 681
intro 923
dne 924
intro 925
gen 926
mp 921 922 927
= 25 692
imp 929 76
all 930
imp 931 76
= 8 704
imp 933 76
all 934
imp 935 76
spec 150 1 249
spec 149 17 937
= 115 5
imp 939 76
all 940
imp 941 76
imp 942 76
= 8 114
imp 944 76
all 945
imp 946 76
imp 943 947
spec 948 1 249
= 705 6
imp 950 76
all 951
imp 952 76
imp 942 953
spec 150 17 249
spec 954 1 955
mp 108 956 249
subst 713 160 5 758 957
mp 697 249 958
intro 959
mp 568 949 960
mp 572 938 961
subst 936 160 5 758 962
mp 932 249 963
intro 964
gen 965
mp 163 740 966
intro 967
dne 968
mp 914 249 969
intro 970
= 8 692
imp 972 76
all 973
imp 974 76
spec 89 6 249
subst 975 0 1 880 976
mp 914 249 977
intro 978
mp 159 971 979
intro 980
dne 981
intro 982
gen 983
intro 984
gen 985
mp 918 928 986
mp 174 909 987
intro 988
= 160 0
imp 990 76
= 6 160
imp 992 76
all 993
imp 994 76
imp 991 995
imp 165 996
all 997
= 0 0
imp 999 76
= 0 160
imp 1001 76
all 1002
imp 1003 76
imp 1000 1004
ind 165
refl 0
law 1007
mp 999 249 1008
intro 1009
dne 1010
intro 1011
mp 1005 1006 1012
= 160 160
spec 993 1 249
refl 160
law 1016
mp 1014 1015 1017
intro 1018
intro 1019
intro 1020
gen 1021
mp 998 1013 1022
mp 166 989 1023
intro 1024
nz 1
law 1026
+ 5 160
= 1028 799
+ 1 6
= 1030 797
= 6 0
imp 1031 1032
+ 1 143
= 1034 13
= 143 5
imp 1035 1036
all 1037
spec 46 160 249
spec 1038 0 1039
spec 1033 5 1040
+ 17 6
= 1042 1
+ 143 5
= 1044 1
= 1 882
add0 5
law 1047
refl 799
law 1049
subst 1046 799 5 1048 1050
subst 1045 5 799 1051 249
+ 759 13
= 1 1044
+ 759 17
+ 1055 5
= 1056 1
+ 759 18
= 1058 766
refl 827
law 1060
subst 1059 8 13 256 1061
+ 1055 1
+ 759 25
= 1063 1064
spec 829 5 830
spec 1065 1 1066
subst 1057 827 1053 1062 1067
= 1044 13
= 143 1
spec 254 759 255
+ 17 759
= 1 1072
= 1072 1
s 882
= 1075 160
refl 800
law 1077
subst 1076 799 5 1048 1078
addS 5 0
law 1080
subst 1074 800 6 1079 1081
refl 794
law 1083
subst 1073 794 6 1082 1084
subst 1070 794 768 1071 1085
refl 7
law 1087
subst 1069 6 768 1086 1088
subst 1045 826 1053 1068 1089
subst 1054 7 1053 1090 1088
+ 5 766
+ 17 768
= 1093 1
+ 17 766
= 1095 1064
+ 99 8
+ 5 100
= 1097 1098
all 1099
spec 34 5 249
spec 1100 759 1101
spec 1096 1 1102
subst 1094 827 1053 1062 1103
= 1042 25
refl 1028
law 1106
subst 1105 160 766 813 1107
subst 1043 1092 1053 1104 1108
subst 1043 1053 7 1091 1109
subst 1043 7 799 1052 1110
mp 1029 1041 1111
mp 990 1027 1112
mp 76 249 1113
intro 1114
gen 1115
mp 154 249 1116
intro 1117
dne 1118
intro 1119
gen 1120
mp 157 1025 1121
intro 1122
= 693 143
imp 1124 76
all 1125
imp 1126 76
spec 1125 1 249
+ 692 5
= 1129 160
= 1 133
refl 25
law 1132
subst 1131 25 5 249 1133
subst 755 5 25 1134 757
= 1129 1
+ 759 42
s 25
s 133
= 1 1139
= 1139 1
+ 42 759
+ 5 99
+ 1143 759
= 1144 1
+ 1 1055
= 1092 827
spec 34 1 249
spec 33 759 1148
spec 1147 17 1149
+ 1 1072
+ 5 836
= 1152 8
= 100 760
spec 15 17 249
spec 1154 759 1155
refl 1151
law 1157
subst 1153 1072 1055 1156 1158
+ 1143 1
= 1160 1098
spec 23 1 249
spec 22 17 1162
spec 1161 759 1163
subst 1145 1151 1146 1159 1164
subst 1145 1146 1137 1150 1165
s 42
= 1 1144
+ 42 0
s 1169
+ 1143 0
s 1171
= 1172 160
add0 42
law 1174
refl 1170
law 1176
subst 1173 1169 42 1175 1177
addS 42 0
law 1179
subst 1145 1170 1167 1178 1180
refl 1142
law 1182
subst 1168 1142 1167 1181 1183
= 1139 160
spec 1154 1 1155
refl 1138
law 1187
subst 1185 25 42 1186 1188
subst 1141 1167 1142 1184 1189
subst 1141 1142 1137 1166 1190
subst 1140 1138 1137 1191 1188
+ 819 5
= 1193 1
+ 759 133
= 1195 766
refl 1064
law 1197
subst 1196 25 42 1186 1198
= 820 771
spec 829 17 830
spec 1200 1 1201
subst 1194 1064 1137 1199 1202
= 1129 13
= 692 1
= 1 836
= 836 1
= 842 160
refl 1075
law 1209
subst 1208 882 17 884 1210
addS 17 0
law 1212
subst 1207 1075 143 1211 1213
refl 1072
law 1215
subst 1206 1072 143 1214 1216
subst 1205 1072 1055 1156 1217
refl 144
law 1219
subst 1204 143 1055 1218 1220
subst 1136 1063 1137 1203 1221
subst 1136 1137 1138 1192 1222
subst 1130 25 5 1135 1223
mp 145 1128 1224
intro 1225
mp 1127 249 1226
intro 1227
gen 1228
mp 94 249 1229
intro 1230
dne 1231
intro 1232
gen 1233
gen 1234
mp 151 1123 1235
intro 1236
spec 117 1 249
+ 100 5
= 1239 18
= 306 100
= 305 99
imp 1241 1242
+ 232 17
+ 1244 1
= 1245 8
= 1244 5
imp 1246 1247
all 1248
spec 40 100 249
spec 1249 17 1250
spec 1243 5 1251
+ 305 17
= 1253 1
+ 1 1143
+ 748 5
= 1 1256
= 1256 1
+ 17 114
+ 1259 5
= 1260 1
+ 5 760
spec 1100 1 1101
spec 32 99 1263
+ 17 305
= 1265 25
refl 1098
law 1267
subst 1266 100 760 774 1268
+ 1259 1
+ 17 115
= 1270 1271
= 134 1097
all 1273
spec 23 5 249
spec 1274 99 1275
spec 1272 1 1276
subst 1261 1098 1262 1269 1277
subst 1261 1262 1255 1264 1278
= 1256 13
spec 384 5 385
refl 134
law 1282
subst 1280 133 1143 1281 1283
subst 1258 1160 1255 1279 1284
subst 1257 134 1255 1285 1283
+ 760 5
+ 5 114
+ 1288 17
= 1289 1
+ 1 133
+ 5 748
= 1292 8
refl 1291
law 1294
subst 1293 133 1143 1281 1295
+ 1288 1
+ 5 115
= 1297 1298
spec 22 99 1162
spec 1299 5 1300
subst 1290 1291 1255 1296 1301
= 1253 42
refl 1239
law 1304
subst 1303 100 760 774 1305
subst 1254 1287 1255 1302 1306
subst 1254 1255 134 1286 1307
subst 1254 134 18 249 1308
mp 1240 1252 1309
mp 101 1238 1310
intro 1311
mp 119 249 1312
intro 1313
gen 1314
mp 137 249 1315
intro 1316
dne 1317
intro 1318
gen 1319
gen 1320
gen 1321
mp 142 1237 1322
intro 1323
* 232 99
+ 1325 1
= 1326 120
imp 1327 76
all 1328
imp 1329 76
* 280 114
+ 1331 1
= 1332 1325
imp 1333 76
all 1334
imp 1335 76
* 5 99
+ 1337 217
+ 1325 1338
= 1339 120
spec 1334 1338 249
* 17 114
+ 1342 57
+ 1331 1343
* 1 99
= 1344 1345
= 1 232
+ 280 17
= 1 1348
refl 317
law 1350
subst 1349 317 114 249 1351
refl 114
law 1353
subst 1347 114 317 1352 1354
* 1348 5
+ 1342 1356
+ 1331 1357
* 1348 1
= 1358 1359
= 1 305
refl 100
law 1362
subst 1361 100 17 249 1363
subst 286 17 100 1364 288
= 1358 1
* 1 232
* 99 232
+ 1337 1368
+ 1367 1369
+ 57 1370
* 317 100
* 1348 305
= 1 1373
= 1373 1
+ 5 232
* 1376 760
+ 17 280
* 1378 1288
= 1379 1
+ 57 1337
+ 1367 1368
+ 1381 1382
* 5 17
+ 1384 1342
* 5 280
* 114 280
+ 1386 1387
+ 1385 1388
= 1389 1
+ 1337 1382
+ 57 1391
+ 1342 1388
+ 1384 1393
+ 1384 1
= 1394 1395
+ 1386 1
+ 1342 1397
+ 1342 1
+ 1386 1399
= 1398 1400
+ 1368 8
+ 1368 1
+ 5 1403
= 1402 1404
all 1405
spec 34 1337 249
spec 1406 1367 1407
spec 1401 1368 1408
refl 1392
law 1410
subst 1396 1391 1370 1409 1411
+ 1385 1
+ 1384 1399
= 1413 1414
* 17 99
+ 1416 5
+ 1417 1
+ 1416 8
= 1418 1419
all 1420
spec 23 57 249
spec 1421 1337 1422
spec 1415 1382 1423
subst 1390 1392 1371 1412 1424
* 5 760
* 232 760
+ 1426 1427
* 17 1288
* 280 1288
+ 1429 1430
= 1431 1
+ 1381 1427
+ 1385 1430
= 1434 1413
= 1430 1
+ 233 1325
+ 524 1331
= 1438 1
+ 1367 1325
+ 1386 1331
= 1441 1397
* 1 280
= 281 1443
spec 59 232 249
spec 1444 99 1445
refl 1440
law 1447
subst 1442 1325 1368 1446 1448
+ 1 1331
= 1438 1450
spec 1444 1 1445
refl 1437
law 1453
subst 1451 233 1367 1452 1454
subst 1439 1440 1382 1449 1455
* 280 8
+ 524 281
= 1457 1458
spec 630 1 631
spec 1459 99 1460
subst 1436 1437 1382 1456 1461
refl 1433
law 1463
subst 1435 1427 1382 1462 1464
+ 1 1430
= 1431 1466
= 1429 1
+ 52 1337
+ 62 1342
+ 1 1342
= 1470 1471
* 1 17
= 63 1473
spec 59 5 249
spec 1474 1 1475
refl 1469
law 1477
subst 1472 52 57 1476 1478
* 99 8
+ 122 194
= 1480 1481
all 1482
spec 67 5 249
spec 1483 1 1484
spec 65 99 1485
subst 1468 1469 1381 1479 1486
refl 1428
law 1488
subst 1467 1426 1381 1487 1489
subst 1432 1433 1383 1465 1490
* 1378 1
+ 63 281
= 1492 1493
* 133 1
+ 194 52
= 1495 1496
all 1497
spec 73 5 249
spec 1498 232 1499
spec 1494 760 1500
subst 1380 1428 1383 1491 1501
subst 1380 1383 1371 1425 1502
* 1376 100
* 1378 305
= 1505 1492
refl 1504
law 1507
subst 1506 100 760 774 1508
* 1 305
= 1373 1510
+ 1 280
= 519 1512
spec 15 232 249
spec 1513 5 1514
refl 1372
law 1516
subst 1511 317 1376 1515 1517
subst 1375 1504 1377 1509 1518
subst 1375 1377 1371 1503 1519
subst 1374 1372 1371 1520 1517
+ 1367 1337
+ 57 1522
+ 1368 1523
+ 1386 1342
+ 1384 1525
+ 1387 1526
= 1527 1
+ 1368 1522
+ 57 1529
+ 1387 1525
+ 1384 1531
= 1532 1395
= 1531 1
+ 1368 1337
+ 1367 1535
+ 1387 1342
+ 1386 1537
= 1538 1397
+ 1387 1
+ 1 1387
= 1540 1541
spec 15 1368 249
spec 1542 1337 1543
refl 1536
law 1545
subst 1539 1535 1369 1544 1546
+ 1387 1397
+ 1386 1540
= 1548 1549
* 232 497
+ 1551 8
+ 1551 1
+ 5 1553
= 1552 1554
all 1555
spec 34 1368 249
spec 1556 1367 1557
spec 1550 1337 1558
subst 1534 1536 1370 1547 1559
refl 1530
law 1561
subst 1533 1529 1370 1560 1562
+ 1387 1395
+ 1384 1540
= 1564 1565
spec 1556 57 1557
spec 1566 1522 1567
subst 1528 1530 1371 1563 1568
* 317 1
+ 1337 1570
+ 1368 1571
+ 1387 1357
= 1573 1540
= 1357 1
+ 57 1367
+ 1337 1576
+ 1384 1386
+ 1342 1578
= 1579 1
+ 1337 1367
+ 57 1581
+ 1342 1386
+ 1384 1583
= 1584 1395
= 1399 1471
spec 15 1337 249
spec 1586 1367 1587
refl 1582
law 1589
subst 1585 1581 1522 1588 1590
+ 1342 1395
= 1592 1414
spec 1406 57 1407
spec 1593 1367 1594
subst 1580 1582 1523 1591 1595
= 1357 1399
= 1356 1
* 1376 1
* 1378 5
= 1600 1
+ 52 233
+ 62 524
= 1603 1
+ 57 233
+ 1384 524
= 1606 1395
refl 1605
law 1608
subst 1607 233 1367 1452 1609
= 1603 597
refl 1602
law 1612
subst 1611 52 57 1476 1613
subst 1604 1605 1576 1610 1614
spec 1494 1 1500
subst 1601 1602 1576 1615 1616
= 1356 57
refl 1570
law 1619
subst 1618 317 1376 1515 1620
subst 1598 1599 1576 1617 1621
refl 1571
law 1623
subst 1597 1570 1576 1622 1624
subst 1575 1577 1523 1596 1625
refl 1572
law 1627
subst 1574 1571 1523 1626 1628
+ 1 1357
= 1358 1630
+ 1325 1571
refl 1632
law 1633
subst 1631 1325 1368 1446 1634
subst 1366 1572 1524 1629 1635
subst 1366 1524 1371 1569 1636
subst 1366 1371 1372 1521 1637
subst 1360 100 17 1365 1638
subst 1346 317 114 1355 1639
mp 1340 1341 1640
intro 1641
mp 1336 249 1642
intro 1643
gen 1644
mp 103 249 1645
intro 1646
dne 1647
mp 1330 249 1648
intro 1649
gen 1650
mp 118 249 1651
intro 1652
dne 1653
intro 1654
intro 1655
gen 1656
gen 1657
gen 1658
gen 1659
mp 132 1324 1660
intro 1661
= 115 17
imp 1663 76
all 1664
imp 1665 76
= 323 99
imp 1667 76
all 1668
imp 1669 76
+ 114 8
= 1671 17
spec 1668 8 249
+ 232 18
= 1674 1
= 1674 13
= 1 114
= 1 1244
refl 305
law 1679
subst 1678 305 99 249 1680
refl 99
law 1682
subst 1677 99 305 1681 1683
+ 1 1288
+ 1244 5
= 1 1686
= 1686 1
+ 17 232
+ 1689 5
= 1690 1
+ 5 383
spec 32 114 1263
+ 17 317
= 1694 25
+ 1 232
= 323 1696
spec 15 114 249
spec 1697 1 1698
refl 1298
law 1700
subst 1695 115 383 1699 1701
+ 1689 1
+ 17 323
= 1703 1704
spec 1274 114 1275
spec 1705 1 1706
subst 1691 1298 1692 1702 1707
subst 1691 1692 1685 1693 1708
= 1686 13
spec 1697 5 1698
refl 306
law 1712
subst 1710 305 1288 1711 1713
subst 1688 1297 1685 1709 1714
subst 1687 306 1685 1715 1713
+ 114 13
+ 232 212
= 1718 1
+ 1 305
+ 5 1244
= 1721 8
refl 1720
law 1723
subst 1722 305 1288 1711 1724
+ 280 8
+ 5 519
= 1726 1727
all 1728
spec 34 114 249
spec 1729 1 1730
spec 783 5 1731
subst 1719 1720 1685 1725 1732
= 1674 323
refl 1671
law 1735
subst 1734 8 13 256 1736
subst 1675 1717 1685 1733 1737
subst 1675 1685 306 1716 1738
subst 1676 305 99 1684 1739
subst 1675 100 17 1365 1740
mp 1672 1673 1741
intro 1742
mp 1670 249 1743
intro 1744
gen 1745
mp 103 249 1746
intro 1747
dne 1748
mp 1666 249 1749
intro 1750
gen 1751
mp 103 249 1752
intro 1753
dne 1754
intro 1755
intro 1756
gen 1757
gen 1758
gen 1759
mp 113 1662 1760
intro 1761
= 799 1
spec 93 0 249
= 882 1
subst 1765 5 1 249 1048
mp 1763 1764 1766
intro 1767
intro 1768
gen 1769
gen 1770
mp 98 1762 1771
intro 1772
spec 87 1 249
spec 3 1 249
mp 3 1774 1775
intro 1776
gen 1777
mp 90 1773 1778
intro 1779
= 797 1
spec 82 0 249
mp 1781 1782 803
intro 1783
gen 1784
mp 85 1780 1785
intro 1786
* 1 0
= 1788 0
spec 77 0 249
mul0 1
law 1791
mp 1789 1790 1792
intro 1793
gen 1794
mp 80 1787 1795
intro 1796
* 265 5
= 1798 1
* 1 18
* 5 265
= 1801 1
+ 1473 57
+ 1337 1384
= 1804 1
+ 63 57
+ 122 1384
+ 122 1
= 1807 1808
spec 59 1 249
spec 58 5 1810
refl 1806
law 1812
subst 1809 57 52 1811 1813
+ 1 1384
= 1804 1815
spec 58 17 1810
refl 1803
law 1818
subst 1816 1473 63 1817 1819
subst 1805 1806 70 1814 1820
* 5 100
+ 1337 52
= 1822 1823
spec 67 1 249
spec 66 17 1825
spec 1824 5 1826
subst 1802 1803 70 1821 1827
* 265 1
* 1 265
= 1829 1830
spec 59 18 249
spec 1831 1 1832
subst 1799 1800 70 1828 1833
gen 1834
gen 1835
gen 1836
mp 74 1797 1837
intro 1838
* 17 1028
* 17 160
+ 62 1841
= 1840 1842
imp 65 1843
all 1844
* 5 797
* 5 0
+ 52 1847
= 1846 1848
ind 65
* 17 799
= 1851 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1855 1856
* 17 0
= 1 1858
mul0 5
law 1860
refl 1847
law 1862
subst 1859 1847 0 1861 1863
refl 1854
law 1865
subst 1857 0 1847 1864 1866
= 1 1855
add0 52
law 1869
subst 1868 1854 52 1870 1866
subst 1853 1854 1848 1867 1871
= 1851 63
refl 1846
law 1874
subst 1873 797 1 803 1875
subst 1852 52 1848 1872 1876
mp 1849 1850 1877
* 99 1042
= 1879 1
* 17 9
s 18
* 99 1882
= 1883 1
+ 61 17
* 99 18
+ 1886 99
= 1887 1
+ 64 17
* 99 17
+ 1890 122
+ 1891 99
= 1892 1
+ 63 17
+ 62 1894
+ 122 99
+ 1890 1896
+ 1890 1
= 1897 1898
* 99 6
= 1 1900
mulS 17 1
law 1902
refl 1841
law 1904
subst 1901 1841 1894 1903 1905
refl 1895
law 1907
subst 1899 1894 1841 1906 1908
+ 1891 1
+ 1890 1808
= 1910 1911
* 114 99
+ 1913 5
+ 1914 1
+ 1913 8
= 1915 1916
all 1917
spec 23 62 249
spec 1918 63 1919
spec 1912 17 1920
subst 1893 1895 1842 1909 1921
= 1887 760
refl 1885
law 1924
subst 1923 61 64 249 1925
subst 1888 1889 1842 1922 1926
mulS 17 8
law 1928
subst 1884 1885 1842 1927 1929
= 1879 194
addS 5 1
law 1932
refl 1840
law 1934
subst 1931 1028 9 1933 1935
subst 1880 1881 1842 1930 1936
intro 1937
gen 1938
mp 1845 1878 1939
gen 1940
gen 1941
mp 68 1839 1942
intro 1943
* 5 160
* 160 5
= 1945 1946
imp 58 1947
all 1948
= 1788 48
ind 58
= 1847 1
* 0 5
= 1 1953
spec 49 1 249
refl 48
law 1956
subst 1954 48 0 1955 1957
subst 1952 0 48 1958 1792
mp 1950 1951 1959
* 17 6
= 1961 1
+ 52 5
+ 62 17
= 1964 1
+ 57 5
* 6 17
= 1 1967
spec 55 1 249
spec 54 5 1969
refl 1946
law 1971
subst 1968 1946 1966 1970 1972
= 1964 42
refl 1963
law 1975
subst 1974 52 57 249 1976
subst 1965 1966 1946 1973 1977
mulS 5 1
law 1979
subst 1962 1963 1946 1978 1980
intro 1981
gen 1982
mp 1949 1960 1983
gen 1984
mp 60 1944 1985
intro 1986
* 6 160
+ 1945 160
= 1988 1989
imp 54 1990
all 1991
* 160 0
+ 1788 0
= 1993 1994
ind 54
* 6 0
= 1997 1
= 0 1
+ 1847 0
= 1 2000
add0 1788
law 2002
refl 1994
law 2004
subst 2001 1994 1788 2003 2005
= 1 1847
refl 1788
law 2008
subst 2007 1788 0 1792 2009
subst 1999 1788 1994 2006 2010
mul0 160
law 2012
subst 1998 0 1994 2011 2013
mp 1995 1996 2014
* 143 6
= 2016 1
+ 51 6
* 143 5
+ 2019 143
= 2020 1
+ 53 6
+ 62 5
+ 2023 143
= 2024 1
+ 53 5
s 2026
+ 2023 17
s 2028
= 2029 1
+ 1963 1
s 2031
+ 1964 5
s 2033
= 2034 1
+ 1963 160
+ 1964 6
= 2037 1030
= 1 1961
refl 1945
law 2040
subst 2039 1945 1963 1980 2041
refl 2036
law 2043
subst 2038 1963 1945 2042 2044
= 1 2037
addS 1963 1
law 2047
subst 2046 2036 2032 2048 2044
subst 2035 2036 1989 2045 2049
= 2029 160
+ 2023 1
+ 1856 5
= 2052 2053
+ 1890 5
+ 2055 1
+ 1898 5
= 2056 2057
all 2058
spec 29 52 249
spec 2059 1 2060
spec 2054 5 2061
refl 2027
law 2063
subst 2051 2026 2031 2062 2064
subst 2030 2032 1989 2050 2065
addS 53 5
law 2067
subst 2025 2027 1989 2066 2068
= 2020 1034
refl 2018
law 2071
subst 2070 51 53 249 2072
subst 2021 2022 1989 2069 2073
mulS 6 1
law 2075
subst 2017 2018 1989 2074 2076
intro 2077
gen 2078
mp 1992 2015 2079
gen 2080
mp 56 1987 2081
intro 2082
* 0 160
= 2084 0
imp 49 2085
all 2086
* 0 0
= 2088 0
ind 49
mul0 0
law 2091
mp 2089 2090 2092
* 0 6
= 2094 1
+ 48 0
+ 1953 0
= 2097 1
add0 48
law 2099
subst 2098 48 0 249 2100
mulS 0 1
law 2102
subst 2095 2096 0 2101 2103
intro 2104
gen 2105
mp 2087 2093 2106
mp 50 2083 2107
intro 2108
= 100 25
= 99 17
imp 2110 2111
= 115 8
= 114 5
imp 2113 2114
all 2115
spec 40 17 249
spec 2116 5 2117
spec 2112 1 2118
= 133 1
= 1143 1
spec 14 5 792
subst 2121 13 8 2122 249
subst 2120 42 8 2123 1186
mp 36 2119 2124
intro 2125
gen 2126
gen 2127
gen 2128
mp 47 2109 2129
intro 2130
+ 17 160
= 2132 1028
imp 2133 37
imp 38 2134
all 2135
= 799 797
imp 2137 91
ind 38
subst 1765 797 1 803 249
subst 720 799 1 2140 1051
intro 2141
mp 2138 2139 2142
= 1138 9
inj 25 8
law 2145
+ 99 6
= 2147 1
subst 2148 1028 9 1933 249
= 1 2147
addS 17 1
law 2151
refl 2132
law 2153
subst 2150 2132 1138 2152 2154
subst 1141 2132 9 2149 2155
mp 2144 2146 2156
mp 36 249 2157
intro 2158
intro 2159
gen 2160
mp 2136 2143 2161
gen 2162
gen 2163
mp 41 2131 2164
intro 2165
+ 99 18
= 2167 1
+ 265 5
= 2169 1
+ 212 1
+ 373 1
+ 17 100
= 2172 2173
spec 1274 17 1275
spec 2174 1 2175
= 2169 13
spec 1154 5 1155
refl 19
law 2179
subst 2177 18 212 2178 2180
subst 2170 2171 31 2176 2181
= 1 2169
+ 265 1
+ 99 25
= 2184 2185
= 306 1671
all 2187
spec 23 17 249
spec 2188 5 2189
spec 2186 1 2190
subst 2183 19 20 2191 2180
subst 2168 19 31 2182 2192
gen 2193
gen 2194
gen 2195
mp 35 2166 2196
intro 2197
+ 17 13
+ 133 17
= 1 2200
spec 2188 1 2189
spec 1273 5 2202
refl 26
law 2204
subst 2201 26 2199 2203 2205
= 2167 100
refl 20
law 2208
subst 2207 8 13 256 2209
subst 2168 2199 26 2206 2210
subst 2170 20 26 2211 2191
gen 2212
gen 2213
gen 2214
mp 30 2198 2215
intro 2216
+ 18 160
+ 17 1028
= 2218 2219
imp 21 2220
all 2221
+ 8 0
+ 5 797
= 2223 2224
ind 21
+ 18 0
= 2227 1
= 18 25
= 1 799
refl 797
law 2231
subst 2230 797 1 803 2232
refl 8
law 2234
subst 2229 1 797 2233 2235
add0 8
law 2237
subst 2228 8 2224 2236 2238
mp 2225 2226 2239
+ 265 6
= 2241 1
s 19
s 2169
= 2244 1
s 20
s 2167
= 2247 1
+ 17 9
+ 99 1882
= 2250 100
= 1 1042
subst 2252 1028 9 1933 1107
refl 2249
law 2254
subst 2251 9 1028 2253 2255
= 1 2250
addS 17 8
law 2258
subst 2257 2249 2246 2259 2255
subst 2248 2249 2219 2256 2260
= 2244 160
refl 2243
law 2263
subst 2262 19 20 249 2264
subst 2245 2246 2219 2261 2265
addS 18 1
law 2267
subst 2242 2243 2219 2266 2268
intro 2269
gen 2270
mp 2222 2240 2271
gen 2272
gen 2273
mp 24 2217 2274
intro 2275
+ 160 5
= 1028 2277
imp 14 2278
all 2279
= 797 2
ind 14
= 1 307
refl 2
law 2284
subst 2283 2 1 1775 2285
subst 1763 1 2 2286 803
mp 2281 2282 2287
= 1882 1
s 13
+ 6 17
= 1 2291
spec 11 1 249
spec 10 5 2293
refl 2277
law 2295
subst 2292 2277 2290 2294 2296
= 1882 160
refl 9
law 2299
subst 2298 8 13 249 2300
subst 2289 2290 2277 2297 2301
subst 1043 9 2277 2302 1933
intro 2303
gen 2304
mp 2280 2288 2305
gen 2306
mp 16 2276 2307
intro 2308
+ 6 160
s 1028
= 2310 2311
imp 10 2312
all 2313
+ 160 0
= 2315 798
ind 10
+ 6 0
= 2318 1
subst 992 1 797 2233 1017
add0 160
law 2321
subst 2319 160 798 2320 2322
mp 2316 2317 2323
+ 143 6
= 2325 1
s 7
s 1044
= 2328 1
s 9
s 1882
= 2331 160
refl 2330
law 2333
subst 2332 9 1028 2253 2334
= 2328 160
refl 2327
law 2337
subst 2336 7 9 249 2338
subst 2329 2330 2311 2335 2339
addS 6 1
law 2341
subst 2326 2327 2311 2340 2342
intro 2343
gen 2344
mp 2314 2324 2345
gen 2346
mp 12 2309 2347
intro 2348
+ 0 160
= 2350 160
imp 3 2351
all 2352
+ 0 0
= 2354 0
ind 3
add0 0
law 2357
mp 2355 2356 2358
+ 0 6
= 2360 1
s 2
s 307
= 2363 160
refl 2362
law 2365
subst 2364 2 1 249 2366
addS 0 1
law 2368
subst 2361 2362 160 2367 2369
intro 2370
gen 2371
mp 2353 2359 2372
mp 4 2349 2373"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n2)) → ((∃ n3 : Nat, ((n0 * n3) = (n1 + n2))) → (∃ n3 : Nat, ((n0 * n3) = n1))))))) :=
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
