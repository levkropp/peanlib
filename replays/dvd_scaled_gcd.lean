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
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n6
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
v n2
* 38 3
= 15 39
imp 40 5
all 41
imp 42 5
* 38 9
= 15 44
imp 45 5
all 46
imp 47 5
* 38 0
= 15 49
imp 50 5
all 51
imp 52 5
imp 48 53
imp 43 54
imp 37 55
all 56
all 57
all 58
all 59
all 60"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
imp 218 86
all 233
imp 234 86
imp 235 193
all 236
= 56 17
imp 238 86
all 239
imp 240 86
imp 241 241
imp 94 242
all 243
imp 244 86
imp 89 245
imp 246 86
imp 247 86
imp 94 248
imp 249 86
all 250
+ 51 1
= 252 5
imp 253 86
all 254
imp 255 86
imp 256 199
all 257
= 252 6
imp 259 86
all 260
imp 261 86
all 262
s 114
= 7 264
imp 265 86
all 266
imp 267 86
* 264 1
+ 269 5
= 270 17
imp 271 86
all 272
imp 273 86
imp 274 86
imp 268 275
imp 276 86
imp 277 86
all 278
imp 279 86
all 280
all 281
= 7 114
imp 283 86
all 284
imp 285 86
+ 66 1
= 287 114
imp 288 86
imp 286 289
imp 290 86
imp 291 86
all 292
imp 293 86
imp 294 86
all 295
imp 296 86
imp 256 297
all 298
all 299
= 17 0
= 1 114
imp 301 302
= 252 114
imp 304 86
all 305
imp 306 86
* 114 1
+ 308 5
= 309 129
imp 310 86
all 311
imp 312 86
imp 313 86
imp 286 314
imp 315 86
imp 307 316
imp 317 86
imp 303 318
imp 319 86
imp 291 320
all 321
all 322
all 323
all 324
= 5 0
= 1 17
imp 326 327
= 252 17
imp 329 86
all 330
imp 331 86
= 7 17
imp 333 86
all 334
imp 335 86
+ 67 5
= 337 114
imp 338 86
all 339
imp 340 86
imp 341 86
imp 336 342
imp 343 86
imp 332 344
imp 345 86
imp 328 346
imp 347 86
imp 348 86
all 349
imp 350 86
all 351
all 352
imp 175 110
all 354
all 355
= 56 114
imp 357 86
all 358
imp 359 86
= 56 129
imp 361 86
all 362
imp 363 86
imp 360 241
imp 364 365
all 366
imp 367 86
imp 241 368
imp 369 86
imp 370 86
imp 360 371
imp 372 86
imp 364 241
imp 360 374
all 375
imp 376 86
imp 360 377
imp 378 86
imp 379 86
imp 241 380
imp 381 86
imp 373 382
all 383
all 384
all 385
= 308 17
imp 387 86
all 388
imp 389 86
= 308 18
imp 391 86
all 392
imp 393 86
= 308 5
imp 395 86
all 396
imp 397 86
imp 394 398
imp 390 399
all 400
all 401
all 402
imp 394 390
imp 398 404
all 405
all 406
all 407
+ 17 150
+ 0 308
= 409 410
imp 411 86
all 412
imp 413 86
imp 414 86
all 415
imp 416 86
= 67 5
imp 418 86
all 419
imp 420 86
imp 417 421
all 422
all 423
v n5
* 425 5
+ 129 426
* 425 1
+ 114 428
= 427 429
imp 430 86
all 431
imp 432 86
imp 433 86
all 434
imp 435 86
+ 114 426
+ 17 428
= 437 438
imp 439 86
all 440
imp 441 86
imp 442 86
all 443
imp 444 86
= 427 438
imp 446 86
all 447
imp 448 86
imp 449 86
all 450
imp 451 86
imp 445 452
imp 436 453
all 454
all 455
all 456
all 457
* 129 5
+ 114 459
* 129 1
+ 17 461
= 460 462
imp 463 86
all 464
imp 465 86
imp 466 86
all 467
imp 468 86
+ 17 459
+ 114 461
= 470 471
imp 472 86
all 473
imp 474 86
imp 475 86
all 476
imp 477 86
imp 469 478
all 479
all 480
all 481
= 461 114
imp 483 86
all 484
imp 485 86
imp 469 445
imp 486 487
all 488
all 489
all 490
all 491
imp 421 417
all 493
all 494
= 56 425
imp 496 86
all 497
imp 498 86
imp 499 241
imp 364 500
all 501
imp 502 86
imp 364 503
imp 504 86
imp 505 86
imp 360 506
imp 507 86
imp 360 500
all 509
imp 510 86
imp 364 511
imp 512 86
imp 513 86
imp 241 514
imp 515 86
imp 508 516
imp 436 517
all 518
all 519
all 520
all 521
imp 301 326
= 7 129
imp 524 86
all 525
imp 526 86
* 114 17
+ 528 1
= 529 129
imp 530 86
imp 527 531
imp 532 86
imp 533 86
all 534
imp 535 86
imp 307 536
imp 537 86
imp 523 538
imp 539 86
imp 291 540
all 541
all 542
all 543
all 544
imp 326 193
imp 332 294
imp 547 86
imp 546 548
imp 549 86
imp 550 86
all 551
imp 552 86
all 553
all 554
imp 202 336
all 556
all 557
s 129
+ 559 1
s 425
= 560 561
imp 562 86
all 563
imp 564 86
* 559 5
+ 566 114
= 567 425
* 559 1
+ 569 17
= 570 425
imp 571 206
imp 568 572
imp 565 573
all 574
all 575
all 576
all 577
all 578
all 579
+ 264 1
= 581 425
imp 582 86
all 583
imp 584 86
* 129 114
+ 586 17
= 587 425
imp 588 86
imp 585 589
imp 590 86
= 7 425
imp 592 86
all 593
imp 594 86
+ 459 1
= 596 425
imp 597 86
imp 595 598
imp 599 86
= 114 5
= 17 1
imp 602 86
imp 601 603
imp 604 86
imp 600 605
imp 591 606
all 607
all 608
all 609
all 610
all 611
all 612
imp 320 291
imp 540 614
imp 307 615
all 616
all 617
all 618
all 619
imp 320 288
imp 540 621
all 622
all 623
all 624
all 625
+ 129 308
= 409 627
imp 628 86
all 629
imp 630 86
imp 631 86
all 632
imp 633 86
imp 348 634
all 635
all 636
all 637
= 114 0
= 5 17
imp 639 640
= 252 129
imp 642 86
all 643
imp 644 86
= 171 129
imp 646 86
all 647
imp 648 86
+ 461 17
= 650 114
imp 651 86
all 652
imp 653 86
imp 654 86
imp 649 655
imp 656 86
imp 645 657
imp 658 86
imp 641 659
imp 660 86
imp 499 374
all 662
imp 663 86
imp 360 664
imp 665 86
imp 666 86
imp 364 667
imp 668 86
imp 516 669
imp 661 670
all 671
all 672
all 673
all 674
= 25 114
imp 676 86
all 677
imp 678 86
imp 373 86
all 680
imp 681 86
imp 679 682
all 683
all 684
all 685
all 682
all 687
imp 421 398
imp 390 689
all 690
all 691
all 692
* 528 1
= 694 150
imp 695 86
all 696
imp 697 86
imp 421 698
all 699
all 700
all 701
imp 301 86
imp 698 421
imp 703 704
all 705
all 706
all 707
imp 326 86
* 17 114
= 56 710
imp 711 86
all 712
imp 713 86
hyp
v n6
* 114 716
= 56 717
imp 718 86
all 719
imp 720 86
* 114 425
= 56 722
imp 723 86
all 724
imp 725 86
v n7
* 129 727
= 56 728
imp 729 86
all 730
imp 731 86
* 129 716
= 56 733
imp 734 86
all 735
imp 736 86
imp 737 241
imp 732 738
all 739
imp 740 86
imp 726 741
imp 742 86
imp 743 86
imp 721 744
imp 745 86
imp 746 86
all 747
v n8
* 425 749
= 56 750
imp 751 86
all 752
imp 753 86
imp 754 365
all 755
imp 756 86
imp 241 757
imp 758 86
imp 759 86
imp 732 760
imp 761 86
imp 762 86
all 763
imp 764 86
* 5 114
* 5 129
spec 687 767 715
spec 765 766 768
* 114 129
= 67 770
imp 771 86
all 772
imp 773 86
= 308 722
imp 775 86
all 776
imp 777 86
= 308 717
imp 779 86
all 780
imp 781 86
mp 743 715 715
intro 783
intro 784
mp 745 715 785
intro 786
dne 787
mp 740 715 715
intro 789
intro 790
mp 742 788 791
intro 792
dne 793
spec 739 17 794
* 17 425
= 796 796
spec 780 425 715
refl 796
law 799
mp 797 798 800
intro 801
mp 782 795 802
* 17 129
= 804 804
spec 776 129 715
refl 804
law 807
mp 805 806 808
intro 809
mp 778 803 810
* 129 425
= 308 812
imp 813 86
all 814
imp 815 86
= 67 812
imp 817 86
all 818
imp 819 86
= 461 5
imp 821 86
all 822
imp 823 86
imp 398 824
imp 486 825
= 428 17
imp 827 86
all 828
imp 829 86
= 428 5
imp 831 86
all 832
imp 833 86
imp 421 834
imp 830 835
all 836
spec 692 17 715
spec 837 5 838
spec 826 770 839
= 308 733
imp 841 86
all 842
imp 843 86
= 308 728
imp 845 86
all 846
imp 847 86
* 425 727
= 56 849
imp 850 86
all 851
imp 852 86
imp 853 360
imp 754 854
= 67 733
imp 856 86
all 857
imp 858 86
all 855
imp 860 86
imp 859 861
= 67 728
imp 863 86
all 864
imp 865 86
imp 862 86
imp 867 86
imp 866 868
mp 867 715 715
intro 870
intro 871
mp 869 715 872
intro 873
dne 874
mp 860 715 715
intro 876
intro 877
mp 862 875 878
intro 879
dne 880
spec 855 17 881
mp 848 882 715
mp 844 883 715
mp 390 840 884
* 425 716
= 56 886
imp 887 86
all 888
imp 889 86
* 425 17
* 891 1
= 892 426
imp 893 86
all 894
imp 895 86
imp 421 896
* 716 17
* 898 1
* 716 5
= 899 900
imp 901 86
all 902
imp 903 86
imp 421 904
all 905
spec 701 114 715
spec 906 1 907
spec 897 129 908
= 56 716
imp 910 86
all 911
imp 912 86
= 56 727
imp 914 86
all 915
imp 916 86
= 56 749
imp 918 86
all 919
imp 920 86
imp 917 913
imp 921 922
= 428 716
imp 924 86
all 925
imp 926 86
all 923
imp 928 86
imp 927 929
= 428 727
imp 931 86
all 932
imp 933 86
imp 930 86
imp 935 86
imp 934 936
mp 935 715 715
intro 938
intro 939
mp 937 715 940
intro 941
dne 942
mp 928 715 715
intro 944
intro 945
mp 930 943 946
intro 947
dne 948
spec 923 1 949
* 459 1
= 951 728
imp 952 86
all 953
imp 954 86
imp 639 86
= 129 0
imp 957 86
imp 896 421
imp 958 959
= 425 0
imp 961 86
imp 904 421
imp 962 963
all 964
spec 707 114 715
spec 965 1 966
spec 960 716 967
mp 956 968 715
= 1 459
refl 308
law 971
subst 970 308 5 715 972
mp 866 715 715
intro 974
intro 975
mp 869 715 976
intro 977
dne 978
subst 754 5 308 973 979
mp 955 969 980
mp 917 950 981
= 951 733
imp 983 86
all 984
imp 985 86
spec 960 425 967
mp 956 987 715
mp 859 715 715
intro 989
intro 990
mp 862 875 991
intro 992
dne 993
subst 853 5 308 973 994
mp 986 988 995
mp 913 982 996
mp 499 909 997
subst 890 308 5 715 998
mp 820 885 999
mp 816 715 1000
intro 1001
gen 1002
mp 397 811 1003
intro 1004
dne 1005
mp 774 715 1006
intro 1007
gen 1008
mp 748 769 1009
intro 1010
dne 1011
mp 714 715 1012
intro 1013
* 5 17
= 1 710
* 1 114
= 1017 0
refl 5
law 1019
subst 327 5 0 715 1020
spec 49 17 715
subst 1018 0 5 1021 1022
refl 1015
law 1024
subst 1016 1015 0 1023 1025
spec 94 1 715
subst 421 0 1015 1026 1027
mp 714 715 1028
intro 1029
mp 709 1014 1030
intro 1031
dne 1032
intro 1033
intro 1034
intro 1035
gen 1036
gen 1037
gen 1038
gen 1039
gen 1040
intro 1041
spec 388 1 715
= 129 195
imp 1044 86
all 1045
spec 200 114 715
mp 956 1047 715
= 150 17
* 150 195
= 1050 222
* 148 195
* 114 195
= 1052 1053
= 148 114
imp 1054 1055
* 425 114
* 1057 195
= 1058 223
= 1057 5
imp 1059 1060
all 1061
spec 231 150 715
spec 1062 17 1063
spec 1056 1 1064
* 148 1
= 1066 308
* 148 425
= 1068 1
* 586 5
* 425 129
* 1071 17
= 1072 1
* 1 425
= 428 1074
spec 63 129 715
spec 1075 17 1076
subst 1073 148 804 1077 715
* 5 770
= 1 1072
* 770 5
* 812 17
= 1082 1
* 114 767
* 129 796
= 1085 1
* 766 129
* 804 1
* 17 461
= 1088 1089
* 150 1
* 114 56
= 1091 1092
all 1093
spec 83 5 715
spec 1094 114 1095
spec 1090 129 1096
* 150 129
= 1068 1074
* 1 129
= 461 1100
spec 63 114 715
spec 1101 5 1102
refl 1098
law 1104
subst 1099 150 766 1103 1105
= 1 1068
* 129 67
= 1066 1108
* 426 1
* 425 56
= 1110 1111
all 1112
spec 83 114 715
spec 1113 5 1114
spec 1109 129 1115
subst 1107 1098 1084 1116 1105
subst 1086 1098 1087 1106 1117
subst 1086 1087 1079 1097 1118
* 114 459
* 129 891
= 1121 461
spec 1075 5 1076
refl 1120
law 1124
subst 1122 459 767 1123 1125
* 812 1
* 129 428
= 1127 1128
spec 1113 129 1114
spec 1129 5 1130
subst 1083 1120 1084 1126 1131
subst 1083 1084 1079 1119 1132
* 1 17
= 1072 1134
spec 1075 114 1076
refl 1070
law 1137
subst 1135 586 770 1136 1138
subst 1073 1081 1079 1133 1139
subst 1080 1070 1079 1140 1138
subst 1069 1087 1079 1097 1106
subst 1069 1079 1070 1141 1142
subst 1069 1070 804 1078 1143
subst 1067 129 195 715 1144
mp 1051 1065 1145
mp 1049 715 1146
intro 1147
gen 1148
mp 1046 1048 1149
intro 1150
dne 1151
mp 418 1043 1152
intro 1153
mp 390 715 1154
intro 1155
gen 1156
mp 697 715 1157
intro 1158
dne 1159
intro 1160
intro 1161
gen 1162
gen 1163
gen 1164
mp 708 1042 1165
intro 1166
* 586 1
= 1168 148
imp 1169 86
all 1170
imp 1171 86
spec 1170 1 715
= 1070 1
* 114 67
* 129 150
= 1176 461
refl 1175
law 1178
subst 1177 67 5 715 1179
* 1 710
= 1 1176
= 1176 1
* 114 1134
* 129 766
= 1185 1
* 1 528
* 5 586
= 1188 56
spec 1101 17 1102
refl 1187
law 1191
subst 1189 528 710 1190 1192
* 1017 17
* 767 1
* 5 461
= 1195 1196
spec 83 1 715
spec 82 114 1198
spec 1197 17 1199
* 308 17
* 459 114
= 1202 1017
spec 1101 1 1102
refl 1201
law 1205
subst 1203 308 1017 1204 1206
= 1 1202
* 129 56
= 951 1209
spec 1113 1 1114
spec 1210 17 1211
subst 1208 1201 1184 1212 1206
subst 1186 1201 1194 1207 1213
subst 1186 1194 1187 1200 1214
subst 1186 1187 1181 1193 1215
= 308 1017
spec 63 17 715
spec 1217 1 1218
subst 1177 67 1134 1219 1179
subst 1183 1184 1181 1216 1220
subst 1182 1175 1181 1221 1179
* 710 1
= 1081 1
* 17 1017
= 1084 1
* 1134 114
* 766 1
* 5 308
= 1228 1229
spec 82 17 1198
spec 1230 114 1231
* 67 114
= 1098 1100
refl 1233
law 1235
subst 1234 67 1134 1219 1236
= 1 1098
all 1210
spec 83 17 715
spec 1239 1 1240
spec 1093 114 1241
subst 1238 1233 1225 1242 1236
subst 1226 1233 1227 1237 1243
subst 1226 1227 1181 1232 1244
* 17 308
= 1120 308
refl 1246
law 1248
subst 1247 308 1017 1204 1249
* 770 1
* 114 461
= 1251 1252
spec 1239 114 1240
spec 1253 1 1254
subst 1224 1246 1225 1250 1255
subst 1224 1225 1181 1245 1256
= 1070 61
refl 694
law 1259
subst 1258 528 710 1190 1260
subst 1174 1223 1181 1257 1261
subst 1174 1181 1175 1222 1262
subst 1174 1175 150 1180 1263
mp 695 1173 1264
intro 1265
mp 1172 715 1266
intro 1267
gen 1268
mp 420 715 1269
intro 1270
dne 1271
intro 1272
gen 1273
gen 1274
gen 1275
mp 702 1167 1276
intro 1277
= 461 17
imp 1279 86
all 1280
imp 1281 86
= 428 114
imp 1283 86
all 1284
imp 1285 86
= 1209 17
spec 1284 56 715
* 425 66
= 1289 1
* 891 5
= 1291 1
= 1291 61
refl 951
law 1294
subst 1293 459 114 715 1295
subst 1292 308 17 715 1296
= 1 1291
* 425 67
= 892 1299
* 900 1
* 716 56
= 1301 1302
all 1303
spec 83 129 715
spec 1304 5 1305
spec 1300 1 1306
subst 1298 951 1209 1307 1295
subst 1290 951 17 1297 1308
mp 1287 1288 1309
intro 1310
mp 1286 715 1311
intro 1312
gen 1313
mp 389 715 1314
intro 1315
dne 1316
mp 1282 715 1317
intro 1318
gen 1319
mp 389 715 1320
intro 1321
dne 1322
intro 1323
intro 1324
gen 1325
gen 1326
gen 1327
mp 693 1278 1328
intro 1329
= 25 17
imp 1331 86
all 1332
imp 1333 86
= 115 114
imp 1335 86
all 1336
imp 1337 86
imp 499 365
all 1339
imp 1340 86
imp 241 1341
imp 1342 86
imp 1343 86
imp 364 1344
imp 1345 86
imp 1346 86
all 1347
imp 1348 86
imp 1338 1349
= 25 129
imp 1351 86
all 1352
imp 1353 86
imp 1354 682
all 1355
spec 685 5 715
spec 1356 5 1357
spec 1350 1 1358
spec 99 5 715
mp 1334 1359 1360
gen 1361
gen 1362
mp 688 1330 1363
intro 1364
= 25 264
imp 1366 86
all 1367
imp 1368 86
imp 1369 682
all 1370
all 1371
imp 685 1372
all 1373
= 25 0
imp 1375 86
all 1376
imp 1377 86
imp 1378 682
all 1379
all 1380
ind 685
imp 360 242
all 1383
imp 1384 86
imp 89 1385
imp 1386 86
imp 1387 86
imp 241 1388
imp 1389 86
spec 680 1 715
= 67 17
imp 1392 86
all 1393
imp 1394 86
imp 360 360
imp 241 1396
all 1397
imp 1398 86
imp 1395 1399
imp 1400 86
imp 1401 86
imp 421 1402
imp 1403 86
spec 236 5 715
mp 1378 1405 715
subst 327 5 0 1406 1020
spec 250 1 715
subst 1404 0 5 1407 1408
mp 1390 1391 1409
intro 1410
intro 1411
gen 1412
gen 1413
mp 1381 1382 1414
= 1 5
imp 301 1416
= 309 17
imp 1418 86
all 1419
imp 1420 86
imp 1421 86
imp 286 1422
imp 1423 86
imp 307 1424
imp 1425 86
imp 1417 1426
imp 1427 86
imp 1428 86
all 1429
spec 352 1 715
spec 351 5 1431
imp 669 86
all 1433
imp 1434 86
imp 516 86
all 1436
= 8 129
imp 1438 86
all 1439
imp 1440 86
= 25 425
imp 1442 86
all 1443
imp 1444 86
imp 1445 682
= 25 716
imp 1447 86
all 1448
imp 1449 86
imp 1450 682
all 1451
spec 1452 1 715
spec 1446 17 1453
= 7 559
imp 1455 86
all 1456
imp 1457 86
spec 355 1 715
spec 354 114 1459
= 115 559
imp 1461 86
all 1462
imp 1463 86
= 130 5
imp 1465 86
all 1466
imp 1467 86
imp 1468 188
imp 649 1469
= 581 17
imp 1471 86
all 1472
imp 1473 86
= 581 5
imp 1475 86
all 1476
imp 1477 86
imp 110 1478
imp 1474 1479
all 1480
spec 127 195 715
spec 1481 17 1482
spec 1470 264 1483
mp 1425 715 715
intro 1485
intro 1486
mp 1427 715 1487
intro 1488
dne 1489
= 0 17
imp 1491 86
= 2 114
imp 1493 86
all 1494
imp 1495 86
= 0 1
imp 1497 86
imp 1498 256
imp 104 1499
spec 212 0 715
spec 1500 17 1501
spec 104 17 715
mp 1496 1502 1503
refl 0
law 1505
subst 193 0 17 715 1506
mp 301 715 1507
intro 1508
mp 1492 1504 1509
mp 307 1490 1510
mp 286 715 715
intro 1512
intro 1513
mp 1423 1511 1514
intro 1515
dne 1516
mp 286 1484 1517
mp 1464 1518 715
mp 1458 1460 1519
mp 1441 1454 1520
imp 913 500
all 1522
imp 1523 86
imp 364 1524
imp 1525 86
imp 1526 86
imp 499 1527
imp 1528 86
imp 1529 86
all 1530
imp 1531 86
spec 1530 1 715
= 17 114
imp 957 1534
= 252 425
imp 1536 86
all 1537
imp 1538 86
+ 428 114
= 1540 129
imp 1541 86
all 1542
imp 1543 86
imp 1544 86
imp 585 1545
imp 1546 86
imp 1539 1547
imp 1548 86
imp 1535 1549
imp 1550 86
imp 913 241
imp 364 1552
all 1553
imp 1554 86
imp 499 1555
imp 1556 86
imp 1557 86
imp 360 1558
imp 1559 86
imp 1560 1529
imp 1551 1561
= 5 129
imp 961 1563
= 252 716
imp 1565 86
all 1566
imp 1567 86
= 171 716
imp 1569 86
all 1570
imp 1571 86
* 716 1
+ 1573 17
= 1574 425
imp 1575 86
all 1576
imp 1577 86
imp 1578 86
imp 1572 1579
imp 1580 86
imp 1568 1581
imp 1582 86
imp 1564 1583
imp 1584 86
imp 917 241
imp 360 1586
all 1587
imp 1588 86
imp 913 1589
imp 1590 86
imp 1591 86
imp 241 1592
imp 1593 86
imp 917 1552
all 1595
imp 1596 86
imp 499 1597
imp 1598 86
imp 1599 86
imp 913 1600
imp 1601 86
imp 1594 1602
imp 1585 1603
all 1604
= 716 0
imp 1606 640
= 252 727
imp 1608 86
all 1609
imp 1610 86
= 171 727
imp 1612 86
all 1613
imp 1614 86
* 727 1
+ 1616 17
= 1617 114
imp 1618 86
all 1619
imp 1620 86
imp 1621 86
imp 1615 1622
imp 1623 86
imp 1611 1624
imp 1625 86
imp 1607 1626
imp 1627 86
imp 921 241
imp 360 1629
all 1630
imp 1631 86
imp 917 1632
imp 1633 86
imp 1634 86
imp 241 1635
imp 1636 86
imp 921 374
all 1638
imp 1639 86
imp 360 1640
imp 1641 86
imp 1642 86
imp 917 1643
imp 1644 86
imp 1637 1645
imp 1628 1646
all 1647
all 1648
spec 674 114 715
spec 1649 17 1650
spec 1605 5 1651
spec 1562 1 1652
mp 661 1653 715
mp 516 1654 715
mp 669 1533 1655
intro 1656
mp 1532 715 1657
intro 1658
gen 1659
mp 1437 1521 1660
intro 1661
dne 1662
mp 1435 715 1663
intro 1664
gen 1665
mp 1430 1432 1666
intro 1667
dne 1668
mp 682 715 1669
intro 1670
subst 1404 0 5 1021 1408
mp 1390 1391 1672
intro 1673
mp 682 715 1674
intro 1675
mp 709 1671 1676
intro 1677
dne 1678
intro 1679
gen 1680
gen 1681
intro 1682
gen 1683
mp 1374 1415 1684
mp 686 1365 1685
intro 1686
imp 499 1552
all 1688
imp 1689 86
imp 499 1690
imp 1691 86
imp 1692 86
imp 364 1693
imp 1694 86
imp 1695 1529
imp 913 365
all 1697
imp 1698 86
imp 241 1699
imp 1700 86
imp 1701 86
imp 499 1702
imp 1703 86
imp 360 1552
all 1705
imp 1706 86
imp 499 1707
imp 1708 86
imp 1709 86
imp 241 1710
imp 1711 86
imp 1704 1712
all 1713
spec 385 17 715
spec 1714 114 1715
spec 1696 1 1716
+ 129 428
= 437 1718
imp 1719 86
all 1720
imp 1721 86
imp 1722 86
all 1723
imp 1724 86
+ 129 900
+ 425 1573
= 1726 1727
imp 1728 86
all 1729
imp 1730 86
imp 1731 86
all 1732
imp 1733 86
imp 1560 1695
imp 1734 1735
* 727 5
+ 425 1737
+ 114 1616
= 1738 1739
imp 1740 86
all 1741
imp 1742 86
imp 1743 86
all 1744
imp 1745 86
imp 499 1586
all 1747
imp 1748 86
imp 913 1749
imp 1750 86
imp 1751 86
imp 364 1752
imp 1753 86
imp 1754 1594
imp 1746 1755
all 1756
* 749 5
+ 129 1758
* 749 1
+ 114 1760
= 1759 1761
imp 1762 86
all 1763
imp 1764 86
imp 1765 86
all 1766
imp 1767 86
imp 364 1629
all 1769
imp 1770 86
imp 917 1771
imp 1772 86
imp 1773 86
imp 360 1774
imp 1775 86
imp 1776 1637
imp 1768 1777
all 1778
all 1779
spec 521 114 715
spec 1780 5 1781
spec 1757 17 1782
spec 1736 1 1783
imp 957 302
+ 428 5
= 1786 129
imp 1787 86
all 1788
imp 1789 86
imp 1790 86
imp 595 1791
imp 1792 86
imp 1539 1793
imp 1794 86
imp 1785 1795
imp 1796 86
+ 17 900
= 1798 1727
imp 1799 86
all 1800
imp 1801 86
imp 1802 86
all 1803
imp 1804 86
imp 1797 1805
= 1 129
imp 326 1807
= 337 425
imp 1809 86
all 1810
imp 1811 86
imp 1812 86
imp 336 1813
imp 1814 86
imp 332 1815
imp 1816 86
imp 1808 1817
imp 1818 86
+ 716 308
= 409 1820
imp 1821 86
all 1822
imp 1823 86
imp 1824 86
all 1825
imp 1826 86
imp 1819 1827
all 1828
spec 637 17 715
spec 1829 114 1830
spec 1806 5 1831
mp 661 1832 715
mp 1725 1784 1833
mp 516 1834 715
mp 508 1717 1835
intro 1836
intro 1837
gen 1838
gen 1839
gen 1840
gen 1841
mp 675 1687 1842
intro 1843
imp 301 193
+ 150 1
= 1846 129
imp 1847 86
imp 527 1848
imp 1849 86
imp 1850 86
all 1851
imp 1852 86
imp 307 1853
imp 1854 86
imp 1845 1855
imp 1856 86
imp 1857 86
all 1858
= 287 425
imp 1860 86
imp 286 1861
imp 1862 86
imp 1863 86
all 1864
imp 1865 86
imp 332 1866
imp 1867 86
imp 546 1868
imp 1869 86
imp 1870 86
all 1871
imp 1872 86
spec 554 17 715
spec 1873 5 1874
+ 425 461
= 460 1876
imp 1877 86
all 1878
imp 1879 86
imp 1880 86
all 1881
imp 1882 86
spec 1881 1 715
+ 5 67
* 17 0
+ 114 1886
= 1885 1887
spec 629 0 715
= 409 1
+ 150 17
= 1891 1
* 114 0
+ 129 1893
= 1 1894
= 1894 1
+ 114 0
add0 114
law 1898
= 1894 130
mul0 17
law 1901
refl 1887
law 1903
subst 1900 1886 0 1902 1904
subst 1896 1897 114 1899 1905
subst 1895 1887 114 1906 1904
= 5 114
imp 301 1908
= 171 114
imp 1910 86
all 1911
imp 1912 86
+ 308 17
= 1914 129
imp 1915 86
all 1916
imp 1917 86
imp 1918 86
imp 1913 1919
imp 1920 86
imp 307 1921
imp 1922 86
imp 1909 1923
imp 1924 86
imp 639 326
= 149 425
imp 1927 86
imp 595 1928
imp 1929 86
imp 1930 86
all 1931
imp 1932 86
imp 645 1933
imp 1934 86
imp 1926 1935
imp 1936 86
imp 639 1807
+ 461 5
= 1939 425
imp 1940 86
all 1941
imp 1942 86
imp 1943 86
imp 527 1944
imp 1945 86
imp 645 1946
imp 1947 86
imp 1938 1948
imp 1949 86
imp 1950 1847
imp 1937 1951
imp 957 326
= 7 716
imp 1954 86
all 1955
imp 1956 86
+ 891 1
= 1958 716
imp 1959 86
imp 1957 1960
imp 1961 86
imp 1962 86
all 1963
imp 1964 86
imp 1539 1965
imp 1966 86
imp 1953 1967
imp 1968 86
= 1 425
imp 957 1970
= 1786 716
imp 1972 86
all 1973
imp 1974 86
imp 1975 86
imp 595 1976
imp 1977 86
imp 1539 1978
imp 1979 86
imp 1971 1980
imp 1981 86
imp 1982 597
imp 1969 1983
all 1984
= 529 727
imp 1986 86
imp 527 1987
imp 1988 86
imp 1989 86
all 1990
imp 1991 86
imp 307 1992
imp 1993 86
imp 523 1994
imp 1995 86
= 1 716
imp 301 1997
= 309 727
imp 1999 86
all 2000
imp 2001 86
imp 2002 86
imp 286 2003
imp 2004 86
imp 307 2005
imp 2006 86
imp 1998 2007
imp 2008 86
= 287 716
imp 2009 2010
imp 1996 2011
all 2012
all 2013
spec 625 114 715
spec 2014 17 2015
spec 1985 1 2016
spec 1952 5 2017
mp 1857 2018 715
mp 1925 2019 715
subst 1892 114 1887 1907 2020
+ 1134 5
= 1 1891
= 1891 42
refl 337
law 2025
subst 2024 67 1134 1219 2026
subst 2023 337 2022 2027 2026
+ 5 1134
= 25 42
spec 15 5 715
spec 2030 1134 2031
= 409 25
refl 1885
law 2034
subst 2033 67 1134 1219 2035
subst 1890 2029 2022 2032 2036
subst 1890 2022 337 2028 2037
subst 1890 337 1887 2021 2038
mp 1888 1889 2039
intro 2040
mp 631 1884 2041
intro 2042
mp 1883 715 2043
intro 2044
gen 2045
mp 1859 1875 2046
intro 2047
dne 2048
intro 2049
gen 2050
gen 2051
gen 2052
mp 638 1844 2053
intro 2054
imp 639 301
+ 586 1
= 2057 425
imp 2058 86
imp 595 2059
imp 2060 86
imp 2061 86
all 2062
imp 2063 86
imp 645 2064
imp 2065 86
imp 2056 2066
imp 2067 86
imp 1950 533
imp 2068 2069
imp 645 2070
imp 1982 600
imp 1969 2072
imp 1539 2073
all 2074
imp 2010 86
imp 286 2076
imp 2077 86
imp 2009 2078
imp 1996 2079
imp 307 2080
all 2081
all 2082
spec 619 114 715
spec 2083 17 2084
spec 2075 5 2085
spec 2071 1 2086
mp 307 2087 1510
mp 540 2088 715
mp 320 2089 715
mp 288 715 715
intro 2091
intro 2092
mp 290 2090 2093
intro 2094
dne 2095
mp 288 715 2096
intro 2097
+ 528 5
= 2099 1
mp 303 715 715
intro 2101
intro 2102
mp 319 715 2103
intro 2104
dne 2105
mp 301 2106 715
spec 3 1 715
= 2099 13
= 528 1
* 0 5
spec 49 5 715
= 528 1134
refl 66
law 2114
subst 2113 17 0 715 2115
subst 2110 2111 0 2112 2116
refl 287
law 2118
subst 2109 66 0 2117 2119
subst 2100 2 1 2108 2120
subst 2100 1 114 2107 2121
mp 288 715 2122
intro 2123
mp 703 2098 2124
intro 2125
dne 2126
intro 2127
intro 2128
gen 2129
gen 2130
gen 2131
gen 2132
mp 626 2055 2133
intro 2134
mp 537 715 715
intro 2136
intro 2137
mp 539 715 2138
intro 2139
dne 2140
mp 307 2141 715
= 2099 129
imp 2143 86
imp 649 2144
imp 2145 86
= 650 425
imp 2147 86
all 2148
imp 2149 86
imp 2150 86
imp 649 2151
imp 2152 86
imp 585 2148
imp 2154 86
+ 1071 1
= 2156 716
imp 2157 86
imp 1957 2158
imp 2159 86
= 114 1
imp 640 86
imp 2161 2162
= 171 425
imp 2164 86
all 2165
imp 2166 86
+ 586 5
= 2168 425
imp 2169 86
imp 2167 2170
imp 2171 86
= 581 716
imp 2173 86
all 2174
imp 2175 86
+ 1071 17
= 2177 716
imp 2178 86
imp 2176 2179
imp 2180 86
+ 426 1
= 2182 716
imp 2183 86
imp 1957 2184
imp 2185 86
= 129 5
imp 2187 603
imp 2188 86
imp 2186 2189
imp 2181 2190
= 560 727
imp 2192 86
all 2193
imp 2194 86
* 716 425
+ 2196 114
= 2197 727
imp 2198 86
imp 2195 2199
imp 2200 86
= 7 727
imp 2202 86
all 2203
imp 2204 86
+ 900 1
= 2206 727
imp 2207 86
imp 2205 2208
imp 2209 86
= 425 5
imp 2161 86
imp 2211 2212
imp 2213 86
imp 2210 2214
imp 2201 2215
all 2216
= 581 749
imp 2218 86
all 2219
imp 2220 86
* 727 716
+ 2222 17
= 2223 749
imp 2224 86
imp 2221 2225
imp 2226 86
= 7 749
imp 2228 86
all 2229
imp 2230 86
+ 1737 1
= 2232 749
imp 2233 86
imp 2231 2234
imp 2235 86
= 716 5
imp 2237 603
imp 2238 86
imp 2236 2239
imp 2227 2240
all 2241
all 2242
v n9
= 581 2244
imp 2245 86
all 2246
imp 2247 86
* 749 114
+ 2249 17
= 2250 2244
imp 2251 86
imp 2248 2252
imp 2253 86
= 7 2244
imp 2255 86
all 2256
imp 2257 86
+ 1758 1
= 2259 2244
imp 2260 86
imp 2258 2261
imp 2262 86
imp 2263 605
imp 2254 2264
all 2265
all 2266
all 2267
v n10
= 587 2269
imp 2270 86
imp 585 2271
imp 2272 86
= 596 2269
imp 2274 86
imp 595 2275
imp 2276 86
imp 2277 605
imp 2273 2278
all 2279
all 2280
all 2281
all 2282
spec 612 425 715
spec 2283 129 2284
spec 2268 114 2285
spec 2243 5 2286
spec 2217 1 2287
spec 2191 17 2288
mp 2172 2289 715
mp 2155 2290 715
mp 640 715 715
intro 2292
intro 2293
mp 2163 2291 2294
intro 2295
dne 2296
subst 2160 5 17 2297 715
intro 2298
mp 585 715 715
mp 2147 2300 715
intro 2301
mp 2155 2299 2302
mp 591 715 2303
intro 2304
gen 2305
mp 2149 715 2306
intro 2307
dne 2308
intro 2309
mp 2150 715 715
intro 2311
intro 2312
mp 2152 715 2313
intro 2314
dne 2315
mp 2150 2310 2316
intro 2317
mp 649 715 715
intro 2319
intro 2320
mp 2152 715 2321
intro 2322
dne 2323
mp 649 2318 2324
intro 2325
imp 639 1563
imp 645 2153
imp 2328 86
imp 2327 2329
mp 2328 715 715
intro 2331
intro 2332
mp 2330 715 2333
intro 2334
dne 2335
mp 645 2336 715
mp 2153 2326 2337
intro 2338
mp 530 715 715
intro 2340
intro 2341
mp 532 715 2342
intro 2343
dne 2344
mp 530 2339 2345
intro 2346
mp 527 715 715
intro 2348
intro 2349
mp 532 715 2350
intro 2351
dne 2352
mp 527 2347 2353
intro 2354
mp 533 2355 715
mp 2146 715 2356
intro 2357
gen 2358
mp 535 2142 2359
intro 2360
dne 2361
intro 2362
intro 2363
intro 2364
gen 2365
gen 2366
gen 2367
gen 2368
mp 620 2135 2369
intro 2370
= 425 195
imp 2372 86
all 2373
spec 257 129 715
= 252 264
imp 2376 86
all 2377
imp 2378 86
= 252 559
imp 2380 86
all 2381
imp 2382 86
= 560 5
imp 2384 86
all 2385
imp 2386 86
imp 2387 256
imp 2383 2388
imp 110 256
imp 332 2390
all 2391
spec 127 51 715
spec 2392 170 2393
spec 2389 129 2394
imp 104 262
spec 177 0 715
spec 2396 17 2397
mp 1496 2398 1503
mp 2379 2395 2399
intro 2300
intro 2401
mp 590 715 2402
intro 2403
dne 2404
mp 585 2400 2405
mp 1539 2375 2406
= 129 17
imp 601 86
imp 2408 2409
imp 2410 86
= 560 6
imp 2412 86
all 2413
imp 2414 86
* 195 129
+ 2416 114
= 2417 716
imp 2418 86
imp 2415 2419
imp 2420 86
* 195 17
+ 2422 5
= 2423 716
imp 2424 86
imp 175 2425
imp 2426 86
= 115 425
imp 2428 86
all 2429
imp 2430 86
+ 425 1
= 2432 114
imp 2433 86
all 2434
imp 2435 86
+ 716 1
= 2437 5
imp 2438 86
all 2439
imp 2440 86
= 8 716
imp 2442 86
all 2443
imp 2444 86
= 425 1
imp 2445 2446
imp 2441 2447
spec 216 129 715
spec 2448 17 2449
= 581 170
imp 2451 86
all 2452
imp 2453 86
* 6 114
+ 2455 17
= 2456 727
+ 55 129
= 2458 727
imp 2459 1441
imp 2457 2460
imp 2454 2461
= 560 264
imp 2463 86
all 2464
imp 2465 86
* 170 5
+ 2467 114
= 2468 749
* 170 1
+ 2470 425
= 2471 749
imp 2472 206
imp 2469 2473
imp 2466 2474
all 2475
+ 561 1
= 2477 559
imp 2478 86
all 2479
imp 2480 86
* 264 5
+ 2482 129
= 2483 2244
+ 269 17
= 2485 2244
imp 2486 206
imp 2484 2487
imp 2481 2488
all 2489
all 2490
= 567 2269
= 570 2269
imp 2493 206
imp 2492 2494
imp 565 2495
all 2496
all 2497
all 2498
v n11
= 567 2500
= 570 2500
imp 2502 206
imp 2501 2503
imp 565 2504
all 2505
all 2506
all 2507
all 2508
spec 579 716 715
spec 2509 1 2510
spec 2499 5 2511
spec 2491 114 2512
spec 2476 17 2513
spec 2462 129 2514
mp 175 2515 715
mp 2424 2516 715
mp 2418 2517 715
mp 2436 2450 2518
= 2477 170
imp 2520 86
all 2521
imp 2522 86
* 6 425
+ 2524 129
= 2525 727
+ 55 17
= 2527 727
imp 2528 2445
imp 2526 2529
imp 2523 2530
s 716
+ 2532 1
= 2533 264
imp 2534 86
all 2535
imp 2536 86
+ 2467 425
= 2538 749
+ 2470 114
= 2540 749
imp 2541 206
imp 2539 2542
imp 2537 2543
all 2544
s 727
+ 2546 1
= 2547 559
imp 2548 86
all 2549
imp 2550 86
+ 2482 716
= 2552 2244
imp 2553 2487
imp 2551 2554
all 2555
all 2556
spec 2499 114 2511
spec 2557 5 2558
spec 2545 129 2559
spec 2531 17 2560
mp 2415 2561 715
mp 2418 2562 715
mp 2424 2563 715
mp 2431 2519 2564
mp 2408 715 2565
+ 2416 5
= 2417 2567
+ 1 129
= 2569 42
imp 2570 2408
+ 1 425
= 2572 13
imp 2573 2211
all 2574
spec 46 114 715
spec 2575 5 2576
spec 2571 2416 2577
= 2525 1
= 727 1
= 2456 2527
refl 129
law 2582
subst 1970 129 17 2565 2583
refl 2423
law 2585
subst 2581 17 129 2584 2586
= 1 2456
subst 2588 2423 716 715 2586
subst 2580 2423 2567 2587 2589
subst 2579 716 2567 2590 715
mp 2568 2578 2591
mp 601 2566 2592
intro 2593
intro 2594
mp 2424 715 715
intro 2596
intro 2597
mp 2426 715 2598
intro 2599
dne 2600
mp 2424 2595 2601
intro 2602
mp 175 715 715
intro 2604
intro 2605
mp 2426 715 2606
intro 2607
dne 2608
mp 175 2603 2609
intro 2610
+ 1017 17
= 2612 727
imp 2613 86
imp 1478 2614
imp 2615 86
subst 2616 425 195 715 715
mp 2427 2611 2617
intro 2618
mp 2418 715 715
intro 2620
intro 2621
mp 2420 715 2622
intro 2623
dne 2624
mp 2418 2619 2625
intro 2626
mp 2415 715 715
intro 2628
intro 2629
mp 2420 715 2630
intro 2631
dne 2632
mp 2415 2627 2633
intro 2634
= 2477 5
imp 2636 86
all 2637
imp 2638 86
+ 1074 129
= 2640 727
imp 2641 86
imp 2639 2642
imp 2643 86
subst 2644 425 195 715 715
mp 2421 2635 2645
mp 2411 715 2646
intro 2647
gen 2648
mp 2374 2407 2649
intro 2650
dne 2651
intro 2652
intro 2653
gen 2654
gen 2655
gen 2656
gen 2657
gen 2658
gen 2659
mp 613 2371 2660
intro 2661
* 561 17
+ 2663 129
s 2664
+ 2665 1
= 2666 2664
imp 2667 86
all 2668
imp 2669 86
spec 183 567 715
* 561 5
+ 2672 114
+ 2673 1
= 2674 2664
imp 2675 86
all 2676
imp 2677 86
= 2666 2673
imp 2679 86
all 2680
imp 2681 86
* 2532 114
+ 2683 425
s 2684
+ 2685 1
* 2532 17
+ 2687 129
= 2686 2688
imp 2689 86
all 2690
imp 2691 86
+ 2688 1
= 2693 5
imp 2694 86
all 2695
imp 2696 86
= 2686 5
imp 2698 86
all 2699
imp 2700 86
imp 2697 2701
imp 2692 2702
* 2546 129
+ 2704 716
s 2705
+ 2706 1
= 2707 17
imp 2708 86
all 2709
imp 2710 86
= 2707 5
imp 2712 86
all 2713
imp 2714 86
imp 110 2715
imp 2711 2716
all 2717
s 567
spec 127 2719 715
spec 2718 570 2720
spec 2703 567 2721
+ 2663 561
+ 2723 1
= 2724 2673
imp 2725 86
all 2726
imp 2727 86
= 2666 2723
imp 2729 86
all 2730
imp 2731 86
+ 2683 2532
= 2686 2733
imp 2734 86
all 2735
imp 2736 86
+ 2733 1
= 2738 5
imp 2739 86
all 2740
imp 2741 86
imp 2742 2701
imp 2737 2743
+ 566 559
spec 2718 2745 2720
spec 2744 570 2746
+ 2663 559
+ 2748 1
= 2749 2723
imp 2750 86
all 2751
imp 2752 86
= 2666 2748
imp 2754 86
all 2755
imp 2756 86
+ 2683 561
= 2686 2758
imp 2759 86
all 2760
imp 2761 86
+ 2758 1
= 2763 5
imp 2764 86
all 2765
imp 2766 86
imp 2767 2701
imp 2762 2768
+ 566 264
spec 2718 2770 2720
spec 2769 2745 2771
= 2719 2770
= 2665 1
imp 2774 2701
spec 112 2719 715
spec 2775 2770 2776
= 1 2748
addS 566 114
law 2779
refl 2770
law 2781
subst 2778 2770 2719 2780 2782
mp 2773 2777 2783
mp 2757 2772 2784
+ 2663 1
= 2786 2663
imp 2787 86
all 2788
imp 2789 86
+ 2683 1
= 2791 2683
imp 2792 86
all 2793
imp 2794 86
+ 2683 5
= 2763 2796
imp 2797 86
all 2798
imp 2799 86
imp 2639 2800
imp 2795 2801
+ 2704 1
= 2803 2704
imp 2804 86
all 2805
imp 2806 86
+ 2704 17
+ 2808 1
+ 2704 5
= 2809 2810
imp 2811 86
all 2812
imp 2813 86
imp 110 2814
imp 2807 2815
all 2816
s 749
* 2818 425
+ 2819 1
= 2820 114
imp 2821 86
all 2822
imp 2823 86
+ 2819 17
+ 2825 1
= 2826 137
imp 2827 86
all 2828
imp 2829 86
imp 110 2830
imp 2824 2831
all 2832
all 2833
spec 146 566 715
spec 2834 566 2835
spec 2817 264 2836
spec 2802 559 2837
spec 99 566 715
mp 2790 2838 2839
mp 565 2840 715
mp 2753 2785 2841
mp 2732 2747 2842
+ 2672 1
= 2844 2673
imp 2845 86
all 2846
imp 2847 86
= 2724 2672
imp 2849 86
all 2850
imp 2851 86
= 2738 2687
imp 2853 86
all 2854
imp 2855 86
+ 2687 1
= 2857 5
imp 2858 86
all 2859
imp 2860 86
imp 2861 2742
imp 2856 2862
+ 2704 2546
+ 2864 1
= 2865 17
imp 2866 86
all 2867
imp 2868 86
= 2865 5
imp 2870 86
all 2871
imp 2872 86
imp 110 2873
imp 2869 2874
all 2875
spec 127 2745 715
spec 2876 569 2877
spec 2863 570 2878
* 561 170
+ 2880 1
= 2881 2672
imp 2882 86
all 2883
imp 2884 86
= 2724 2880
imp 2886 86
all 2887
imp 2888 86
* 2532 264
= 2738 2890
imp 2891 86
all 2892
imp 2893 86
+ 2890 1
= 2895 5
imp 2896 86
all 2897
imp 2898 86
imp 2899 2742
imp 2894 2900
* 559 6
spec 2876 2902 2877
spec 2901 569 2903
= 2745 2902
= 2723 1
imp 2906 2742
spec 112 2745 715
spec 2907 2902 2908
= 1 2880
mulS 559 5
law 2911
refl 2902
law 2913
subst 2910 2902 2745 2912 2914
mp 2905 2909 2915
mp 2889 2904 2916
= 2477 561
imp 2918 86
all 2919
imp 2920 86
= 2533 2532
imp 2922 86
all 2923
imp 2924 86
* 2532 5
= 2895 2926
imp 2927 86
all 2928
imp 2929 86
imp 1478 2930
imp 2925 2931
= 2547 2546
imp 2933 86
all 2934
imp 2935 86
* 2546 17
+ 2937 1
* 2546 5
= 2938 2939
imp 2940 86
all 2941
imp 2942 86
imp 110 2943
imp 2936 2944
all 2945
+ 2818 1
= 2947 114
imp 2948 86
all 2949
imp 2950 86
* 2818 17
+ 2952 1
= 2953 150
imp 2954 86
all 2955
imp 2956 86
imp 110 2957
imp 2951 2958
all 2959
all 2960
spec 159 559 715
spec 2961 559 2962
spec 2946 6 2963
spec 2932 1 2964
spec 99 559 715
mp 2921 2965 2966
mp 188 2967 715
mp 2885 2917 2968
mp 2852 2879 2969
= 570 570
spec 2846 17 715
refl 570
law 2973
mp 2971 2972 2974
intro 2975
mp 2848 2970 2976
mp 2728 2843 2977
mp 2682 2722 2978
= 570 567
= 2673 1
imp 2981 2697
spec 112 570 715
spec 2982 567 2983
= 1 2664
refl 567
law 2986
subst 2985 567 425 715 2987
subst 2981 425 567 2988 715
mp 2980 2984 2989
mp 2678 2979 2990
mp 2670 2671 2991
intro 2992
imp 206 86
spec 557 1 715
spec 556 5 2995
mp 2994 2996 715
mp 188 2993 2997
intro 2998
dne 2999
intro 3000
intro 3001
intro 3002
gen 3003
gen 3004
gen 3005
gen 3006
gen 3007
gen 3008
mp 580 2662 3009
intro 3010
imp 1416 86
spec 212 1 715
spec 211 5 3013
imp 123 86
= 8 114
imp 3016 86
all 3017
imp 3018 86
imp 3015 3019
spec 208 5 715
spec 3020 1 3021
mp 202 3022 715
mp 206 3014 3023
imp 602 123
spec 112 5 715
spec 3025 1 3026
refl 1
law 3028
subst 1416 1 5 715 3029
mp 106 3027 3030
mp 110 715 3031
intro 3032
mp 3012 3024 3033
intro 3034
gen 3035
gen 3036
mp 558 3011 3037
intro 3038
= 287 129
imp 3040 86
imp 286 3041
imp 3042 86
imp 3043 86
all 3044
imp 3045 86
imp 3046 86
all 3047
imp 3048 86
imp 256 3049
spec 299 5 715
spec 3050 1 3051
spec 1500 1 1501
spec 104 1 715
mp 104 3053 3054
subst 193 0 1 715 1506
mp 193 715 3056
intro 3057
mp 1498 3055 3058
mp 256 3052 3059
imp 1859 86
imp 639 193
imp 600 86
all 3063
imp 3064 86
imp 645 3065
imp 3066 86
imp 3062 3067
imp 3068 86
imp 3069 86
all 3070
imp 3071 86
spec 3070 5 715
imp 533 2068
imp 600 1969
all 3075
imp 2078 1996
all 3077
all 3078
spec 544 114 715
spec 3079 17 3080
spec 3076 5 3081
spec 3074 1 3082
mp 291 3083 715
mp 540 3073 3084
intro 3085
mp 3072 715 3086
intro 3087
gen 3088
mp 293 715 3089
intro 3090
dne 3091
mp 3061 715 3092
intro 3093
gen 3094
mp 296 3060 3095
intro 3096
dne 3097
mp 553 715 3098
intro 3099
= 0 0
imp 193 3101
* 5 0
+ 3103 1
= 3104 17
imp 3105 86
imp 336 3106
imp 3107 86
imp 3108 86
all 3109
imp 3110 86
imp 256 3111
imp 3112 86
imp 3102 3113
imp 3114 86
spec 551 0 715
intro 1506
mp 3102 715 3117
imp 256 1498
spec 191 0 715
spec 3119 1 3120
mp 256 3121 715
subst 1416 1 0 715 3029
mp 1497 3122 3123
intro 3124
dne 3125
intro 3126
mp 3112 3118 3127
intro 3128
mp 3115 3116 3129
intro 3130
mp 553 715 3131
intro 3132
mp 194 3100 3133
intro 3134
dne 3135
gen 3136
gen 3137
mp 555 3039 3138
intro 3139
spec 3119 17 3120
= 252 170
imp 3142 86
all 3143
imp 3144 86
imp 188 256
imp 3145 3146
spec 2392 195 2393
spec 3147 17 3148
spec 2396 1 2397
mp 104 3150 3054
mp 262 3149 3151
mp 290 715 1514
intro 3153
dne 3154
mp 286 3152 3155
mp 307 3141 3156
refl 17
law 3158
subst 302 17 0 715 3159
mp 1491 3157 3160
intro 3161
dne 3162
intro 3163
mp 523 715 3164
spec 534 1 715
mp 291 3166 715
intro 3167
intro 3168
mp 537 3165 3169
intro 3170
intro 3171
gen 3172
gen 3173
gen 3174
gen 3175
mp 545 3140 3176
intro 3177
+ 114 66
+ 0 67
= 3179 3180
imp 3181 86
all 3182
imp 3183 86
imp 3184 86
all 3185
imp 3186 86
spec 423 1 715
spec 422 5 3188
+ 129 66
= 3190 3180
imp 3191 86
all 3192
imp 3193 86
imp 3194 86
all 3195
imp 3196 86
+ 129 67
= 3179 3198
imp 3199 86
all 3200
imp 3201 86
imp 3202 86
all 3203
imp 3204 86
+ 129 150
+ 425 308
= 3206 3207
imp 3208 86
all 3209
imp 3210 86
imp 3211 86
all 3212
imp 3213 86
+ 425 150
+ 17 308
= 3215 3216
imp 3217 86
all 3218
imp 3219 86
imp 3220 86
all 3221
imp 3222 86
= 3206 3216
imp 3224 86
all 3225
imp 3226 86
imp 3227 86
all 3228
imp 3229 86
imp 3223 3230
imp 3214 3231
+ 425 459
= 3233 471
imp 3234 86
all 3235
imp 3236 86
imp 3237 86
all 3238
imp 3239 86
= 3233 462
imp 3241 86
all 3242
imp 3243 86
imp 3244 86
all 3245
imp 3246 86
imp 469 3247
imp 3240 3248
all 3249
spec 457 1 715
spec 456 5 3251
spec 3250 17 3252
spec 3232 0 3253
+ 114 67
= 3190 3255
imp 3256 86
all 3257
imp 3258 86
imp 3259 86
all 3260
imp 3261 86
= 409 3207
imp 3263 86
all 3264
imp 3265 86
imp 3266 86
all 3267
imp 3268 86
imp 3223 3269
spec 481 1 715
spec 480 17 3271
spec 3270 5 3272
= 67 425
imp 3274 86
all 3275
imp 3276 86
+ 425 900
+ 17 1573
= 3278 3279
imp 3280 86
all 3281
imp 3282 86
imp 3283 86
all 3284
imp 3285 86
imp 3286 3223
imp 3277 3287
= 308 716
imp 3289 86
all 3290
imp 3291 86
+ 114 1737
+ 17 1616
= 3293 3294
imp 3295 86
all 3296
imp 3297 86
imp 3298 86
all 3299
imp 3300 86
imp 3301 469
imp 3292 3302
all 3303
spec 491 1 715
spec 490 114 3305
spec 3304 17 3306
spec 3288 5 3307
mp 505 715 715
intro 3309
intro 3310
mp 507 715 3311
intro 3312
dne 3313
mp 364 715 715
intro 3315
intro 3316
mp 504 3314 3317
intro 3318
dne 3319
mp 364 3308 3320
mp 436 3321 715
mp 3262 3273 3322
mp 3205 3254 3323
spec 494 1 715
spec 493 17 3325
mp 360 715 715
intro 3327
intro 3328
mp 507 715 3329
intro 3330
dne 3331
mp 360 3326 3332
mp 3197 3324 3333
mp 3187 3189 3334
mp 241 715 3335
mp 364 715 3320
imp 913 360
imp 499 3338
all 3339
imp 3340 86
imp 3277 3341
= 67 129
imp 3343 86
all 3344
imp 3345 86
imp 3342 86
imp 3347 86
imp 3346 3348
mp 3347 715 715
intro 3350
intro 3351
mp 3349 715 3352
intro 3353
dne 3354
mp 3340 715 715
intro 3356
intro 3357
mp 3342 3355 3358
intro 3359
dne 3360
spec 3339 1 3361
+ 425 66
= 3363 3180
imp 3364 86
all 3365
imp 3366 86
imp 3367 86
all 3368
imp 3369 86
spec 422 114 3188
= 3363 3198
imp 3372 86
all 3373
imp 3374 86
imp 3375 86
all 3376
imp 3377 86
+ 716 150
= 3379 3207
imp 3380 86
all 3381
imp 3382 86
imp 3383 86
all 3384
imp 3385 86
= 3379 3216
imp 3387 86
all 3388
imp 3389 86
imp 3390 86
all 3391
imp 3392 86
imp 3223 3393
imp 3386 3394
+ 727 459
= 3396 471
imp 3397 86
all 3398
imp 3399 86
imp 3400 86
all 3401
imp 3402 86
= 3396 462
imp 3404 86
all 3405
imp 3406 86
imp 3407 86
all 3408
imp 3409 86
imp 469 3410
imp 3403 3411
all 3412
spec 456 114 3251
spec 3413 17 3414
spec 3395 0 3415
+ 425 67
= 3190 3417
imp 3418 86
all 3419
imp 3420 86
imp 3421 86
all 3422
imp 3423 86
spec 3270 114 3272
= 67 716
imp 3426 86
all 3427
imp 3428 86
= 1738 3294
imp 3430 86
all 3431
imp 3432 86
imp 3433 86
all 3434
imp 3435 86
imp 3436 3223
imp 3429 3437
= 308 727
imp 3439 86
all 3440
imp 3441 86
+ 114 1758
+ 17 1760
= 3443 3444
imp 3445 86
all 3446
imp 3447 86
imp 3448 86
all 3449
imp 3450 86
imp 3451 469
imp 3442 3452
all 3453
spec 490 129 3305
spec 3454 17 3455
spec 3438 114 3456
mp 499 3457 715
+ 129 1573
= 3278 3459
imp 3460 86
all 3461
imp 3462 86
imp 3463 86
all 3464
imp 3465 86
+ 716 1737
= 3467 3294
imp 3468 86
all 3469
imp 3470 86
imp 3471 86
all 3472
imp 3473 86
+ 17 1737
+ 716 1616
= 3475 3476
imp 3477 86
all 3478
imp 3479 86
imp 3480 86
all 3481
imp 3482 86
imp 3474 3483
+ 17 1758
= 3485 1761
imp 3486 86
all 3487
imp 3488 86
imp 3489 86
all 3490
imp 3491 86
imp 3451 3492
all 3493
spec 481 129 715
spec 3494 114 3495
spec 3484 17 3496
mp 3466 3497 715
mp 1734 3458 3498
mp 3424 3425 3499
mp 3378 3416 3500
mp 360 3326 715
mp 3197 3501 3502
mp 3370 3371 3503
mp 364 3362 3504
mp 499 3505 715
intro 3506
intro 3507
gen 3508
mp 510 3337 3509
intro 3510
mp 513 3336 3511
intro 3512
intro 3513
intro 3514
gen 3515
gen 3516
gen 3517
gen 3518
mp 522 3178 3519
intro 3520
+ 0 461
= 460 3522
imp 3523 86
all 3524
imp 3525 86
imp 3526 86
all 3527
imp 3528 86
+ 17 1893
= 3530 410
imp 3531 86
all 3532
imp 3533 86
spec 3527 0 715
+ 5 1886
= 3536 3180
spec 3532 1 715
= 3530 1
= 150 1
+ 0 150
= 1 3541
= 3541 1
+ 0 1134
spec 3 1134 715
= 3541 2
refl 3180
law 3547
subst 3546 67 1134 1219 3548
subst 3543 3544 1134 3545 3549
subst 3542 3180 1134 3550 3548
subst 3540 1134 3180 3551 1219
= 1 150
refl 67
law 3554
subst 3553 67 5 715 3555
subst 602 67 3180 3552 3556
+ 5 0
add0 5
law 3559
= 3530 25
refl 3536
law 3562
subst 3561 1886 0 1902 3563
subst 3539 3558 5 3560 3564
subst 3539 5 3180 3557 3565
mp 3537 3538 3566
intro 3567
mp 3534 3535 3568
intro 3569
mp 3529 715 3570
intro 3571
gen 3572
mp 420 715 3573
intro 3574
dne 3575
intro 3576
gen 3577
gen 3578
mp 495 3521 3579
intro 3580
+ 114 1573
= 1726 3582
imp 3583 86
all 3584
imp 3585 86
imp 3586 86
all 3587
imp 3588 86
+ 129 1616
= 1738 3590
imp 3591 86
all 3592
imp 3593 86
imp 3594 86
all 3595
imp 3596 86
+ 716 1758
+ 425 1760
= 3598 3599
imp 3600 86
all 3601
imp 3602 86
imp 3603 86
all 3604
imp 3605 86
* 727 528
+ 425 3607
= 3608 3590
imp 3609 86
all 3610
imp 3611 86
spec 3604 66 715
* 716 66
+ 129 3614
* 716 67
+ 114 3616
= 3615 3617
spec 3610 67 715
= 3608 1
* 898 5
+ 129 3621
* 727 114
* 3623 17
+ 425 3624
= 3625 1
+ 425 898
= 3627 1
= 1726 1
+ 114 899
* 3623 5
+ 129 3631
= 3632 1
* 17 716
* 1 3634
+ 3635 114
* 727 150
+ 129 3637
= 1 3638
= 3638 1
+ 114 3635
= 130 2569
spec 15 114 715
spec 3642 3635 3643
= 3638 130
= 3637 1
* 716 1134
* 727 766
= 3648 1
* 1 898
* 5 3623
= 3651 56
* 1 727
= 1616 3653
spec 63 716 715
spec 3654 17 3655
refl 3650
law 3657
subst 3652 898 3634 3656 3658
* 1 716
* 3660 17
* 5 727
* 3662 1
* 5 1616
= 3663 3664
spec 82 716 1198
spec 3665 17 3666
* 1573 17
* 1737 114
= 3669 1017
spec 3654 1 3655
refl 3668
law 3672
subst 3670 1573 3660 3671 3673
= 1 3669
* 1737 1
* 727 56
= 3676 3677
* 1758 1
* 749 56
= 3679 3680
all 3681
spec 83 716 715
spec 3682 1 3683
spec 3678 17 3684
subst 3675 3668 3647 3685 3673
subst 3649 3668 3661 3674 3686
subst 3649 3661 3650 3667 3687
subst 3649 3650 3635 3659 3688
= 3637 1616
refl 3616
law 3691
subst 3690 67 1134 1219 3692
subst 3646 3647 3635 3689 3693
refl 3617
law 3695
subst 3645 3616 3635 3694 3696
subst 3640 3641 3636 3644 3697
subst 3639 3617 3636 3698 3696
= 3632 130
= 3631 1
* 3634 1
* 114 727
* 3703 5
= 3704 1
* 17 3660
* 114 3662
= 3707 1
* 1134 716
spec 1230 716 1231
* 67 716
* 150 727
= 3712 3653
refl 3711
law 3714
subst 3713 67 1134 1219 3715
= 1 3712
spec 1093 716 1241
subst 3717 3711 3706 3718 3715
subst 3708 3711 3709 3716 3719
subst 3708 3709 3635 3710 3720
* 17 1573
* 114 1737
= 3723 308
refl 3722
law 3725
subst 3724 1573 3660 3671 3726
* 3703 1
* 114 1616
= 3728 3729
spec 1239 716 1240
spec 3730 1 3731
subst 3705 3722 3706 3727 3732
subst 3705 3706 3635 3721 3733
= 3631 61
refl 899
law 3736
subst 3735 898 3634 3656 3737
subst 3701 3702 3635 3734 3738
refl 3630
law 3740
subst 3700 899 3635 3739 3741
subst 3633 3641 3636 3644 3742
subst 3633 3636 3617 3699 3743
+ 129 61
= 1726 3745
= 1 3623
refl 898
law 3748
subst 3747 898 425 715 3749
refl 429
law 3751
subst 3746 425 898 3750 3752
subst 3629 3630 3617 3744 3753
subst 3628 429 3617 3754 715
+ 425 1134
= 3625 3756
refl 3622
law 3758
subst 3757 898 425 715 3759
subst 3626 427 3617 3755 3760
* 5 3634
+ 3762 129
= 1 3625
+ 129 3762
= 2432 2572
spec 15 129 715
spec 3766 3762 3767
= 3625 2432
= 3624 1
* 3634 5
* 3703 17
= 3772 1
* 5 716
* 17 3774
* 17 727
* 114 3776
= 3777 1
* 1015 716
= 1223 1246
spec 1094 17 1095
spec 3780 716 3781
* 66 716
* 528 727
= 3784 3653
spec 1217 5 1218
refl 3783
law 3787
subst 3785 66 1015 3786 3788
= 1 3784
= 694 1175
spec 1239 5 1240
spec 3791 716 3792
subst 3790 3783 3775 3793 3788
subst 3778 3783 3779 3789 3794
subst 3778 3779 3762 3782 3795
* 17 900
* 727 17
* 114 3798
= 3799 308
spec 3654 5 3655
refl 3797
law 3802
subst 3800 900 3774 3801 3803
spec 3730 5 3731
subst 3773 3797 3775 3804 3805
subst 3773 3775 3762 3796 3806
= 3624 1134
refl 3621
law 3809
subst 3808 898 3634 3656 3810
subst 3770 3771 3762 3807 3811
subst 3769 3621 3762 3812 3759
subst 3626 3765 3763 3768 3813
subst 3764 3622 3763 3814 3759
= 3608 2432
= 3607 1
* 716 1015
* 727 710
= 3819 1
* 5 898
* 17 3623
= 3822 67
refl 3821
law 3824
subst 3823 898 3634 3656 3825
* 3774 17
* 3776 1
* 17 1616
= 3828 3829
spec 1094 716 1095
spec 3830 17 3831
* 900 17
* 3798 114
= 3834 1017
refl 3833
law 3836
subst 3835 900 3774 3801 3837
= 1 3834
* 3798 1
* 727 67
= 3840 3841
spec 3682 5 3683
spec 3842 17 3843
subst 3839 3833 3818 3844 3837
subst 3820 3833 3827 3838 3845
subst 3820 3827 3821 3832 3846
subst 3820 3821 3762 3826 3847
= 3607 1616
refl 3614
law 3850
subst 3849 66 1015 3786 3851
subst 3817 3818 3762 3848 3852
refl 3615
law 3854
subst 3816 3614 3762 3853 3855
subst 3620 3765 3763 3768 3856
subst 3620 3763 3622 3815 3857
subst 3620 3622 3617 3761 3858
mp 3618 3619 3859
intro 3860
mp 3612 3613 3861
intro 3862
mp 3606 715 3863
intro 3864
gen 3865
mp 432 715 3866
intro 3867
dne 3868
mp 3597 715 3869
intro 3870
gen 3871
mp 435 715 3872
intro 3873
dne 3874
mp 3589 715 3875
intro 3876
gen 3877
mp 485 715 3878
intro 3879
dne 3880
intro 3881
intro 3882
gen 3883
gen 3884
gen 3885
gen 3886
mp 492 3581 3887
intro 3888
spec 1732 1 715
= 462 460
spec 1720 5 715
+ 129 891
= 1 3893
refl 460
law 3895
subst 3894 460 462 715 3896
mp 3891 3892 3897
intro 3898
mp 1722 3890 3899
intro 3900
mp 1734 715 3901
intro 3902
gen 3903
mp 465 715 3904
intro 3905
dne 3906
mp 1725 715 3907
intro 3908
gen 3909
mp 468 715 3910
intro 3911
dne 3912
intro 3913
gen 3914
gen 3915
gen 3916
mp 482 3889 3917
intro 3918
= 3278 3582
imp 3920 86
all 3921
imp 3922 86
imp 3923 86
all 3924
imp 3925 86
= 3467 3590
imp 3927 86
all 3928
imp 3929 86
imp 3930 86
all 3931
imp 3932 86
+ 727 1758
= 3934 3599
imp 3935 86
all 3936
imp 3937 86
imp 3938 86
all 3939
imp 3940 86
* 2244 5
+ 749 3942
* 2244 1
+ 716 3944
= 3943 3945
imp 3946 86
all 3947
imp 3948 86
imp 3949 86
all 3950
imp 3951 86
* 749 135
+ 727 3953
= 3954 3599
imp 3955 86
all 3956
imp 3957 86
spec 3950 137 715
* 727 137
+ 716 3960
* 727 25
+ 129 3962
= 3961 3963
spec 3956 25 715
= 3954 1
+ 716 3623
+ 3967 1737
* 749 129
+ 727 3969
* 749 17
+ 3970 3971
= 3972 1
+ 425 3798
+ 3974 1737
+ 716 2249
+ 3976 3971
= 3977 1
+ 1738 3798
+ 716 3971
+ 3980 2249
= 3981 1
+ 3590 3798
+ 425 1758
+ 3984 2249
= 3985 1
+ 3776 129
+ 3653 3987
* 749 137
+ 425 3989
= 1 3990
= 3990 1
+ 3653 3776
+ 129 3993
* 5 749
* 114 749
+ 3995 3996
+ 425 3997
= 3998 1
+ 129 3776
+ 3653 4000
+ 425 3996
+ 3995 4002
+ 3995 1
= 4003 4004
spec 3766 3776 3767
refl 4001
law 4007
subst 4005 4000 3987 4006 4008
+ 425 4004
+ 3995 2432
= 4010 4011
+ 716 8
+ 5 2437
= 4013 4014
all 4015
spec 34 129 715
spec 4016 3653 4017
spec 4012 3776 4018
subst 3999 4001 3988 4009 4019
= 3990 2432
= 3989 1
* 727 42
+ 5 114
* 749 4024
= 4025 1
+ 1616 3798
+ 1758 2249
= 4028 1
+ 3653 3798
+ 3995 2249
= 4031 4004
* 1 749
= 1760 4033
spec 63 727 715
spec 4034 17 4035
refl 4030
law 4037
subst 4032 3798 3776 4036 4038
+ 1 2249
= 4028 4040
spec 4034 1 4035
refl 4027
law 4043
subst 4041 1616 3653 4042 4044
subst 4029 4030 3993 4039 4045
* 749 8
+ 1758 1760
= 4047 4048
* 2244 8
+ 3942 3944
= 4050 4051
all 4052
spec 71 727 715
spec 4053 1 4054
spec 4049 17 4055
subst 4026 4027 3993 4046 4056
= 3989 1760
+ 1 114
= 115 4059
spec 15 17 715
spec 4060 1 4061
refl 3962
law 4063
subst 4058 25 42 4062 4064
subst 4022 4023 3993 4057 4065
refl 3963
law 4067
subst 4021 3962 3993 4066 4068
subst 3992 3994 3988 4020 4069
subst 3991 3963 3988 4070 4068
+ 3653 129
+ 4072 3776
+ 3995 425
+ 4074 3996
= 4075 1
+ 4074 1
= 4077 4011
* 17 2244
+ 4079 5
+ 4080 1
+ 4079 8
= 4081 4082
all 4083
spec 23 3653 715
spec 4084 129 4085
spec 4078 3776 4086
subst 4076 4001 3988 4009 4087
+ 4072 3798
+ 4074 2249
= 4090 4077
refl 4089
law 4092
subst 4091 3798 3776 4036 4093
= 3985 4040
= 3984 1
+ 129 3653
spec 3766 3653 3767
= 3984 2432
refl 3590
law 4100
subst 4099 1616 3653 4042 4101
subst 4096 4097 4072 4098 4102
refl 3983
law 4104
subst 4095 3590 4072 4103 4105
subst 3986 4089 4073 4094 4106
subst 3986 4073 3988 4088 4107
subst 3986 3988 3963 4071 4108
= 3981 4040
refl 3979
law 4111
subst 4110 1738 3590 715 4112
subst 3982 3983 3963 4109 4113
+ 3776 425
+ 3662 4115
= 1 3981
+ 3662 425
+ 4118 3776
* 17 749
+ 4120 716
+ 4121 3996
= 4122 1
+ 425 3776
+ 3662 4124
+ 716 3996
+ 4120 4126
+ 4120 1
= 4127 4128
+ 1 716
= 2437 4130
spec 15 425 715
spec 4131 3776 4132
refl 4125
law 4134
subst 4129 4124 4115 4133 4135
+ 4121 1
+ 4120 2437
= 4137 4138
* 114 2244
+ 4140 5
+ 4141 1
+ 4140 8
= 4142 4143
all 4144
spec 23 3662 715
spec 4145 425 4146
spec 4139 3776 4147
subst 4123 4125 4116 4136 4148
+ 4118 3798
+ 4121 2249
= 4151 4137
refl 4150
law 4153
subst 4152 3798 3776 4036 4154
= 3980 1
+ 425 3662
spec 4131 3662 4132
= 3980 2437
spec 4034 5 4035
refl 1738
law 4161
subst 4159 1737 3662 4160 4162
subst 4156 4157 4118 4158 4163
subst 4110 1738 4118 4164 4112
subst 3982 4150 4119 4155 4165
subst 3982 4119 4116 4149 4166
subst 4117 3979 4116 4167 4112
+ 4115 3662
+ 3996 716
+ 4170 4120
= 4171 1
+ 3776 4118
+ 3996 4128
+ 3996 1
+ 4120 4175
= 4174 4176
* 129 2244
+ 4178 8
+ 4178 1
+ 5 4180
= 4179 4181
all 4182
spec 34 3776 715
spec 4183 3662 4184
spec 4177 425 4185
+ 3776 4157
+ 716 4120
+ 3996 4188
= 4189 4175
refl 4187
law 4191
subst 4190 4157 4118 4158 4192
+ 4170 1
+ 3996 2437
= 4194 4195
+ 4178 5
+ 4197 1
= 4198 4179
all 4199
spec 23 3776 715
spec 4200 425 4201
spec 4196 3662 4202
subst 4172 4187 4173 4193 4203
subst 4172 4173 4116 4186 4204
+ 4115 1737
+ 4170 3971
= 4207 4194
refl 4206
law 4209
subst 4208 1737 3662 4160 4210
+ 1 3971
= 3977 4212
= 3976 1
= 3976 2437
refl 3974
law 4216
subst 4215 3798 3776 4036 4217
subst 4214 4124 4115 4133 4218
refl 3975
law 4220
subst 4213 3974 4115 4219 4221
subst 3978 4206 4169 4211 4222
subst 3978 4169 4116 4205 4223
subst 3978 4116 3979 4168 4224
subst 3978 3979 3963 4114 4225
= 3972 4212
refl 3968
law 4228
subst 4227 3967 3974 715 4229
subst 3973 3975 3963 4226 4230
+ 3703 716
+ 3662 4232
= 1 3972
+ 4232 3662
* 129 749
+ 4236 727
+ 4237 4120
= 4238 1
+ 3662 716
+ 3703 4240
+ 4236 4128
+ 4236 1
+ 4120 4243
= 4242 4244
* 425 2244
+ 4246 8
+ 4246 1
+ 5 4248
= 4247 4249
all 4250
spec 34 3703 715
spec 4251 3662 4252
spec 4245 716 4253
+ 716 3662
+ 3703 4255
+ 727 4120
+ 4236 4257
= 4258 4243
+ 727 1
+ 1 727
= 4260 4261
spec 15 716 715
spec 4262 3662 4263
refl 4256
law 4265
subst 4259 4255 4240 4264 4266
+ 4237 1
+ 4236 4260
= 4268 4269
+ 4246 5
+ 4271 1
= 4272 4247
all 4273
spec 23 3703 715
spec 4274 716 4275
spec 4270 3662 4276
subst 4239 4256 4241 4267 4277
subst 4239 4241 4233 4254 4278
+ 4232 1737
+ 4237 3971
= 4281 4268
refl 4280
law 4283
subst 4282 1737 3662 4160 4284
= 3970 1
+ 716 3703
spec 4262 3703 4263
= 3970 4260
spec 4034 114 4035
refl 3967
law 4291
subst 4289 3623 3703 4290 4292
subst 4286 4287 4232 4288 4293
subst 4227 3967 4232 4294 4229
subst 3973 4280 4235 4285 4295
subst 3973 4235 4233 4279 4296
subst 4234 3968 4233 4297 4229
+ 3662 3703
+ 716 4299
+ 4120 4236
+ 727 4301
= 4302 1
+ 3662 4287
+ 727 4236
+ 4120 4305
= 4306 4128
refl 4304
law 4308
subst 4307 4287 4232 4288 4309
+ 727 4128
+ 4120 4260
= 4311 4312
+ 749 8
+ 749 1
+ 5 4315
= 4314 4316
all 4317
spec 34 716 715
spec 4318 3662 4319
spec 4313 3703 4320
subst 4303 4304 4233 4310 4321
= 3954 4260
= 3953 1
* 727 4024
+ 17 129
* 749 4326
= 4327 1
+ 1737 3623
+ 3971 3969
= 4330 1
+ 3662 3623
+ 4120 3969
= 4333 4128
refl 4332
law 4335
subst 4334 3623 3703 4290 4336
+ 1 3969
= 4330 4338
refl 4329
law 4340
subst 4339 1737 3662 4160 4341
subst 4331 4332 4299 4337 4342
* 749 25
+ 3971 1760
= 4344 4345
spec 4053 5 4054
spec 4346 114 4347
subst 4328 4329 4299 4343 4348
= 3953 1760
spec 3642 5 3643
refl 3960
law 4352
subst 4350 137 4024 4351 4353
subst 4324 4325 4299 4349 4354
refl 3961
law 4356
subst 4323 3960 4299 4355 4357
subst 3966 4300 4233 4322 4358
subst 3966 4233 3968 4298 4359
subst 3966 3968 3963 4231 4360
mp 3964 3965 4361
intro 4362
mp 3958 3959 4363
intro 4364
mp 3952 715 4365
intro 4366
gen 4367
mp 3593 715 4368
intro 4369
dne 4370
mp 3941 715 4371
intro 4372
gen 4373
mp 3596 715 4374
intro 4375
dne 4376
mp 3933 715 4377
intro 4378
gen 4379
mp 432 715 4380
intro 4381
dne 4382
mp 3926 715 4383
intro 4384
gen 4385
mp 435 715 4386
intro 4387
dne 4388
intro 4389
intro 4390
gen 4391
gen 4392
gen 4393
gen 4394
mp 458 3919 4395
intro 4396
+ 114 148
= 461 4398
imp 4399 86
all 4400
imp 4401 86
= 461 148
imp 4403 86
all 4404
imp 4405 86
+ 129 5
= 428 4407
imp 4408 86
all 4409
imp 4410 86
= 428 129
imp 4412 86
all 4413
imp 4414 86
imp 4411 4415
imp 834 4416
= 1573 5
imp 4418 86
all 4419
imp 4420 86
= 1573 18
imp 4422 86
all 4423
imp 4424 86
= 1573 17
imp 4426 86
all 4427
imp 4428 86
imp 4425 4429
imp 4421 4430
all 4431
spec 407 114 715
spec 4432 17 4433
spec 4417 150 4434
= 150 150
spec 4404 5 715
refl 150
law 4438
mp 4436 4437 4439
intro 4440
mp 4406 4435 4441
= 308 409
spec 4400 1 715
= 459 1
= 1 4398
refl 409
law 4447
subst 4446 409 410 715 4448
+ 0 459
= 1 4450
= 4450 1
+ 0 1017
spec 3 1017 715
= 4450 2
refl 410
law 4456
subst 4455 308 1017 1204 4457
subst 4452 4453 1017 4454 4458
subst 4451 410 1017 4459 4457
subst 4445 1017 410 4460 1204
subst 4445 410 409 4449 4461
mp 4443 4444 4462
intro 4463
mp 4402 4442 4464
mp 486 715 4465
intro 4466
gen 4467
mp 413 715 4468
intro 4469
dne 4470
mp 390 715 4471
intro 4472
gen 4473
mp 416 715 4474
intro 4475
dne 4476
intro 4477
gen 4478
gen 4479
mp 424 4397 4480
intro 4481
+ 5 17
= 308 4483
imp 4484 86
all 4485
imp 4486 86
= 461 18
imp 4488 86
all 4489
imp 4490 86
imp 4491 824
imp 1282 4492
= 428 18
imp 4494 86
all 4495
imp 4496 86
imp 4497 834
imp 830 4498
all 4499
spec 402 17 715
spec 4500 1 4501
spec 4493 5 4502
mp 398 4503 715
spec 2030 1 2031
subst 824 8 13 4505 715
mp 4487 4504 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
mp 408 4482 4512
intro 4513
+ 114 17
= 461 4515
imp 4516 86
all 4517
+ 129 114
+ 4519 1
= 4520 129
imp 4521 86
all 4522
imp 4523 86
spec 94 129 715
subst 4421 0 17 3160 4525
intro 4526
= 115 0
imp 4528 86
all 4529
imp 4530 86
spec 236 17 715
+ 114 129
+ 4533 1
+ 0 129
= 4534 4535
imp 4536 86
all 4537
imp 4538 86
+ 4407 1
+ 0 5
= 4540 4541
imp 4542 86
all 4543
imp 4544 86
= 130 0
imp 4546 86
all 4547
imp 4548 86
imp 4545 4549
+ 425 5
+ 4551 1
= 4552 18
imp 4553 86
all 4554
imp 4555 86
= 2432 17
imp 4557 86
all 4558
imp 4559 86
imp 4556 4560
all 4561
spec 168 17 715
spec 4562 0 4563
spec 4550 114 4564
= 4520 4535
imp 4566 86
all 4567
imp 4568 86
= 4534 4519
imp 4570 86
all 4571
imp 4572 86
+ 129 425
+ 4574 1
+ 425 129
= 4575 4576
imp 4577 86
all 4578
imp 4579 86
+ 4576 1
= 4581 5
imp 4582 86
all 4583
imp 4584 86
= 4575 5
imp 4586 86
all 4587
imp 4588 86
imp 4585 4589
imp 4580 4590
+ 0 114
+ 425 716
+ 4593 1
= 4594 17
imp 4595 86
all 4596
imp 4597 86
= 4594 5
imp 4599 86
all 4600
imp 4601 86
imp 110 4602
imp 4598 4603
all 4604
+ 17 114
spec 127 4606 715
spec 4605 4515 4607
spec 4591 4592 4608
= 4606 4515
= 4533 1
imp 4611 4589
spec 112 4606 715
spec 4612 4515 4613
= 1 4519
spec 3642 17 3643
refl 4515
law 4617
subst 4615 4515 4606 4616 4618
mp 4610 4614 4619
mp 4573 4609 4620
= 130 4535
imp 4622 86
all 4623
imp 4624 86
= 4581 425
imp 4626 86
all 4627
imp 4628 86
= 2432 5
imp 4630 86
all 4631
imp 4632 86
imp 4633 4585
imp 4629 4634
+ 716 425
+ 4636 1
= 4637 17
imp 4638 86
all 4639
imp 4640 86
= 4637 5
imp 4642 86
all 4643
imp 4644 86
imp 110 4645
imp 4641 4646
all 4647
spec 127 4515 715
spec 4648 114 4649
spec 4635 4592 4650
mp 4524 4651 715
= 114 4592
= 129 1
imp 4654 4633
spec 112 114 715
spec 4655 4592 4656
= 1 4535
spec 3 114 715
refl 4592
law 4660
subst 4658 4592 114 4659 4661
mp 4653 4657 4662
mp 4625 4652 4663
mp 4569 4621 4664
mp 4539 4565 4665
mp 4531 4532 4666
mp 301 4527 4667
intro 4668
= 2182 129
imp 4670 86
all 4671
imp 4672 86
= 4520 426
imp 4674 86
all 4675
imp 4676 86
= 4581 898
imp 4678 86
all 4679
imp 4680 86
+ 898 1
= 4682 5
imp 4683 86
all 4684
imp 4685 86
imp 4686 4585
imp 4681 4687
spec 4648 461 4649
spec 4688 114 4689
= 4515 461
= 4519 1
imp 4692 4585
spec 112 4515 715
spec 4693 461 4694
= 1 426
refl 461
law 4697
subst 4696 461 4515 715 4698
mp 4691 4695 4699
mp 4677 4690 4700
= 1958 129
imp 4702 86
all 4703
imp 4704 86
= 2182 891
imp 4706 86
all 4707
imp 4708 86
* 716 114
= 4682 4710
imp 4711 86
all 4712
imp 4713 86
+ 4710 1
= 4715 5
imp 4716 86
all 4717
imp 4718 86
imp 4719 4686
imp 4714 4720
+ 3623 1
= 4722 17
imp 4723 86
all 4724
imp 4725 86
= 4722 5
imp 4727 86
all 4728
imp 4729 86
imp 110 4730
imp 4726 4731
all 4732
spec 127 461 715
spec 4733 459 4734
spec 4721 114 4735
= 2432 425
imp 4737 86
all 4738
imp 4739 86
= 2437 716
imp 4741 86
all 4742
imp 4743 86
= 4682 900
imp 4745 86
all 4746
imp 4747 86
imp 110 4748
imp 4744 4749
= 4260 727
imp 4751 86
all 4752
imp 4753 86
+ 3798 1
= 4755 1737
imp 4756 86
all 4757
imp 4758 86
imp 110 4759
imp 4754 4760
all 4761
= 4315 114
imp 4763 86
all 4764
imp 4765 86
+ 3971 1
= 4767 150
imp 4768 86
all 4769
imp 4770 86
imp 110 4771
imp 4766 4772
all 4773
all 4774
spec 159 129 715
spec 4775 129 4776
spec 4762 1 4777
spec 4750 5 4778
spec 99 129 715
mp 4740 4779 4780
mp 206 4781 3023
mp 4709 4736 4782
= 459 114
= 891 1
imp 4785 4719
spec 112 459 715
spec 4786 114 4787
mp 4784 4788 715
mp 4705 4783 4789
mp 4673 4701 4790
mp 4524 4669 4791
mp 1286 715 4792
intro 4793
= 1573 129
imp 4795 86
all 4796
imp 4797 86
spec 4796 1 715
= 1718 4519
+ 1 900
= 4801 2569
= 900 129
imp 4802 4803
+ 1 3798
= 4805 13
= 3798 5
imp 4806 4807
all 4808
spec 46 428 715
spec 4809 114 4810
spec 4804 129 4811
= 3278 1
+ 891 428
+ 4710 900
= 4815 1
* 425 25
* 716 137
= 4818 1
= 4818 1573
refl 4817
law 4821
subst 4820 25 5 715 4822
subst 4819 426 4519 715 4823
= 1 4818
* 716 115
+ 4710 1573
= 4826 4827
* 727 8
+ 1737 1616
= 4829 4830
all 4831
spec 71 425 715
spec 4832 17 4833
spec 4828 1 4834
subst 4825 4817 4814 4835 4822
subst 4816 4817 4519 4824 4836
= 3278 4801
= 1 4710
refl 891
law 4840
subst 4839 891 129 715 4841
refl 1718
law 4843
subst 4838 129 891 4842 4844
subst 4813 4814 4519 4837 4845
mp 4800 4812 4846
mp 1283 4799 4847
intro 4848
mp 4798 715 4849
intro 4850
gen 4851
mp 109 715 4852
intro 4853
dne 4854
mp 1286 715 4855
intro 4856
mp 202 4794 4857
intro 4858
dne 4859
mp 1286 715 4860
intro 4861
gen 4862
mp 4518 715 4863
intro 4864
dne 4865
mp 1282 715 4866
intro 4867
gen 4868
mp 389 715 4869
intro 4870
dne 4871
intro 4872
intro 4873
gen 4874
gen 4875
gen 4876
mp 403 4514 4877
intro 4878
mp 370 715 715
intro 4880
intro 4881
mp 372 715 4882
intro 4883
dne 4884
mp 241 715 715
intro 4886
intro 4887
mp 369 4885 4888
intro 4889
dne 4890
mp 241 715 4891
mp 372 715 3329
intro 4893
dne 4894
mp 360 715 4895
imp 364 360
imp 499 4897
= 67 114
imp 4899 86
all 4900
imp 4901 86
all 4898
imp 4903 86
imp 4902 4904
imp 4905 86
imp 4906 86
imp 3346 4907
mp 4906 715 715
intro 4909
intro 4910
mp 4908 715 4911
intro 4912
dne 4913
mp 4903 715 715
intro 4915
intro 4916
mp 4905 4914 4917
intro 4918
dne 4919
spec 4898 1 4920
mp 364 4921 715
mp 360 4922 715
intro 4923
intro 4924
gen 4925
mp 376 4896 4926
intro 4927
mp 379 4892 4928
intro 4929
intro 4930
gen 4931
gen 4932
gen 4933
mp 386 4879 4934
intro 4935
+ 17 51
+ 4937 1
+ 5 51
= 4938 4939
imp 4940 86
all 4941
imp 4942 86
= 4540 18
imp 4944 86
all 4945
imp 4946 86
= 130 17
imp 4948 86
all 4949
imp 4950 86
imp 4947 4951
all 4952
spec 168 5 715
spec 4953 1 4954
spec 166 51 4955
= 171 4939
imp 4957 86
all 4958
imp 4959 86
= 4938 170
imp 4961 86
all 4962
imp 4963 86
+ 114 51
+ 4965 1
= 4966 264
imp 4967 86
all 4968
imp 4969 86
= 4966 5
imp 4971 86
all 4972
imp 4973 86
imp 1478 4974
imp 4970 4975
+ 1 51
+ 129 51
+ 4978 1
= 4979 17
imp 4980 86
all 4981
imp 4982 86
= 4979 5
imp 4984 86
all 4985
imp 4986 86
imp 110 4987
imp 4983 4988
all 4989
spec 127 4939 715
spec 4990 6 4991
spec 4976 4977 4992
= 4939 6
= 4937 1
imp 4995 4974
spec 112 4939 715
spec 4996 6 4997
+ 51 5
= 1 170
= 170 1
spec 2030 51 2031
= 1 4937
s 3558
+ 17 0
s 5005
= 5006 195
refl 5004
law 5008
subst 5007 3558 5 3560 5009
addS 5 0
law 5011
subst 4995 5004 6 5010 5012
refl 4939
law 5014
subst 5003 4939 6 5013 5015
subst 5001 4939 4999 5002 5016
refl 6
law 5018
subst 5000 6 4999 5017 5019
subst 4995 4999 6 5020 5002
mp 4994 4998 5021
mp 4964 4993 5022
= 7 4939
imp 5024 86
all 5025
imp 5026 86
imp 188 1478
imp 2454 5028
= 560 17
imp 5030 86
all 5031
imp 5032 86
imp 110 2387
imp 5033 5034
all 5035
spec 127 6 715
spec 5036 195 5037
spec 5029 4977 5038
mp 175 5039 715
= 195 4977
= 6 1
imp 5042 188
spec 112 195 715
spec 5043 4977 5044
= 1 4939
spec 15 1 715
spec 14 51 5047
refl 4977
law 5049
subst 5046 4977 252 5048 5050
= 4939 1
+ 1 0
s 5053
= 5004 195
add0 1
law 5056
refl 5054
law 5058
subst 5055 5053 1 5057 5059
addS 1 0
law 5061
subst 5052 5054 195 5060 5062
subst 5046 4977 195 5063 5050
subst 5042 4977 252 5048 5064
subst 5042 252 4977 5051 5065
mp 5041 5045 5066
mp 5027 5040 5067
mp 4960 5023 5068
mp 4943 4956 5069
intro 5070
gen 5071
gen 5072
mp 356 4936 5073
intro 5074
imp 320 86
all 5076
imp 5077 86
imp 1950 86
all 5079
imp 5080 86
spec 5079 1 715
imp 533 1950
imp 600 1982
all 5084
imp 2078 2009
all 5086
all 5087
spec 324 114 715
spec 5088 17 5089
spec 5085 5 5090
spec 5083 1 5091
mp 291 5092 715
mp 320 5082 5093
intro 5094
mp 5081 715 5095
intro 5096
gen 5097
mp 293 715 5098
intro 5099
dne 5100
mp 5078 715 5101
intro 5102
gen 5103
mp 296 3060 5104
intro 5105
dne 5106
mp 351 715 5107
intro 5108
= 5 5
imp 193 5110
+ 56 17
= 5112 17
imp 5113 86
all 5114
imp 5115 86
imp 5116 86
imp 188 5117
imp 5118 86
imp 256 5119
imp 5120 86
imp 5111 5121
imp 5122 86
spec 349 5 715
intro 1020
mp 5111 715 5125
mp 5120 5126 3127
intro 5127
mp 5123 5124 5128
intro 5129
mp 351 715 5130
intro 5131
mp 194 5109 5132
intro 5133
dne 5134
gen 5135
gen 5136
mp 353 5075 5137
intro 5138
mp 303 715 3164
mp 286 715 3155
spec 311 5 715
mp 290 715 2093
intro 5143
dne 5144
mp 288 5142 5145
intro 5146
mp 313 5141 5147
intro 5148
intro 5149
mp 317 5140 5150
intro 5151
intro 5152
gen 5153
gen 5154
gen 5155
gen 5156
mp 325 5139 5157
intro 5158
spec 257 1 715
mp 256 5160 715
imp 1853 86
all 5162
imp 5163 86
imp 1866 86
all 5165
imp 5166 86
subst 327 5 195 715 1020
= 7 170
imp 5169 86
all 5170
imp 5171 86
+ 2470 5
= 5173 129
imp 5174 86
all 5175
imp 5176 86
imp 5177 86
imp 5172 5178
imp 5179 86
imp 5180 86
all 5181
spec 281 1 715
spec 280 17 5183
+ 2482 1
= 5185 425
imp 5186 86
imp 1458 5187
imp 5188 86
imp 5189 86
all 5190
imp 5191 86
imp 5192 86
all 5193
imp 5194 86
= 7 561
imp 5196 86
all 5197
imp 5198 86
+ 566 1
= 5200 716
imp 5201 86
imp 5199 5202
imp 5203 86
imp 5204 86
all 5205
imp 5206 86
imp 5207 86
all 5208
imp 5209 86
spec 5208 1 715
= 171 264
imp 5212 86
all 5213
imp 5214 86
imp 5215 5175
imp 5216 86
spec 5190 5 715
mp 5215 715 715
mp 5174 5219 715
intro 5220
mp 5217 5218 5221
intro 5222
mp 5192 5211 5223
intro 5224
mp 5210 715 5225
intro 5226
gen 5227
mp 5176 715 5228
intro 5229
dne 5230
intro 5231
mp 5177 715 715
intro 5233
intro 5234
mp 5179 715 5235
intro 5236
dne 5237
mp 5177 5232 5238
intro 5239
mp 5172 715 715
intro 5241
intro 5242
mp 5179 715 5243
intro 5244
dne 5245
mp 5172 5240 5246
intro 5247
mp 5180 5248 715
mp 5195 715 5249
intro 5250
gen 5251
mp 5182 5184 5252
intro 5253
dne 5254
subst 5167 195 5 5168 5255
mp 5164 715 5256
intro 5257
gen 5258
mp 198 5161 5259
intro 5260
dne 5261
intro 5262
gen 5263
gen 5264
mp 300 5159 5265
intro 5266
= 270 170
imp 5268 86
all 5269
imp 5270 86
imp 5271 86
imp 268 5272
imp 5273 86
imp 5274 86
all 5275
imp 5276 86
imp 280 5277
all 5278
= 5173 0
imp 5280 86
all 5281
imp 5282 86
imp 5283 86
imp 5172 5284
imp 5285 86
imp 5286 86
all 5287
imp 5288 86
ind 280
+ 55 0
= 5291 0
imp 5292 86
all 5293
imp 5294 86
imp 5295 86
imp 262 5296
imp 5297 86
spec 5287 0 715
spec 262 1 715
mp 262 715 5300
* 195 0
+ 5302 0
= 5303 0
spec 5293 0 715
* 6 0
+ 5306 0
= 5307 1
mul0 195
law 5309
add0 5302
law 5311
subst 5308 5302 0 5310 5312
mp 5304 5305 5313
intro 5314
mp 5295 5301 5315
intro 5316
mp 5298 5299 5317
intro 5318
mp 5289 5290 5319
+ 569 5
= 5321 264
imp 5322 86
all 5323
imp 5324 86
imp 5325 86
imp 1458 5326
imp 5327 86
imp 5328 86
all 5329
imp 5330 86
mp 274 715 715
intro 5332
intro 5333
mp 276 715 5334
intro 5335
dne 5336
* 561 1
+ 5338 5
= 5339 559
imp 5340 86
all 5341
imp 5342 86
imp 5343 86
imp 5199 5344
imp 5345 86
imp 5346 86
all 5347
imp 5348 86
= 6 264
imp 5350 86
s 170
+ 5352 1
= 5353 559
imp 5354 86
all 5355
imp 5356 86
+ 569 170
= 5358 264
imp 5359 86
all 5360
imp 5361 86
imp 5362 86
imp 5357 5363
imp 5364 86
spec 5347 6 715
= 171 559
imp 5367 86
all 5368
imp 5369 86
imp 5001 86
s 264
+ 5372 1
= 5373 5
imp 5374 86
all 5375
imp 5376 86
imp 5371 5377
imp 1478 5378
spec 212 6 715
spec 5379 264 5380
mp 5370 5381 715
mp 5351 5382 715
mp 5357 715 5383
+ 269 6
= 5385 170
spec 5360 1 715
+ 566 170
= 5388 1
s 270
+ 566 17
s 5391
= 5392 195
refl 5390
law 5394
subst 5393 270 17 715 5395
addS 269 5
law 5397
subst 5389 5390 170 5396 5398
mp 5386 5387 5399
intro 5400
mp 5362 5384 5401
intro 5402
mp 5365 5366 5403
intro 5404
mp 5349 715 5405
intro 5406
+ 569 0
= 5408 264
imp 5409 86
all 5410
imp 5411 86
imp 5412 86
imp 2383 5413
imp 5414 86
spec 5347 0 715
spec 262 114 715
mp 2383 715 5417
* 264 195
+ 5419 0
= 5420 170
spec 5410 195 715
+ 2902 0
= 5423 1
+ 269 264
= 2745 1
+ 61 1
+ 61 170
= 5427 5428
= 1 559
subst 5000 6 264 715 5019
refl 264
law 5432
subst 5430 264 6 5431 5433
+ 55 6
refl 5435
law 5436
subst 5429 6 264 5434 5437
subst 5426 5385 170 5399 5438
mulS 264 1
law 5440
add0 5419
law 5442
subst 5424 5419 5425 5441 5443
subst 5424 5425 170 5439 5444
mp 5421 5422 5445
intro 5446
mp 5412 5418 5447
intro 5448
mp 5415 5416 5449
intro 5450
mp 5349 715 5451
intro 5452
mp 5351 5407 5453
intro 5454
dne 5455
mp 5349 715 5456
intro 5457
gen 5458
mp 273 5337 5459
intro 5460
dne 5461
intro 5462
mp 268 715 715
intro 5464
intro 5465
mp 276 715 5466
intro 5467
dne 5468
mp 268 5463 5469
mp 5331 715 5470
intro 5471
gen 5472
mp 279 715 5473
intro 5474
dne 5475
intro 5476
gen 5477
mp 5279 5320 5478
gen 5479
mp 282 5267 5480
intro 5481
gen 3151
mp 263 5482 5483
intro 5484
spec 200 1 715
mp 194 5486 3125
intro 5487
gen 5488
mp 258 5485 5489
intro 5490
mp 94 715 1027
spec 89 1 715
mp 89 715 5493
intro 715
intro 5495
gen 5496
mp 244 5494 5497
intro 5498
mp 247 5492 5499
intro 5500
gen 5501
mp 251 5491 5502
intro 5503
spec 216 1 715
spec 215 0 5505
mp 235 5506 715
mp 104 5507 3054
intro 5508
gen 5509
mp 237 5504 5510
intro 5511
imp 119 86
= 223 222
= 115 129
imp 5515 86
all 5516
imp 5517 86
= 222 1053
imp 5519 1534
imp 5518 5520
= 1053 223
imp 5522 601
imp 4951 5523
all 5524
spec 228 5 715
spec 5525 17 5526
spec 5521 1 5527
imp 1468 86
imp 5529 1441
spec 208 17 715
spec 5530 5 5531
mp 5513 5532 715
mp 679 5528 5533
* 114 6
= 1 5535
refl 222
law 5537
subst 5536 222 223 715 5538
mp 5514 5534 5539
subst 327 5 17 5540 1020
mp 37 715 5541
intro 5542
= 1053 222
= 114 17
imp 5544 5545
imp 134 5546
* 129 195
= 5548 223
imp 5549 2187
imp 4560 5550
all 5551
spec 228 17 715
spec 5552 5 5553
spec 5547 1 5554
mp 119 5555 715
mp 224 5556 715
mp 37 715 5557
intro 5558
mp 5513 5543 5559
intro 5560
dne 5561
intro 5562
gen 5563
gen 5564
gen 5565
mp 232 5512 5566
intro 5567
* 1 6
= 5569 0
= 129 130
+ 129 0
= 1 5572
refl 1897
law 5574
subst 5573 1897 114 1899 5575
subst 5571 0 1 3123 5576
subst 4654 115 17 715 5577
intro 5578
= 5427 0
+ 1015 1
= 5581 0
imp 5582 193
spec 220 61 715
spec 5583 1 5584
+ 1015 5
= 5586 1
* 5 170
= 1 5588
mulS 1 5
law 5590
refl 5569
law 5592
subst 5589 5569 5427 5591 5593
subst 5587 5569 0 715 5594
mp 5580 5585 5595
mp 193 5579 5596
intro 5597
+ 5535 5569
+ 5535 0
= 5599 5600
+ 1 5588
= 5602 5053
= 5588 0
imp 5603 5604
* 17 264
+ 1 5606
= 5607 13
= 5606 5
imp 5608 5609
all 5610
spec 46 5569 715
spec 5611 0 5612
spec 5605 5535 5613
* 129 170
+ 5615 5588
= 5616 1
* 115 6
* 4407 170
= 5619 1
* 17 6
* 114 170
= 5622 1
+ 5615 0
= 1 5624
add0 5535
law 5626
refl 5600
law 5628
subst 5625 5600 5535 5627 5629
= 1 5615
refl 5535
law 5632
subst 5631 5535 5621 715 5633
subst 5623 5535 5600 5630 5634
* 1 170
= 5619 5636
refl 5618
law 5638
subst 5637 115 17 715 5639
subst 5620 5621 5600 5635 5640
+ 766 114
+ 61 5642
+ 1 5643
= 1 5619
* 4059 4999
+ 5 129
+ 51 17
* 5647 5648
= 5649 1
+ 1 61
+ 5651 5642
+ 5 1015
+ 5653 1
+ 5 5581
= 5654 5655
spec 23 1 715
spec 22 61 5657
spec 5656 5642 5658
* 1 4999
* 114 4999
+ 5660 5661
* 5 5648
* 129 5648
+ 5663 5664
= 5665 1
+ 5651 5661
+ 5653 5664
= 5668 5654
= 5664 1
+ 114 766
spec 3642 766 3643
* 114 51
+ 5673 150
* 129 51
+ 5675 148
= 5676 1
+ 114 150
+ 129 148
= 5679 130
refl 5678
law 5681
subst 5680 150 766 1103 5682
+ 1 148
= 5676 5684
spec 53 114 715
refl 5674
law 5687
subst 5685 5673 114 5686 5688
subst 5677 5678 5671 5683 5689
* 129 252
+ 5675 461
= 5691 5692
* 425 8
+ 426 428
= 5694 5695
all 5696
spec 71 114 715
spec 5697 51 5698
spec 5693 5 5699
subst 5670 5674 5671 5690 5700
subst 5670 5671 5642 5672 5701
refl 5667
law 5703
subst 5669 5661 5642 5702 5704
+ 1 5664
= 5665 5706
= 5663 1
+ 52 61
* 5 51
+ 5710 1015
+ 1 1015
= 5711 5712
spec 53 1 715
refl 5709
law 5715
subst 5713 52 1 5714 5716
* 5 252
+ 5710 56
= 5718 5719
spec 71 1 715
spec 70 51 5721
spec 5720 5 5722
subst 5708 5709 5651 5717 5723
refl 5662
law 5725
subst 5707 5660 5651 5724 5726
subst 5666 5667 5652 5705 5727
* 5647 1
+ 56 461
= 5729 5730
spec 77 1 715
spec 76 114 5732
spec 5731 4999 5733
subst 5650 5662 5652 5728 5734
subst 5650 5652 5644 5659 5735
* 4059 6
* 5647 170
= 5738 5729
refl 5737
law 5740
subst 5739 6 4999 5017 5741
spec 3642 1 3643
subst 5637 115 4059 5743 5639
subst 5620 5737 5646 5742 5744
subst 5620 5646 5644 5736 5745
subst 5645 5618 5644 5746 5639
+ 5642 5651
+ 804 129
+ 5749 5653
= 5750 1
+ 61 114
+ 1 5752
+ 766 5753
+ 1015 129
+ 5 5755
+ 804 5756
= 5757 1
+ 766 5752
+ 1 5759
+ 804 5755
+ 5 5761
= 5762 8
+ 804 5581
+ 804 1
+ 1015 5765
= 5764 5766
+ 722 8
+ 722 1
+ 5 5769
= 5768 5770
all 5771
spec 34 766 715
spec 5772 61 5773
spec 5767 114 5774
refl 5760
law 5776
subst 5763 5759 5643 5775 5777
+ 804 8
+ 5 5765
= 5779 5780
spec 5772 1 5773
spec 5781 5752 5782
subst 5758 5760 5644 5778 5783
+ 114 5651
+ 766 5785
+ 129 5653
+ 804 5787
= 5788 5765
= 5787 1
+ 114 61
+ 1 5791
+ 129 1015
+ 5 5793
= 5794 8
spec 3642 61 3643
refl 5792
law 5797
subst 5795 5791 5752 5796 5798
+ 129 8
+ 5 130
= 5800 5801
+ 425 8
+ 5 2432
= 5803 5804
all 5805
spec 34 114 715
spec 5806 1 5807
spec 5802 61 5808
subst 5790 5792 5753 5799 5809
refl 5786
law 5811
subst 5789 5785 5753 5810 5812
+ 5749 1
+ 804 130
= 5814 5815
+ 722 5
+ 5817 1
= 5818 5768
all 5819
spec 23 766 715
spec 5820 114 5821
spec 5816 5651 5822
subst 5751 5786 5754 5813 5823
subst 5751 5754 5644 5784 5824
+ 5642 5569
+ 5749 5588
= 5827 5814
= 5588 1
= 5588 56
subst 5830 6 4999 5017 5593
subst 5829 5660 5651 5724 5831
refl 5826
law 5833
subst 5828 5569 5651 5832 5834
= 5616 5602
= 5615 1
= 5615 461
subst 5838 6 4999 5017 5633
subst 5837 5661 5642 5702 5839
refl 5599
law 5841
subst 5836 5535 5642 5840 5842
subst 5617 5826 5748 5835 5843
subst 5617 5748 5644 5825 5844
subst 5617 5644 5618 5747 5845
subst 5617 5618 5600 5641 5846
mp 5601 5614 5847
mp 5570 5598 5848
mp 5545 715 5849
intro 5850
gen 5851
mp 118 715 5852
intro 5853
dne 5854
intro 5855
intro 5856
gen 5857
gen 5858
gen 5859
mp 229 5568 5860
intro 5861
+ 5 195
= 5863 0
= 195 0
imp 5864 5865
imp 219 5866
all 5867
= 5053 0
imp 5869 3101
ind 219
mp 5870 5871 3117
= 9 0
nz 8
law 5874
s 18
= 5876 1
+ 17 6
= 1 5878
addS 5 1
law 5880
refl 5863
law 5882
subst 5879 5863 9 5881 5883
subst 5877 5863 0 715 5884
mp 5873 5875 5885
intro 5886
dne 5887
intro 5888
intro 5889
gen 5890
mp 5868 5872 5891
gen 5892
mp 221 5862 5893
intro 5894
= 171 17
imp 5896 86
all 5897
imp 5898 86
spec 183 5 715
spec 5036 1 5037
spec 1480 5 5901
imp 603 1478
imp 123 5903
spec 212 5 715
spec 5904 1 5905
mp 110 5906 715
mp 189 5907 715
mp 188 5902 5908
mp 206 5909 715
mp 5899 5900 5910
intro 5911
dne 5912
intro 5913
intro 5914
gen 5915
gen 5916
mp 217 5895 5917
intro 5918
mp 194 5486 715
= 560 114
imp 5921 86
all 5922
imp 5923 86
spec 5922 1 715
+ 559 5
= 5926 1
= 1 135
refl 137
law 5929
subst 5928 137 17 715 5930
subst 302 17 137 5931 3159
= 5926 130
+ 51 4059
+ 114 195
+ 129 6
= 1 5936
= 5936 1
+ 114 252
+ 129 4999
= 5940 1
+ 51 115
+ 51 4407
= 5943 252
refl 5942
law 5945
subst 5944 115 4059 5743 5946
+ 129 252
+ 51 130
= 5948 5949
spec 5806 51 5807
spec 5950 1 5951
subst 5941 5942 5934 5947 5952
= 5936 130
refl 5935
law 5955
subst 5954 195 252 5065 5956
subst 5938 5939 5934 5953 5957
subst 5937 5935 5934 5958 5956
+ 51 114
+ 5960 1
+ 51 129
+ 5962 5
= 5963 1
+ 5962 1
= 5965 5949
+ 4999 1
+ 51 8
= 5967 5968
all 5969
spec 23 51 715
spec 5970 114 5971
spec 5966 1 5972
subst 5964 5942 5934 5947 5973
= 5926 13
= 559 1
spec 3642 51 3643
= 1 4978
= 4978 1
s 1897
s 5572
= 5981 195
refl 5980
law 5983
subst 5982 1897 114 1899 5984
addS 114 0
law 5986
subst 5979 5980 264 5985 5987
refl 4965
law 5989
subst 5978 4965 264 5988 5990
subst 5976 4965 5960 5977 5991
refl 581
law 5993
subst 5975 264 5960 5992 5994
subst 5927 5961 5934 5974 5995
subst 5927 5934 5935 5959 5996
subst 5933 195 5 5168 5997
subst 5927 137 17 5932 5998
mp 1471 5925 5999
intro 6000
mp 5924 715 6001
intro 6002
gen 6003
mp 198 5920 6004
intro 6005
dne 6006
mp 1474 715 6007
intro 6008
= 114 115
= 1 1897
add0 17
law 6012
refl 5005
law 6014
subst 6011 5005 17 6013 6015
subst 6010 0 1 3123 6016
subst 2161 25 5 715 6017
mp 37 715 6018
intro 6019
dne 6020
mp 1474 715 6021
intro 6022
mp 194 6009 6023
intro 6024
dne 6025
mp 1474 715 6026
intro 6027
gen 6028
mp 109 715 6029
intro 6030
dne 6031
intro 6032
intro 6033
gen 6034
gen 6035
mp 213 5919 6036
intro 6037
imp 188 86
= 8 170
imp 6040 86
all 6041
imp 6042 86
imp 6039 6043
all 6044
imp 208 6045
all 6046
imp 104 86
imp 6048 235
all 6049
ind 208
mp 104 715 3054
intro 6052
dne 6053
intro 6054
gen 6055
mp 6050 6051 6056
= 8 559
imp 6058 86
all 6059
imp 6060 86
spec 177 1 715
spec 176 17 6062
spec 5530 1 715
imp 1468 2415
spec 177 17 715
spec 6065 1 6066
mp 123 6067 715
subst 2387 195 5 5168 6068
mp 1474 715 6069
intro 6070
mp 3015 6064 6071
mp 3019 6063 6072
subst 6061 195 5 5168 6073
mp 1369 715 6074
intro 6075
gen 6076
mp 198 5920 6077
intro 6078
dne 6079
mp 6043 715 6080
intro 6081
= 8 264
imp 6083 86
all 6084
imp 6085 86
spec 104 6 715
subst 6086 0 1 3123 6087
mp 6043 715 6088
intro 6089
mp 194 6082 6090
intro 6091
dne 6092
intro 6093
gen 6094
intro 6095
gen 6096
mp 6047 6057 6097
mp 209 6038 6098
intro 6099
imp 5865 86
= 6 195
imp 6102 86
all 6103
imp 6104 86
imp 6101 6105
imp 200 6106
all 6107
imp 3101 86
= 0 195
imp 6110 86
all 6111
imp 6112 86
imp 6109 6113
ind 200
mp 3101 715 1506
intro 6116
dne 6117
intro 6118
mp 6114 6115 6119
= 195 195
spec 6103 1 715
refl 195
law 6123
mp 6121 6122 6124
intro 6125
intro 6126
intro 6127
gen 6128
mp 6108 6120 6129
mp 201 6100 6130
intro 6131
mp 188 5902 715
spec 112 1 715
spec 111 5 6134
subst 327 5 1 715 1020
mp 1416 6135 6136
mp 206 6133 6137
mp 5899 5900 6138
intro 6139
intro 6140
gen 6141
gen 6142
mp 192 6132 6143
intro 6144
nz 1
law 6146
= 5863 3558
+ 1 6
= 6149 5053
= 6 0
imp 6150 6151
+ 1 170
= 6153 13
= 170 5
imp 6154 6155
all 6156
spec 46 195 715
spec 6157 0 6158
spec 6152 5 6159
= 5878 1
+ 170 5
= 6162 1
= 1 5005
refl 3558
law 6165
subst 6164 3558 5 3560 6166
subst 6163 5 3558 6167 715
+ 51 13
= 1 6162
+ 5648 5
= 6171 1
+ 51 18
= 6173 252
refl 5968
law 6175
subst 6174 8 13 4505 6176
+ 5648 1
+ 51 25
= 6178 6179
spec 5970 5 5971
spec 6180 1 6181
subst 6172 5968 6169 6177 6182
= 6162 13
refl 7
law 6185
subst 6184 6 4999 5017 6186
subst 6163 5967 6169 6183 6187
subst 6170 7 6169 6188 6186
+ 5 252
+ 17 4999
= 6191 1
+ 17 252
= 6193 6179
+ 114 8
+ 5 115
= 6195 6196
all 6197
spec 34 5 715
spec 6198 51 6199
spec 6194 1 6200
subst 6192 5968 6169 6177 6201
= 5878 25
subst 6203 195 252 5065 5883
subst 6161 6190 6169 6202 6204
subst 6161 6169 7 6189 6205
subst 6161 7 3558 6168 6206
mp 6148 6160 6207
mp 5865 6147 6208
mp 86 715 6209
intro 6210
gen 6211
mp 181 715 6212
intro 6213
dne 6214
intro 6215
gen 6216
mp 184 6145 6217
intro 6218
spec 2452 1 715
+ 264 5
= 6221 195
= 1 137
refl 25
law 6224
subst 6223 25 5 715 6225
subst 327 5 25 6226 1020
= 6221 1
+ 51 42
s 25
s 137
= 1 6231
= 6231 1
+ 42 51
+ 4024 51
= 6235 1
+ 1 5648
= 6190 5968
spec 34 1 715
spec 33 51 6239
spec 6238 17 6240
+ 1 4937
+ 5 4965
= 6243 8
spec 4060 51 4061
refl 6242
law 6246
subst 6244 4937 5648 6245 6247
+ 4024 1
= 6249 6196
spec 22 17 5657
spec 6250 51 6251
subst 6236 6242 6237 6248 6252
subst 6236 6237 6229 6241 6253
s 42
= 1 6235
+ 42 0
s 6257
+ 4024 0
s 6259
= 6260 195
add0 42
law 6262
refl 6258
law 6264
subst 6261 6257 42 6263 6265
addS 42 0
law 6267
subst 6236 6258 6255 6266 6268
refl 6234
law 6270
subst 6256 6234 6255 6269 6271
= 6231 195
refl 6230
law 6274
subst 6273 25 42 4062 6275
subst 6233 6255 6234 6272 6276
subst 6233 6234 6229 6254 6277
subst 6232 6230 6229 6278 6275
+ 5960 5
= 6280 1
+ 51 137
= 6282 252
refl 6179
law 6284
subst 6283 25 42 4062 6285
= 5961 5942
spec 5970 17 5971
spec 6287 1 6288
subst 6281 6179 6229 6286 6289
= 6221 13
= 264 1
= 1 4965
= 4965 1
= 5980 195
refl 5006
law 6296
subst 6295 5005 17 6013 6297
addS 17 0
law 6299
subst 6294 5006 170 6298 6300
refl 4937
law 6302
subst 6293 4937 170 6301 6303
subst 6292 4937 5648 6245 6304
refl 171
law 6306
subst 6291 170 5648 6305 6307
subst 6228 6178 6229 6290 6308
subst 6228 6229 6230 6279 6309
subst 6222 25 5 6227 6310
mp 172 6220 6311
intro 6312
mp 2454 715 6313
intro 6314
gen 6315
mp 109 715 6316
intro 6317
dne 6318
intro 6319
gen 6320
gen 6321
mp 178 6219 6322
intro 6323
spec 132 1 715
+ 115 5
= 6326 18
= 4540 115
= 4407 114
imp 6328 6329
+ 425 17
+ 6331 1
= 6332 8
= 6331 5
imp 6333 6334
all 6335
spec 40 115 715
spec 6336 17 6337
spec 6330 5 6338
+ 4407 17
= 6340 1
+ 1 4024
+ 135 5
= 1 6343
= 6343 1
+ 4326 5
= 6346 1
+ 5 4059
spec 6198 1 6199
spec 32 114 6349
+ 17 4407
= 6351 25
refl 6196
law 6353
subst 6352 115 4059 5743 6354
+ 4326 1
+ 17 130
= 6356 6357
= 161 6195
all 6359
spec 23 5 715
spec 6360 114 6361
spec 6358 1 6362
subst 6347 6196 6348 6355 6363
subst 6347 6348 6342 6350 6364
= 6343 13
refl 161
law 6367
subst 6366 137 4024 4351 6368
subst 6345 6249 6342 6365 6369
subst 6344 161 6342 6370 6368
+ 4059 5
+ 5647 17
= 6373 1
+ 1 137
+ 5 135
= 6376 8
refl 6375
law 6378
subst 6377 137 4024 4351 6379
+ 5647 1
= 6381 5801
spec 22 114 5657
spec 6382 5 6383
subst 6374 6375 6342 6380 6384
= 6340 42
refl 6326
law 6387
subst 6386 115 4059 5743 6388
subst 6341 6372 6342 6385 6389
subst 6341 6342 161 6371 6390
subst 6341 161 18 715 6391
mp 6327 6339 6392
mp 116 6325 6393
intro 6394
mp 134 715 6395
intro 6396
gen 6397
mp 164 715 6398
intro 6399
dne 6400
intro 6401
gen 6402
gen 6403
gen 6404
mp 169 6324 6405
intro 6406
+ 1057 1
= 6408 148
imp 6409 86
all 6410
imp 6411 86
* 716 129
+ 6413 1
= 6414 1057
imp 6415 86
all 6416
imp 6417 86
+ 766 461
+ 1057 6419
= 6420 148
spec 6416 6419 715
+ 804 61
+ 6413 6423
= 6424 1017
+ 716 17
= 1 6426
refl 4551
law 6428
subst 6427 4551 129 715 6429
subst 1970 129 4551 6430 2583
* 6426 5
+ 804 6432
+ 6413 6433
* 6426 1
= 6434 6435
= 1 4407
refl 115
law 6438
subst 6437 115 17 715 6439
subst 302 17 115 6440 3159
= 6434 1
+ 766 722
+ 1074 6443
+ 61 6444
* 4551 115
* 6426 4407
= 1 6447
= 6447 1
+ 5 425
* 6450 4059
+ 17 716
* 6452 5647
= 6453 1
+ 61 766
+ 1074 722
+ 6455 6456
+ 1015 804
+ 3774 733
+ 6458 6459
= 6460 1
+ 766 6456
+ 61 6462
+ 804 6459
+ 1015 6464
= 6465 5581
+ 3774 1
+ 804 6467
+ 3774 5765
= 6468 6469
spec 5772 1074 5773
spec 6470 722 6471
refl 6463
law 6473
subst 6466 6462 6444 6472 6474
+ 6458 1
= 6476 5766
+ 710 5
+ 6478 1
+ 710 8
= 6479 6480
all 6481
spec 23 61 715
spec 6482 766 6483
spec 6477 6456 6484
subst 6461 6463 6445 6475 6485
* 5 4059
* 425 4059
+ 6487 6488
* 17 5647
* 716 5647
+ 6490 6491
= 6492 1
+ 6455 6488
+ 6458 6491
= 6495 6476
= 6491 1
+ 428 1057
+ 900 6413
= 6499 1
+ 1074 1057
+ 3774 6413
= 6502 6467
= 1573 3660
spec 63 425 715
spec 6504 114 6505
refl 6501
law 6507
subst 6503 1057 722 6506 6508
+ 1 6413
= 6499 6510
spec 6504 1 6505
refl 6498
law 6513
subst 6511 428 1074 6512 6514
subst 6500 6501 6456 6509 6515
* 716 8
+ 900 1573
= 6517 6518
spec 4832 1 4833
spec 6519 114 6520
subst 6497 6498 6456 6516 6521
refl 6494
law 6523
subst 6496 6488 6456 6522 6524
+ 1 6491
= 6492 6526
= 6490 1
+ 56 766
+ 66 804
+ 1 804
= 6530 6531
= 67 1134
spec 63 5 715
spec 6533 1 6534
refl 6529
law 6536
subst 6532 56 61 6535 6537
* 114 8
+ 150 308
= 6539 6540
all 6541
spec 71 5 715
spec 6542 1 6543
spec 69 114 6544
subst 6528 6529 6455 6538 6545
refl 6489
law 6547
subst 6527 6487 6455 6546 6548
subst 6493 6494 6457 6525 6549
* 6452 1
+ 67 1573
= 6551 6552
* 137 1
+ 308 56
= 6554 6555
all 6556
spec 77 5 715
spec 6557 425 6558
spec 6553 4059 6559
subst 6454 6489 6457 6550 6560
subst 6454 6457 6445 6486 6561
* 6450 115
* 6452 4407
= 6564 6551
refl 6563
law 6566
subst 6565 115 4059 5743 6567
* 1 4407
= 6447 6569
spec 4131 5 4132
refl 6446
law 6572
subst 6570 4551 6450 6571 6573
subst 6449 6563 6451 6568 6574
subst 6449 6451 6445 6562 6575
subst 6448 6446 6445 6576 6573
+ 1074 766
+ 61 6578
+ 722 6579
+ 3774 804
+ 1015 6581
+ 733 6582
= 6583 1
+ 722 6578
+ 61 6585
+ 733 6581
+ 1015 6587
= 6588 5581
= 6587 1
+ 722 766
+ 1074 6591
+ 733 804
+ 3774 6593
= 6594 6467
+ 733 1
+ 1 733
= 6596 6597
spec 15 722 715
spec 6598 766 6599
refl 6592
law 6601
subst 6595 6591 6443 6600 6602
+ 733 6467
+ 3774 6596
= 6604 6605
+ 849 8
+ 849 1
+ 5 6608
= 6607 6609
all 6610
spec 34 722 715
spec 6611 1074 6612
spec 6606 766 6613
subst 6590 6592 6444 6603 6614
refl 6586
law 6616
subst 6589 6585 6444 6615 6617
+ 733 5581
+ 1015 6596
= 6619 6620
spec 6611 61 6612
spec 6621 6578 6622
subst 6584 6586 6445 6618 6623
* 4551 1
+ 766 6625
+ 722 6626
+ 733 6433
= 6628 6596
= 6433 1
+ 61 1074
+ 766 6631
+ 1015 3774
+ 804 6633
= 6634 1
+ 766 1074
+ 61 6636
+ 804 3774
+ 1015 6638
= 6639 5581
= 5765 6531
spec 15 766 715
spec 6641 1074 6642
refl 6637
law 6644
subst 6640 6636 6578 6643 6645
spec 5767 1074 5774
subst 6635 6637 6579 6646 6647
= 6433 5765
= 6432 1
* 6450 1
* 6452 5
= 6652 1
+ 56 428
+ 66 900
= 6655 1
+ 61 428
+ 1015 900
= 6658 5581
refl 6657
law 6660
subst 6659 428 1074 6512 6661
= 6655 4801
refl 6654
law 6664
subst 6663 56 61 6535 6665
subst 6656 6657 6631 6662 6666
spec 6553 1 6559
subst 6653 6654 6631 6667 6668
= 6432 61
refl 6625
law 6671
subst 6670 4551 6450 6571 6672
subst 6650 6651 6631 6669 6673
refl 6626
law 6675
subst 6649 6625 6631 6674 6676
subst 6630 6632 6579 6648 6677
refl 6627
law 6679
subst 6629 6626 6579 6678 6680
+ 1 6433
= 6434 6682
+ 1057 6626
refl 6684
law 6685
subst 6683 1057 722 6506 6686
subst 6442 6627 6580 6681 6687
subst 6442 6580 6445 6624 6688
subst 6442 6445 6446 6577 6689
subst 6436 115 17 6441 6690
subst 6425 4551 129 6431 6691
mp 6421 6422 6692
intro 6693
mp 6418 715 6694
intro 6695
gen 6696
mp 118 715 6697
intro 6698
dne 6699
mp 6412 715 6700
intro 6701
gen 6702
mp 133 715 6703
intro 6704
dne 6705
intro 6706
intro 6707
gen 6708
gen 6709
gen 6710
gen 6711
mp 160 6407 6712
intro 6713
+ 425 114
+ 6715 1
= 6716 135
imp 6717 86
all 6718
imp 6719 86
+ 716 129
+ 6721 1
= 6722 6715
imp 6723 86
all 6724
imp 6725 86
+ 6715 8
= 6727 135
spec 6724 8 715
+ 6721 18
= 6730 4059
+ 6426 1
= 6730 6732
= 6730 1
+ 114 425
+ 5 6735
+ 1 6736
+ 4551 115
+ 6426 4407
= 1 6739
= 6739 1
+ 6450 4059
+ 6452 5647
= 6743 1
+ 1 6735
+ 5 6745
spec 32 6735 6349
+ 425 4059
+ 5 6748
+ 716 5647
+ 17 6750
= 6751 25
= 6750 1
+ 1 6715
+ 5 6721
= 6755 8
spec 4131 114 4132
refl 6754
law 6758
subst 6756 6715 6735 6757 6759
+ 727 8
+ 5 4260
= 6761 6762
all 6763
spec 34 425 715
spec 6764 1 6765
spec 4015 114 6766
subst 6753 6754 6745 6760 6767
refl 6749
law 6769
subst 6752 6748 6745 6768 6770
+ 6452 1
+ 17 2437
= 6772 6773
spec 6360 425 6361
spec 6774 4059 6775
subst 6744 6749 6746 6771 6776
subst 6744 6746 6737 6747 6777
+ 6450 115
+ 6452 4407
= 6780 6772
refl 6779
law 6782
subst 6781 115 4059 5743 6783
+ 1 4407
= 6739 6785
refl 6738
law 6787
subst 6786 4551 6450 6571 6788
subst 6741 6779 6742 6784 6789
subst 6741 6742 6737 6778 6790
subst 6740 6738 6737 6791 6788
+ 6735 13
+ 129 716
+ 6794 4483
= 6795 1
+ 1 6450
+ 114 6797
+ 5 6452
+ 129 6799
= 6800 1
+ 114 6450
+ 1 6802
+ 129 6452
+ 5 6804
= 6805 8
+ 129 25
= 6807 6357
spec 5806 5 5807
spec 6808 425 6809
refl 6803
law 6811
subst 6806 6802 6736 6810 6812
spec 5802 6450 5808
subst 6801 6803 6737 6813 6814
+ 425 13
+ 114 6816
+ 716 4483
+ 129 6818
= 6819 130
= 6818 1
+ 1 4551
+ 5 6426
= 6823 8
refl 6822
law 6825
subst 6824 4551 6450 6571 6826
spec 4015 5 6766
subst 6821 6822 6797 6827 6828
refl 6817
law 6830
subst 6820 6816 6797 6829 6831
+ 6794 1
+ 129 2437
= 6833 6834
= 4552 5803
all 6836
spec 23 114 715
spec 6837 425 6838
spec 6835 13 6839
subst 6796 6817 6798 6832 6840
subst 6796 6798 6737 6815 6841
+ 6735 8
+ 6794 18
= 6844 6833
refl 6843
law 6846
subst 6845 8 13 4505 6847
+ 1 18
= 6730 6849
refl 6727
law 6851
subst 6850 6715 6735 6757 6852
subst 6734 6843 6793 6848 6853
subst 6734 6793 6737 6842 6854
subst 6734 6737 6738 6792 6855
subst 6733 115 17 6441 6856
subst 6731 4551 129 6431 6857
mp 6728 6729 6858
intro 6859
mp 6726 715 6860
intro 6861
gen 6862
mp 118 715 6863
intro 6864
dne 6865
mp 6720 715 6866
intro 6867
gen 6868
mp 133 715 6869
intro 6870
dne 6871
intro 6872
intro 6873
gen 6874
gen 6875
gen 6876
gen 6877
mp 147 6714 6878
intro 6879
= 5800 17
spec 2434 8 715
+ 425 18
= 6883 1
= 6883 13
= 1 6331
refl 4407
law 6887
subst 6886 4407 114 715 6888
refl 114
law 6890
subst 1807 114 4407 6889 6891
+ 1 5647
+ 6331 5
= 1 6894
= 6894 1
+ 17 425
+ 6897 5
= 6898 1
+ 5 2569
spec 32 129 6349
+ 17 4551
= 6902 25
spec 3766 1 3767
refl 5801
law 6905
subst 6903 130 2569 6904 6906
+ 6897 1
+ 17 2432
= 6908 6909
spec 6360 129 6361
spec 6910 1 6911
subst 6899 5801 6900 6907 6912
subst 6899 6900 6893 6901 6913
= 6894 13
spec 3766 5 3767
refl 4540
law 6917
subst 6915 4407 5647 6916 6918
subst 6896 6381 6893 6914 6919
subst 6895 4540 6893 6920 6918
+ 129 13
+ 425 4483
= 6923 1
+ 5 6331
= 6925 8
refl 6785
law 6927
subst 6926 4407 5647 6916 6928
spec 4016 1 4017
spec 5805 5 6930
subst 6924 6785 6893 6929 6931
= 6883 2432
refl 5800
law 6934
subst 6933 8 13 4505 6935
subst 6884 6922 6893 6932 6936
subst 6884 6893 4540 6921 6937
subst 6885 4407 114 6892 6938
subst 6884 115 17 6441 6939
mp 6881 6882 6940
intro 6941
mp 2436 715 6942
intro 6943
gen 6944
mp 118 715 6945
intro 6946
dne 6947
mp 4951 715 6948
intro 6949
gen 6950
mp 118 715 6951
intro 6952
dne 6953
intro 6954
intro 6955
gen 6956
gen 6957
gen 6958
mp 128 6880 6959
intro 6960
= 3558 1
spec 108 0 715
= 5005 1
subst 6964 5 1 715 3560
mp 6962 6963 6965
intro 6966
intro 6967
gen 6968
gen 6969
mp 113 6961 6970
intro 6971
spec 102 1 715
mp 3 6973 2108
intro 6974
gen 6975
mp 105 6972 6976
intro 6977
= 5053 1
spec 97 0 715
mp 6979 6980 5057
intro 6981
gen 6982
mp 100 6978 6983
intro 6984
* 1 0
= 6986 0
spec 92 0 715
mul0 1
law 6989
mp 6987 6988 6990
intro 6991
gen 6992
mp 95 6985 6993
intro 6994
spec 87 51 715
mp 53 6996 5714
intro 6997
gen 6998
mp 90 6995 6999
intro 7000
* 66 195
* 17 223
= 7002 7003
imp 81 7004
all 7005
* 56 0
* 5 6986
= 7007 7008
ind 81
* 66 0
= 7011 1
= 1886 67
= 1 3103
refl 6986
law 7015
subst 7014 6986 0 6990 7016
refl 3103
law 7018
subst 7013 0 6986 7017 7019
= 1 1886
mul0 5
law 7022
subst 7021 3103 0 7023 7019
subst 1497 3103 7008 7020 7024
mul0 56
law 7026
subst 7012 0 7008 7025 7027
mp 7009 7010 7028
* 528 6
= 7030 1
+ 79 66
* 528 5
+ 7033 528
= 7034 1
+ 80 66
* 114 66
+ 7037 528
= 7038 1
+ 56 5
* 17 7040
+ 66 17
* 114 7042
= 7043 308
= 1 5621
mulS 5 1
law 7046
refl 223
law 7048
subst 7045 223 7040 7047 7049
refl 7041
law 7051
subst 7044 7040 223 7050 7052
= 1 7043
* 114 287
+ 7037 308
= 7055 7056
* 129 8
+ 459 461
= 7058 7059
all 7060
spec 71 17 715
spec 7061 56 7062
spec 7057 5 7063
subst 7054 7041 7036 7064 7052
subst 7039 7041 7003 7053 7065
+ 1 528
= 7034 7067
refl 7032
law 7069
subst 7068 79 80 715 7070
subst 7035 7036 7003 7066 7071
mulS 66 1
law 7073
subst 7031 7032 7003 7072 7074
intro 7075
gen 7076
mp 7006 7029 7077
gen 7078
gen 7079
mp 84 7001 7080
intro 7081
* 4515 5
= 7083 1
* 1 18
* 5 4515
= 7086 1
+ 1134 61
+ 766 1015
= 7089 1
+ 67 61
+ 150 1015
= 7092 1846
spec 63 1 715
spec 62 5 7094
refl 7091
law 7096
subst 7093 61 56 7095 7097
= 7089 5712
spec 62 17 7094
refl 7088
law 7101
subst 7099 1134 67 7100 7102
subst 7090 7091 74 7098 7103
* 5 115
+ 766 56
= 7105 7106
spec 70 17 5721
spec 7107 5 7108
subst 7087 7088 74 7104 7109
* 4515 1
* 1 4515
= 7111 7112
spec 63 18 715
spec 7113 1 7114
subst 7084 7085 74 7110 7115
gen 7116
gen 7117
gen 7118
mp 78 7082 7119
intro 7120
* 17 5863
+ 66 222
= 7122 7123
imp 69 7124
all 7125
* 5 5053
+ 56 3103
= 7127 7128
ind 69
* 17 3558
= 7131 1
= 66 1
+ 56 0
+ 66 0
= 7135 287
refl 7134
law 7137
subst 7136 0 3103 7024 7138
= 1 7135
add0 56
law 7141
subst 7140 7134 56 7142 7138
subst 7133 7134 7128 7139 7143
= 7131 67
refl 7127
law 7146
subst 7145 5053 1 5057 7147
subst 7132 56 7128 7144 7148
mp 7129 7130 7149
* 114 5878
= 7151 1
* 17 9
* 114 5876
= 7154 1
+ 65 17
* 114 18
+ 7157 114
= 7158 1
+ 68 17
+ 528 150
+ 7161 114
= 7162 1
+ 67 17
+ 66 7164
+ 150 114
+ 528 7166
= 7167 529
mulS 17 1
law 7169
subst 5536 222 7164 7170 5538
refl 7165
law 7172
subst 7168 7164 222 7171 7173
+ 7161 1
+ 528 1846
= 7175 7176
+ 2168 1
+ 586 8
= 7178 7179
all 7180
spec 23 66 715
spec 7181 67 7182
spec 7177 17 7183
subst 7163 7165 7123 7174 7184
= 7158 4059
refl 7156
law 7187
subst 7186 65 68 715 7188
subst 7159 7160 7123 7185 7189
mulS 17 8
law 7191
subst 7155 7156 7123 7190 7192
= 7151 308
refl 7122
law 7195
subst 7194 5863 9 5881 7196
subst 7152 7153 7123 7193 7197
intro 7198
gen 7199
mp 7126 7150 7200
gen 7201
gen 7202
mp 72 7121 7203
intro 7204
* 195 5
= 223 7206
imp 62 7207
all 7208
= 6986 48
ind 62
= 3103 1
= 1 2111
spec 49 1 715
refl 48
law 7215
subst 7213 48 0 7214 7216
subst 7212 0 48 7217 6990
mp 7210 7211 7218
= 5621 1
= 7042 1
+ 61 5
* 6 17
= 1 7223
spec 59 1 715
spec 58 5 7225
refl 7206
law 7227
subst 7224 7206 7222 7226 7228
= 7042 42
refl 7040
law 7231
subst 7230 56 61 715 7232
subst 7221 7222 7206 7229 7233
subst 7220 7040 7206 7234 7047
intro 7235
gen 7236
mp 7209 7219 7237
gen 7238
mp 64 7205 7239
intro 7240
* 6 195
+ 223 195
= 7242 7243
imp 58 7244
all 7245
+ 6986 0
= 5302 7247
ind 58
= 5306 1
+ 3103 0
= 1 7251
add0 6986
law 7253
refl 7247
law 7255
subst 7252 7247 6986 7254 7256
subst 1497 6986 7247 7257 7017
subst 7250 0 7247 7258 5310
mp 7248 7249 7259
* 170 6
= 7261 1
+ 2467 170
= 7263 1
+ 57 6
+ 66 5
+ 7266 170
= 7267 1
+ 57 5
s 7269
+ 7266 17
s 7271
= 7272 1
+ 7040 1
s 7274
+ 7042 5
s 7276
= 7277 1
+ 7040 195
+ 7042 6
= 7280 6149
refl 7279
law 7282
subst 7281 7040 223 7050 7283
= 1 7280
addS 7040 1
law 7286
subst 7285 7279 7275 7287 7283
subst 7278 7279 7243 7284 7288
= 7272 195
+ 7266 1
+ 287 5
= 7291 7292
+ 2099 1
+ 529 5
= 7294 7295
all 7296
spec 29 56 715
spec 7297 1 7298
spec 7293 5 7299
refl 7270
law 7301
subst 7290 7269 7274 7300 7302
subst 7273 7275 7243 7289 7303
addS 57 5
law 7305
subst 7268 7270 7243 7304 7306
= 7263 6153
subst 7308 55 57 715 5437
subst 7264 7265 7243 7307 7309
mulS 6 1
law 7311
subst 7262 5435 7243 7310 7312
intro 7313
gen 7314
mp 7246 7260 7315
gen 7316
mp 60 7241 7317
intro 7318
= 5710 1
+ 6986 1
+ 3103 5
= 7322 1
= 7322 13
refl 7321
law 7325
subst 7324 6986 0 6990 7326
subst 7323 2 1 2108 7327
mulS 1 0
law 7329
subst 7320 7321 1 7328 7330
gen 7331
mp 54 7319 7332
intro 7333
* 0 195
= 7335 0
imp 49 7336
all 7337
* 0 0
= 7339 0
ind 49
mul0 0
law 7342
mp 7340 7341 7343
* 0 6
= 7345 1
+ 48 0
+ 2111 0
= 7348 1
add0 48
law 7350
subst 7349 48 0 715 7351
mulS 0 1
law 7353
subst 7346 7347 0 7352 7354
intro 7355
gen 7356
mp 7338 7344 7357
mp 50 7334 7358
intro 7359
= 115 25
imp 7361 5545
= 130 8
imp 7363 2187
all 7364
spec 40 17 715
spec 7365 5 7366
spec 7362 1 7367
= 137 1
= 4024 1
spec 14 5 5047
subst 7370 13 8 7371 715
subst 7369 42 8 7372 4062
mp 36 7368 7373
intro 7374
gen 7375
gen 7376
gen 7377
mp 47 7360 7378
intro 7379
+ 17 195
= 7381 5863
imp 7382 37
imp 38 7383
all 7384
= 3558 5053
imp 7386 106
ind 38
subst 6964 5053 1 5057 715
subst 602 3558 1 7389 6167
intro 7390
mp 7387 7388 7391
= 6230 9
inj 25 8
law 7394
+ 114 6
= 7396 1
subst 7397 5863 9 5881 715
= 1 7396
addS 17 1
law 7400
refl 7381
law 7402
subst 7399 7381 6230 7401 7403
subst 6233 7381 9 7398 7404
mp 7393 7395 7405
mp 36 715 7406
intro 7407
intro 7408
gen 7409
mp 7385 7392 7410
gen 7411
gen 7412
mp 41 7380 7413
intro 7414
+ 114 18
= 7416 1
+ 4515 5
= 7418 1
+ 4483 1
+ 4606 1
+ 17 115
= 7421 7422
spec 6360 17 6361
spec 7423 1 7424
= 7418 13
spec 4060 5 4061
refl 19
law 7428
subst 7426 18 4483 7427 7429
subst 7419 7420 31 7425 7430
= 1 7418
+ 4515 1
+ 114 25
= 7433 7434
= 4540 5800
all 7436
spec 23 17 715
spec 7437 5 7438
spec 7435 1 7439
subst 7432 19 20 7440 7429
subst 7417 19 31 7431 7441
gen 7442
gen 7443
gen 7444
mp 35 7415 7445
intro 7446
+ 17 13
+ 137 17
= 1 7449
spec 7437 1 7438
spec 6359 5 7451
refl 26
law 7453
subst 7450 26 7448 7452 7454
= 7416 115
refl 20
law 7457
subst 7456 8 13 4505 7458
subst 7417 7448 26 7455 7459
subst 7419 20 26 7460 7440
gen 7461
gen 7462
gen 7463
mp 30 7447 7464
intro 7465
+ 18 195
+ 17 5863
= 7467 7468
imp 21 7469
all 7470
+ 8 0
+ 5 5053
= 7472 7473
ind 21
+ 18 0
= 7476 1
= 18 25
= 1 3558
refl 5053
law 7480
subst 7479 5053 1 5057 7481
refl 8
law 7483
subst 7478 1 5053 7482 7484
add0 8
law 7486
subst 7477 8 7473 7485 7487
mp 7474 7475 7488
+ 4515 6
= 7490 1
s 19
s 7418
= 7493 1
s 20
s 7416
= 7496 1
+ 17 9
+ 114 5876
= 7499 115
refl 7498
law 7501
subst 7500 9 5863 5884 7502
= 1 7499
addS 17 8
law 7505
subst 7504 7498 7495 7506 7502
subst 7497 7498 7468 7503 7507
= 7493 195
refl 7492
law 7510
subst 7509 19 20 715 7511
subst 7494 7495 7468 7508 7512
addS 18 1
law 7514
subst 7491 7492 7468 7513 7515
intro 7516
gen 7517
mp 7471 7489 7518
gen 7519
gen 7520
mp 24 7466 7521
intro 7522
+ 195 5
= 5863 7524
imp 14 7525
all 7526
= 5053 2
ind 14
= 1 4541
refl 2
law 7531
subst 7530 2 1 2108 7532
subst 6962 1 2 7533 5057
mp 7528 7529 7534
s 13
+ 6 17
= 1 7537
spec 11 1 715
spec 10 5 7539
refl 7524
law 7541
subst 7538 7524 7536 7540 7542
= 5876 195
refl 9
law 7545
subst 7544 8 13 715 7546
subst 5877 7536 7524 7543 7547
subst 6161 9 7524 7548 5881
intro 7549
gen 7550
mp 7527 7535 7551
gen 7552
mp 16 7523 7553
intro 7554
+ 6 195
s 5863
= 7556 7557
imp 10 7558
all 7559
+ 195 0
= 7561 5054
ind 10
+ 6 0
= 7564 1
subst 6102 1 5053 7482 6124
add0 195
law 7567
subst 7565 195 5054 7566 7568
mp 7562 7563 7569
+ 170 6
= 7571 1
s 7
s 6162
= 7574 1
s 9
s 5876
= 7577 195
refl 7576
law 7579
subst 7578 9 5863 5884 7580
= 7574 195
refl 7573
law 7583
subst 7582 7 9 715 7584
subst 7575 7576 7557 7581 7585
addS 6 1
law 7587
subst 7572 7573 7557 7586 7588
intro 7589
gen 7590
mp 7560 7570 7591
gen 7592
mp 12 7555 7593
intro 7594
+ 0 195
= 7596 195
imp 3 7597
all 7598
+ 0 0
= 7600 0
ind 3
add0 0
law 7603
mp 7601 7602 7604
+ 0 6
= 7606 1
s 2
s 4541
= 7609 195
refl 7608
law 7611
subst 7610 2 1 715 7612
addS 0 1
law 7614
subst 7607 7608 195 7613 7615
intro 7616
gen 7617
mp 7599 7605 7618
mp 4 7595 7619"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 3 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n3 * n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = (n3 * n1)) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = (n3 * n2)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → ((∃ n5 : Nat, ((n4 * n5) = (n3 * n0))) → ((∃ n5 : Nat, ((n4 * n5) = (n3 * n1))) → (∃ n5 : Nat, ((n4 * n5) = (n3 * n2))))))))))) :=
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
