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
  peanis_table% "v n4
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
+ 9 1
= 14 3
imp 15 5
all 16
imp 17 5
v n1
+ 19 1
= 20 9
imp 18 21
+ 3 1
= 23 9
imp 24 5
all 25
imp 26 5
z
= 1 28
imp 27 29
imp 30 5
imp 22 31
imp 32 5
= 2 19
imp 34 5
all 35
imp 36 5
imp 33 37
imp 13 38
imp 8 39
all 40
all 41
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
imp 104 76
* 114 1
= 213 5
imp 214 76
all 215
imp 216 76
hyp
= 213 18
imp 219 76
all 220
imp 221 76
= 213 17
imp 223 76
all 224
imp 225 76
v n5
* 227 1
= 228 99
imp 229 76
all 230
imp 231 76
= 228 133
imp 233 76
all 234
imp 235 76
= 228 5
imp 237 76
all 238
imp 239 76
imp 236 240
imp 232 241
v n6
* 243 1
= 244 17
imp 245 76
all 246
imp 247 76
= 244 18
imp 249 76
all 250
imp 251 76
= 244 5
imp 253 76
all 254
imp 255 76
imp 252 256
imp 248 257
all 258
spec 210 99 218
spec 259 5 260
spec 242 1 261
mp 226 262 218
= 1 18
= 25 99
imp 265 76
all 266
imp 267 76
imp 268 168
imp 104 158
imp 270 76
imp 269 271
mp 269 218 218
intro 273
intro 274
mp 272 218 275
intro 276
dne 277
= 115 5
imp 279 76
all 280
imp 281 76
imp 282 76
= 8 114
imp 284 76
all 285
imp 286 76
imp 283 287
spec 173 17 218
spec 288 5 289
mp 212 290 218
mp 268 278 291
refl 8
law 293
subst 264 8 17 292 294
subst 240 17 8 295 218
mp 222 263 296
mp 217 218 297
intro 298
= 1 5
mp 270 218 218
intro 301
intro 302
mp 272 218 303
intro 304
dne 305
mp 104 306 218
refl 1
law 308
subst 300 1 0 307 309
spec 79 99 218
subst 240 0 1 310 311
mp 217 218 312
intro 313
mp 212 299 314
intro 315
dne 316
intro 317
intro 318
intro 319
gen 320
gen 321
gen 322
gen 323
intro 324
+ 99 17
= 213 326
imp 327 76
all 328
+ 114 99
+ 330 1
= 331 114
imp 332 76
all 333
imp 334 76
= 17 0
= 1 99
refl 17
law 338
subst 337 17 0 218 339
spec 79 114 218
subst 256 0 17 340 341
intro 342
= 100 0
imp 344 76
all 345
imp 346 76
spec 192 17 218
+ 99 114
+ 349 1
+ 0 114
= 350 351
imp 352 76
all 353
imp 354 76
+ 114 5
+ 356 1
+ 0 5
= 357 358
imp 359 76
all 360
imp 361 76
= 115 0
imp 363 76
all 364
imp 365 76
imp 362 366
+ 227 5
+ 368 1
= 369 18
imp 370 76
all 371
imp 372 76
+ 227 1
= 374 17
imp 375 76
all 376
imp 377 76
imp 373 378
all 379
spec 141 17 218
spec 380 0 381
spec 367 99 382
= 331 351
imp 384 76
all 385
imp 386 76
= 350 330
imp 388 76
all 389
imp 390 76
+ 114 227
+ 392 1
+ 227 114
= 393 394
imp 395 76
all 396
imp 397 76
+ 394 1
= 399 5
imp 400 76
all 401
imp 402 76
= 393 5
imp 404 76
all 405
imp 406 76
imp 403 407
imp 398 408
+ 0 99
+ 227 243
+ 411 1
= 412 17
imp 413 76
all 414
imp 415 76
= 412 5
imp 417 76
all 418
imp 419 76
imp 95 420
imp 416 421
all 422
+ 17 99
spec 112 424 218
spec 423 326 425
spec 409 410 426
= 424 326
= 349 1
imp 429 407
spec 97 424 218
spec 430 326 431
= 1 330
+ 1 114
= 115 434
spec 15 99 218
spec 435 17 436
refl 326
law 438
subst 433 326 424 437 439
mp 428 432 440
mp 391 427 441
= 115 351
imp 443 76
all 444
imp 445 76
= 399 227
imp 447 76
all 448
imp 449 76
= 374 5
imp 451 76
all 452
imp 453 76
imp 454 403
imp 450 455
+ 243 227
+ 457 1
= 458 17
imp 459 76
all 460
imp 461 76
= 458 5
imp 463 76
all 464
imp 465 76
imp 95 466
imp 462 467
all 468
spec 112 326 218
spec 469 99 470
spec 456 410 471
mp 335 472 218
= 99 410
= 114 1
imp 475 454
spec 97 99 218
spec 476 410 477
= 1 351
spec 3 99 218
refl 410
law 481
subst 479 410 99 480 482
mp 474 478 483
mp 446 473 484
mp 387 442 485
mp 355 383 486
mp 347 348 487
mp 336 343 488
intro 489
* 227 5
+ 491 1
= 492 114
imp 493 76
all 494
imp 495 76
= 331 491
imp 497 76
all 498
imp 499 76
* 243 17
= 399 501
imp 502 76
all 503
imp 504 76
+ 501 1
= 506 5
imp 507 76
all 508
imp 509 76
imp 510 403
imp 505 511
spec 469 213 470
spec 512 99 513
= 326 213
= 330 1
imp 516 403
spec 97 326 218
spec 517 213 518
= 1 491
refl 213
law 521
subst 520 213 326 218 522
mp 515 519 523
mp 500 514 524
* 227 17
+ 526 1
= 527 114
imp 528 76
all 529
imp 530 76
= 492 526
imp 532 76
all 533
imp 534 76
* 243 99
= 506 536
imp 537 76
all 538
imp 539 76
+ 536 1
= 541 5
imp 542 76
all 543
imp 544 76
imp 545 510
imp 540 546
v n7
* 548 99
+ 549 1
= 550 17
imp 551 76
all 552
imp 553 76
= 550 5
imp 555 76
all 556
imp 557 76
imp 95 558
imp 554 559
all 560
* 114 5
spec 112 213 218
spec 561 562 563
spec 547 99 564
= 374 227
imp 566 76
all 567
imp 568 76
+ 243 1
= 570 243
imp 571 76
all 572
imp 573 76
* 243 5
= 506 575
imp 576 76
all 577
imp 578 76
imp 95 579
imp 574 580
+ 548 1
= 582 548
imp 583 76
all 584
imp 585 76
* 548 17
+ 587 1
* 548 5
= 588 589
imp 590 76
all 591
imp 592 76
imp 95 593
imp 586 594
all 595
v n8
+ 597 1
= 598 99
imp 599 76
all 600
imp 601 76
* 597 17
+ 603 1
= 604 122
imp 605 76
all 606
imp 607 76
imp 95 608
imp 602 609
all 610
all 611
spec 131 114 218
spec 612 114 613
spec 596 1 614
spec 581 5 615
spec 84 114 218
mp 569 616 617
imp 108 76
= 8 99
imp 620 76
all 621
imp 622 76
imp 619 623
spec 173 5 218
spec 624 1 625
mp 167 626 218
mp 171 618 627
mp 535 565 628
= 562 99
= 526 1
imp 631 545
spec 97 562 218
spec 632 99 633
mp 630 634 218
mp 531 629 635
mp 496 525 636
mp 335 490 637
mp 232 218 638
intro 639
= 244 114
imp 641 76
all 642
imp 643 76
spec 642 1 218
+ 114 228
= 646 330
+ 1 575
= 648 434
= 575 114
imp 649 650
+ 1 587
= 652 13
= 587 5
imp 653 654
all 655
spec 46 228 218
spec 656 99 657
spec 651 114 658
+ 227 575
= 660 1
+ 526 228
+ 536 575
= 663 1
* 227 25
* 243 133
= 666 1
= 666 244
refl 665
law 669
subst 668 25 5 218 670
subst 667 491 330 218 671
= 1 666
* 243 100
+ 536 244
= 674 675
* 548 8
* 548 1
+ 589 678
= 677 679
all 680
spec 67 227 218
spec 681 17 682
spec 676 1 683
subst 673 665 662 684 670
subst 664 665 330 672 685
= 660 648
= 1 536
refl 526
law 689
subst 688 526 114 218 690
refl 646
law 692
subst 687 114 526 691 693
subst 661 662 330 686 694
mp 647 659 695
mp 229 645 696
intro 697
mp 644 218 698
intro 699
gen 700
mp 94 218 701
intro 702
dne 703
mp 232 218 704
intro 705
mp 167 640 706
intro 707
dne 708
mp 232 218 709
intro 710
gen 711
mp 329 218 712
intro 713
dne 714
mp 226 218 715
intro 716
gen 717
mp 197 218 718
intro 719
dne 720
intro 721
intro 722
gen 723
gen 724
gen 725
mp 211 325 726
intro 727
spec 186 1 218
spec 185 0 729
mp 191 730 218
spec 89 1 218
mp 89 731 732
intro 733
gen 734
mp 193 728 735
intro 736
= 144 17
imp 738 76
all 739
imp 740 76
spec 156 5 218
s 99
+ 743 1
= 744 17
imp 745 76
all 746
imp 747 76
= 744 5
imp 749 76
all 750
imp 751 76
imp 95 752
imp 748 753
s 114
+ 755 1
= 756 17
imp 757 76
all 758
imp 759 76
= 756 5
imp 761 76
all 762
imp 763 76
imp 95 764
imp 760 765
all 766
spec 112 6 218
spec 767 1 768
spec 754 5 769
= 17 1
imp 771 76
imp 772 752
imp 108 773
spec 182 5 218
spec 774 1 775
mp 95 776 218
mp 175 777 218
mp 179 770 778
mp 171 779 218
mp 741 742 780
intro 781
dne 782
intro 783
intro 784
gen 785
gen 786
mp 187 737 787
intro 788
spec 165 1 218
mp 159 790 218
= 756 99
imp 792 76
all 793
imp 794 76
spec 793 1 218
+ 755 5
= 797 1
+ 114 17
= 1 799
refl 133
law 801
subst 800 133 17 218 802
subst 337 17 133 803 339
= 797 115
= 1 17
refl 5
law 807
subst 806 5 160 218 808
s 0
+ 1 99
+ 810 811
+ 99 160
+ 114 6
= 1 814
= 814 1
+ 810 1
+ 99 817
+ 810 5
+ 114 819
= 820 1
+ 810 100
+ 810 356
= 823 817
spec 435 1 436
refl 822
law 826
subst 824 100 811 825 827
+ 114 817
+ 810 115
= 829 830
+ 227 8
+ 5 374
= 832 833
all 834
spec 34 99 218
spec 835 810 836
spec 831 1 837
subst 821 822 812 828 838
= 814 115
= 6 1
+ 1 810
spec 15 1 218
spec 14 810 843
+ 5 810
= 1 845
= 845 1
+ 1 0
s 848
+ 5 0
s 850
= 851 160
add0 1
law 853
refl 849
law 855
subst 852 848 1 854 856
addS 1 0
law 858
subst 847 849 160 857 859
refl 842
law 861
subst 846 842 160 860 862
subst 841 842 817 844 863
refl 813
law 865
subst 840 160 817 864 866
subst 816 818 812 839 867
subst 815 813 812 868 866
+ 810 99
+ 870 1
+ 810 114
+ 872 5
= 873 1
+ 872 1
= 875 830
+ 819 1
+ 810 8
= 877 878
all 879
spec 23 810 218
spec 880 99 881
spec 876 1 882
subst 874 822 812 828 883
= 797 13
= 755 1
+ 99 810
spec 435 810 436
+ 114 810
= 1 889
= 889 1
+ 99 0
s 892
+ 114 0
s 894
= 895 160
add0 99
law 897
refl 893
law 899
subst 896 892 99 898 900
addS 99 0
law 902
subst 891 893 743 901 903
refl 887
law 905
subst 890 887 743 904 906
subst 886 887 870 888 907
refl 744
law 909
subst 885 743 870 908 910
subst 798 871 812 884 911
subst 798 812 813 869 912
subst 805 160 5 809 913
subst 798 133 17 804 914
mp 745 796 915
intro 916
mp 795 218 917
intro 918
gen 919
mp 163 791 920
intro 921
dne 922
mp 748 218 923
intro 924
= 99 1
= 99 100
subst 300 1 0 218 309
= 1 892
+ 17 0
add0 17
law 931
refl 930
law 933
subst 929 930 17 932 934
subst 927 0 1 928 935
subst 926 25 5 218 936
mp 37 218 937
intro 938
dne 939
mp 748 218 940
intro 941
mp 159 925 942
intro 943
dne 944
mp 748 218 945
intro 946
gen 947
mp 94 218 948
intro 949
dne 950
intro 951
intro 952
gen 953
gen 954
mp 183 789 955
intro 956
imp 179 76
= 8 143
imp 959 76
all 960
imp 961 76
imp 958 962
all 963
imp 173 964
all 965
imp 89 76
imp 967 191
all 968
ind 173
mp 89 218 732
intro 971
dne 972
intro 973
gen 974
mp 969 970 975
= 25 743
imp 977 76
all 978
imp 979 76
= 8 755
imp 981 76
all 982
imp 983 76
spec 150 1 218
spec 149 17 985
spec 288 1 218
= 756 6
imp 988 76
all 989
imp 990 76
imp 282 991
spec 150 17 218
spec 992 1 993
mp 108 994 218
subst 764 160 5 809 995
mp 748 218 996
intro 997
mp 619 987 998
mp 623 986 999
subst 984 160 5 809 1000
mp 980 218 1001
intro 1002
gen 1003
mp 163 791 1004
intro 1005
dne 1006
mp 962 218 1007
intro 1008
= 8 743
imp 1010 76
all 1011
imp 1012 76
spec 89 6 218
subst 1013 0 1 928 1014
mp 962 218 1015
intro 1016
mp 159 1009 1017
intro 1018
dne 1019
intro 1020
gen 1021
intro 1022
gen 1023
mp 966 976 1024
mp 174 957 1025
intro 1026
= 160 0
imp 1028 76
= 6 160
imp 1030 76
all 1031
imp 1032 76
imp 1029 1033
imp 165 1034
all 1035
= 0 0
imp 1037 76
= 0 160
imp 1039 76
all 1040
imp 1041 76
imp 1038 1042
ind 165
refl 0
law 1045
mp 1037 218 1046
intro 1047
dne 1048
intro 1049
mp 1043 1044 1050
= 160 160
spec 1031 1 218
refl 160
law 1054
mp 1052 1053 1055
intro 1056
intro 1057
intro 1058
gen 1059
mp 1036 1051 1060
mp 166 1027 1061
intro 1062
nz 1
law 1064
+ 5 160
= 1066 850
+ 1 6
= 1068 848
= 6 0
imp 1069 1070
+ 1 143
= 1072 13
= 143 5
imp 1073 1074
all 1075
spec 46 160 218
spec 1076 0 1077
spec 1071 5 1078
+ 17 6
= 1080 1
+ 143 5
= 1082 1
= 1 930
add0 5
law 1085
refl 850
law 1087
subst 1084 850 5 1086 1088
subst 1083 5 850 1089 218
+ 810 13
= 1 1082
+ 810 17
+ 1093 5
= 1094 1
+ 810 18
= 1096 817
= 25 42
spec 15 5 218
spec 1098 1 1099
refl 878
law 1101
subst 1097 8 13 1100 1102
+ 1093 1
+ 810 25
= 1104 1105
spec 880 5 881
spec 1106 1 1107
subst 1095 878 1091 1103 1108
= 1082 13
= 143 1
spec 1098 810 1099
+ 17 810
= 1 1113
= 1113 1
s 930
= 1116 160
refl 851
law 1118
subst 1117 850 5 1086 1119
addS 5 0
law 1121
subst 1115 851 6 1120 1122
refl 845
law 1124
subst 1114 845 6 1123 1125
subst 1111 845 819 1112 1126
refl 7
law 1128
subst 1110 6 819 1127 1129
subst 1083 877 1091 1109 1130
subst 1092 7 1091 1131 1129
+ 5 817
+ 17 819
= 1134 1
+ 17 817
= 1136 1105
+ 99 8
+ 5 100
= 1138 1139
all 1140
spec 34 5 218
spec 1141 810 1142
spec 1137 1 1143
subst 1135 878 1091 1103 1144
= 1080 25
refl 1066
law 1147
subst 1146 160 817 864 1148
subst 1081 1133 1091 1145 1149
subst 1081 1091 7 1132 1150
subst 1081 7 850 1090 1151
mp 1067 1079 1152
mp 1028 1065 1153
mp 76 218 1154
intro 1155
gen 1156
mp 154 218 1157
intro 1158
dne 1159
intro 1160
gen 1161
mp 157 1063 1162
intro 1163
= 744 143
imp 1165 76
all 1166
imp 1167 76
spec 1166 1 218
+ 743 5
= 1170 160
= 1 133
refl 25
law 1173
subst 1172 25 5 218 1174
subst 806 5 25 1175 808
= 1170 1
+ 810 42
s 25
s 133
= 1 1180
= 1180 1
+ 42 810
+ 5 99
+ 1184 810
= 1185 1
+ 1 1093
= 1133 878
spec 34 1 218
spec 33 810 1189
spec 1188 17 1190
+ 1 1113
+ 5 887
= 1193 8
= 100 811
spec 15 17 218
spec 1195 810 1196
refl 1192
law 1198
subst 1194 1113 1093 1197 1199
+ 1184 1
= 1201 1139
spec 23 1 218
spec 22 17 1203
spec 1202 810 1204
subst 1186 1192 1187 1200 1205
subst 1186 1187 1178 1191 1206
s 42
= 1 1185
+ 42 0
s 1210
+ 1184 0
s 1212
= 1213 160
add0 42
law 1215
refl 1211
law 1217
subst 1214 1210 42 1216 1218
addS 42 0
law 1220
subst 1186 1211 1208 1219 1221
refl 1183
law 1223
subst 1209 1183 1208 1222 1224
= 1180 160
spec 1195 1 1196
refl 1179
law 1228
subst 1226 25 42 1227 1229
subst 1182 1208 1183 1225 1230
subst 1182 1183 1178 1207 1231
subst 1181 1179 1178 1232 1229
+ 870 5
= 1234 1
+ 810 133
= 1236 817
refl 1105
law 1238
subst 1237 25 42 1227 1239
= 871 822
spec 880 17 881
spec 1241 1 1242
subst 1235 1105 1178 1240 1243
= 1170 13
= 743 1
= 1 887
= 887 1
= 893 160
refl 1116
law 1250
subst 1249 930 17 932 1251
addS 17 0
law 1253
subst 1248 1116 143 1252 1254
refl 1113
law 1256
subst 1247 1113 143 1255 1257
subst 1246 1113 1093 1197 1258
refl 144
law 1260
subst 1245 143 1093 1259 1261
subst 1177 1104 1178 1244 1262
subst 1177 1178 1179 1233 1263
subst 1171 25 5 1176 1264
mp 145 1169 1265
intro 1266
mp 1168 218 1267
intro 1268
gen 1269
mp 94 218 1270
intro 1271
dne 1272
intro 1273
gen 1274
gen 1275
mp 151 1164 1276
intro 1277
spec 117 1 218
+ 100 5
= 1280 18
= 357 100
= 356 99
imp 1282 1283
+ 227 17
+ 1285 1
= 1286 8
= 1285 5
imp 1287 1288
all 1289
spec 40 100 218
spec 1290 17 1291
spec 1284 5 1292
+ 356 17
= 1294 1
+ 1 1184
+ 799 5
= 1 1297
= 1297 1
+ 17 114
+ 1300 5
= 1301 1
+ 5 811
spec 1141 1 1142
spec 32 99 1304
+ 17 356
= 1306 25
refl 1139
law 1308
subst 1307 100 811 825 1309
+ 1300 1
+ 17 115
= 1311 1312
= 134 1138
all 1314
spec 23 5 218
spec 1315 99 1316
spec 1313 1 1317
subst 1302 1139 1303 1310 1318
subst 1302 1303 1296 1305 1319
= 1297 13
spec 435 5 436
refl 134
law 1323
subst 1321 133 1184 1322 1324
subst 1299 1201 1296 1320 1325
subst 1298 134 1296 1326 1324
+ 811 5
+ 5 114
+ 1329 17
= 1330 1
+ 1 133
+ 5 799
= 1333 8
refl 1332
law 1335
subst 1334 133 1184 1322 1336
+ 1329 1
+ 5 115
= 1338 1339
spec 22 99 1203
spec 1340 5 1341
subst 1331 1332 1296 1337 1342
= 1294 42
refl 1280
law 1345
subst 1344 100 811 825 1346
subst 1295 1328 1296 1343 1347
subst 1295 1296 134 1327 1348
subst 1295 134 18 218 1349
mp 1281 1293 1350
mp 101 1279 1351
intro 1352
mp 119 218 1353
intro 1354
gen 1355
mp 137 218 1356
intro 1357
dne 1358
intro 1359
gen 1360
gen 1361
gen 1362
mp 142 1278 1363
intro 1364
* 227 99
+ 1366 1
= 1367 120
imp 1368 76
all 1369
imp 1370 76
* 243 114
+ 1372 1
= 1373 1366
imp 1374 76
all 1375
imp 1376 76
* 5 99
+ 1378 213
+ 1366 1379
= 1380 120
spec 1375 1379 218
* 17 114
+ 1383 57
+ 1372 1384
* 1 99
= 1385 1386
= 1 227
+ 243 17
= 1 1389
refl 368
law 1391
subst 1390 368 114 218 1392
refl 114
law 1394
subst 1388 114 368 1393 1395
* 1389 5
+ 1383 1397
+ 1372 1398
* 1389 1
= 1399 1400
= 1 356
refl 100
law 1403
subst 1402 100 17 218 1404
subst 337 17 100 1405 339
= 1399 1
* 1 227
* 99 227
+ 1378 1409
+ 1408 1410
+ 57 1411
* 368 100
* 1389 356
= 1 1414
= 1414 1
+ 5 227
* 1417 811
+ 17 243
* 1419 1329
= 1420 1
+ 57 1378
+ 1408 1409
+ 1422 1423
* 5 17
+ 1425 1383
* 5 243
* 114 243
+ 1427 1428
+ 1426 1429
= 1430 1
+ 1378 1423
+ 57 1432
+ 1383 1429
+ 1425 1434
+ 1425 1
= 1435 1436
+ 1427 1
+ 1383 1438
+ 1383 1
+ 1427 1440
= 1439 1441
+ 1409 8
+ 1409 1
+ 5 1444
= 1443 1445
all 1446
spec 34 1378 218
spec 1447 1408 1448
spec 1442 1409 1449
refl 1433
law 1451
subst 1437 1432 1411 1450 1452
+ 1426 1
+ 1425 1440
= 1454 1455
* 17 99
+ 1457 5
+ 1458 1
+ 1457 8
= 1459 1460
all 1461
spec 23 57 218
spec 1462 1378 1463
spec 1456 1423 1464
subst 1431 1433 1412 1453 1465
* 5 811
* 227 811
+ 1467 1468
* 17 1329
* 243 1329
+ 1470 1471
= 1472 1
+ 1422 1468
+ 1426 1471
= 1475 1454
= 1471 1
+ 228 1366
+ 575 1372
= 1479 1
+ 1408 1366
+ 1427 1372
= 1482 1438
* 1 243
= 244 1484
spec 59 227 218
spec 1485 99 1486
refl 1481
law 1488
subst 1483 1366 1409 1487 1489
+ 1 1372
= 1479 1491
spec 1485 1 1486
refl 1478
law 1494
subst 1492 228 1408 1493 1495
subst 1480 1481 1423 1490 1496
* 243 8
+ 575 244
= 1498 1499
spec 681 1 682
spec 1500 99 1501
subst 1477 1478 1423 1497 1502
refl 1474
law 1504
subst 1476 1468 1423 1503 1505
+ 1 1471
= 1472 1507
= 1470 1
+ 52 1378
+ 62 1383
+ 1 1383
= 1511 1512
* 1 17
= 63 1514
spec 59 5 218
spec 1515 1 1516
refl 1510
law 1518
subst 1513 52 57 1517 1519
* 99 8
+ 122 194
= 1521 1522
all 1523
spec 67 5 218
spec 1524 1 1525
spec 65 99 1526
subst 1509 1510 1422 1520 1527
refl 1469
law 1529
subst 1508 1467 1422 1528 1530
subst 1473 1474 1424 1506 1531
* 1419 1
+ 63 244
= 1533 1534
* 133 1
+ 194 52
= 1536 1537
all 1538
spec 73 5 218
spec 1539 227 1540
spec 1535 811 1541
subst 1421 1469 1424 1532 1542
subst 1421 1424 1412 1466 1543
* 1417 100
* 1419 356
= 1546 1533
refl 1545
law 1548
subst 1547 100 811 825 1549
* 1 356
= 1414 1551
+ 1 243
= 570 1553
spec 15 227 218
spec 1554 5 1555
refl 1413
law 1557
subst 1552 368 1417 1556 1558
subst 1416 1545 1418 1550 1559
subst 1416 1418 1412 1544 1560
subst 1415 1413 1412 1561 1558
+ 1408 1378
+ 57 1563
+ 1409 1564
+ 1427 1383
+ 1425 1566
+ 1428 1567
= 1568 1
+ 1409 1563
+ 57 1570
+ 1428 1566
+ 1425 1572
= 1573 1436
= 1572 1
+ 1409 1378
+ 1408 1576
+ 1428 1383
+ 1427 1578
= 1579 1438
+ 1428 1
+ 1 1428
= 1581 1582
spec 15 1409 218
spec 1583 1378 1584
refl 1577
law 1586
subst 1580 1576 1410 1585 1587
+ 1428 1438
+ 1427 1581
= 1589 1590
* 227 548
+ 1592 8
+ 1592 1
+ 5 1594
= 1593 1595
all 1596
spec 34 1409 218
spec 1597 1408 1598
spec 1591 1378 1599
subst 1575 1577 1411 1588 1600
refl 1571
law 1602
subst 1574 1570 1411 1601 1603
+ 1428 1436
+ 1425 1581
= 1605 1606
spec 1597 57 1598
spec 1607 1563 1608
subst 1569 1571 1412 1604 1609
* 368 1
+ 1378 1611
+ 1409 1612
+ 1428 1398
= 1614 1581
= 1398 1
+ 57 1408
+ 1378 1617
+ 1425 1427
+ 1383 1619
= 1620 1
+ 1378 1408
+ 57 1622
+ 1383 1427
+ 1425 1624
= 1625 1436
= 1440 1512
spec 15 1378 218
spec 1627 1408 1628
refl 1623
law 1630
subst 1626 1622 1563 1629 1631
+ 1383 1436
= 1633 1455
spec 1447 57 1448
spec 1634 1408 1635
subst 1621 1623 1564 1632 1636
= 1398 1440
= 1397 1
* 1417 1
* 1419 5
= 1641 1
+ 52 228
+ 62 575
= 1644 1
+ 57 228
+ 1425 575
= 1647 1436
refl 1646
law 1649
subst 1648 228 1408 1493 1650
= 1644 648
refl 1643
law 1653
subst 1652 52 57 1517 1654
subst 1645 1646 1617 1651 1655
spec 1535 1 1541
subst 1642 1643 1617 1656 1657
= 1397 57
refl 1611
law 1660
subst 1659 368 1417 1556 1661
subst 1639 1640 1617 1658 1662
refl 1612
law 1664
subst 1638 1611 1617 1663 1665
subst 1616 1618 1564 1637 1666
refl 1613
law 1668
subst 1615 1612 1564 1667 1669
+ 1 1398
= 1399 1671
+ 1366 1612
refl 1673
law 1674
subst 1672 1366 1409 1487 1675
subst 1407 1613 1565 1670 1676
subst 1407 1565 1412 1610 1677
subst 1407 1412 1413 1562 1678
subst 1401 100 17 1406 1679
subst 1387 368 114 1396 1680
mp 1381 1382 1681
intro 1682
mp 1377 218 1683
intro 1684
gen 1685
mp 103 218 1686
intro 1687
dne 1688
mp 1371 218 1689
intro 1690
gen 1691
mp 118 218 1692
intro 1693
dne 1694
intro 1695
intro 1696
gen 1697
gen 1698
gen 1699
gen 1700
mp 132 1365 1701
intro 1702
= 115 17
imp 1704 76
all 1705
imp 1706 76
= 374 99
imp 1708 76
all 1709
imp 1710 76
+ 114 8
= 1712 17
spec 1709 8 218
+ 227 18
= 1715 1
= 1715 13
= 1 114
= 1 1285
refl 356
law 1720
subst 1719 356 99 218 1721
refl 99
law 1723
subst 1718 99 356 1722 1724
+ 1 1329
+ 1285 5
= 1 1727
= 1727 1
+ 17 227
+ 1730 5
= 1731 1
+ 5 434
spec 32 114 1304
+ 17 368
= 1735 25
+ 1 227
= 374 1737
spec 15 114 218
spec 1738 1 1739
refl 1339
law 1741
subst 1736 115 434 1740 1742
+ 1730 1
+ 17 374
= 1744 1745
spec 1315 114 1316
spec 1746 1 1747
subst 1732 1339 1733 1743 1748
subst 1732 1733 1726 1734 1749
= 1727 13
spec 1738 5 1739
refl 357
law 1753
subst 1751 356 1329 1752 1754
subst 1729 1338 1726 1750 1755
subst 1728 357 1726 1756 1754
+ 114 13
+ 5 17
+ 227 1759
= 1760 1
+ 1 356
+ 5 1285
= 1763 8
refl 1762
law 1765
subst 1764 356 1329 1752 1766
+ 243 8
+ 5 570
= 1768 1769
all 1770
spec 34 114 218
spec 1771 1 1772
spec 834 5 1773
subst 1761 1762 1726 1767 1774
= 1715 374
refl 1712
law 1777
subst 1776 8 13 1100 1778
subst 1716 1758 1726 1775 1779
subst 1716 1726 357 1757 1780
subst 1717 356 99 1725 1781
subst 1716 100 17 1406 1782
mp 1713 1714 1783
intro 1784
mp 1711 218 1785
intro 1786
gen 1787
mp 103 218 1788
intro 1789
dne 1790
mp 1707 218 1791
intro 1792
gen 1793
mp 103 218 1794
intro 1795
dne 1796
intro 1797
intro 1798
gen 1799
gen 1800
gen 1801
mp 113 1703 1802
intro 1803
= 850 1
spec 93 0 218
= 930 1
subst 1807 5 1 218 1086
mp 1805 1806 1808
intro 1809
intro 1810
gen 1811
gen 1812
mp 98 1804 1813
intro 1814
spec 87 1 218
spec 3 1 218
mp 3 1816 1817
intro 1818
gen 1819
mp 90 1815 1820
intro 1821
= 848 1
spec 82 0 218
mp 1823 1824 854
intro 1825
gen 1826
mp 85 1822 1827
intro 1828
* 1 0
= 1830 0
spec 77 0 218
mul0 1
law 1833
mp 1831 1832 1834
intro 1835
gen 1836
mp 80 1829 1837
intro 1838
* 326 5
= 1840 1
* 1 18
* 5 326
= 1843 1
+ 1514 57
+ 1378 1425
= 1846 1
+ 63 57
+ 122 1425
+ 122 1
= 1849 1850
spec 59 1 218
spec 58 5 1852
refl 1848
law 1854
subst 1851 57 52 1853 1855
+ 1 1425
= 1846 1857
spec 58 17 1852
refl 1845
law 1860
subst 1858 1514 63 1859 1861
subst 1847 1848 70 1856 1862
* 5 100
+ 1378 52
= 1864 1865
spec 67 1 218
spec 66 17 1867
spec 1866 5 1868
subst 1844 1845 70 1863 1869
* 326 1
* 1 326
= 1871 1872
spec 59 18 218
spec 1873 1 1874
subst 1841 1842 70 1870 1875
gen 1876
gen 1877
gen 1878
mp 74 1839 1879
intro 1880
* 17 1066
* 17 160
+ 62 1883
= 1882 1884
imp 65 1885
all 1886
* 5 848
* 5 0
+ 52 1889
= 1888 1890
ind 65
* 17 850
= 1893 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 1897 1898
* 17 0
= 1 1900
mul0 5
law 1902
refl 1889
law 1904
subst 1901 1889 0 1903 1905
refl 1896
law 1907
subst 1899 0 1889 1906 1908
= 1 1897
add0 52
law 1911
subst 1910 1896 52 1912 1908
subst 1895 1896 1890 1909 1913
= 1893 63
refl 1888
law 1916
subst 1915 848 1 854 1917
subst 1894 52 1890 1914 1918
mp 1891 1892 1919
* 99 1080
= 1921 1
* 17 9
s 18
* 99 1924
= 1925 1
+ 61 17
* 99 18
+ 1928 99
= 1929 1
+ 64 17
* 99 17
+ 1932 122
+ 1933 99
= 1934 1
+ 63 17
+ 62 1936
+ 122 99
+ 1932 1938
+ 1932 1
= 1939 1940
* 99 6
= 1 1942
mulS 17 1
law 1944
refl 1883
law 1946
subst 1943 1883 1936 1945 1947
refl 1937
law 1949
subst 1941 1936 1883 1948 1950
+ 1933 1
+ 1932 1850
= 1952 1953
* 114 99
+ 1955 5
+ 1956 1
+ 1955 8
= 1957 1958
all 1959
spec 23 62 218
spec 1960 63 1961
spec 1954 17 1962
subst 1935 1937 1884 1951 1963
= 1929 811
refl 1927
law 1966
subst 1965 61 64 218 1967
subst 1930 1931 1884 1964 1968
mulS 17 8
law 1970
subst 1926 1927 1884 1969 1971
= 1921 194
addS 5 1
law 1974
refl 1882
law 1976
subst 1973 1066 9 1975 1977
subst 1922 1923 1884 1972 1978
intro 1979
gen 1980
mp 1887 1920 1981
gen 1982
gen 1983
mp 68 1881 1984
intro 1985
* 5 160
* 160 5
= 1987 1988
imp 58 1989
all 1990
= 1830 48
ind 58
= 1889 1
* 0 5
= 1 1995
spec 49 1 218
refl 48
law 1998
subst 1996 48 0 1997 1999
subst 1994 0 48 2000 1834
mp 1992 1993 2001
* 17 6
= 2003 1
+ 52 5
+ 62 17
= 2006 1
+ 57 5
* 6 17
= 1 2009
spec 55 1 218
spec 54 5 2011
refl 1988
law 2013
subst 2010 1988 2008 2012 2014
= 2006 42
refl 2005
law 2017
subst 2016 52 57 218 2018
subst 2007 2008 1988 2015 2019
mulS 5 1
law 2021
subst 2004 2005 1988 2020 2022
intro 2023
gen 2024
mp 1991 2002 2025
gen 2026
mp 60 1986 2027
intro 2028
* 6 160
+ 1987 160
= 2030 2031
imp 54 2032
all 2033
* 160 0
+ 1830 0
= 2035 2036
ind 54
* 6 0
= 2039 1
= 0 1
+ 1889 0
= 1 2042
add0 1830
law 2044
refl 2036
law 2046
subst 2043 2036 1830 2045 2047
= 1 1889
refl 1830
law 2050
subst 2049 1830 0 1834 2051
subst 2041 1830 2036 2048 2052
mul0 160
law 2054
subst 2040 0 2036 2053 2055
mp 2037 2038 2056
* 143 6
= 2058 1
+ 51 6
* 143 5
+ 2061 143
= 2062 1
+ 53 6
+ 62 5
+ 2065 143
= 2066 1
+ 53 5
s 2068
+ 2065 17
s 2070
= 2071 1
+ 2005 1
s 2073
+ 2006 5
s 2075
= 2076 1
+ 2005 160
+ 2006 6
= 2079 1068
= 1 2003
refl 1987
law 2082
subst 2081 1987 2005 2022 2083
refl 2078
law 2085
subst 2080 2005 1987 2084 2086
= 1 2079
addS 2005 1
law 2089
subst 2088 2078 2074 2090 2086
subst 2077 2078 2031 2087 2091
= 2071 160
+ 2065 1
+ 1898 5
= 2094 2095
+ 1932 5
+ 2097 1
+ 1940 5
= 2098 2099
all 2100
spec 29 52 218
spec 2101 1 2102
spec 2096 5 2103
refl 2069
law 2105
subst 2093 2068 2073 2104 2106
subst 2072 2074 2031 2092 2107
addS 53 5
law 2109
subst 2067 2069 2031 2108 2110
= 2062 1072
refl 2060
law 2113
subst 2112 51 53 218 2114
subst 2063 2064 2031 2111 2115
mulS 6 1
law 2117
subst 2059 2060 2031 2116 2118
intro 2119
gen 2120
mp 2034 2057 2121
gen 2122
mp 56 2029 2123
intro 2124
* 0 160
= 2126 0
imp 49 2127
all 2128
* 0 0
= 2130 0
ind 49
mul0 0
law 2133
mp 2131 2132 2134
* 0 6
= 2136 1
+ 48 0
+ 1995 0
= 2139 1
add0 48
law 2141
subst 2140 48 0 218 2142
mulS 0 1
law 2144
subst 2137 2138 0 2143 2145
intro 2146
gen 2147
mp 2129 2135 2148
mp 50 2125 2149
intro 2150
= 100 25
= 99 17
imp 2152 2153
= 115 8
= 114 5
imp 2155 2156
all 2157
spec 40 17 218
spec 2158 5 2159
spec 2154 1 2160
= 133 1
= 1184 1
spec 14 5 843
subst 2163 13 8 2164 218
subst 2162 42 8 2165 1227
mp 36 2161 2166
intro 2167
gen 2168
gen 2169
gen 2170
mp 47 2151 2171
intro 2172
+ 17 160
= 2174 1066
imp 2175 37
imp 38 2176
all 2177
= 850 848
imp 2179 91
ind 38
subst 1807 848 1 854 218
subst 771 850 1 2182 1089
intro 2183
mp 2180 2181 2184
= 1179 9
inj 25 8
law 2187
+ 99 6
= 2189 1
subst 2190 1066 9 1975 218
= 1 2189
addS 17 1
law 2193
refl 2174
law 2195
subst 2192 2174 1179 2194 2196
subst 1182 2174 9 2191 2197
mp 2186 2188 2198
mp 36 218 2199
intro 2200
intro 2201
gen 2202
mp 2178 2185 2203
gen 2204
gen 2205
mp 41 2173 2206
intro 2207
+ 99 18
= 2209 1
+ 326 5
= 2211 1
+ 1759 1
+ 424 1
+ 17 100
= 2214 2215
spec 1315 17 1316
spec 2216 1 2217
= 2211 13
spec 1195 5 1196
refl 19
law 2221
subst 2219 18 1759 2220 2222
subst 2212 2213 31 2218 2223
= 1 2211
+ 326 1
+ 99 25
= 2226 2227
= 357 1712
all 2229
spec 23 17 218
spec 2230 5 2231
spec 2228 1 2232
subst 2225 19 20 2233 2222
subst 2210 19 31 2224 2234
gen 2235
gen 2236
gen 2237
mp 35 2208 2238
intro 2239
+ 17 13
+ 133 17
= 1 2242
spec 2230 1 2231
spec 1314 5 2244
refl 26
law 2246
subst 2243 26 2241 2245 2247
= 2209 100
refl 20
law 2250
subst 2249 8 13 1100 2251
subst 2210 2241 26 2248 2252
subst 2212 20 26 2253 2233
gen 2254
gen 2255
gen 2256
mp 30 2240 2257
intro 2258
+ 18 160
+ 17 1066
= 2260 2261
imp 21 2262
all 2263
+ 8 0
+ 5 848
= 2265 2266
ind 21
+ 18 0
= 2269 1
= 18 25
= 1 850
refl 848
law 2273
subst 2272 848 1 854 2274
subst 2271 1 848 2275 294
add0 8
law 2277
subst 2270 8 2266 2276 2278
mp 2267 2268 2279
+ 326 6
= 2281 1
s 19
s 2211
= 2284 1
s 20
s 2209
= 2287 1
+ 17 9
+ 99 1924
= 2290 100
= 1 1080
subst 2292 1066 9 1975 1148
refl 2289
law 2294
subst 2291 9 1066 2293 2295
= 1 2290
addS 17 8
law 2298
subst 2297 2289 2286 2299 2295
subst 2288 2289 2261 2296 2300
= 2284 160
refl 2283
law 2303
subst 2302 19 20 218 2304
subst 2285 2286 2261 2301 2305
addS 18 1
law 2307
subst 2282 2283 2261 2306 2308
intro 2309
gen 2310
mp 2264 2280 2311
gen 2312
gen 2313
mp 24 2259 2314
intro 2315
+ 160 5
= 1066 2317
imp 14 2318
all 2319
= 848 2
ind 14
= 1 358
refl 2
law 2324
subst 2323 2 1 1817 2325
subst 1805 1 2 2326 854
mp 2321 2322 2327
= 1924 1
s 13
+ 6 17
= 1 2331
spec 11 1 218
spec 10 5 2333
refl 2317
law 2335
subst 2332 2317 2330 2334 2336
= 1924 160
refl 9
law 2339
subst 2338 8 13 218 2340
subst 2329 2330 2317 2337 2341
subst 1081 9 2317 2342 1975
intro 2343
gen 2344
mp 2320 2328 2345
gen 2346
mp 16 2316 2347
intro 2348
+ 6 160
s 1066
= 2350 2351
imp 10 2352
all 2353
+ 160 0
= 2355 849
ind 10
+ 6 0
= 2358 1
subst 1030 1 848 2275 1055
add0 160
law 2361
subst 2359 160 849 2360 2362
mp 2356 2357 2363
+ 143 6
= 2365 1
s 7
s 1082
= 2368 1
s 9
s 1924
= 2371 160
refl 2370
law 2373
subst 2372 9 1066 2293 2374
= 2368 160
refl 2367
law 2377
subst 2376 7 9 218 2378
subst 2369 2370 2351 2375 2379
addS 6 1
law 2381
subst 2366 2367 2351 2380 2382
intro 2383
gen 2384
mp 2354 2364 2385
gen 2386
mp 12 2349 2387
intro 2388
+ 0 160
= 2390 160
imp 3 2391
all 2392
+ 0 0
= 2394 0
ind 3
add0 0
law 2397
mp 2395 2396 2398
+ 0 6
= 2400 1
s 2
s 358
= 2403 160
refl 2402
law 2405
subst 2404 2 1 218 2406
addS 0 1
law 2408
subst 2401 2402 160 2407 2409
intro 2410
gen 2411
mp 2393 2399 2412
mp 4 2389 2413"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n0 * n4) = n2) → False)) → False) → ((((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → ((n2 + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n1)) → ((∃ n4 : Nat, ((n0 * n4) = n2)) → ((((∃ n4 : Nat, ((n2 + n4) = n1)) → ((n2 + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (n3 = 0))) → (∃ n4 : Nat, ((n0 * n4) = n3))))))))) :=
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
