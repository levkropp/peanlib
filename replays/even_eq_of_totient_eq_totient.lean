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
+ 1 1
= 0 9
imp 10 5
all 11
imp 12 5
z
s 14
+ 15 1
* 15 3
s 17
= 16 18
imp 19 5
all 20
imp 21 5
* 1 18
+ 23 14
= 0 24
imp 25 5
all 26
imp 27 5
imp 28 5
imp 22 29
imp 30 5
s 0
+ 32 1
v n8
= 33 34
imp 35 5
all 36
imp 37 5
s 3
+ 39 1
v n3
* 32 41
s 42
= 40 43
imp 44 5
all 45
imp 46 5
v n4
* 1 43
+ 49 3
= 48 50
imp 51 5
all 52
imp 53 5
imp 54 5
imp 47 55
imp 56 5
* 3 1
v n9
= 58 59
imp 60 5
all 61
imp 62 5
= 58 41
imp 64 5
all 65
imp 66 5
= 1 15
imp 67 68
imp 63 69
all 70
s 39
+ 72 1
s 32
* 74 41
s 75
= 73 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 39
= 48 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
imp 71 89
imp 71 5
= 40 76
imp 92 5
all 93
imp 94 5
+ 81 3
= 48 96
imp 97 5
all 98
imp 99 5
imp 100 5
imp 95 101
imp 102 5
imp 91 103
imp 104 5
imp 90 105
imp 106 5
imp 57 107
imp 38 108
all 109
all 110
s 48
+ 112 1
v n6
s 114
* 115 3
s 116
= 113 117
imp 118 5
all 119
imp 120 5
* 1 117
+ 122 48
= 0 123
imp 124 5
all 125
imp 126 5
imp 127 5
imp 121 128
imp 129 5
imp 130 5
imp 111 131
imp 132 5
imp 133 5
imp 31 134
imp 135 5
imp 136 5
all 137
imp 138 5
imp 139 5
all 140
imp 141 5
v n7
= 33 143
imp 144 5
all 145
imp 146 5
= 58 34
imp 148 5
all 149
imp 150 5
imp 151 69
all 152
imp 153 89
imp 153 5
imp 155 103
imp 156 5
imp 154 157
imp 158 5
imp 57 159
imp 147 160
all 161
all 162
s 41
+ 164 1
v n5
s 166
* 167 3
s 168
= 165 169
imp 170 5
all 171
imp 172 5
* 1 169
+ 174 41
= 0 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 173 180
imp 181 5
imp 182 5
imp 163 183
imp 184 5
imp 185 5
imp 31 186
imp 187 5
imp 188 5
all 189
imp 190 5
imp 191 5
all 192
imp 193 5
= 3 1
imp 194 195
imp 142 196
all 197
all 198
imp 199 195
imp 13 200
imp 8 201
all 202
all 203"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
* 51 5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 0
= 17 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
= 184 0
imp 262 89
all 263
imp 264 89
* 183 127
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 142 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
v n6
= 59 281
imp 282 89
all 283
imp 284 89
= 59 127
imp 286 89
all 287
imp 288 89
= 1 51
imp 289 290
imp 285 291
all 292
s 6
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 6
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 293 89
= 7 298
imp 314 89
all 315
imp 316 89
+ 303 5
= 142 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 317 323
imp 324 89
imp 313 325
imp 326 89
imp 312 327
imp 328 89
imp 280 329
imp 265 330
all 331
all 332
imp 261 89
imp 333 334
imp 335 89
imp 336 89
imp 261 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
= 246 6
imp 347 89
all 348
imp 349 89
all 350
= 246 17
imp 352 89
all 353
imp 354 89
= 246 5
imp 356 89
all 357
imp 358 89
= 246 69
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
all 365
all 366
* 127 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 188 123
all 381
all 382
= 25 69
imp 384 89
all 385
imp 386 89
imp 359 387
all 388
all 389
= 8 127
imp 391 89
all 392
imp 393 89
= 59 17
imp 395 89
all 396
imp 397 89
imp 394 398
imp 359 399
all 400
imp 136 89
imp 401 402
imp 403 89
imp 404 89
imp 359 405
imp 406 89
imp 407 89
all 408
imp 409 89
all 410
all 411
s 127
= 7 413
imp 414 89
all 415
imp 416 89
* 413 1
+ 418 5
= 419 17
imp 420 89
all 421
imp 422 89
imp 423 89
imp 417 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
all 430
* 267 1
+ 432 5
= 433 142
imp 434 89
all 435
imp 436 89
imp 437 89
imp 271 438
imp 439 89
imp 440 280
all 441
all 442
all 443
all 444
imp 280 89
all 446
imp 447 89
all 448
all 449
all 450
imp 359 212
all 452
* 5 5
* 5 454
s 455
= 58 456
imp 457 89
all 458
imp 459 89
imp 359 460
all 461
* 127 17
* 463 59
* 163 70
= 464 465
all 466
all 467
all 468
all 469
= 246 142
imp 471 89
all 472
imp 473 89
= 8 142
imp 475 89
all 476
imp 477 89
v n5
= 59 479
imp 480 89
all 481
imp 482 89
imp 478 483
imp 359 484
all 485
= 25 127
imp 487 89
all 488
imp 489 89
= 7 17
imp 491 89
all 492
imp 493 89
* 183 479
s 495
* 496 5
* 413 479
s 498
* 499 1
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 494 508
imp 490 509
imp 486 510
imp 474 511
all 512
all 513
all 514
all 515
s 70
* 5 517
+ 518 1
* 17 519
s 520
s 69
* 522 517
= 521 523
all 524
all 525
all 526
imp 219 289
imp 359 528
all 529
= 7 127
imp 531 89
all 532
imp 533 89
* 6 142
s 535
* 536 1
* 413 142
s 538
* 539 17
s 540
= 537 541
imp 542 89
all 543
imp 544 89
imp 534 545
all 546
imp 547 89
all 548
imp 549 89
imp 530 550
imp 355 551
all 552
all 553
s 418
+ 463 5
* 555 556
+ 17 557
* 1 556
+ 559 17
* 560 413
+ 561 5
= 558 562
all 563
all 564
all 565
all 566
= 184 539
imp 568 89
all 569
imp 570 89
* 1 539
+ 572 17
= 479 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
* 539 1
= 581 5
imp 582 89
all 583
imp 584 89
+ 479 5
= 586 573
imp 587 89
all 588
imp 589 89
imp 590 89
imp 571 591
imp 592 89
imp 585 593
imp 580 594
all 595
all 596
all 597
all 598
all 599
= 246 127
imp 601 89
all 602
imp 603 89
= 59 142
imp 605 89
all 606
imp 607 89
imp 394 608
imp 359 609
all 610
= 5 573
imp 612 89
all 613
imp 614 89
imp 615 89
imp 571 616
imp 617 89
= 184 479
imp 619 89
all 620
imp 621 89
* 183 281
s 623
= 7 624
imp 625 89
all 626
imp 627 89
v n7
* 1 624
+ 630 5
= 629 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 628 636
imp 637 89
= 127 631
imp 639 89
all 640
imp 641 89
imp 642 89
imp 628 643
imp 644 89
imp 638 645
imp 622 646
all 647
all 648
imp 649 89
imp 618 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 394 655
imp 611 656
imp 604 657
all 658
all 659
all 660
all 661
imp 280 478
all 663
all 664
all 665
all 666
imp 215 494
all 668
all 669
s 142
+ 671 1
s 479
= 672 673
imp 674 89
all 675
imp 676 89
* 671 5
+ 678 127
= 679 479
* 671 1
+ 681 17
= 682 479
imp 683 219
imp 680 684
imp 677 685
all 686
all 687
all 688
all 689
all 690
all 691
= 184 413
imp 693 89
all 694
imp 695 89
+ 418 17
= 697 142
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
= 419 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 417 709
imp 710 89
imp 711 119
imp 704 712
all 713
all 714
all 715
all 716
imp 280 440
all 718
all 719
all 720
all 721
= 7 539
imp 723 89
all 724
imp 725 89
+ 572 5
= 479 727
imp 728 89
all 729
imp 730 89
imp 731 89
imp 726 732
imp 733 89
imp 734 119
imp 580 735
all 736
all 737
all 738
all 739
all 740
= 143 5
imp 742 89
all 743
imp 744 89
* 183 142
s 746
= 7 747
imp 748 89
all 749
imp 750 89
* 1 747
+ 752 5
= 127 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 638 760
imp 622 761
all 762
all 763
imp 764 89
all 765
imp 766 89
imp 745 767
imp 401 768
imp 359 769
all 770
all 771
all 772
all 773
+ 413 1
s 678
= 775 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 127
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 281
imp 790 89
all 791
imp 792 89
* 183 629
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n8
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 280
imp 793 810
all 811
all 812
imp 813 89
imp 789 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
all 822
all 823
all 824
all 825
* 183 800
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n9
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 638
imp 622 843
all 844
all 845
= 184 127
imp 847 89
all 848
imp 849 89
= 479 753
imp 851 89
all 852
imp 853 89
imp 854 89
imp 751 855
imp 856 89
imp 857 638
imp 850 858
imp 846 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
= 59 800
imp 868 89
all 869
imp 870 89
imp 871 291
all 872
imp 873 311
imp 873 89
imp 875 325
imp 876 89
imp 874 877
imp 878 89
imp 280 879
imp 793 880
all 881
all 882
imp 789 89
imp 883 884
imp 885 89
imp 886 89
imp 261 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 608 291
all 896
imp 897 89
s 281
= 184 899
imp 900 89
all 901
imp 902 89
imp 903 880
all 904
all 905
s 671
* 907 5
s 908
= 775 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 127
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 906 923
imp 924 89
imp 925 89
imp 261 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 898 934
imp 895 935
all 936
all 937
all 938
s 413
+ 940 1
= 941 909
imp 942 89
all 943
imp 944 89
+ 914 413
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 945 951
imp 952 89
imp 953 89
imp 906 954
imp 955 89
imp 956 89
imp 261 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 895 966
all 967
all 968
all 969
imp 895 89
all 971
imp 972 89
all 973
all 974
= 672 127
imp 976 89
all 977
imp 978 89
s 161
+ 980 1
= 981 163
imp 982 89
all 983
imp 984 89
imp 123 985
imp 355 986
imp 979 987
all 988
all 989
all 990
all 991
= 59 629
imp 993 89
all 994
imp 995 89
imp 996 291
all 997
imp 998 311
imp 998 89
imp 1000 325
imp 1001 89
imp 999 1002
imp 1003 89
imp 280 1004
imp 265 1005
all 1006
all 1007
= 775 248
imp 1009 89
all 1010
imp 1011 89
+ 253 127
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
imp 1020 89
imp 1008 1021
imp 1022 89
imp 1023 89
imp 261 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 206
all 1033
all 1034
= 184 629
imp 1036 89
all 1037
imp 1038 89
= 59 833
imp 1040 89
all 1041
imp 1042 89
imp 1043 291
all 1044
imp 1045 311
imp 1045 89
imp 1047 325
imp 1048 89
imp 1046 1049
imp 1050 89
imp 280 1051
imp 1039 1052
all 1053
all 1054
* 673 5
s 1056
= 775 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 127
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
imp 1070 89
imp 1055 1071
imp 1072 89
imp 1073 89
imp 261 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 608 290
imp 483 1083
all 1084
imp 1085 209
imp 1085 89
imp 1087 119
imp 1088 89
imp 1086 1089
imp 1090 89
imp 1091 89
imp 1082 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 934 1097
all 1098
all 1099
all 1100
= 672 1057
imp 1102 89
all 1103
imp 1104 89
+ 1062 142
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1105 1111
imp 1112 89
imp 1113 89
imp 1055 1114
imp 1115 89
imp 1116 89
imp 261 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1082 119
imp 1125 1126
all 1127
all 1128
all 1129
all 1130
s 629
= 184 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 1052
all 1137
all 1138
s 673
* 1140 5
s 1141
= 775 1142
imp 1143 89
all 1144
imp 1145 89
* 1 1142
+ 1147 127
= 17 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1146 1153
imp 1154 89
imp 1155 89
imp 1139 1156
imp 1157 89
imp 1158 89
imp 261 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
= 1 6
imp 1085 1168
= 1 5
imp 1087 1170
imp 1171 89
imp 1169 1172
imp 1173 89
imp 1167 1174
imp 1125 1175
all 1176
all 1177
all 1178
all 1179
+ 800 281
= 184 1181
imp 1182 89
all 1183
imp 1184 89
v n10
= 59 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 291
all 1191
imp 1192 311
imp 1192 89
imp 1194 325
imp 1195 89
imp 1193 1196
imp 1197 89
imp 280 1198
imp 1185 1199
all 1200
all 1201
+ 281 142
s 1203
* 1204 5
s 1205
= 775 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1202 1220
imp 1221 89
imp 1222 89
imp 261 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
+ 127 17
= 8 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 136 1237
imp 1238 89
imp 1231 1239
all 1240
all 1241
imp 895 1242
all 1243
all 1244
all 1245
= 184 800
imp 1247 89
all 1248
imp 1249 89
imp 1250 1199
all 1251
all 1252
* 899 5
s 1254
= 672 1255
imp 1256 89
all 1257
imp 1258 89
* 1 1255
+ 1260 142
= 17 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1259 1266
imp 1267 89
imp 1268 89
imp 1253 1269
imp 1270 89
imp 1271 89
imp 261 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1039 1199
all 1281
all 1282
imp 1283 1071
imp 1284 89
imp 1285 89
imp 261 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 123
imp 1280 1295
imp 147 1296
all 1297
all 1298
all 1299
all 1300
all 1301
= 70 5
imp 1303 89
all 1304
imp 1305 89
imp 207 123
imp 1306 1307
all 1308
all 1309
= 48 5
imp 1311 89
all 1312
imp 1313 89
imp 1314 206
all 1315
imp 398 119
imp 1306 1317
all 1318
all 1319
= 59 51
imp 1321 89
all 1322
imp 1323 89
imp 1324 290
all 1325
imp 398 1325
all 1327
imp 89 89
imp 1328 1329
imp 1329 1328
imp 1331 89
imp 1330 1332
imp 1333 89
all 1334
imp 398 290
imp 1324 1336
all 1337
imp 1338 1329
imp 1329 1338
imp 1340 89
imp 1339 1341
imp 1342 89
all 1343
= 184 51
imp 1345 89
all 1346
imp 1347 89
imp 1324 291
all 1349
imp 1350 311
imp 1350 89
imp 1352 325
imp 1353 89
imp 1351 1354
imp 1355 89
imp 280 1356
imp 1348 1357
all 1358
all 1359
s 51
* 1361 5
s 1362
= 775 1363
imp 1364 89
all 1365
imp 1366 89
* 1 1363
+ 1368 127
= 17 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1367 1374
imp 1375 89
imp 1376 89
imp 1360 1377
imp 1378 89
imp 1379 89
imp 261 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 290
all 1389
imp 793 1005
all 1391
all 1392
imp 1393 884
imp 1394 89
imp 1395 89
imp 261 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 359
imp 355 1405
all 1406
all 1407
* 0 0
+ 1409 1
= 1410 0
imp 1411 89
all 1412
imp 1413 89
* 51 51
= 246 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 201 89
imp 1423 219
all 1424
all 1425
s 454
+ 1427 1
* 6 6
= 1428 1429
imp 1430 89
all 1431
imp 1432 89
all 1433
+ 454 1
= 1435 454
imp 1436 89
all 1437
imp 1438 89
imp 1433 89
imp 1439 1440
imp 1441 89
all 1442
= 1435 17
imp 1444 89
all 1445
imp 1446 89
= 184 1429
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1447 1452
imp 1453 89
= 1435 413
imp 1455 89
all 1456
imp 1457 89
= 941 1429
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1458 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1454 1468
all 1469
all 1470
imp 1454 89
all 1472
imp 1473 89
all 1474
= 5 51
imp 1476 89
+ 1361 1
= 1478 5
imp 1479 89
all 1480
imp 1481 89
imp 290 89
imp 1483 1170
imp 398 1484
all 1485
imp 1486 89
imp 1482 1487
imp 1488 89
imp 1489 89
imp 202 1490
imp 1477 1491
imp 1306 1492
all 1493
all 1494
= 1478 17
imp 1496 89
all 1497
imp 1498 89
imp 201 1490
imp 1499 1500
imp 1306 1501
all 1502
all 1503
= 7 454
imp 1505 89
all 1506
imp 1507 89
imp 1482 1508
all 1509
imp 1454 494
imp 1499 1511
all 1512
all 1513
all 1511
imp 1482 1515
all 1516
imp 1170 89
imp 1518 89
imp 1483 1519
imp 1520 89
imp 1521 89
imp 398 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1490 1527
imp 1482 1528
all 1529
= 5 0
imp 1531 89
imp 207 1532
imp 1306 1533
all 1534
all 1535
imp 494 89
imp 1482 1537
imp 1538 89
imp 1539 89
imp 398 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1490 1545
imp 1482 1546
all 1547
* 17 17
+ 1549 1
= 1550 127
imp 1551 89
all 1552
imp 1553 89
= 1435 127
imp 1555 89
all 1556
imp 1557 89
= 775 1429
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1558 1563
imp 1564 89
imp 1565 123
imp 1554 1566
all 1567
all 1568
all 1569
all 1566
imp 398 89
imp 1571 1572
imp 1482 1573
all 1574
imp 1575 89
imp 1482 1576
imp 1577 89
imp 1489 1578
imp 1578 1489
imp 1580 89
imp 1579 1581
imp 1582 89
all 1583
imp 289 89
imp 219 1585
imp 1482 1586
all 1587
= 1 17
imp 1483 1589
imp 289 1590
all 1591
imp 1592 89
imp 1499 1593
imp 1594 89
imp 1588 1595
imp 1451 1596
imp 1499 1597
all 1598
all 1599
= 1478 1361
imp 1601 89
all 1602
imp 1603 89
= 59 1361
imp 1605 89
all 1606
imp 1607 89
= 1 1361
imp 1483 1609
imp 1608 1610
all 1611
imp 1612 89
imp 1604 1613
imp 1614 89
+ 69 1
= 1616 127
imp 1617 89
imp 534 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 359 1626
all 1627
all 1628
= 17 0
imp 1630 1531
= 7 142
imp 1632 89
all 1633
imp 1634 89
+ 463 1
= 1636 142
imp 1637 89
imp 1635 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 604 1643
imp 1644 89
imp 1631 1645
imp 1646 89
imp 1620 1647
all 1648
all 1649
all 1650
all 1651
imp 1531 206
imp 355 1623
imp 1654 89
imp 1653 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
all 1660
all 1661
= 1 127
imp 1630 1663
+ 368 5
= 1665 142
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 534 1670
imp 1671 89
imp 604 1672
imp 1673 89
imp 1664 1674
imp 1675 89
imp 1620 1676
all 1677
all 1678
all 1679
all 1680
imp 1531 1589
+ 70 5
= 1683 127
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 494 1688
imp 1689 89
imp 355 1690
imp 1691 89
imp 1682 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
all 1697
all 1698
= 1361 0
imp 1700 1170
= 246 1361
imp 1702 89
all 1703
imp 1704 89
= 7 1361
imp 1706 89
all 1707
imp 1708 89
* 1361 1
+ 1710 5
= 1711 17
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1705 1718
imp 1719 89
imp 1701 1720
imp 1721 89
imp 207 290
imp 1722 1723
all 1724
all 1725
+ 1 1
= 5 1727
imp 1728 89
all 1729
imp 1730 89
= 1710 5
imp 1732 89
all 1733
imp 1734 89
imp 1731 1735
imp 1735 1731
imp 1737 89
imp 1736 1738
imp 1739 89
all 1740
imp 231 89
all 1742
imp 1743 89
imp 1744 206
all 1745
= 368 18
imp 1747 89
all 1748
imp 1749 89
= 368 5
imp 1751 89
all 1752
imp 1753 89
imp 1750 1754
imp 372 1755
all 1756
all 1757
all 1758
imp 1750 372
imp 1754 1760
all 1761
all 1762
all 1763
+ 17 163
+ 0 368
= 1765 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 1306
all 1774
all 1775
* 142 5
+ 127 1777
* 142 1
+ 17 1779
= 1778 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
+ 17 1777
+ 127 1779
= 1788 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1787 1796
all 1797
all 1798
all 1799
= 775 479
imp 1801 89
all 1802
imp 1803 89
* 142 127
+ 1805 17
= 1806 479
imp 1807 89
imp 1804 1808
imp 1809 89
= 7 479
imp 1811 89
all 1812
imp 1813 89
+ 1777 1
= 1815 479
imp 1816 89
imp 1814 1817
imp 1818 89
= 127 5
= 17 1
imp 1821 89
imp 1820 1822
imp 1823 89
imp 1819 1824
imp 1810 1825
all 1826
all 1827
all 1828
all 1829
all 1830
all 1831
imp 1676 1620
imp 1647 1833
imp 604 1834
all 1835
all 1836
all 1837
all 1838
imp 1676 1617
imp 1647 1840
all 1841
all 1842
all 1843
all 1844
+ 142 368
= 1765 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1694 1853
all 1854
all 1855
all 1856
+ 17 142
* 479 5
+ 1858 1859
+ 17 127
* 479 1
+ 1861 1862
= 1860 1863
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
+ 142 1859
+ 127 1862
= 1871 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1870 1879
all 1880
all 1881
all 1882
all 1883
imp 1879 1870
all 1885
all 1886
all 1887
all 1888
imp 1306 1773
all 1890
all 1891
+ 1232 1779
= 1778 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 1754
imp 1754 1900
imp 1902 89
imp 1901 1903
imp 1904 89
all 1905
all 1906
all 1907
+ 1861 1
= 1909 5
imp 1910 89
all 1911
imp 1912 89
imp 201 1913
imp 1787 1914
all 1915
all 1916
all 1917
+ 5 127
= 184 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 123
imp 1787 1924
all 1925
all 1926
all 1927
imp 534 119
imp 850 1929
imp 1787 1930
all 1931
all 1932
all 1933
+ 127 1859
+ 17 1862
= 1935 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
= 1871 1936
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1943 1950
imp 1879 1951
all 1952
all 1953
all 1954
all 1955
+ 17 368
= 1765 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
all 1964
all 1965
* 0 5
+ 127 1967
+ 17 48
= 1968 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 119
imp 119 1976
imp 1978 89
imp 1977 1979
imp 1980 89
all 1981
all 1982
= 142 0
= 5 127
imp 1984 1985
= 246 479
imp 1987 89
all 1988
imp 1989 89
+ 1862 17
= 1991 142
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 622 1996
imp 1997 89
imp 1990 1998
imp 1999 89
imp 1986 2000
imp 2001 89
imp 1984 1589
+ 1862 5
= 2004 127
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 1814 2009
imp 2010 89
imp 1990 2011
imp 2012 89
imp 2003 2013
imp 2014 89
* 281 5
+ 479 2016
* 281 1
+ 142 2018
= 2017 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 119
imp 119 2026
imp 2028 89
imp 2027 2029
imp 2030 89
imp 2015 2031
imp 2002 2032
all 2033
all 2034
all 2035
all 2036
all 2037
imp 1630 1985
+ 368 17
= 2040 142
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 850 2045
imp 2046 89
imp 604 2047
imp 2048 89
imp 2039 2049
imp 2050 89
imp 1676 119
imp 2051 2052
all 2053
all 2054
all 2055
all 2056
= 1683 0
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 494 2062
imp 2063 89
imp 355 2064
imp 2065 89
imp 1653 2066
imp 2067 89
imp 2068 206
all 2069
all 2070
= 70 127
imp 2072 89
all 2073
imp 2074 89
imp 206 2075
imp 2075 206
imp 2077 89
imp 2076 2078
imp 2079 89
imp 1694 2080
all 2081
all 2082
all 2083
+ 142 69
+ 127 70
= 2085 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 1531 1663
= 1683 142
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 494 2099
imp 2100 89
imp 355 2101
imp 2102 89
imp 2094 2103
imp 2104 89
imp 2105 1589
all 2106
imp 201 2107
imp 2093 2108
all 2109
all 2110
all 2111
imp 1722 206
all 2113
imp 1731 2114
imp 2114 1731
imp 2116 89
imp 2115 2117
imp 2118 89
all 2119
imp 1731 89
imp 1722 290
all 2122
imp 2121 2123
imp 2123 2121
imp 2125 89
imp 2124 2126
imp 2127 89
all 2128
+ 1362 51
= 1710 2130
imp 2131 89
all 2132
all 2133
imp 2133 89
imp 2135 89
all 2136
= 2130 1727
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
+ 1710 51
= 5 2144
imp 2145 89
all 2146
imp 2147 89
imp 2121 2148
imp 2148 2121
imp 2150 89
imp 2149 2151
imp 2152 89
all 2153
imp 1306 1754
imp 372 2155
all 2156
all 2157
all 2158
imp 1489 1572
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 1483 2164
all 2165
imp 1735 89
imp 2148 2167
all 2168
= 17 2144
imp 2170 89
all 2171
imp 2172 89
imp 1306 2173
imp 2148 2174
all 2175
all 2176
imp 1609 89
imp 2178 2148
imp 1489 2179
all 2180
s 1361
+ 2182 1
= 2183 5
imp 2184 89
all 2185
imp 2186 89
s 2182
* 2188 1
= 2189 5
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2148 89
imp 398 2195
imp 2196 89
imp 2197 89
imp 1489 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2194 2203
imp 2187 2204
all 2205
imp 490 216
imp 132 206
imp 2208 89
imp 2207 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
all 2214
all 2215
+ 127 1362
+ 17 1710
= 2217 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
= 17 1727
imp 2226 89
all 2227
imp 2228 89
imp 2229 1731
imp 1731 2229
imp 2231 89
imp 2230 2232
imp 2233 89
imp 2225 2234
imp 2234 2225
imp 2236 89
imp 2235 2237
imp 2238 89
all 2239
all 2240
= 1779 5
imp 2242 89
all 2243
imp 2244 89
imp 1879 2245
imp 2245 1879
imp 2247 89
imp 2246 2248
imp 2249 89
imp 120 2250
all 2251
all 2252
all 2253
all 2254
imp 2211 1731
all 2256
imp 2257 2234
imp 2234 2257
imp 2259 89
imp 2258 2260
imp 2261 89
imp 219 2262
all 2263
all 2264
imp 2195 1731
imp 1731 2195
imp 2267 89
imp 2266 2268
imp 2269 89
all 2270
imp 2173 2148
imp 2148 2173
imp 2273 89
imp 2272 2274
imp 2275 89
imp 2257 2276
imp 2276 2257
imp 2278 89
imp 2277 2279
imp 2280 89
imp 219 2281
all 2282
all 2283
imp 2148 2257
imp 2173 2285
all 2286
all 2287
imp 355 356
= 25 51
imp 2290 89
all 2291
imp 2292 89
imp 2293 206
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 1731
all 2298
imp 2178 2299
imp 1489 2300
all 2301
= 5 1361
imp 2303 89
imp 1306 2304
imp 2148 2305
all 2306
all 2307
= 7 69
imp 2309 89
all 2310
imp 2311 89
imp 207 2312
imp 1595 2313
all 2314
all 2315
imp 289 1336
all 2317
imp 608 1336
all 2319
imp 2318 2320
imp 372 2321
all 2322
all 2323
all 2324
imp 398 291
all 2326
imp 2318 2327
all 2328
all 2329
imp 398 398
imp 102 2331
all 2332
imp 2333 89
imp 92 2334
imp 2335 89
imp 2336 89
imp 102 2337
imp 2338 89
all 2339
imp 289 398
imp 608 2341
all 2342
imp 2343 89
imp 398 2344
imp 2345 89
imp 2346 89
imp 289 2347
imp 2348 89
imp 608 398
imp 289 2350
all 2351
imp 2352 89
imp 289 2353
imp 2354 89
imp 2355 89
imp 398 2356
imp 2357 89
imp 2349 2358
all 2359
all 2360
all 2361
= 1779 127
imp 2363 89
all 2364
imp 2365 89
imp 1787 1943
imp 2366 2367
all 2368
all 2369
all 2370
all 2371
imp 483 398
imp 608 2373
all 2374
imp 2375 89
imp 608 2376
imp 2377 89
imp 2378 89
imp 289 2379
imp 2380 89
imp 289 2373
all 2382
imp 2383 89
imp 608 2384
imp 2385 89
imp 2386 89
imp 398 2387
imp 2388 89
imp 2381 2389
imp 1879 2390
all 2391
all 2392
all 2393
all 2394
= 127 0
= 5 17
imp 2396 2397
= 184 142
imp 2399 89
all 2400
imp 2401 89
+ 1779 17
= 2403 127
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2402 2408
imp 2409 89
imp 474 2410
imp 2411 89
imp 2398 2412
imp 2413 89
imp 483 2350
all 2415
imp 2416 89
imp 289 2417
imp 2418 89
imp 2419 89
imp 608 2420
imp 2421 89
imp 2389 2422
imp 2414 2423
all 2424
all 2425
all 2426
all 2427
imp 2349 89
all 2429
imp 2430 89
imp 490 2431
all 2432
all 2433
all 2434
all 2431
all 2436
* 463 1
= 2438 163
imp 2439 89
all 2440
imp 2441 89
imp 1306 2442
all 2443
all 2444
all 2445
imp 1630 89
imp 2442 1306
imp 2447 2448
all 2449
all 2450
all 2451
= 368 479
imp 2453 89
all 2454
imp 2455 89
= 368 142
imp 2457 89
all 2458
imp 2459 89
imp 483 608
imp 285 2461
all 2462
imp 2463 89
imp 2460 2464
imp 2465 89
imp 2466 89
imp 2456 2467
imp 2468 89
* 17 479
= 59 2470
imp 2471 89
all 2472
imp 2473 89
* 17 142
= 59 2475
imp 2476 89
all 2477
imp 2478 89
* 17 127
= 59 2480
imp 2481 89
all 2482
imp 2483 89
imp 2479 2484
imp 2474 2485
imp 2469 2486
all 2487
all 2488
all 2489
all 2490
all 2491
imp 119 1306
all 2493
all 2494
= 55 17
imp 2496 89
all 2497
imp 2498 89
imp 398 1324
imp 289 2500
all 2501
imp 2502 89
imp 97 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2318 2508
all 2509
all 2510
= 59 463
imp 2512 89
all 2513
imp 2514 89
imp 2515 289
imp 289 2515
imp 2517 89
imp 2516 2518
imp 2519 89
imp 2327 2520
all 2521
all 2522
all 2523
imp 398 1083
all 2525
imp 2515 398
imp 398 2515
imp 2528 89
imp 2527 2529
imp 2530 89
imp 2526 2531
all 2532
all 2533
all 2534
= 59 1805
imp 2536 89
all 2537
imp 2538 89
imp 2539 1336
all 2540
imp 2318 89
imp 2320 2542
imp 2543 89
imp 2541 2544
imp 2544 2541
imp 2546 89
imp 2545 2547
imp 2548 89
all 2549
all 2550
all 2551
= 1478 127
imp 2553 89
all 2554
imp 2555 89
imp 1483 1663
imp 608 2557
all 2558
imp 2559 89
imp 2556 2560
imp 2561 89
imp 372 89
* 833 629
= 184 2564
imp 2565 89
all 2566
imp 2567 89
* 1186 833
= 59 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 291
all 2574
imp 2575 311
imp 2575 89
imp 2577 325
imp 2578 89
imp 2576 2579
imp 2580 89
imp 280 2581
imp 2568 2582
all 2583
all 2584
* 629 479
s 2586
* 2587 5
s 2588
= 672 2589
imp 2590 89
all 2591
imp 2592 89
* 1 2589
+ 2594 142
= 17 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2593 2600
imp 2601 89
imp 2602 89
imp 2585 2603
imp 2604 89
imp 2605 89
imp 261 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2568 1052
all 2615
all 2616
+ 142 127
s 2618
+ 2619 1
= 2620 2589
imp 2621 89
all 2622
imp 2623 89
+ 2594 2618
= 17 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 2632 89
imp 2617 2633
imp 2634 89
imp 2635 89
imp 261 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 1082 2644
imp 2614 2645
all 2646
all 2647
s 2564
= 184 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 2582
all 2654
all 2655
s 2587
* 2657 5
s 2658
= 672 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 142
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2656 2673
imp 2674 89
imp 2675 89
imp 261 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2653 1052
all 2685
all 2686
= 2620 2659
imp 2688 89
all 2689
imp 2690 89
+ 2664 2618
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 2687 2700
imp 2701 89
imp 2702 89
imp 261 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 1167 2711
imp 2684 2712
all 2713
all 2714
imp 2648 2715
imp 2563 2716
imp 2562 2717
all 2718
all 2719
all 2720
imp 483 291
all 2722
v n11
* 2724 1186
= 59 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 291
all 2730
imp 2731 311
imp 2731 89
imp 2733 325
imp 2734 89
imp 2732 2735
imp 2736 89
imp 280 2737
imp 1250 2738
all 2739
all 2740
imp 2741 1269
imp 2742 89
imp 2743 89
imp 261 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 2620 1255
imp 2753 89
all 2754
imp 2755 89
+ 1260 2618
= 17 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 2764 89
imp 1253 2765
imp 2766 89
imp 2767 89
imp 261 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 1294 2776
imp 2752 2777
all 2778
all 2779
s 800
= 184 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 2738
all 2786
all 2787
s 899
* 2789 5
s 2790
= 672 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 142
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2804 89
imp 2788 2805
imp 2806 89
imp 2807 89
imp 261 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2785 1199
all 2817
all 2818
= 2620 2791
imp 2820 89
all 2821
imp 2822 89
+ 2796 2618
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 2831 89
imp 2819 2832
imp 2833 89
imp 2834 89
imp 261 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 1294 2843
imp 2816 2844
all 2845
all 2846
imp 2780 2847
imp 2723 2848
all 2849
all 2850
all 2851
all 2852
* 1186 800
+ 2854 1132
= 184 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 2738
all 2860
all 2861
* 800 281
+ 2863 673
s 2864
* 2865 5
s 2866
= 672 2867
imp 2868 89
all 2869
imp 2870 89
* 1 2867
+ 2872 142
= 17 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2871 2878
imp 2879 89
imp 2880 89
imp 2862 2881
imp 2882 89
imp 2883 89
imp 261 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
= 775 2791
imp 2893 89
all 2894
imp 2895 89
+ 2796 127
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 89
imp 2819 2905
imp 2906 89
imp 2907 89
imp 261 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2859 1199
all 2917
all 2918
= 2620 2867
imp 2920 89
all 2921
imp 2922 89
+ 2872 2618
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 2919 2932
imp 2933 89
imp 2934 89
imp 261 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2916 2943
imp 2892 2944
all 2945
all 2946
imp 1635 2947
all 2948
imp 2648 2949
imp 2563 2950
imp 2562 2951
all 2952
all 2953
all 2954
imp 1306 89
all 2648
imp 2956 2957
imp 1595 2958
all 2959
all 2960
imp 1754 1750
imp 372 2962
all 2963
all 2964
all 2965
= 59 1232
imp 2967 89
all 2968
imp 2969 89
imp 2970 290
imp 289 2971
all 2972
imp 2973 2318
imp 2318 2973
imp 2975 89
imp 2974 2976
imp 2977 89
all 2978
all 2979
imp 793 1052
all 2981
all 2982
imp 2983 884
imp 2984 89
imp 2985 89
imp 261 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 1185 1052
all 2995
all 2996
+ 479 127
s 2998
+ 2999 1
= 3000 1206
imp 3001 89
all 3002
imp 3003 89
+ 1211 2998
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 2997 3013
imp 3014 89
imp 3015 89
imp 261 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2994 3024
all 3025
all 3026
imp 1404 3027
all 3028
all 3029
* 479 629
= 184 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 880
all 3036
all 3037
* 127 142
s 3039
+ 3040 1
* 127 479
s 3042
* 3043 5
s 3044
= 3041 3045
imp 3046 89
all 3047
imp 3048 89
* 1 3045
+ 3050 3039
= 17 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3049 3056
imp 3057 89
imp 3058 89
imp 3038 3059
imp 3060 89
imp 3061 89
imp 261 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
all 3070
imp 1404 3071
all 3072
all 3073
= 1478 142
imp 3075 89
all 3076
imp 3077 89
= 1 142
imp 1483 3079
imp 483 3080
all 3081
imp 3082 89
imp 3078 3083
imp 3084 89
imp 2366 89
imp 1039 880
all 3087
all 3088
imp 3089 1114
imp 3090 89
imp 3091 89
imp 261 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
* 800 629
= 184 3101
imp 3102 89
all 3103
imp 3104 89
* 833 800
= 59 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 291
all 3111
imp 3112 311
imp 3112 89
imp 3114 325
imp 3115 89
imp 3113 3116
imp 3117 89
imp 280 3118
imp 3105 3119
all 3120
all 3121
* 281 479
s 3123
* 3124 5
s 3125
= 775 3126
imp 3127 89
all 3128
imp 3129 89
* 1 3126
+ 3131 127
= 17 3132
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 3130 3137
imp 3138 89
imp 3139 89
imp 3122 3140
imp 3141 89
imp 3142 89
imp 261 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
= 13 163
imp 3151 3152
imp 3100 3153
imp 3086 3154
imp 3085 3155
all 3156
all 3157
all 3158
all 3159
= 208 127
= 3041 3126
imp 3162 89
all 3163
imp 3164 89
+ 3131 3039
= 17 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3165 3171
imp 3172 89
imp 3173 89
imp 3122 3174
imp 3175 89
imp 3176 89
imp 261 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3161 3185
imp 3100 3186
imp 3086 3187
imp 3085 3188
all 3189
all 3190
all 3191
all 3192
imp 793 3119
all 3194
all 3195
imp 3196 884
imp 3197 89
imp 3198 89
imp 261 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 895 3207
all 3208
all 3209
imp 1306 3210
all 3211
all 3212
imp 102 291
all 3214
imp 3215 311
imp 3215 89
imp 3217 325
imp 3218 89
imp 3216 3219
imp 3220 89
imp 280 3221
imp 265 3222
all 3223
all 3224
imp 3225 1021
imp 3226 89
imp 3227 89
imp 261 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 206
all 3237
imp 3151 1306
imp 3100 3239
all 3240
all 3241
all 3242
all 3243
imp 1250 1052
all 3245
all 3246
imp 3247 1269
imp 3248 89
imp 3249 89
imp 261 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3089 1071
imp 3259 89
imp 3260 89
imp 261 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 1306
imp 3258 3270
all 3271
all 3272
imp 1306 3273
all 3274
all 3275
imp 1324 89
imp 1489 3277
all 3278
imp 1404 1731
all 3280
imp 2187 3281
all 3282
= 0 2144
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
= 184 1361
imp 3289 89
all 3290
imp 3291 89
imp 1608 291
all 3293
imp 3294 311
imp 3294 89
imp 3296 325
imp 3297 89
imp 3295 3298
imp 3299 89
imp 280 3300
imp 3292 3301
all 3302
all 3303
* 2182 5
s 3305
= 775 3306
imp 3307 89
all 3308
imp 3309 89
* 1 3306
+ 3311 127
= 17 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3310 3317
imp 3318 89
imp 3319 89
imp 3304 3320
imp 3321 89
imp 3322 89
imp 261 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 290
all 3332
imp 1477 2303
imp 1404 290
imp 3334 3335
all 3336
all 3337
imp 1404 2148
all 3339
imp 3340 1610
imp 1610 3340
imp 3342 89
imp 3341 3343
imp 3344 89
all 3345
all 3335
imp 3347 1610
imp 1610 3347
imp 3349 89
imp 3348 3350
imp 3351 89
all 3352
= 8 51
imp 3354 89
all 3355
imp 3356 89
imp 1404 3357
all 3358
imp 3359 1608
imp 359 3360
all 3361
imp 895 219
all 3363
all 3364
all 3365
imp 1404 219
all 3367
all 3368
= 184 833
imp 3370 89
all 3371
imp 3372 89
imp 3373 1199
all 3374
all 3375
+ 673 1
* 1132 5
s 3378
= 3377 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 479
= 17 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 89
imp 3376 3393
imp 3394 89
imp 3395 89
imp 261 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
= 184 3106
imp 3405 89
all 3406
imp 3407 89
imp 3408 2582
all 3409
all 3410
* 629 281
s 3412
* 3413 5
s 3414
= 775 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 127
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3428 89
imp 3411 3429
imp 3430 89
imp 3431 89
imp 261 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
= 1636 5
imp 3441 89
all 3442
imp 3443 89
imp 3440 3444
imp 3258 3445
imp 3404 3446
all 3447
all 3448
all 3449
all 3450
all 3451
imp 3269 119
imp 3258 3453
all 3454
all 3455
= 1362 1
imp 202 3457
imp 3456 3458
imp 1306 3459
all 3460
all 3461
imp 3269 89
all 3463
imp 2994 89
all 3465
imp 3466 89
hyp
spec 974 5 3468
spec 3467 5 3469
= 1 1710
= 7 1362
imp 3472 89
all 3473
imp 3474 89
spec 204 1 3468
spec 203 1710 3476
+ 248 1
= 3478 1362
imp 3479 89
all 3480
imp 3481 89
= 7 248
imp 3483 89
all 3484
imp 3485 89
* 51 17
s 3487
= 184 3488
imp 3489 89
all 3490
imp 3491 89
+ 3488 1
= 3493 5
imp 3494 89
all 3495
imp 3496 89
imp 3497 201
imp 3492 3498
= 775 17
imp 3500 89
all 3501
imp 3502 89
= 775 5
imp 3504 89
all 3505
imp 3506 89
imp 123 3507
imp 3503 3508
all 3509
s 55
spec 140 208 3468
spec 3510 3511 3512
spec 3499 1710 3513
= 208 3511
= 6 1
imp 3516 201
spec 125 208 3468
spec 3517 3511 3518
= 1 248
= 248 1
+ 1 51
spec 15 1 3468
spec 14 51 3523
+ 5 51
= 1 3525
= 3525 1
+ 1 0
s 3528
+ 5 0
s 3530
= 3531 208
add0 1
law 3533
refl 3529
law 3535
subst 3532 3528 1 3534 3536
addS 1 0
law 3538
subst 3527 3529 208 3537 3539
refl 3522
law 3541
subst 3526 3522 208 3540 3542
= 248 208
spec 56 1 3468
refl 3511
law 3546
subst 3544 55 1 3545 3547
subst 3521 208 3522 3543 3548
subst 3521 3522 246 3524 3549
subst 3520 3511 246 3550 3547
subst 3516 3522 246 3524 3543
subst 3516 246 3511 3551 3552
mp 3515 3519 3553
mp 3486 3514 3554
+ 1362 1
= 3556 1362
imp 3557 89
all 3558
imp 3559 89
* 1361 17
= 3493 3561
imp 3562 89
all 3563
imp 3564 89
+ 3561 1
= 3566 5
imp 3567 89
all 3568
imp 3569 89
imp 3570 3497
imp 3565 3571
* 51 127
s 3573
+ 3574 1
= 3575 17
imp 3576 89
all 3577
imp 3578 89
= 3575 5
imp 3580 89
all 3581
imp 3582 89
imp 123 3583
imp 3579 3584
all 3585
spec 140 3511 3468
spec 3586 1710 3587
spec 3572 1710 3588
= 3493 1362
imp 3590 89
all 3591
imp 3592 89
imp 123 3593
imp 355 3594
imp 1604 3595
all 3596
= 3493 163
imp 3598 89
all 3599
imp 3600 89
imp 123 3601
imp 355 3602
imp 2556 3603
all 3604
all 3605
spec 991 51 3468
spec 3606 1361 3607
spec 3597 1 3608
spec 3596 1 3609
spec 107 1361 3468
mp 1604 3610 3611
= 775 1255
imp 3613 89
all 3614
imp 3615 89
+ 1260 127
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3247 3625
imp 3626 89
imp 3627 89
imp 261 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 359
imp 474 3637
spec 1407 17 3468
spec 3638 1 3639
= 0 17
imp 3641 89
= 2 127
imp 3643 89
all 3644
imp 3645 89
= 0 1
imp 3647 89
imp 3648 359
imp 112 3649
spec 225 0 3468
spec 3650 17 3651
spec 112 17 3468
mp 3646 3652 3653
= 127 1
= 48 17
imp 3656 89
all 3657
imp 3658 89
spec 1315 5 3468
subst 289 17 0 3468 3468
mp 3659 3660 3661
refl 5
law 3663
subst 1589 5 0 3662 3664
subst 3655 0 5 3665 3468
mp 37 3468 3666
intro 3667
refl 0
law 3669
subst 206 0 17 3468 3670
mp 1630 3668 3671
intro 3672
mp 3642 3654 3673
mp 604 3640 3674
mp 3269 3675 3468
mp 359 3612 3676
spec 107 1 3468
mp 107 3677 3678
mp 3482 3589 3679
= 1710 1710
imp 3457 3570
spec 125 1710 3468
spec 3682 1710 3683
refl 1710
law 3685
mp 3681 3684 3686
mp 3560 3680 3687
mp 3482 3555 3688
mp 3475 3477 3689
* 1361 127
s 3691
+ 3692 1
= 3693 776
imp 3694 89
all 3695
imp 3696 89
+ 781 3691
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3697 3703
imp 3704 89
imp 3705 89
imp 1393 3706
imp 3707 89
imp 3708 89
imp 261 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
= 672 3379
imp 3718 89
all 3719
imp 3720 89
+ 3384 142
= 17 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 89
imp 3376 3730
imp 3731 89
imp 3732 89
imp 261 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3636 119
imp 3741 3742
all 3743
spec 3744 1 3468
spec 3454 1710 3745
mp 3269 3746 3468
imp 622 330
all 3748
all 3749
* 1361 142
s 3751
+ 3752 1
* 413 5
s 3754
= 3753 3755
imp 3756 89
all 3757
imp 3758 89
* 1 3755
+ 3760 3751
= 17 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3759 3766
imp 3767 89
imp 3768 89
imp 3750 3769
imp 3770 89
imp 3771 89
imp 261 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 37 89
all 3744
= 184 1186
imp 3783 89
all 3784
imp 3785 89
= 59 2724
imp 3787 89
all 3788
imp 3789 89
imp 3790 291
all 3791
imp 3792 311
imp 3792 89
imp 3794 325
imp 3795 89
imp 3793 3796
imp 3797 89
imp 280 3798
imp 3786 3799
all 3800
all 3801
* 2781 5
s 3803
= 672 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 142
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
imp 3817 89
imp 3802 3818
imp 3819 89
imp 3820 89
imp 261 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 3453
all 3830
all 3831
imp 3655 89
= 3691 1
imp 3833 3834
imp 3832 3835
imp 2245 3836
spec 3461 17 3468
spec 3837 5 3838
mp 372 3839 3468
mp 3782 3840 3468
mp 3781 3841 3468
* 1361 629
= 184 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 880
all 3848
all 3849
* 1361 479
s 3851
* 3852 5
s 3853
= 3693 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 3691
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
imp 3867 89
imp 3850 3868
imp 3869 89
imp 3870 89
imp 261 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
* 1361 800
= 184 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 1052
all 3885
all 3886
* 1361 281
s 3888
* 3889 5
s 3890
= 775 3891
imp 3892 89
all 3893
imp 3894 89
* 1 3891
+ 3896 127
= 17 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3895 3902
imp 3903 89
imp 3904 89
imp 3887 3905
imp 3906 89
imp 3907 89
imp 261 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
* 1361 833
= 59 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 291
all 3922
imp 3923 311
imp 3923 89
imp 3925 325
imp 3926 89
imp 3924 3927
imp 3928 89
imp 280 3929
imp 3884 3930
all 3931
all 3932
imp 3933 3905
imp 3934 89
imp 3935 89
imp 261 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3916 3944
imp 793 1199
all 3946
all 3947
imp 3948 884
imp 3949 89
imp 3950 89
imp 261 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
* 1361 1186
= 59 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 291
all 3965
imp 3966 311
imp 3966 89
imp 3968 325
imp 3969 89
imp 3967 3970
imp 3971 89
imp 280 3972
imp 793 3973
all 3974
all 3975
imp 3976 884
imp 3977 89
imp 3978 89
imp 261 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3959 3987
all 3988
= 1710 127
imp 3990 89
all 3991
imp 3992 89
= 59 3880
imp 3994 89
all 3995
imp 3996 89
imp 3997 291
all 3998
imp 3999 311
imp 3999 89
imp 4001 325
imp 4002 89
imp 4000 4003
imp 4004 89
imp 280 4005
imp 793 4006
all 4007
all 4008
imp 4009 884
imp 4010 89
imp 4011 89
imp 261 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 895 4020
all 4021
all 4022
imp 1735 4023
spec 3212 1361 3468
spec 4024 17 4025
= 127 1727
imp 4027 89
all 4028
imp 4029 89
imp 4030 3993
imp 3993 4030
imp 4032 89
imp 4031 4033
spec 1740 17 3468
mp 4031 3468 3468
intro 4036
intro 4037
mp 4034 4035 4038
intro 4039
dne 4040
mp 4030 4041 3468
mp 3993 4026 4042
spec 3989 3561 4043
spec 3945 1710 4044
* 479 800
= 184 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 1052
all 4051
all 4052
* 127 281
s 4054
* 4055 5
s 4056
= 3041 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 3039
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
imp 4070 89
imp 4053 4071
imp 4072 89
imp 4073 89
imp 261 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
* 479 833
= 184 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 1199
all 4088
all 4089
* 127 629
s 4091
* 4092 5
s 4093
= 3041 4094
imp 4095 89
all 4096
imp 4097 89
* 1 4094
+ 4099 3039
= 17 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 4098 4105
imp 4106 89
imp 4107 89
imp 4090 4108
imp 4109 89
imp 4110 89
imp 261 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
all 4119
imp 3636 4120
spec 3073 17 3468
spec 4121 1 4122
mp 3269 4123 3468
spec 4082 1361 4124
mp 3879 4045 4125
subst 3780 3561 5 3842 4126
mp 3717 3747 4127
mp 3471 3690 4128
mp 89 3468 4129
intro 4130
gen 4131
mp 3464 3470 4132
intro 4133
dne 4134
intro 4135
dne 4136
intro 4137
intro 4138
intro 4139
gen 4140
gen 4141
intro 4142
= 3561 5
= 3691 17
= 3751 1
= 1 1777
= 1779 3751
mp 1612 3468 3468
intro 4149
intro 4150
mp 1614 3468 4151
intro 4152
dne 4153
spec 1611 1 4154
spec 3361 1 3468
spec 3650 1 3651
spec 112 1 3468
mp 112 4157 4158
spec 1535 1 3468
spec 1534 17 4160
* 1 127
= 4162 17
spec 287 127 3468
* 5 142
= 4165 1
* 1 142
= 1779 4167
spec 66 127 3468
spec 4168 1 4169
refl 368
law 4171
subst 4147 368 4162 4170 4172
subst 4166 368 17 3468 4173
mp 4163 4164 4174
intro 4175
mp 289 4161 4176
imp 359 3648
spec 204 0 3468
spec 4178 17 4179
imp 136 359
imp 604 4181
imp 123 359
imp 355 4183
all 4184
spec 140 51 3468
spec 4185 5 4186
spec 4182 17 4187
= 775 3379
imp 4189 89
all 4190
imp 4191 89
+ 3384 127
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 3376 4201
imp 4202 89
imp 4203 89
imp 261 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 359
imp 1990 4213
spec 1407 127 3468
spec 4214 5 4215
= 0 127
imp 4217 89
= 2 142
imp 4219 89
all 4220
imp 4221 89
spec 3650 127 3651
spec 112 127 3468
mp 4222 4223 4224
= 127 17
= 142 1
= 48 127
imp 4228 89
all 4229
imp 4230 89
spec 1315 17 3468
subst 608 127 0 3468 3468
mp 4231 4232 4233
refl 17
law 4235
subst 1663 17 0 4234 4236
subst 4227 0 17 4237 3468
mp 4226 3468 4238
intro 4239
subst 206 0 127 3468 3670
mp 2396 4240 4241
intro 4242
mp 4218 4225 4243
mp 474 4216 4244
mp 3258 4245 3468
mp 355 4188 4246
imp 3636 478
spec 3368 17 3468
spec 4248 5 4249
mp 3100 4250 3468
mp 490 4247 4251
mp 604 4180 4252
subst 1663 17 0 3468 4236
mp 3641 4253 4254
intro 4255
mp 2447 4177 4256
subst 206 0 1 3468 3670
mp 206 4257 4258
intro 4259
mp 3648 4159 4260
mp 359 4156 4261
imp 1482 89
imp 4263 3357
spec 1425 51 3468
spec 4264 1 4265
= 775 127
imp 4267 89
all 4268
imp 4269 89
spec 196 17 3468
+ 163 1
= 4272 127
imp 4273 89
all 4274
imp 4275 89
= 775 163
imp 4277 89
all 4278
imp 4279 89
= 672 161
imp 4281 89
all 4282
imp 4283 89
= 162 5
imp 4285 89
all 4286
imp 4287 89
= 672 5
imp 4289 89
all 4290
imp 4291 89
imp 4288 4292
imp 4284 4293
= 3377 17
imp 4295 89
all 4296
imp 4297 89
= 3377 5
imp 4299 89
all 4300
imp 4301 89
imp 123 4302
imp 4298 4303
all 4304
spec 140 183 3468
spec 4305 70 4306
spec 4294 17 4307
= 3575 163
imp 4309 89
all 4310
imp 4311 89
= 775 3574
imp 4313 89
all 4314
imp 4315 89
* 51 142
s 4317
= 672 4318
imp 4319 89
all 4320
imp 4321 89
+ 4318 1
= 4323 5
imp 4324 89
all 4325
imp 4326 89
imp 4327 4292
imp 4322 4328
spec 4305 3488 4306
spec 4329 70 4330
= 183 3488
= 413 1
imp 4333 4292
spec 125 183 3468
spec 4334 3488 4335
+ 51 17
= 1 3574
= 3574 1
+ 17 51
+ 1 127
= 128 4341
spec 15 17 3468
spec 4342 51 4343
+ 127 51
= 1 4345
= 4345 1
+ 17 0
s 4348
+ 127 0
s 4350
= 4351 208
add0 17
law 4353
refl 4349
law 4355
subst 4352 4348 17 4354 4356
addS 17 0
law 4358
subst 4347 4349 183 4357 4359
refl 4340
law 4361
subst 4346 4340 183 4360 4362
= 3574 208
spec 56 17 3468
refl 3488
law 4366
subst 4364 3487 17 4365 4367
subst 4339 183 4340 4363 4368
subst 4339 4340 4337 4344 4369
subst 4338 3488 4337 4370 4367
subst 4333 4340 4337 4344 4363
subst 4333 4337 3488 4371 4372
mp 4332 4336 4373
mp 4316 4331 4374
* 5 127
+ 4376 1
= 4377 163
imp 4378 89
all 4379
imp 4380 89
= 3575 4376
imp 4382 89
all 4383
imp 4384 89
= 4323 2475
imp 4386 89
all 4387
imp 4388 89
+ 2475 1
= 4390 5
imp 4391 89
all 4392
imp 4393 89
imp 4394 4327
imp 4389 4395
* 51 479
s 4397
+ 4398 1
= 4399 17
imp 4400 89
all 4401
imp 4402 89
= 4399 5
imp 4404 89
all 4405
imp 4406 89
imp 123 4407
imp 4403 4408
all 4409
* 1 17
spec 140 3488 3468
spec 4410 4411 4412
spec 4396 70 4413
= 128 127
imp 4415 89
all 4416
imp 4417 89
= 4323 69
imp 4419 89
all 4420
imp 4421 89
imp 745 4422
imp 474 4423
imp 1499 4424
spec 3606 1 3607
spec 3605 17 4426
spec 4425 17 4427
mp 1482 4428 3468
= 246 281
imp 4430 89
all 4431
imp 4432 89
= 775 3804
imp 4434 89
all 4435
imp 4436 89
+ 3809 127
= 17 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
imp 4445 89
imp 3802 4446
imp 4447 89
imp 4448 89
imp 261 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 359
imp 4433 4458
spec 1407 142 3468
spec 4459 17 4460
= 0 142
imp 4462 89
= 2 479
imp 4464 89
all 4465
imp 4466 89
spec 3650 142 3651
spec 112 142 3468
mp 4467 4468 4469
= 142 127
= 479 1
= 48 142
imp 4473 89
all 4474
imp 4475 89
spec 1315 127 3468
subst 483 142 0 3468 3468
mp 4476 4477 4478
refl 127
law 4480
subst 3079 127 0 4479 4481
subst 4472 0 127 4482 3468
mp 4471 3468 4483
intro 4484
subst 206 0 142 3468 3670
mp 1984 4485 4486
intro 4487
mp 4463 4470 4488
mp 1990 4461 4489
mp 3404 4490 3468
mp 604 4429 4491
spec 107 17 3468
mp 4418 4492 4493
mp 4385 4414 4494
= 4411 70
= 4376 1
imp 4497 4394
spec 125 4411 3468
spec 4498 70 4499
= 1 163
= 368 4162
spec 66 17 3468
spec 4502 1 4503
refl 70
law 4505
subst 4501 70 4411 4504 4506
mp 4496 4500 4507
mp 4381 4495 4508
mp 4312 4375 4509
mp 4280 4308 4510
* 833 281
= 184 4512
imp 4513 89
all 4514
imp 4515 89
* 1186 629
= 59 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 291
all 4522
imp 4523 311
imp 4523 89
imp 4525 325
imp 4526 89
imp 4524 4527
imp 4528 89
imp 280 4529
imp 4516 4530
all 4531
all 4532
* 629 142
s 4534
* 4535 5
s 4536
= 3377 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 479
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 89
imp 4533 4551
imp 4552 89
imp 4553 89
imp 261 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
+ 899 1
= 4563 3804
imp 4564 89
all 4565
imp 4566 89
+ 3809 281
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4567 4573
imp 4574 89
imp 4575 89
imp 3802 4576
imp 4577 89
imp 4578 89
imp 261 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
= 184 4517
imp 4588 89
all 4589
imp 4590 89
* 2724 800
= 59 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 291
all 4597
imp 4598 311
imp 4598 89
imp 4600 325
imp 4601 89
imp 4599 4602
imp 4603 89
imp 280 4604
imp 4591 4605
all 4606
all 4607
* 800 479
s 4609
* 4610 5
s 4611
= 775 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 127
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 89
imp 4608 4626
imp 4627 89
imp 4628 89
imp 261 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 4288
imp 3100 4638
imp 4587 4639
= 184 2724
imp 4641 89
all 4642
imp 4643 89
v n12
= 59 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 291
all 4650
imp 4651 311
imp 4651 89
imp 4653 325
imp 4654 89
imp 4652 4655
imp 4656 89
imp 280 4657
imp 4644 4658
all 4659
all 4660
+ 1132 1
s 833
* 4663 5
s 4664
= 4662 4665
imp 4666 89
all 4667
imp 4668 89
* 1 4665
+ 4670 629
= 17 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
imp 4669 4676
imp 4677 89
imp 4678 89
imp 4661 4679
imp 4680 89
imp 4681 89
imp 261 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
= 184 4592
imp 4691 89
all 4692
imp 4693 89
* 4645 833
= 59 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 291
all 4700
imp 4701 311
imp 4701 89
imp 4703 325
imp 4704 89
imp 4702 4705
imp 4706 89
imp 280 4707
imp 4694 4708
all 4709
all 4710
s 4512
* 4712 5
s 4713
= 775 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 127
= 17 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 89
imp 4711 4728
imp 4729 89
imp 4730 89
imp 261 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
* 479 17
+ 4740 1
= 4741 5
imp 4742 89
all 4743
imp 4744 89
imp 4739 4745
imp 3258 4746
imp 4690 4747
all 4748
= 184 4645
imp 4750 89
all 4751
imp 4752 89
v n13
= 59 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 291
all 4759
imp 4760 311
imp 4760 89
imp 4762 325
imp 4763 89
imp 4761 4764
imp 4765 89
imp 280 4766
imp 4753 4767
all 4768
all 4769
s 1186
* 4771 5
s 4772
= 3377 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 479
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4770 4787
imp 4788 89
imp 4789 89
imp 261 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
= 184 4695
imp 4799 89
all 4800
imp 4801 89
* 4754 1186
= 59 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 291
all 4808
imp 4809 311
imp 4809 89
imp 4811 325
imp 4812 89
imp 4810 4813
imp 4814 89
imp 280 4815
imp 4802 4816
all 4817
all 4818
s 4517
* 4820 5
s 4821
= 775 4822
imp 4823 89
all 4824
imp 4825 89
* 1 4822
+ 4827 127
= 17 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4826 4833
imp 4834 89
imp 4835 89
imp 4819 4836
imp 4837 89
imp 4838 89
imp 261 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 3444
imp 3741 4848
imp 4798 4849
all 4850
all 4851
= 184 4754
imp 4853 89
all 4854
imp 4855 89
v n14
= 59 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 291
all 4862
imp 4863 311
imp 4863 89
imp 4865 325
imp 4866 89
imp 4864 4867
imp 4868 89
imp 280 4869
imp 4856 4870
all 4871
all 4872
s 2724
* 4874 5
s 4875
= 3377 4876
imp 4877 89
all 4878
imp 4879 89
* 1 4876
+ 4881 479
= 17 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4880 4887
imp 4888 89
imp 4889 89
imp 4873 4890
imp 4891 89
imp 4892 89
imp 261 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
* 4754 800
= 184 4902
imp 4903 89
all 4904
imp 4905 89
* 4857 833
= 59 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 291
all 4912
imp 4913 311
imp 4913 89
imp 4915 325
imp 4916 89
imp 4914 4917
imp 4918 89
imp 280 4919
imp 4906 4920
all 4921
all 4922
* 2724 281
s 4924
* 4925 5
s 4926
= 775 4927
imp 4928 89
all 4929
imp 4930 89
* 1 4927
+ 4932 127
= 17 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4931 4938
imp 4939 89
imp 4940 89
imp 4923 4941
imp 4942 89
imp 4943 89
imp 261 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 3444
imp 3258 4953
imp 4901 4954
all 4955
all 4956
all 4957
spec 3451 142 3468
spec 4958 5 4959
spec 4852 17 4960
spec 4749 1 4961
spec 4640 17 4962
mp 3404 4963 3468
mp 1404 4964 3468
= 4563 3755
imp 4966 89
all 4967
imp 4968 89
+ 3760 281
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4969 4975
imp 4976 89
imp 4977 89
imp 3750 4978
imp 4979 89
imp 4980 89
imp 261 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
= 1 4740
refl 1777
law 4991
subst 4990 1777 127 3468 4992
subst 4989 127 1777 4993 3468
mp 4562 4965 4994
mp 4276 4511 4995
mp 4270 4271 4996
intro 4997
mp 4263 4266 4998
intro 4999
gen 5000
mp 3359 4262 5001
mp 1608 4155 5002
= 1779 142
refl 1
law 5005
subst 1170 1 51 3468 5006
spec 53 127 3468
subst 5004 51 1 5007 5008
subst 4147 368 127 5009 4172
subst 4227 368 17 3468 5010
mp 4226 3468 5011
intro 5012
mp 1483 5003 5013
subst 1170 1 1361 5014 5006
* 142 1361
= 5016 1
+ 127 127
= 1 3751
+ 51 51
* 5020 127
* 5020 142
= 5022 1
+ 3573 3573
+ 4317 4317
= 5025 1
+ 127 3573
+ 142 4317
= 5028 143
spec 56 127 3468
refl 5027
law 5031
subst 5029 3573 127 5030 5032
+ 1 4317
= 5025 5034
refl 5024
law 5036
subst 5035 3573 127 5030 5037
subst 5026 5027 5018 5033 5038
* 5020 1
+ 55 55
= 5040 5041
+ 51 5
* 5043 1
+ 55 59
= 5044 5045
all 5046
spec 80 51 3468
spec 5047 51 5048
spec 5042 127 5049
subst 5023 5024 5018 5039 5050
= 3751 4167
= 1 5020
= 5020 1
+ 51 0
s 5055
= 5056 208
add0 51
law 5058
refl 5056
law 5060
subst 5057 5055 51 5059 5061
addS 51 0
law 5063
subst 5054 5056 1361 5062 5064
refl 5020
law 5066
subst 5053 5020 1361 5065 5067
refl 3691
law 5069
subst 5052 1361 5020 5068 5070
subst 4146 5021 5018 5051 5071
subst 5019 3691 5018 5072 5070
* 127 5020
* 142 5020
= 5075 1
* 127 51
+ 5077 5077
* 142 51
+ 5079 5079
= 5080 1
+ 127 5077
+ 142 5079
= 5083 143
refl 5082
law 5085
subst 5084 5077 127 5008 5086
+ 1 5079
= 5080 5088
refl 5078
law 5090
subst 5089 5077 127 5008 5091
subst 5081 5082 5018 5087 5092
* 142 246
+ 5079 1779
= 5094 5095
* 479 8
+ 1859 1862
= 5097 5098
all 5099
spec 74 127 3468
spec 5100 51 5101
spec 5096 51 5102
subst 5076 5078 5018 5093 5103
= 5016 1779
* 127 1361
refl 5106
law 5107
subst 5105 1361 5020 5068 5108
subst 5017 5074 5018 5104 5109
subst 5017 5018 3691 5073 5110
subst 4148 1361 1 5015 5111
subst 4147 368 3691 5112 4172
subst 4146 368 17 3468 5113
mp 4145 3468 5114
intro 5115
gen 5116
mp 371 3468 5117
intro 5118
dne 5119
intro 5120
imp 3636 1821
imp 3404 5122
imp 4212 119
imp 3829 5124
all 5125
spec 5126 5 3468
spec 5123 1 5127
mp 3258 5128 3468
mp 3269 5129 3468
subst 1589 5 1 5130 3664
subst 3636 1 5 5131 3468
mp 3100 3468 5132
intro 5133
gen 5134
mp 3464 3470 5135
intro 5136
dne 5137
mp 1404 5121 5138
mp 4144 3468 5139
intro 5140
gen 5141
mp 3464 3470 5142
intro 5143
dne 5144
intro 5145
intro 5146
intro 5147
gen 5148
gen 5149
mp 3462 4143 5150
intro 5151
imp 494 3451
all 5153
all 5154
= 7 6
imp 5156 89
all 5157
imp 5158 89
= 7 183
imp 5160 89
all 5161
imp 5162 89
imp 5163 3451
spec 5154 208 3468
spec 5164 1 5165
spec 107 208 3468
mp 5159 5166 5167
gen 5168
intro 5169
all 5164
imp 5154 5171
all 5172
= 7 0
imp 5174 89
all 5175
imp 5176 89
imp 5177 3451
all 5178
ind 5154
spec 196 1 3468
imp 112 201
imp 265 5182
spec 3510 0 3512
spec 5183 1 5184
mp 5177 5185 3468
mp 112 5186 4158
mp 195 5181 5187
intro 5188
dne 5189
intro 5190
gen 5191
mp 5179 5180 5192
spec 2165 1 3468
mp 1483 5194 3468
= 3377 3804
imp 5196 89
all 5197
imp 5198 89
+ 3809 479
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 3802 5208
imp 5209 89
imp 5210 89
imp 261 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
= 184 2854
imp 5220 89
all 5221
imp 5222 89
* 2724 833
= 59 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 291
all 5229
imp 5230 311
imp 5230 89
imp 5232 325
imp 5233 89
imp 5231 5234
imp 5235 89
imp 280 5236
imp 5223 5237
all 5238
all 5239
s 2863
* 5241 5
s 5242
= 775 5243
imp 5244 89
all 5245
imp 5246 89
* 1 5243
+ 5248 127
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5247 5254
imp 5255 89
imp 5256 89
imp 5240 5257
imp 5258 89
imp 5259 89
imp 261 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 3444
imp 3258 5269
imp 5219 5270
all 5271
all 5272
all 5273
all 5274
= 3377 4665
imp 5276 89
all 5277
imp 5278 89
+ 4670 479
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 4661 5288
imp 5289 89
imp 5290 89
imp 261 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 4739 3444
imp 3258 5300
imp 5299 5301
all 5302
all 5303
all 5304
all 5305
imp 4457 89
all 5307
imp 793 4658
all 5309
all 5310
imp 5311 884
imp 5312 89
imp 5313 89
imp 261 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
spec 974 142 3468
spec 5325 142 5326
+ 1805 1
= 5328 17
imp 5329 89
all 5330
imp 5331 89
= 184 2725
imp 5333 89
all 5334
imp 5335 89
* 4645 2724
= 59 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 291
all 5342
imp 5343 311
imp 5343 89
imp 5345 325
imp 5346 89
imp 5344 5347
imp 5348 89
imp 280 5349
imp 5336 5350
all 5351
all 5352
s 3106
* 5354 5
s 5355
= 775 5356
imp 5357 89
all 5358
imp 5359 89
* 1 5356
+ 5361 127
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5360 5367
imp 5368 89
imp 5369 89
imp 5353 5370
imp 5371 89
imp 5372 89
imp 261 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
* 4754 4645
= 59 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 291
all 5389
imp 5390 311
imp 5390 89
imp 5392 325
imp 5393 89
imp 5391 5394
imp 5395 89
imp 280 5396
imp 793 5397
all 5398
all 5399
imp 5400 884
imp 5401 89
imp 5402 89
imp 261 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
* 479 142
spec 974 5415 3468
spec 5414 5415 5416
+ 5415 1
= 5418 127
imp 5419 89
all 5420
imp 5421 89
* 800 1
= 5423 629
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
= 800 208
imp 5429 89
all 5430
= 629 0
imp 5432 89
spec 213 629 3468
= 0 629
= 246 800
imp 5436 89
all 5437
imp 5438 89
spec 4178 629 4179
= 1478 800
imp 5441 89
all 5442
imp 5443 89
imp 1482 359
imp 1705 5445
spec 4185 1361 4186
spec 5446 629 5447
spec 117 51 3468
mp 1705 5448 5449
= 1 800
imp 1483 5451
imp 1043 5452
all 5453
imp 5454 89
imp 5444 5455
mp 5444 3468 3468
intro 5457
intro 5458
mp 5456 3468 5459
intro 5460
dne 5461
mp 5444 5450 5462
mp 5439 5440 5463
refl 629
law 5465
subst 5451 629 0 3468 5466
mp 5435 5464 5467
intro 5468
mp 5433 5434 5469
+ 3123 1
= 5471 142
imp 5472 89
all 5473
imp 5474 89
* 833 1
= 5476 3101
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
* 5 3042
+ 5482 1
= 5483 142
imp 5484 89
all 5485
imp 5486 89
= 5471 5482
imp 5488 89
all 5489
imp 5490 89
+ 3412 1
* 142 281
* 17 5493
= 5492 5494
imp 5495 89
all 5496
imp 5497 89
+ 5494 1
= 5499 5
imp 5500 89
all 5501
imp 5502 89
= 5492 5
imp 5504 89
all 5505
imp 5506 89
imp 5503 5507
imp 5498 5508
+ 3101 1
= 5510 17
imp 5511 89
all 5512
imp 5513 89
= 5510 5
imp 5515 89
all 5516
imp 5517 89
imp 123 5518
imp 5514 5519
all 5520
* 1 2475
spec 140 5415 3468
spec 5521 5522 5523
spec 5509 127 5524
= 5415 5522
= 3123 1
imp 5527 5507
spec 125 5415 3468
spec 5528 5522 5529
* 1 479
= 5531 5482
= 1 281
= 184 5384
imp 5534 89
all 5535
imp 5536 89
* 4857 4754
= 59 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 291
all 5543
imp 5544 311
imp 5544 89
imp 5546 325
imp 5547 89
imp 5545 5548
imp 5549 89
imp 280 5550
imp 5537 5551
all 5552
all 5553
+ 3043 1
s 2725
* 5556 5
s 5557
= 5555 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 3042
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5571 89
imp 5554 5572
imp 5573 89
imp 5574 89
imp 261 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
+ 2781 1
= 5584 5558
imp 5585 89
all 5586
imp 5587 89
+ 5563 800
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 5554 5597
imp 5598 89
imp 5599 89
imp 261 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
= 184 5538
imp 5609 89
all 5610
imp 5611 89
v n15
* 5613 4857
= 59 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 291
all 5619
imp 5620 311
imp 5620 89
imp 5622 325
imp 5623 89
imp 5621 5624
imp 5625 89
imp 280 5626
imp 5612 5627
all 5628
all 5629
+ 4663 1
s 5337
* 5632 5
s 5633
= 5631 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 833
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
imp 5647 89
imp 5630 5648
imp 5649 89
imp 5650 89
imp 261 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
= 775 5634
imp 5660 89
all 5661
imp 5662 89
+ 5639 127
= 17 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 89
imp 5630 5672
imp 5673 89
imp 5674 89
imp 261 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 281 1
imp 5683 5684
imp 5659 5685
= 184 5614
imp 5687 89
all 5688
imp 5689 89
v n16
* 5691 5613
= 59 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 291
all 5697
imp 5698 311
imp 5698 89
imp 5700 325
imp 5701 89
imp 5699 5702
imp 5703 89
imp 280 5704
imp 5690 5705
all 5706
all 5707
s 5384
* 5709 5
s 5710
= 672 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 142
= 17 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 89
imp 5708 5725
imp 5726 89
imp 5727 89
imp 261 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
= 775 5711
imp 5737 89
all 5738
imp 5739 89
+ 5716 127
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5740 5746
imp 5747 89
imp 5748 89
imp 5708 5749
imp 5750 89
imp 5751 89
imp 261 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 119
imp 5736 5761
all 5762
v n17
* 5764 5691
= 59 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 291
all 5770
imp 5771 311
imp 5771 89
imp 5773 325
imp 5774 89
imp 5772 5775
imp 5776 89
imp 280 5777
imp 1039 5778
all 5779
all 5780
imp 5781 1114
imp 5782 89
imp 5783 89
imp 261 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5781 1071
imp 5793 89
imp 5794 89
imp 261 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 119
imp 5792 5804
all 5805
all 5806
spec 1130 3101 3468
spec 5807 3101 5808
spec 5763 479 5809
spec 5686 4411 5810
mp 5608 5811 3468
= 208 800
= 5476 800
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
= 1478 833
imp 5819 89
all 5820
imp 5821 89
= 1 833
imp 1483 5823
imp 1190 5824
all 5825
imp 5826 89
imp 5822 5827
imp 5828 89
= 1478 1186
imp 5830 89
all 5831
imp 5832 89
= 1 1186
imp 1483 5834
imp 3790 5835
all 5836
imp 5837 89
imp 5833 5838
imp 5839 89
* 1186 1
= 5841 833
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
= 4563 4876
imp 5847 89
all 5848
imp 5849 89
+ 4881 281
= 17 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 89
imp 4873 5859
imp 5860 89
imp 5861 89
imp 261 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
= 208 833
+ 4055 1
= 5872 5634
imp 5873 89
all 5874
imp 5875 89
+ 5639 4054
= 17 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 89
imp 5630 5885
imp 5886 89
imp 5887 89
imp 261 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5871 5896
imp 5870 5897
imp 5846 5898
imp 5840 5899
= 1478 2724
imp 5901 89
all 5902
imp 5903 89
= 1 2724
imp 1483 5905
imp 4649 5906
all 5907
imp 5908 89
imp 5904 5909
imp 5910 89
* 2724 1
= 5912 1186
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
= 184 4857
imp 5918 89
all 5919
imp 5920 89
= 59 5613
imp 5922 89
all 5923
imp 5924 89
imp 5925 291
all 5926
imp 5927 311
imp 5927 89
imp 5929 325
imp 5930 89
imp 5928 5931
imp 5932 89
imp 280 5933
imp 5921 5934
all 5935
all 5936
s 4645
* 5938 5
s 5939
= 672 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 142
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5937 5954
imp 5955 89
imp 5956 89
imp 261 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 208 1186
= 3041 5711
imp 5967 89
all 5968
imp 5969 89
+ 5716 3039
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5978 89
imp 5708 5979
imp 5980 89
imp 5981 89
imp 261 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5966 5990
imp 5965 5991
imp 5917 5992
imp 5911 5993
all 5994
= 1478 4645
imp 5996 89
all 5997
imp 5998 89
= 1 4645
imp 1483 6000
imp 4758 6001
all 6002
imp 6003 89
imp 5999 6004
imp 6005 89
* 4645 1
= 6007 127
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
= 208 2724
* 5691 629
= 184 6014
imp 6015 89
all 6016
imp 6017 89
* 5764 800
= 59 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 291
all 6024
imp 6025 311
imp 6025 89
imp 6027 325
imp 6028 89
imp 6026 6029
imp 6030 89
imp 280 6031
imp 6018 6032
all 6033
all 6034
* 4857 479
s 6036
* 6037 5
s 6038
= 3041 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 3039
= 17 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
imp 6052 89
imp 6035 6053
imp 6054 89
imp 6055 89
imp 261 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6013 6064
imp 3100 6065
imp 6012 6066
imp 6006 6067
all 6068
all 6069
spec 3192 800 3468
spec 6070 629 6071
spec 5995 17 6072
spec 5900 1 6073
mp 5829 6074 3468
mp 5818 6075 3468
mp 4798 6076 3468
refl 800
law 6078
subst 5823 800 208 3468 6079
mp 5813 6077 6080
mp 5583 5812 6081
refl 479
law 6083
subst 5533 479 4411 6082 6084
* 4376 1
* 5 368
= 6086 6087
spec 86 1 3468
spec 85 17 6089
spec 6088 142 6090
subst 5532 4411 479 6085 6091
mp 5526 5530 6092
mp 5491 5525 6093
* 5 17
+ 6095 1
= 6096 142
imp 6097 89
all 6098
imp 6099 89
= 5483 6095
imp 6101 89
all 6102
imp 6103 89
= 5499 2480
imp 6105 89
all 6106
imp 6107 89
+ 2480 1
= 6109 5
imp 6110 89
all 6111
imp 6112 89
imp 6113 5503
imp 6108 6114
* 127 3031
+ 6116 1
= 6117 17
imp 6118 89
all 6119
imp 6120 89
= 6117 5
imp 6122 89
all 6123
imp 6124 89
imp 123 6125
imp 6121 6126
all 6127
spec 140 5522 3468
spec 6128 64 6129
spec 6115 127 6130
+ 3042 1
= 6132 17
imp 6133 89
all 6134
imp 6135 89
= 25 17
imp 6137 89
all 6138
imp 6139 89
+ 5493 1
= 6141 5
imp 6142 89
all 6143
imp 6144 89
= 5499 69
imp 6146 89
all 6147
imp 6148 89
imp 6145 6149
imp 6140 6150
= 1636 163
imp 6152 89
all 6153
imp 6154 89
imp 123 6155
imp 4418 6156
all 6157
spec 172 1 3468
spec 171 1 6159
spec 6158 2475 6160
spec 6151 5 6161
mp 107 6162 3678
= 184 5337
imp 6164 89
all 6165
imp 6166 89
imp 6167 5397
all 6168
all 6169
s 2569
* 6171 5
s 6172
= 672 6173
imp 6174 89
all 6175
imp 6176 89
* 1 6173
+ 6178 142
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6177 6184
imp 6185 89
imp 6186 89
imp 6170 6187
imp 6188 89
imp 6189 89
imp 261 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
= 5584 4773
imp 6199 89
all 6200
imp 6201 89
+ 4778 800
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6202 6208
imp 6209 89
imp 6210 89
imp 4770 6211
imp 6212 89
imp 6213 89
imp 261 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
= 775 5558
imp 6223 89
all 6224
imp 6225 89
+ 5563 127
= 17 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
imp 6234 89
imp 5554 6235
imp 6236 89
imp 6237 89
imp 261 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 6145
imp 6222 6247
imp 5870 6248
= 4662 5940
imp 6250 89
all 6251
imp 6252 89
+ 5945 629
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6253 6259
imp 6260 89
imp 6261 89
imp 5937 6262
imp 6263 89
imp 6264 89
imp 261 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
= 672 4876
imp 6274 89
all 6275
imp 6276 89
+ 4881 142
= 17 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 89
imp 4873 6286
imp 6287 89
imp 6288 89
imp 261 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 5683 4745
imp 6297 6298
imp 6273 6299
all 6300
= 184 5613
imp 6302 89
all 6303
imp 6304 89
= 59 5691
imp 6306 89
all 6307
imp 6308 89
imp 6309 291
all 6310
imp 6311 311
imp 6311 89
imp 6313 325
imp 6314 89
imp 6312 6315
imp 6316 89
imp 280 6317
imp 6305 6318
all 6319
all 6320
s 4754
* 6322 5
s 6323
= 3377 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 479
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 6337 89
imp 6321 6338
imp 6339 89
imp 6340 89
imp 261 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 5760 3444
imp 5965 6350
imp 6349 6351
all 6352
all 6353
= 184 5691
imp 6355 89
all 6356
imp 6357 89
= 59 5764
imp 6359 89
all 6360
imp 6361 89
imp 6362 291
all 6363
imp 6364 311
imp 6364 89
imp 6366 325
imp 6367 89
imp 6365 6368
imp 6369 89
imp 280 6370
imp 6358 6371
all 6372
all 6373
s 4857
* 6375 5
s 6376
= 3377 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 479
= 17 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
imp 6390 89
imp 6374 6391
imp 6392 89
imp 6393 89
imp 261 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
* 5691 800
= 184 6403
imp 6404 89
all 6405
imp 6406 89
* 5764 833
= 59 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 291
all 6413
imp 6414 311
imp 6414 89
imp 6416 325
imp 6417 89
imp 6415 6418
imp 6419 89
imp 280 6420
imp 6407 6421
all 6422
all 6423
* 4857 281
s 6425
* 6426 5
s 6427
= 775 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 127
= 17 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
imp 6441 89
imp 6424 6442
imp 6443 89
imp 6444 89
imp 261 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 3444
imp 3258 6454
imp 6402 6455
all 6456
all 6457
all 6458
spec 6459 281 3468
spec 6354 17 6460
spec 6301 142 6461
spec 6249 5 6462
mp 4798 6463 3468
mp 4690 6464 3468
mp 6198 6465 3468
mp 6136 6163 6466
mp 6104 6131 6467
= 64 127
= 6095 1
imp 6470 6113
spec 125 64 3468
spec 6471 127 6472
* 4754 5337
= 184 6474
imp 6475 89
all 6476
imp 6477 89
* 4857 5384
= 59 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 291
all 6484
imp 6485 311
imp 6485 89
imp 6487 325
imp 6488 89
imp 6486 6489
imp 6490 89
imp 280 6491
imp 6478 6492
all 6493
all 6494
* 2724 2569
s 6496
* 6497 5
s 6498
= 4563 6499
imp 6500 89
all 6501
imp 6502 89
* 1 6499
+ 6504 281
= 17 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6503 6510
imp 6511 89
imp 6512 89
imp 6495 6513
imp 6514 89
imp 6515 89
imp 261 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
= 3041 6499
imp 6525 89
all 6526
imp 6527 89
+ 6504 3039
= 17 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6528 6534
imp 6535 89
imp 6536 89
imp 6495 6537
imp 6538 89
imp 6539 89
imp 261 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
= 184 6479
imp 6549 89
all 6550
imp 6551 89
* 5613 5538
= 59 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 291
all 6558
imp 6559 311
imp 6559 89
imp 6561 325
imp 6562 89
imp 6560 6563
imp 6564 89
imp 280 6565
imp 6552 6566
all 6567
all 6568
* 142 479
s 6570
+ 6571 1
* 4645 2725
s 6573
* 6574 5
s 6575
= 6572 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 6570
= 17 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
imp 6589 89
imp 6569 6590
imp 6591 89
imp 6592 89
imp 261 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
= 775 6576
imp 6602 89
all 6603
imp 6604 89
+ 6581 127
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
imp 6569 6614
imp 6615 89
imp 6616 89
imp 261 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 6470
imp 6601 6626
= 184 6553
imp 6628 89
all 6629
imp 6630 89
* 5691 5614
= 59 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 291
all 6637
imp 6638 311
imp 6638 89
imp 6640 325
imp 6641 89
imp 6639 6642
imp 6643 89
imp 280 6644
imp 6631 6645
all 6646
all 6647
s 6474
* 6649 5
s 6650
= 672 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 142
= 17 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
imp 6664 89
imp 6648 6665
imp 6666 89
imp 6667 89
imp 261 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
= 775 6651
imp 6677 89
all 6678
imp 6679 89
+ 6656 127
= 17 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6680 6686
imp 6687 89
imp 6688 89
imp 6648 6689
imp 6690 89
imp 6691 89
imp 261 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 119
imp 6676 6701
all 6702
* 5764 5692
= 59 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 291
all 6709
imp 6710 311
imp 6710 89
imp 6712 325
imp 6713 89
imp 6711 6714
imp 6715 89
imp 280 6716
imp 1039 6717
all 6718
all 6719
imp 6720 1114
imp 6721 89
imp 6722 89
imp 261 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6720 1071
imp 6732 89
imp 6733 89
imp 261 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 119
imp 6731 6743
all 6744
all 6745
* 800 3412
spec 1130 6747 3468
spec 6746 6747 6748
spec 6703 64 6749
spec 6627 127 6750
= 5841 3106
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
= 3377 5558
imp 6757 89
all 6758
imp 6759 89
+ 5563 479
= 17 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6760 6766
imp 6767 89
imp 6768 89
imp 5554 6769
imp 6770 89
imp 6771 89
imp 261 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
= 5555 6576
imp 6781 89
all 6782
imp 6783 89
+ 6581 3042
= 17 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6784 6790
imp 6791 89
imp 6792 89
imp 6569 6793
imp 6794 89
imp 6795 89
imp 261 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 5871 6804
imp 6780 6805
imp 6756 6806
imp 5840 6807
= 5912 2569
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
= 672 5634
imp 6814 89
all 6815
imp 6816 89
+ 5639 142
= 17 6818
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6817 6823
imp 6824 89
imp 6825 89
imp 5630 6826
imp 6827 89
imp 6828 89
imp 261 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
= 3041 6651
imp 6838 89
all 6839
imp 6840 89
+ 6656 3039
= 17 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6841 6847
imp 6848 89
imp 6849 89
imp 6648 6850
imp 6851 89
imp 6852 89
imp 261 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 5966 6861
imp 6837 6862
imp 6813 6863
imp 5911 6864
all 6865
spec 6070 3412 6071
spec 6866 5 6867
spec 6808 1 6868
mp 5829 6869 3468
mp 5481 6870 3468
mp 6198 6871 3468
mp 5813 6872 6080
mp 6548 6751 6873
= 4662 3755
imp 6875 89
all 6876
imp 6877 89
+ 3760 629
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 3750 6887
imp 6888 89
imp 6889 89
imp 261 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
* 3101 281
* 3106 629
= 6900 1
* 629 800
* 281 6902
* 833 3101
= 1 6904
= 6904 1
* 281 629
* 800 6907
* 833 6902
= 6909 1
* 281 3101
* 629 3106
* 629 1
= 6912 6913
* 1 833
= 5476 6915
spec 66 800 3468
spec 6916 629 6917
refl 6911
law 6919
subst 6914 3101 6902 6918 6920
* 281 800
* 6922 629
* 629 833
* 6924 1
* 629 5476
= 6925 6926
* 800 5
* 6928 1
* 800 59
= 6929 6930
all 6931
spec 86 281 3468
spec 6932 800 6933
spec 6927 629 6934
* 2863 629
* 2564 800
* 1 800
= 6937 6938
spec 6916 281 6917
refl 6936
law 6941
subst 6939 2863 6922 6940 6942
= 1 6937
* 2564 1
* 833 6913
= 6945 6946
* 1186 5
* 6948 1
* 1186 59
= 6949 6950
all 6951
spec 86 800 3468
spec 6952 281 6953
spec 6947 629 6954
subst 6944 6936 6908 6955 6942
subst 6910 6936 6923 6943 6956
subst 6910 6923 6911 6935 6957
subst 6910 6911 6903 6921 6958
= 6904 5476
= 5423 6938
spec 66 629 3468
spec 6961 281 6962
refl 6747
law 6964
subst 6960 3412 6907 6963 6965
subst 6906 6908 6903 6959 6966
subst 6905 6747 6903 6967 6965
* 6902 281
* 800 833
* 6970 629
= 6971 1
* 629 6922
* 800 6924
= 6974 1
* 6907 800
* 6902 1
* 629 5423
= 6977 6978
spec 6932 629 6933
spec 6979 800 6980
* 3412 800
* 3101 833
= 6983 6915
refl 6982
law 6985
subst 6984 3412 6907 6963 6986
= 1 6983
* 3101 1
* 800 6913
= 6989 6990
* 833 5
* 6992 1
* 833 59
= 6993 6994
all 6995
spec 86 629 3468
spec 6996 281 6997
spec 6991 800 6998
subst 6988 6982 6973 6999 6986
subst 6975 6982 6976 6987 7000
subst 6975 6976 6903 6981 7001
* 629 2863
* 800 2564
= 7004 5423
refl 7003
law 7006
subst 7005 2863 6922 6940 7007
* 6970 1
* 800 5476
= 7009 7010
spec 6996 800 6997
spec 7011 281 7012
subst 6972 7003 6973 7008 7013
subst 6972 6973 6903 7002 7014
* 1 629
= 6900 7016
refl 6899
law 7018
subst 7017 3101 6902 6918 7019
subst 6901 6969 6903 7015 7020
subst 6901 6903 6747 6968 7021
subst 6898 6899 6747 7022 3468
mp 6524 6874 7023
mp 6469 6473 7024
mp 6100 6468 7025
mp 5487 6094 7026
mp 5475 3468 7027
intro 7028
* 833 17
+ 7030 1
= 7031 142
imp 7032 89
all 7033
imp 7034 89
= 5483 7030
imp 7036 89
all 7037
imp 7038 89
* 1186 127
= 5499 7040
imp 7041 89
all 7042
imp 7043 89
+ 7040 1
= 7045 5
imp 7046 89
all 7047
imp 7048 89
imp 7049 5503
imp 7044 7050
spec 6128 6928 6129
spec 7051 127 7052
= 8 833
imp 7054 89
all 7055
imp 7056 89
= 25 1186
imp 7058 89
all 7059
imp 7060 89
= 5499 6948
imp 7062 89
all 7063
imp 7064 89
imp 6145 7065
imp 7061 7066
= 128 2724
imp 7068 89
all 7069
imp 7070 89
* 2724 5
= 1636 7072
imp 7073 89
all 7074
imp 7075 89
imp 123 7076
imp 7071 7077
all 7078
spec 171 800 6159
spec 7079 2475 7080
spec 7067 5 7081
= 7 833
imp 7083 89
all 7084
imp 7085 89
= 25 183
imp 7087 89
all 7088
imp 7089 89
imp 201 123
imp 7090 7091
spec 140 1 3468
spec 139 208 7093
spec 7092 800 7094
spec 117 1 3468
mp 117 7095 7096
spec 3517 800 3518
mp 5813 7098 6080
mp 7086 7097 7099
mp 7057 7082 7100
mp 6136 7101 6466
mp 7039 7053 7102
= 6928 127
= 7030 1
imp 7105 7049
spec 125 6928 3468
spec 7106 127 7107
* 2724 142
s 7109
+ 7110 1
= 7111 6499
imp 7112 89
all 7113
imp 7114 89
+ 6504 7109
= 17 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
imp 7123 89
imp 6495 7124
imp 7125 89
imp 7126 89
imp 261 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
* 4645 479
s 7136
+ 7137 1
= 7138 6576
imp 7139 89
all 7140
imp 7141 89
+ 6581 7136
= 17 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7142 7148
imp 7149 89
imp 7150 89
imp 6569 7151
imp 7152 89
imp 7153 89
imp 261 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 6625 7105
imp 7162 7163
spec 6703 6928 6749
spec 7164 127 7165
imp 6478 5397
all 7167
all 7168
imp 7169 7124
imp 7170 89
imp 7171 89
imp 261 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 6552 5551
all 7181
all 7182
imp 7183 6614
imp 7184 89
imp 7185 89
imp 261 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 6625
imp 793 5627
all 7196
all 7197
imp 7198 884
imp 7199 89
imp 7200 89
imp 261 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 793 6645
all 7210
all 7211
imp 7212 884
imp 7213 89
imp 7214 89
imp 261 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7209 7223
all 7224
= 5841 5
imp 7226 89
all 7227
imp 7228 89
imp 793 6032
all 7230
all 7231
imp 7232 884
imp 7233 89
imp 7234 89
imp 261 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 895 7243
all 7244
all 7245
imp 7229 7246
spec 3212 800 3468
spec 7247 3412 7248
mp 5480 7249 3468
spec 7225 6747 7250
spec 7195 6928 7251
* 479 5384
= 184 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 5551
all 7258
all 7259
* 127 2725
s 7261
* 7262 5
s 7263
= 5555 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 3042
= 17 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
imp 7277 89
imp 7260 7278
imp 7279 89
imp 7280 89
imp 261 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
* 479 5538
= 184 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 5627
all 7295
all 7296
* 127 5337
s 7298
* 7299 5
s 7300
= 3041 7301
imp 7302 89
all 7303
imp 7304 89
* 1 7301
+ 7306 3039
= 17 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7305 7312
imp 7313 89
imp 7314 89
imp 7297 7315
imp 7316 89
imp 7317 89
imp 261 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
all 7326
imp 6246 7327
spec 3073 3412 3468
spec 7328 5 7329
mp 6198 7330 3468
spec 7289 800 7331
mp 7180 7252 7332
mp 7135 7166 7333
mp 6524 7334 7023
mp 7104 7108 7335
mp 7035 7103 7336
mp 5487 6094 7337
mp 5475 3468 7338
intro 7339
mp 5481 7029 7340
intro 7341
dne 7342
mp 5475 3468 7343
intro 7344
gen 7345
mp 5431 5470 7346
intro 7347
dne 7348
mp 5422 3468 7349
intro 7350
* 800 2475
+ 7352 1
= 7353 127
imp 7354 89
all 7355
imp 7356 89
= 5418 7352
imp 7358 89
all 7359
imp 7360 89
* 833 3042
= 5471 7362
imp 7363 89
all 7364
imp 7365 89
+ 7362 1
= 7367 5
imp 7368 89
all 7369
imp 7370 89
= 5471 5
imp 7372 89
all 7373
imp 7374 89
imp 7371 7375
imp 7366 7376
= 5492 17
imp 7378 89
all 7379
imp 7380 89
imp 123 5507
imp 7381 7382
all 7383
* 629 4376
spec 140 1805 3468
spec 7384 7385 7386
spec 7377 17 7387
= 1805 7385
= 5415 1
imp 7390 7375
spec 125 1805 3468
spec 7391 7385 7392
= 4167 7352
* 629 5
= 1 479
* 1186 142
s 7397
+ 7398 1
= 7399 6173
imp 7400 89
all 7401
imp 7402 89
+ 6178 7397
= 17 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7403 7409
imp 7410 89
imp 7411 89
imp 6170 7412
imp 7413 89
imp 7414 89
imp 261 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
= 4662 6173
imp 7424 89
all 7425
imp 7426 89
+ 6178 629
= 17 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7427 7433
imp 7434 89
imp 7435 89
imp 6170 7436
imp 7437 89
imp 7438 89
imp 261 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 6246 4472
imp 5608 7448
imp 5683 119
imp 6837 7450
all 7451
imp 1039 5705
all 7453
all 7454
imp 7455 1114
imp 7456 89
imp 7457 89
imp 261 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7455 1071
imp 7467 89
imp 7468 89
imp 261 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 119
imp 7466 7478
all 7479
all 7480
spec 1130 3412 3468
spec 7481 3412 7482
spec 7452 142 7483
spec 7449 7395 7484
mp 7447 7485 3468
imp 6167 4658
all 7487
all 7488
imp 7489 7412
imp 7490 89
imp 7491 89
imp 261 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 5537 4767
all 7501
all 7502
imp 7503 6235
imp 7504 89
imp 7505 89
imp 261 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 6246
imp 793 4870
all 7516
all 7517
imp 7518 884
imp 7519 89
imp 7520 89
imp 261 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 7209
all 7530
= 5476 5
imp 7532 89
all 7533
imp 7534 89
= 59 6403
imp 7536 89
all 7537
imp 7538 89
imp 7539 291
all 7540
imp 7541 311
imp 7541 89
imp 7543 325
imp 7544 89
imp 7542 7545
imp 7546 89
imp 280 7547
imp 793 7548
all 7549
all 7550
imp 7551 884
imp 7552 89
imp 7553 89
imp 261 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 895 7562
all 7563
all 7564
imp 7535 7565
spec 3212 629 3468
spec 7566 281 7567
mp 5427 7568 3468
spec 7531 3412 7569
spec 7515 7395 7570
* 479 4645
= 184 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 4767
all 7577
all 7578
* 127 1186
s 7580
* 7581 5
s 7582
= 5555 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 3042
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
imp 7596 89
imp 7579 7597
imp 7598 89
imp 7599 89
imp 261 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
= 672 4665
imp 7609 89
all 7610
imp 7611 89
+ 4670 142
= 17 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
imp 7620 89
imp 4661 7621
imp 7622 89
imp 7623 89
imp 261 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
= 775 4773
imp 7633 89
all 7634
imp 7635 89
+ 4778 127
= 17 7637
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 7636 7642
imp 7643 89
imp 7644 89
imp 4770 7645
imp 7646 89
imp 7647 89
imp 261 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
* 479 4754
= 184 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 4870
all 7662
all 7663
* 127 2724
s 7665
* 7666 5
s 7667
= 3041 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 3039
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
imp 7681 89
imp 7664 7682
imp 7683 89
imp 7684 89
imp 261 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
all 7693
imp 7656 7694
spec 3073 281 3468
spec 7695 5 7696
mp 7632 7697 3468
spec 7608 629 7698
mp 7500 7571 7699
mp 7423 7486 7700
refl 142
law 7702
subst 7396 142 7395 7701 7703
* 800 17
* 7705 142
= 7706 1
* 5 4091
= 1 7352
= 7352 1
* 629 127
* 5 7711
* 800 142
* 17 7713
= 7714 70
spec 6961 127 6962
refl 7712
law 7717
subst 7715 7711 4091 7716 7718
* 5 629
* 7720 127
* 17 800
* 7722 1
* 17 5423
= 7723 7724
* 163 1
* 127 59
= 7726 7727
all 7728
spec 86 5 3468
spec 7729 629 7730
spec 7725 127 7731
* 7395 127
= 7706 4167
spec 6961 5 6962
refl 7733
law 7736
subst 7734 7395 7720 7735 7737
= 1 7706
* 7705 1
* 800 70
= 7740 7741
spec 6996 5 6997
spec 7742 127 7743
subst 7739 7733 7385 7744 7737
subst 7710 7733 7721 7738 7745
subst 7710 7721 7712 7732 7746
subst 7710 7712 7708 7719 7747
refl 7385
law 7749
subst 7709 7385 7708 7748 7750
* 7722 142
= 7752 1
subst 7753 7712 7708 7719 7732
subst 7707 7721 7708 7754 7738
subst 7707 7708 7385 7751 7755
subst 7394 7395 142 7704 7756
mp 7389 7393 7757
mp 7361 7388 7758
+ 6928 1
= 7760 127
imp 7761 89
all 7762
imp 7763 89
= 7353 6928
imp 7765 89
all 7766
imp 7767 89
= 7367 7030
imp 7769 89
all 7770
imp 7771 89
= 7031 5
imp 7773 89
all 7774
imp 7775 89
imp 7776 7371
imp 7772 7777
* 1186 5493
+ 7779 1
= 7780 17
imp 7781 89
all 7782
imp 7783 89
= 7780 5
imp 7785 89
all 7786
imp 7787 89
imp 123 7788
imp 7784 7789
all 7790
spec 140 7385 3468
spec 7791 6913 7792
spec 7778 17 7793
+ 800 1
= 7795 800
imp 7796 89
all 7797
imp 7798 89
+ 833 1
= 7800 833
imp 7801 89
all 7802
imp 7803 89
= 6132 5
imp 7805 89
all 7806
imp 7807 89
= 7367 6992
imp 7809 89
all 7810
imp 7811 89
imp 7808 7812
imp 7804 7813
+ 1186 1
= 7815 1186
imp 7816 89
all 7817
imp 7818 89
* 1186 17
+ 7820 1
= 7821 6948
imp 7822 89
all 7823
imp 7824 89
imp 123 7825
imp 7819 7826
all 7827
+ 2724 1
= 7829 127
imp 7830 89
all 7831
imp 7832 89
* 2724 17
+ 7834 1
= 7835 163
imp 7836 89
all 7837
imp 7838 89
imp 123 7839
imp 7833 7840
all 7841
all 7842
spec 172 629 3468
spec 7843 629 7844
spec 7828 4376 7845
spec 7814 1 7846
spec 107 629 3468
mp 7799 7847 7848
= 775 6173
imp 7850 89
all 7851
imp 7852 89
+ 6178 127
= 17 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 89
imp 6170 7862
imp 7863 89
imp 7864 89
imp 261 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 7808
imp 4690 7874
imp 4798 7875
= 672 4773
imp 7877 89
all 7878
imp 7879 89
+ 4778 142
= 17 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7880 7886
imp 7887 89
imp 7888 89
imp 4770 7889
imp 7890 89
imp 7891 89
imp 261 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 6246 4288
imp 7900 7901
imp 5870 7902
all 7903
= 3377 5940
imp 7905 89
all 7906
imp 7907 89
+ 5945 479
= 17 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7908 7914
imp 7915 89
imp 7916 89
imp 5937 7917
imp 7918 89
imp 7919 89
imp 261 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 5683 3444
imp 6297 7929
imp 7928 7930
all 7931
all 7932
* 5613 800
= 184 7934
imp 7935 89
all 7936
imp 7937 89
* 5691 833
= 59 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 291
all 7944
imp 7945 311
imp 7945 89
imp 7947 325
imp 7948 89
imp 7946 7949
imp 7950 89
imp 280 7951
imp 7938 7952
all 7953
all 7954
* 4754 281
s 7956
* 7957 5
s 7958
= 775 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 127
= 17 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
imp 7972 89
imp 7955 7973
imp 7974 89
imp 7975 89
imp 261 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 3444
imp 3258 7985
imp 6349 7986
all 7987
all 7988
all 7989
spec 7990 479 3468
spec 7933 5 7991
spec 7904 127 7992
spec 7876 1 7993
mp 7632 7994 3468
mp 4587 7995 3468
mp 5381 7996 3468
mp 4394 7849 7997
mp 7768 7794 7998
= 6913 17
= 6928 1
imp 8001 7776
spec 125 6913 3468
spec 8002 17 8003
= 184 6573
imp 8005 89
all 8006
imp 8007 89
= 59 6474
imp 8009 89
all 8010
imp 8011 89
imp 8012 291
all 8013
imp 8014 311
imp 8014 89
imp 8016 325
imp 8017 89
imp 8015 8018
imp 8019 89
imp 280 8020
imp 8008 8021
all 8022
all 8023
* 1186 3106
s 8025
* 8026 5
s 8027
= 3377 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 479
= 17 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 89
imp 8024 8042
imp 8043 89
imp 8044 89
imp 261 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
s 7040
+ 8054 1
= 8055 8028
imp 8056 89
all 8057
imp 8058 89
+ 8033 7040
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
imp 8067 89
imp 8024 8068
imp 8069 89
imp 8070 89
imp 261 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
= 775 6499
imp 8080 89
all 8081
imp 8082 89
+ 6504 127
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 6495 8092
imp 8093 89
imp 8094 89
imp 261 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 8001
imp 7135 8104
= 672 6576
imp 8106 89
all 8107
imp 8108 89
+ 6581 142
= 17 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8109 8115
imp 8116 89
imp 8117 89
imp 6569 8118
imp 8119 89
imp 8120 89
imp 261 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 6625 119
imp 8129 8130
all 8131
imp 1039 6645
all 8133
all 8134
imp 8135 1114
imp 8136 89
imp 8137 89
imp 261 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8135 1071
imp 8147 89
imp 8148 89
imp 261 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 119
imp 8146 8158
all 8159
all 8160
* 629 3123
spec 1130 8162 3468
spec 8161 8162 8163
spec 8132 6913 8164
spec 8105 17 8165
imp 8008 5350
all 8167
all 8168
imp 8169 8068
imp 8170 89
imp 8171 89
imp 261 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 7169 8092
imp 8181 89
imp 8182 89
imp 261 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 8103
imp 793 5551
all 8193
all 8194
imp 8195 884
imp 8196 89
imp 8197 89
imp 261 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 793 6566
all 8207
all 8208
imp 8209 884
imp 8210 89
imp 8211 89
imp 261 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8206 8220
all 8221
= 5423 3412
imp 8223 89
all 8224
imp 8225 89
spec 7566 3123 7567
= 5476 6928
imp 8228 89
all 8229
imp 8230 89
imp 5817 8231
= 5841 17
imp 8233 89
all 8234
imp 8235 89
= 5841 69
imp 8237 89
all 8238
imp 8239 89
imp 8236 8240
all 8241
spec 379 629 3468
spec 8242 281 8243
spec 8232 479 8244
mp 5427 8245 3468
mp 8226 8227 8246
spec 8222 8162 8247
spec 8192 6913 8248
* 479 5337
= 184 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 5397
all 8255
all 8256
* 127 2569
s 8258
* 8259 5
s 8260
= 3041 8261
imp 8262 89
all 8263
imp 8264 89
* 1 8261
+ 8266 3039
= 17 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8265 8272
imp 8273 89
imp 8274 89
imp 8257 8275
imp 8276 89
imp 8277 89
imp 261 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
= 3041 7264
imp 8287 89
all 8288
imp 8289 89
+ 7269 3039
= 17 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
imp 8298 89
imp 7260 8299
imp 8300 89
imp 8301 89
imp 261 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
all 8310
imp 7873 8311
spec 3073 3123 3468
spec 8312 1 8313
mp 5381 8314 3468
spec 8286 629 8315
mp 8180 8249 8316
mp 8079 8166 8317
* 3412 479
= 6899 1
* 479 6907
= 1 6747
= 6747 1
* 479 281
* 629 8324
= 6908 1
* 479 3412
= 6911 2018
refl 8327
law 8329
subst 8328 3412 6907 6963 8330
* 3031 281
* 6922 1
* 281 5423
= 8333 8334
* 7395 1
* 629 59
= 8336 8337
all 8338
spec 86 479 3468
spec 8339 629 8340
spec 8335 281 8341
* 2586 281
= 6936 7016
spec 6961 479 6962
refl 8343
law 8346
subst 8344 2586 3031 8345 8347
= 1 6936
* 2863 1
* 800 2018
= 8350 8351
spec 6996 479 6997
spec 8352 281 8353
subst 8349 8343 8325 8354 8347
subst 8326 8343 8332 8348 8355
subst 8326 8332 8327 8342 8356
subst 8326 8327 8321 8331 8357
= 6747 5423
= 6913 7016
spec 66 281 3468
spec 8360 479 8361
refl 8162
law 8363
subst 8359 3123 8324 8362 8364
subst 8323 8325 8321 8358 8365
subst 8322 8162 8321 8366 8364
* 6907 479
= 6969 1
* 281 3031
= 6973 1
* 8324 629
* 6907 1
* 281 6913
= 8373 8374
spec 8339 281 8340
spec 8375 629 8376
* 3123 629
= 6982 6938
refl 8378
law 8380
subst 8379 3123 8324 8362 8381
= 1 6982
* 3412 1
* 629 2018
= 8384 8385
spec 6932 479 6933
spec 8386 629 8387
subst 8383 8378 8370 8388 8381
subst 8371 8378 8372 8382 8389
subst 8371 8372 8321 8377 8390
* 281 2586
= 7003 6913
refl 8392
law 8394
subst 8393 2586 3031 8345 8395
spec 6979 479 6980
subst 8369 8392 8370 8396 8397
subst 8369 8370 8321 8391 8398
* 1 281
= 6899 8400
refl 8319
law 8402
subst 8401 3412 6907 6963 8403
subst 8320 8368 8321 8399 8404
subst 8320 8321 8162 8367 8405
subst 4989 8319 8162 8406 3468
mp 8053 8318 8407
mp 8000 8004 8408
mp 7764 7999 8409
mp 7357 7759 8410
mp 5422 3468 8411
intro 8412
mp 5428 7351 8413
intro 8414
dne 8415
mp 5422 3468 8416
intro 8417
gen 8418
mp 5383 5417 8419
intro 8420
dne 8421
mp 5332 3468 8422
intro 8423
gen 8424
mp 5308 5327 8425
intro 8426
dne 8427
intro 8428
intro 8429
intro 8430
gen 8431
gen 8432
gen 8433
gen 8434
subst 3451 59 17 3468 8435
intro 8436
imp 1635 3451
spec 8438 1 3468
= 7 163
imp 8440 89
all 8441
imp 8442 89
imp 207 8443
imp 2562 8444
spec 2315 5 3468
spec 8445 1 8446
mp 1595 8447 3468
mp 207 8448 3468
subst 201 59 17 3468 8449
mp 534 8439 8450
mp 3451 8437 8451
intro 8452
= 64 17
spec 287 5 3468
= 1 69
= 70 4411
spec 66 5 3468
spec 8457 1 8458
refl 59
law 8460
subst 8456 59 64 8459 8461
subst 6470 59 17 3468 8462
mp 8454 8455 8463
intro 8464
mp 289 4161 8465
mp 2447 8466 3468
mp 207 8453 8467
mp 5306 3468 8468
intro 8469
gen 8470
mp 397 3468 8471
intro 8472
dne 8473
intro 8474
mp 398 3468 3468
intro 8476
intro 8477
mp 2160 3468 8478
intro 8479
dne 8480
mp 398 8475 8481
intro 8482
mp 1489 3468 3468
intro 8484
intro 8485
mp 2160 3468 8486
intro 8487
dne 8488
mp 1489 8483 8489
intro 8490
mp 2161 8491 3468
mp 5275 3468 8492
intro 8493
gen 8494
mp 2163 5195 8495
intro 8496
dne 8497
mp 3451 3468 8498
intro 8499
= 69 1
= 463 1
= 5328 5
imp 8503 89
all 8504
imp 8505 89
imp 8502 8506
spec 125 69 3468
spec 8507 1 8508
imp 4212 1821
imp 3404 8510
imp 4457 119
imp 3829 8512
all 8513
imp 1039 4658
all 8515
all 8516
imp 8517 1114
imp 8518 89
imp 8519 89
imp 261 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8517 1071
imp 8529 89
imp 8530 89
imp 261 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 119
imp 8528 8540
all 8541
all 8542
spec 1130 127 3468
spec 8543 127 8544
spec 8514 5 8545
spec 8511 1 8546
mp 3258 8547 3468
= 672 3755
imp 8549 89
all 8550
imp 8551 89
+ 3760 142
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8552 8558
imp 8559 89
imp 8560 89
imp 3750 8561
imp 8562 89
imp 8563 89
imp 261 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
subst 8572 3573 127 5030 3468
mp 3636 8548 8573
= 4411 17
= 3377 1363
imp 8576 89
all 8577
imp 8578 89
+ 1368 479
= 17 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
imp 8587 89
imp 1360 8588
imp 8589 89
imp 8590 89
imp 261 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
spec 1389 17 3468
mp 8599 8600 3468
subst 1663 17 51 8601 4236
spec 56 5 3468
subst 8575 51 17 8602 8603
subst 8502 5 1 8574 8604
mp 8501 8509 8605
intro 8606
intro 8607
intro 8608
gen 8609
gen 8610
gen 8611
gen 8612
subst 3451 51 1 5007 8613
mp 3451 3468 8614
intro 8615
mp 1483 8500 8616
intro 8617
dne 8618
mp 3451 3468 8619
intro 8620
subst 1170 1 0 3468 5006
imp 3225 334
imp 8623 89
imp 8624 89
imp 261 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 3236 3647
imp 8633 8634
= 672 248
imp 8636 89
all 8637
imp 8638 89
+ 253 142
= 17 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
imp 8647 89
imp 3225 8648
imp 8649 89
imp 8650 89
imp 261 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 3236 119
imp 8659 8660
all 8661
imp 1039 3222
all 8663
all 8664
imp 8665 1114
imp 8666 89
imp 8667 89
imp 261 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8665 1071
imp 8677 89
imp 8678 89
imp 261 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 119
imp 8676 8688
all 8689
all 8690
spec 1130 0 3468
spec 8691 0 8692
spec 8662 0 8693
spec 8635 1 8694
spec 345 0 3468
mp 8633 8695 8696
* 0 127
spec 49 127 3468
subst 8572 8698 0 8699 3468
mp 3236 8697 8700
= 4411 0
= 3377 248
imp 8703 89
all 8704
imp 8705 89
+ 253 479
= 17 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8706 8712
imp 8713 89
imp 8714 89
imp 3225 8715
imp 8716 89
imp 8717 89
imp 261 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
spec 3237 17 3468
mp 8726 8727 3468
subst 1663 17 0 8728 4236
spec 49 5 3468
subst 8702 0 17 8729 8730
subst 8502 0 1 8701 8731
mp 8501 8509 8732
intro 8733
intro 8734
intro 8735
gen 8736
gen 8737
gen 8738
gen 8739
subst 3451 0 1 8622 8740
mp 3451 3468 8741
intro 8742
mp 207 8621 8743
intro 8744
dne 8745
intro 8746
imp 136 201
imp 850 8748
spec 3510 5 3512
spec 8749 17 8750
mp 494 8751 3468
= 775 6
imp 8753 89
all 8754
imp 8755 89
imp 8756 136
spec 382 5 3468
spec 8757 17 8758
mp 696 8759 3468
mp 490 8752 8760
mp 534 8439 8761
intro 8762
gen 8763
mp 5154 8747 8764
intro 8765
gen 8766
intro 8767
gen 8768
mp 5173 5193 8769
mp 5155 5170 8770
mp 3452 5152 8771
intro 8772
imp 3269 394
imp 2994 219
all 8775
spec 3365 5 3468
spec 8776 5 8777
spec 8774 1 8778
mp 1404 8779 3468
intro 8780
gen 8781
gen 8782
mp 3369 8773 8783
intro 8784
imp 123 123
imp 6140 8786
spec 139 1 7093
spec 8787 5 8788
= 1 1
spec 125 1 3468
spec 124 1 8791
mp 8790 8792 5006
mp 107 8789 8793
+ 0 17
+ 8795 1
= 8796 17
imp 8797 89
all 8798
imp 8799 89
= 8 8795
imp 8801 89
all 8802
imp 8803 89
+ 0 127
= 25 8805
imp 8806 89
all 8807
imp 8808 89
+ 8805 1
= 8810 5
imp 8811 89
all 8812
imp 8813 89
imp 8814 123
imp 8809 8815
+ 0 5
spec 139 8817 7093
spec 8816 5 8818
imp 8804 89
imp 112 8820
+ 0 281
= 184 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 880
all 8827
all 8828
+ 0 142
s 8830
* 8831 5
s 8832
= 775 8833
imp 8834 89
all 8835
imp 8836 89
* 1 8833
+ 8838 127
= 17 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8837 8844
imp 8845 89
imp 8846 89
imp 8829 8847
imp 8848 89
imp 8849 89
imp 261 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
+ 0 629
= 184 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 1052
all 8864
all 8865
+ 0 479
s 8867
* 8868 5
s 8869
= 775 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 127
= 17 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
imp 8883 89
imp 8866 8884
imp 8885 89
imp 8886 89
imp 261 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
= 8 8805
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 112 8900
imp 8901 89
imp 8895 8902
imp 8826 1199
all 8904
all 8905
imp 8906 8847
imp 8907 89
imp 8908 89
imp 261 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8821 89
imp 8917 8918
all 8919
imp 265 880
all 8921
all 8922
imp 8923 334
imp 8924 89
imp 8925 89
imp 261 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 265 1052
all 8935
all 8936
imp 8937 1021
imp 8938 89
imp 8939 89
imp 261 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8826 3799
all 8949
all 8950
imp 8951 8847
imp 8952 89
imp 8953 89
imp 261 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8962 1239
all 8963
all 8964
imp 8948 8965
imp 1185 4658
all 8967
all 8968
imp 8969 1220
imp 8970 89
imp 8971 89
imp 261 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 1239
all 8981
all 8982
imp 3959 8983
all 8984
spec 1245 17 3468
spec 8985 0 8986
spec 8966 0 8987
spec 345 17 3468
mp 8934 8988 8989
spec 8920 5 8990
spec 8903 1 8991
imp 622 1052
all 8993
all 8994
imp 8995 8561
imp 8996 89
imp 8997 89
imp 261 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
= 1 8795
spec 3 5 3468
refl 8817
law 9009
subst 9007 8817 5 9008 9010
subst 9006 5 8817 9011 3468
mp 8858 8992 9012
mp 8804 3468 3468
intro 9014
intro 9015
mp 8821 9013 9016
intro 9017
dne 9018
mp 8804 8819 9019
= 8817 5
= 8795 1
imp 9022 8814
spec 125 8817 3468
spec 9023 5 9024
mp 9021 9025 9008
mp 8800 9020 9026
mp 219 8794 9027
intro 9028
gen 9029
gen 9030
gen 9031
mp 3366 8785 9032
intro 9033
spec 3352 1 3468
mp 3348 3468 3468
intro 9036
intro 9037
mp 3351 9035 9038
intro 9039
dne 9040
spec 229 1 3468
spec 228 51 9042
imp 3269 3357
spec 9044 1 3468
mp 1404 9045 3468
mp 3357 9043 9046
imp 3269 359
imp 604 9048
spec 1407 5 3468
spec 9049 1 9050
mp 355 9051 3468
mp 1404 9052 3468
mp 359 9047 9053
intro 9054
gen 9055
mp 3347 9041 9056
mp 1483 9057 3468
spec 92 1 3468
subst 1306 1 1361 9058 9059
mp 1608 3468 9060
intro 9061
* 1 1361
= 9063 1361
spec 1606 1361 3468
* 51 1361
= 9066 1
refl 1361
law 9068
subst 1609 1361 5020 5068 9069
* 51 5020
= 9071 1
+ 1415 1415
= 9073 1
+ 51 1415
= 9075 246
spec 56 51 3468
refl 9075
law 9078
subst 9076 1415 51 9077 9079
+ 1 1415
= 9073 9081
refl 9073
law 9083
subst 9082 1415 51 9077 9084
subst 9074 9075 5020 9080 9085
* 51 246
+ 1415 55
= 9087 9088
* 51 8
+ 247 55
= 9090 9091
all 9092
spec 74 51 3468
spec 9093 51 9094
spec 9089 51 9095
subst 9072 9073 5020 9086 9096
= 9066 55
refl 9066
law 9099
subst 9098 1361 5020 5068 9100
subst 9067 9071 5020 9097 9101
subst 9067 5020 1361 9070 9102
subst 9064 51 1 5007 9103
mp 9064 9065 9104
intro 9105
mp 1608 3468 9106
intro 9107
mp 1483 9062 9108
intro 9109
dne 9110
intro 9111
intro 9112
gen 9113
mp 3362 9034 9114
intro 9115
spec 3345 1 3468
mp 3341 3468 3468
intro 9118
intro 9119
mp 3344 9117 9120
intro 9121
dne 9122
imp 3269 290
spec 9124 1 3468
mp 1404 9125 3468
subst 1170 1 51 9126 5006
* 1361 0
+ 9128 51
= 51 9129
= 51 2144
imp 9131 89
spec 9132 0 3468
= 1 9129
= 9129 1
+ 0 51
spec 3 51 3468
= 9129 3522
= 9128 1
* 5020 0
mul0 5020
law 9141
* 1 0
= 9128 9143
refl 9128
law 9145
subst 9144 1361 5020 5068 9146
subst 9139 9140 0 9142 9147
refl 9129
law 9149
subst 9138 9128 0 9148 9150
subst 9135 9136 51 9137 9151
subst 9134 9129 51 9152 9150
mp 9130 9133 9153
intro 9154
subst 2148 51 1 9127 9155
intro 9156
gen 9157
mp 3340 9123 9158
intro 9159
mp 3348 3468 9160
= 17 51
imp 9162 89
= 17 1361
imp 9163 9164
imp 9165 9124
spec 3337 5 3468
spec 9166 1 9167
mp 3334 9168 3468
mp 1404 9169 3468
intro 9170
gen 9171
intro 9172
mp 3349 9161 9173
intro 9174
gen 9175
mp 3353 9116 9176
intro 9177
= 8 1361
imp 9179 89
all 9180
imp 9181 89
spec 228 1361 9042
imp 2187 89
imp 9184 9182
spec 1425 1361 3468
spec 9185 1 9186
imp 1404 89
all 9188
spec 974 1 3468
spec 973 1 9190
spec 2153 1 3468
mp 2150 3468 3468
intro 9193
intro 9194
mp 2152 9192 9195
intro 9196
dne 9197
imp 3269 2148
spec 9199 1 3468
mp 1404 9200 3468
mp 2148 9198 9201
imp 3269 1731
= 2183 17
imp 9204 89
all 9205
imp 9206 89
spec 3282 5 3468
mp 9207 9208 3468
spec 9203 1 9209
mp 1404 9210 3468
mp 1731 9202 9211
mp 89 3468 9212
intro 9213
gen 9214
mp 9189 9191 9215
intro 9216
dne 9217
intro 9218
mp 9184 9187 9219
mp 9182 9183 9220
= 51 1
imp 9222 89
imp 9223 1482
imp 359 9224
spec 225 51 3468
spec 9225 1 9226
= 246 3755
imp 9228 89
all 9229
imp 9230 89
+ 3760 0
= 17 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9231 9237
imp 9238 89
imp 9239 89
imp 3750 9240
imp 9241 89
imp 9242 89
imp 261 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
spec 3339 0 3468
subst 9251 0 1 8622 8696
mp 9251 9252 9253
mp 3287 3468 9254
intro 9255
mp 206 9256 4258
intro 9257
mp 3648 4159 9258
mp 359 9227 9259
refl 51
law 9261
subst 290 51 1 3468 9262
mp 290 3468 9263
intro 9264
mp 9223 9260 9265
mp 1482 9221 9266
intro 9267
intro 9268
mp 3341 3468 9269
subst 1170 1 51 9170 5006
subst 2148 51 1 9271 9155
intro 9272
gen 9273
intro 9274
mp 3342 9270 9275
intro 9276
gen 9277
mp 3346 9178 9278
intro 9279
spec 3332 1 3468
mp 1477 3468 3468
subst 8572 5 1361 9282 3468
mp 3331 9281 9283
mp 290 3468 9284
intro 9285
spec 1389 1 3468
subst 8572 5 51 3468 3468
mp 1388 9287 9288
mp 290 3468 9289
intro 9290
mp 1477 9286 9291
intro 9292
dne 9293
intro 9294
intro 9295
gen 9296
gen 9297
mp 3338 9280 9298
intro 9299
= 1478 3306
imp 9301 89
all 9302
imp 9303 89
+ 3311 51
= 17 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9304 9310
imp 9311 89
imp 9312 89
imp 3304 9313
imp 9314 89
imp 9315 89
imp 261 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
= 672 3306
imp 9325 89
all 9326
imp 9327 89
+ 3311 142
= 17 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9335 89
imp 9336 89
imp 3304 9337
imp 9338 89
imp 9339 89
imp 261 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 3331 119
imp 9348 9349
all 9350
imp 1039 3301
all 9352
all 9353
imp 9354 1114
imp 9355 89
imp 9356 89
imp 261 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9354 1071
imp 9366 89
imp 9367 89
imp 261 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 119
imp 9365 9377
all 9378
all 9379
spec 1130 1361 3468
spec 9380 1361 9381
spec 9351 1 9382
spec 9350 51 9383
mp 3331 9384 3468
imp 1608 1325
all 9386
imp 1348 3301
all 9388
all 9389
= 246 1363
imp 9391 89
all 9392
imp 9393 89
+ 1368 0
= 17 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
imp 9402 89
imp 9390 9403
imp 9404 89
imp 9405 89
imp 261 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9390 1377
imp 9415 89
imp 9416 89
imp 261 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
= 941 3306
imp 9426 89
all 9427
imp 9428 89
+ 3311 413
= 17 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9429 9435
imp 9436 89
imp 9437 89
imp 3304 9438
imp 9439 89
imp 9440 89
imp 261 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9387 9449
imp 9425 9450
imp 793 3301
all 9452
all 9453
imp 9454 884
imp 9455 89
imp 9456 89
imp 261 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 903 3301
all 9466
all 9467
imp 9468 954
imp 9469 89
imp 9470 89
imp 261 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 3294 9479
imp 9465 9480
all 9481
spec 969 1361 3468
spec 9482 51 9483
spec 9451 0 9484
imp 102 290
imp 1608 9486
all 9487
imp 9488 89
imp 265 3301
all 9490
all 9491
imp 9492 334
imp 9493 89
imp 9494 89
imp 261 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9492 1021
imp 9504 89
imp 9505 89
imp 261 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9489 9425
imp 9514 9515
imp 9468 923
imp 9517 89
imp 9518 89
imp 261 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 3296 9527
imp 9465 9528
all 9529
spec 938 1361 3468
spec 9530 0 9531
spec 9516 0 9532
spec 345 1361 3468
mp 9503 9533 9534
= 1361 51
= 51 1361
imp 1482 9223
spec 204 51 3468
spec 9538 1361 9539
mp 1604 9540 3611
subst 1609 1361 51 3468 9069
mp 9537 9541 9542
intro 9543
= 1710 0
imp 9545 89
all 9546
imp 9547 89
= 1710 1361
imp 9549 89
all 9550
imp 9551 89
spec 9487 1361 3468
spec 92 1361 3468
mp 9552 9553 9554
spec 102 1361 3468
mp 9548 9555 9556
mp 9536 9544 9557
intro 9558
mp 9489 9535 9559
mp 9414 9485 9560
imp 9387 1329
imp 1329 9387
imp 9563 89
imp 9562 9564
spec 1334 1361 3468
mp 9563 3468 3468
intro 9567
intro 9568
mp 9565 9566 9569
intro 9570
dne 9571
intro 3468
mp 1329 9572 9573
mp 9387 9561 9574
mp 9324 9385 9575
intro 9576
gen 9577
mp 3333 9300 9578
intro 9579
= 0 1727
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9585 3287
imp 3287 9585
imp 9587 89
imp 9586 9588
spec 2153 0 3468
mp 9587 3468 3468
intro 9591
intro 9592
mp 9589 9590 9593
intro 9594
dne 9595
mp 3287 9596 3468
+ 0 0
= 0 9598
spec 9582 0 3468
= 1 9598
add0 0
law 9602
refl 9598
law 9604
subst 9601 9598 0 9603 9605
mp 9599 9600 9606
intro 9607
mp 9584 9597 9608
intro 9609
mp 3288 9580 9610
intro 9611
= 2189 17
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 289 2195
imp 9618 89
imp 9619 89
imp 1489 9620
imp 9621 89
imp 9622 89
all 9623
spec 2205 5 3468
mp 9207 9625 3468
mp 9617 9626 3468
imp 2297 89
all 9628
spec 2215 1 3468
spec 2214 51 9630
mp 4032 3468 3468
intro 9632
intro 9633
mp 4034 4035 9634
intro 9635
dne 9636
= 1710 17
imp 9638 89
all 9639
imp 9640 89
imp 1306 1735
imp 9641 9642
all 9643
spec 2158 1361 3468
spec 9644 1 9645
spec 9643 17 9646
spec 1740 1 3468
mp 1736 3468 3468
intro 9649
intro 9650
mp 1739 9648 9651
intro 9652
dne 9653
imp 604 352
= 128 51
imp 9656 89
all 9657
imp 9658 89
imp 9659 206
imp 9660 89
imp 9655 9661
imp 9662 89
imp 9663 1731
spec 2301 5 3468
mp 1595 9665 3468
= 70 17
imp 9667 89
all 9668
imp 9669 89
imp 9164 89
imp 1754 9671
imp 2148 9672
spec 2307 5 3468
spec 9673 5 9674
mp 2173 9675 3468
spec 92 5 3468
mp 9670 9676 9677
mp 2304 9666 9678
spec 9664 1 9679
mp 2297 9680 3468
mp 1731 9654 9681
mp 1735 9647 9682
= 3377 1255
imp 9684 89
all 9685
imp 9686 89
+ 1260 479
= 17 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9687 9693
imp 9694 89
imp 9695 89
imp 3247 9696
imp 9697 89
imp 9698 89
imp 261 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 4212 1306
imp 3100 9708
imp 4457 1306
imp 3258 9710
all 9711
= 70 142
imp 9713 89
all 9714
imp 9715 89
imp 3741 3270
all 9717
all 9718
imp 1754 9719
spec 3275 5 3468
spec 9720 127 9721
mp 9716 9722 3468
spec 9712 1 9723
spec 9709 17 9724
* 5 51
spec 53 5 3468
* 629 51
= 184 9728
imp 9729 89
all 9730
imp 9731 89
* 800 51
= 59 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 291
all 9738
imp 9739 311
imp 9739 89
imp 9741 325
imp 9742 89
imp 9740 9743
imp 9744 89
imp 280 9745
imp 9732 9746
all 9747
all 9748
* 479 51
s 9750
* 9751 5
s 9752
= 775 9753
imp 9754 89
all 9755
imp 9756 89
* 1 9753
+ 9758 127
= 17 9759
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 9757 9764
imp 9765 89
imp 9766 89
imp 9749 9767
imp 9768 89
imp 9769 89
imp 261 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
spec 53 1 3468
= 208 5
= 1478 1363
imp 9781 89
all 9782
imp 9783 89
+ 1368 51
= 17 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9784 9790
imp 9791 89
imp 9792 89
imp 1360 9793
imp 9794 89
imp 9795 89
imp 261 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
= 70 51
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
= 368 51
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
= 208 17
s 5077
+ 9816 1
= 9817 9753
imp 9818 89
all 9819
imp 9820 89
+ 9758 5077
= 17 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
imp 9749 9830
imp 9831 89
imp 9832 89
imp 261 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9815 9841
imp 9804 9842
imp 9814 9843
imp 2562 9844
= 1779 51
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
= 672 1363
imp 9851 89
all 9852
imp 9853 89
+ 1368 142
= 17 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 9854 9860
imp 9861 89
imp 9862 89
imp 1360 9863
imp 9864 89
imp 9865 89
imp 261 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
= 184 9733
imp 9875 89
all 9876
imp 9877 89
* 833 51
= 59 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 291
all 9884
imp 9885 311
imp 9885 89
imp 9887 325
imp 9888 89
imp 9886 9889
imp 9890 89
imp 280 9891
imp 9878 9892
all 9893
all 9894
* 281 51
s 9896
* 9897 5
s 9898
= 3041 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 3039
= 17 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
imp 9912 89
imp 9895 9913
imp 9914 89
imp 9915 89
imp 261 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 3161 9924
imp 9874 9925
imp 9850 9926
imp 3085 9927
all 9928
= 1478 479
imp 9930 89
all 9931
imp 9932 89
imp 1483 7396
imp 285 9934
all 9935
imp 9936 89
imp 9933 9937
imp 9938 89
= 1862 127
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
= 208 142
= 59 2854
imp 9946 89
all 9947
imp 9948 89
imp 9949 291
all 9950
imp 9951 311
imp 9951 89
imp 9953 325
imp 9954 89
imp 9952 9955
imp 9956 89
imp 280 9957
imp 2568 9958
all 9959
all 9960
= 3041 2589
imp 9962 89
all 9963
imp 9964 89
+ 2594 3039
= 17 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9965 9971
imp 9972 89
imp 9973 89
imp 9961 9974
imp 9975 89
imp 9976 89
imp 261 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9945 9985
imp 3100 9986
imp 9944 9987
imp 9939 9988
all 9989
all 9990
spec 3192 5 3468
spec 9991 51 9992
spec 9929 51 9993
spec 9845 1 9994
mp 1595 9995 3468
spec 3278 5 3468
mp 1595 9997 3468
mp 9809 9996 9998
imp 1324 9486
all 10000
imp 265 1357
all 10002
all 10003
imp 10004 334
imp 10005 89
imp 10006 89
imp 261 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10004 1021
imp 10016 89
imp 10017 89
imp 261 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
= 941 1363
imp 10027 89
all 10028
imp 10029 89
+ 1368 413
= 17 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10030 10036
imp 10037 89
imp 10038 89
imp 1360 10039
imp 10040 89
imp 10041 89
imp 261 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10001 10050
imp 10026 10051
imp 793 1357
all 10053
all 10054
imp 10055 884
imp 10056 89
imp 10057 89
imp 261 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 903 1357
all 10067
all 10068
imp 10069 954
imp 10070 89
imp 10071 89
imp 261 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 1350 10080
imp 10066 10081
all 10082
spec 969 51 3468
spec 10083 0 10084
spec 10052 0 10085
spec 345 51 3468
mp 10015 10086 10087
imp 10001 1329
imp 1329 10001
imp 10090 89
imp 10089 10091
spec 1343 0 3468
mp 10090 3468 3468
intro 10094
intro 10095
mp 10092 10093 10096
intro 10097
dne 10098
mp 1329 10099 9573
mp 10001 10088 10100
mp 9804 9999 10101
mp 2289 3468 3468
intro 10103
intro 10104
mp 2296 3468 10105
intro 10106
dne 10107
spec 5446 5 5447
mp 1705 10109 5449
mp 1499 3468 3468
intro 10111
intro 10112
mp 1594 3468 10113
intro 10114
dne 10115
mp 1499 10110 10116
mp 355 10108 10117
subst 3516 246 5 10118 3552
mp 9780 10102 10119
subst 9778 52 1 9779 10120
subst 8572 9726 5 9727 10121
mp 1404 9725 10122
mp 9707 10123 3468
mp 289 9683 10124
mp 3993 9637 10125
mp 4030 3468 10126
intro 10127
gen 10128
mp 9629 9631 10129
intro 10130
dne 10131
intro 10132
mp 2148 3468 3468
intro 10134
intro 10135
mp 9618 3468 10136
intro 10137
dne 10138
mp 2148 10133 10139
intro 10140
mp 289 3468 3468
intro 10142
intro 10143
mp 9618 3468 10144
intro 10145
dne 10146
mp 289 10141 10147
intro 10148
mp 9619 3468 3468
intro 10150
intro 10151
mp 9621 3468 10152
intro 10153
dne 10154
mp 9619 10149 10155
intro 10156
mp 9621 3468 8486
intro 10158
dne 10159
mp 1489 10157 10160
intro 10161
mp 9622 10162 3468
mp 2229 3468 10163
intro 10164
gen 10165
mp 9624 9627 10166
intro 10167
dne 10168
mp 1731 3468 10169
intro 10170
mp 1737 3468 3468
intro 10172
intro 10173
mp 1739 9648 10174
intro 10175
dne 10176
= 184 2188
imp 10178 89
all 10179
imp 10180 89
= 59 2188
imp 10182 89
all 10183
imp 10184 89
imp 10185 291
all 10186
imp 10187 311
imp 10187 89
imp 10189 325
imp 10190 89
imp 10188 10191
imp 10192 89
imp 280 10193
imp 10181 10194
all 10195
all 10196
s 2188
* 10198 5
s 10199
= 2183 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 1361
= 17 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
imp 10213 89
imp 10197 10214
imp 10215 89
imp 10216 89
imp 261 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 3269 1735
imp 10225 10226
= 672 10200
imp 10228 89
all 10229
imp 10230 89
+ 10205 142
= 17 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10231 10237
imp 10238 89
imp 10239 89
imp 10197 10240
imp 10241 89
imp 10242 89
imp 261 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 3636 1306
imp 10251 10252
all 10253
imp 10251 3270
all 10255
all 10256
imp 2193 10257
spec 3275 2188 3468
spec 10258 5 10259
mp 9616 10260 3468
spec 10254 1361 10261
spec 10227 1 10262
= 2183 3755
imp 10264 89
all 10265
imp 10266 89
+ 3760 1361
= 17 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10267 10273
imp 10274 89
imp 10275 89
imp 3750 10276
imp 10277 89
imp 10278 89
imp 261 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
* 1361 1361
= 10288 1
+ 51 5020
+ 51 10290
= 1 2188
= 2188 1
+ 10290 51
= 10294 1
+ 5020 51
+ 51 10296
= 10297 246
+ 5020 1
+ 51 246
= 10299 10300
+ 5043 1
+ 51 8
= 10302 10303
all 10304
spec 23 51 3468
spec 10305 51 10306
spec 10301 51 10307
refl 10297
law 10309
subst 10298 10296 10290 10308 10310
+ 10290 1
+ 51 10299
= 10312 10313
spec 10305 5020 10306
spec 10314 51 10315
subst 10295 10297 10291 10311 10316
s 10290
= 1 10294
+ 10290 0
s 10320
= 10321 208
add0 10290
law 10323
refl 10321
law 10325
subst 10322 10320 10290 10324 10326
addS 10290 0
law 10328
subst 10295 10321 10318 10327 10329
refl 10294
law 10331
subst 10319 10294 10318 10330 10332
= 2188 208
= 2182 1
s 5020
= 1 10296
= 10296 1
+ 5020 0
s 10339
= 10340 208
add0 5020
law 10342
refl 10340
law 10344
subst 10341 10339 5020 10343 10345
addS 5020 0
law 10347
subst 10338 10340 10336 10346 10348
refl 10296
law 10350
subst 10337 10296 10336 10349 10351
= 2182 208
refl 2182
law 10354
subst 10353 1361 5020 5068 10355
subst 10335 10336 10296 10352 10356
subst 10335 10296 10290 10308 10357
refl 2188
law 10359
subst 10334 2182 10290 10358 10360
subst 10293 10318 10294 10333 10361
subst 10293 10294 10291 10317 10362
subst 10292 2188 10291 10363 10360
* 5020 5020
= 10365 1
+ 5020 5020
spec 10301 5020 10307
+ 9071 9071
= 10369 1
+ 5020 9071
= 10371 10299
refl 10371
law 10373
subst 10372 9071 5020 9097 10374
+ 1 9071
= 10369 10376
refl 10369
law 10378
subst 10377 9071 5020 9097 10379
subst 10370 10371 10367 10375 10380
spec 5042 5020 5049
subst 10366 10369 10367 10381 10382
subst 10366 10367 10291 10368 10383
* 5020 1361
= 10385 5040
refl 10385
law 10387
subst 10386 1361 5020 5068 10388
= 10288 9063
refl 10288
law 10391
subst 10390 1361 5020 5068 10392
subst 10289 10385 10365 10389 10393
subst 10289 10365 10291 10384 10394
subst 10289 10291 2188 10364 10395
= 184 10288
imp 10397 89
all 10398
imp 10399 89
= 59 10288
imp 10401 89
all 10402
imp 10403 89
imp 10404 291
all 10405
imp 10406 311
imp 10406 89
imp 10408 325
imp 10409 89
imp 10407 10410
imp 10411 89
imp 280 10412
imp 10400 10413
all 10414
all 10415
s 10288
* 10417 5
s 10418
= 775 10419
imp 10420 89
all 10421
imp 10422 89
* 1 10419
+ 10424 127
= 17 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
imp 10432 89
imp 10416 10433
imp 10434 89
imp 10435 89
imp 261 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
* 1361 51
= 10445 1
* 5020 51
= 10447 1
spec 5042 51 5049
subst 10448 9073 5020 9086 10449
= 10445 52
refl 10445
law 10452
subst 10451 1361 5020 5068 10453
subst 10446 10447 5020 10450 10454
subst 10446 5020 1361 9070 10455
imp 10400 3301
all 10457
all 10458
s 10445
+ 10460 1
= 10461 10419
imp 10462 89
all 10463
imp 10464 89
+ 10424 10445
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 89
imp 10459 10474
imp 10475 89
imp 10476 89
imp 261 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10459 10433
imp 10486 89
imp 10487 89
imp 261 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 10444
imp 793 10413
all 10498
all 10499
imp 10500 884
imp 10501 89
imp 10502 89
imp 261 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 9465 10511
all 10512
spec 4024 1361 4025
mp 9552 10514 9554
spec 10513 10288 10515
spec 10497 10445 10516
* 479 1361
= 184 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 3301
all 10523
all 10524
s 5106
* 10526 5
s 10527
= 9817 10528
imp 10529 89
all 10530
imp 10531 89
* 1 10528
+ 10533 5077
= 17 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10532 10539
imp 10540 89
imp 10541 89
imp 10525 10542
imp 10543 89
imp 10544 89
imp 261 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
= 3041 10528
imp 10554 89
all 10555
imp 10556 89
+ 10533 3039
= 17 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 10565 89
imp 10525 10566
imp 10567 89
imp 10568 89
imp 261 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
all 10577
imp 3331 10578
spec 3073 1361 3468
spec 10579 51 10580
mp 9324 10581 9575
spec 10553 1361 10582
mp 10485 10517 10583
subst 10444 10445 1361 10456 10584
subst 10287 10288 2188 10396 10585
mp 10225 10263 10586
mp 1404 10587 3468
mp 1735 10177 10588
mp 1731 3468 10589
intro 10590
mp 9617 10171 10591
intro 10592
dne 10593
intro 10594
gen 10595
intro 10596
gen 10597
mp 3283 9612 10598
intro 10599
spec 9538 1 9539
mp 1482 3468 3468
intro 10602
intro 10603
mp 1488 3468 10604
intro 10605
dne 10606
mp 1482 10601 10607
mp 9222 10608 5007
intro 10609
spec 1325 1 3468
mp 1324 10611 3468
mp 290 10610 10612
intro 10613
intro 10614
gen 10615
mp 3279 10600 10616
intro 10617
* 281 1186
= 59 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 291
all 10624
imp 10625 311
imp 10625 89
imp 10627 325
imp 10628 89
imp 10626 10629
imp 10630 89
imp 280 10631
imp 4087 10632
all 10633
all 10634
= 672 4094
imp 10636 89
all 10637
imp 10638 89
+ 4099 142
= 17 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
imp 10647 89
imp 10635 10648
imp 10649 89
imp 10650 89
imp 261 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
= 184 10619
imp 10660 89
all 10661
imp 10662 89
* 629 2724
= 59 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 291
all 10669
imp 10670 311
imp 10670 89
imp 10672 325
imp 10673 89
imp 10671 10674
imp 10675 89
imp 280 10676
imp 10663 10677
all 10678
all 10679
* 142 800
s 10681
* 10682 5
s 10683
= 775 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 127
= 17 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
imp 10697 89
imp 10680 10698
imp 10699 89
imp 10700 89
imp 261 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 2245
imp 4587 10710
= 184 10664
imp 10712 89
all 10713
imp 10714 89
* 800 4645
= 59 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 291
all 10721
imp 10722 311
imp 10722 89
imp 10724 325
imp 10725 89
imp 10723 10726
imp 10727 89
imp 280 10728
imp 10715 10729
all 10730
all 10731
s 4083
* 10733 5
s 10734
= 775 10735
imp 10736 89
all 10737
imp 10738 89
* 1 10735
+ 10740 127
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10739 10746
imp 10747 89
imp 10748 89
imp 10732 10749
imp 10750 89
imp 10751 89
imp 261 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 1306
imp 7632 10761
all 10762
spec 3243 1 3468
spec 3242 142 10764
spec 10763 17 10765
spec 10711 5 10766
mp 3404 10767 3468
= 3377 3755
imp 10769 89
all 10770
imp 10771 89
+ 3760 479
= 17 10773
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 10772 10778
imp 10779 89
imp 10780 89
imp 3750 10781
imp 10782 89
imp 10783 89
imp 261 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
= 1862 5531
spec 66 142 3468
spec 10793 1 10794
= 1 1859
refl 1779
law 10797
subst 10796 1779 127 3468 10798
subst 4227 1779 4167 10795 10799
subst 10792 127 4167 10800 3468
mp 10659 10768 10801
mp 372 3468 10802
intro 10803
gen 10804
mp 2365 3468 10805
intro 10806
dne 10807
intro 10808
intro 10809
gen 10810
gen 10811
intro 10812
gen 10813
gen 10814
mp 3276 10618 10815
intro 10816
imp 494 3243
all 10818
all 10819
imp 5163 3243
spec 10819 208 3468
spec 10821 1 10822
mp 5159 10823 5167
gen 10824
intro 10825
all 10821
imp 10819 10827
all 10828
imp 5177 3243
all 10830
ind 10819
mp 10831 10832 5192
= 775 2589
imp 10834 89
all 10835
imp 10836 89
+ 2594 127
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10837 10843
imp 10844 89
imp 10845 89
imp 9961 10846
imp 10847 89
imp 10848 89
imp 261 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 1306
imp 3100 10858
all 10859
all 10860
all 10861
imp 4637 1306
imp 3100 10863
all 10864
all 10865
all 10866
imp 3440 89
all 10868
imp 793 2738
all 10870
all 10871
imp 10872 884
imp 10873 89
imp 10874 89
imp 261 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
spec 974 463 3468
spec 10886 463 10887
= 2018 5415
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
= 281 208
imp 10894 89
all 10895
= 479 0
imp 10897 89
spec 213 479 3468
= 0 479
spec 4178 479 4179
= 1478 281
imp 10902 89
all 10903
imp 10904 89
spec 5446 479 5447
mp 1705 10906 5449
imp 1483 5533
imp 996 10908
all 10909
imp 10910 89
imp 10905 10911
mp 10905 3468 3468
intro 10913
intro 10914
mp 10912 3468 10915
intro 10916
dne 10917
mp 10905 10907 10918
mp 4433 10901 10919
subst 5533 479 0 3468 6084
mp 10900 10920 10921
intro 10922
mp 10898 10899 10923
= 1862 5
imp 10925 89
all 10926
imp 10927 89
= 184 6496
imp 10929 89
all 10930
imp 10931 89
= 59 6573
imp 10933 89
all 10934
imp 10935 89
imp 10936 291
all 10937
imp 10938 311
imp 10938 89
imp 10940 325
imp 10941 89
imp 10939 10942
imp 10943 89
imp 280 10944
imp 10932 10945
all 10946
all 10947
s 6904
* 10949 5
s 10950
= 3377 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 479
= 17 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
imp 10964 89
imp 10948 10965
imp 10966 89
imp 10967 89
imp 261 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
= 3041 10951
imp 10977 89
all 10978
imp 10979 89
+ 10956 3039
= 17 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10980 10986
imp 10987 89
imp 10988 89
imp 10948 10989
imp 10990 89
imp 10991 89
imp 261 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
= 6572 8028
imp 11001 89
all 11002
imp 11003 89
+ 8033 6570
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 89
imp 8024 11013
imp 11014 89
imp 11015 89
imp 261 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
= 775 8028
imp 11025 89
all 11026
imp 11027 89
+ 8033 127
= 17 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11028 11034
imp 11035 89
imp 11036 89
imp 8024 11037
imp 11038 89
imp 11039 89
imp 261 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 6470
imp 11024 11049
= 672 6499
imp 11051 89
all 11052
imp 11053 89
+ 6504 142
= 17 11055
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 11054 11060
imp 11061 89
imp 11062 89
imp 6495 11063
imp 11064 89
imp 11065 89
imp 261 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 8103 119
imp 11074 11075
all 11076
imp 1039 6566
all 11078
all 11079
imp 11080 1114
imp 11081 89
imp 11082 89
imp 261 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11080 1071
imp 11092 89
imp 11093 89
imp 261 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 119
imp 11091 11103
all 11104
all 11105
* 281 5415
spec 1130 11107 3468
spec 11106 11107 11108
spec 11077 64 11109
spec 11050 17 11110
= 208 281
= 184 2569
imp 11113 89
all 11114
imp 11115 89
imp 11116 2738
all 11117
all 11118
s 3101
* 11120 5
s 11121
= 672 11122
imp 11123 89
all 11124
imp 11125 89
* 1 11122
+ 11127 142
= 17 11128
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11126 11133
imp 11134 89
imp 11135 89
imp 11119 11136
imp 11137 89
imp 11138 89
imp 261 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
= 6913 3123
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
= 1478 629
imp 11153 89
all 11154
imp 11155 89
= 1 629
imp 1483 11157
imp 871 11158
all 11159
imp 11160 89
imp 11156 11161
imp 11162 89
imp 5456 89
imp 8226 89
= 3377 5356
imp 11166 89
all 11167
imp 11168 89
+ 5361 479
= 17 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11169 11175
imp 11176 89
imp 11177 89
imp 5353 11178
imp 11179 89
imp 11180 89
imp 261 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
= 208 629
= 5555 8028
imp 11191 89
all 11192
imp 11193 89
+ 8033 3042
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 8024 11203
imp 11204 89
imp 11205 89
imp 261 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11190 11214
imp 11189 11215
imp 11165 11216
imp 11164 11217
imp 5813 6548
imp 6198 11219
imp 5481 11220
imp 5829 11221
all 11222
= 5841 127
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
* 4857 629
= 184 11229
imp 11230 89
all 11231
imp 11232 89
= 59 7934
imp 11234 89
all 11235
imp 11236 89
imp 11237 291
all 11238
imp 11239 311
imp 11239 89
imp 11241 325
imp 11242 89
imp 11240 11243
imp 11244 89
imp 280 11245
imp 11233 11246
all 11247
all 11248
* 7137 5
s 11250
= 3041 11251
imp 11252 89
all 11253
imp 11254 89
* 1 11251
+ 11256 3039
= 17 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11255 11262
imp 11263 89
imp 11264 89
imp 11249 11265
imp 11266 89
imp 11267 89
imp 261 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 5871 11276
imp 3100 11277
imp 11228 11278
imp 5840 11279
all 11280
all 11281
spec 3192 281 3468
spec 11282 5415 11283
spec 11223 5 11284
spec 11218 1 11285
mp 11163 11286 3468
mp 11152 11287 3468
mp 11147 11288 3468
refl 281
law 11290
subst 11157 281 208 3468 11291
mp 11112 11289 11292
mp 11000 11111 11293
* 3123 142
= 8319 1
* 142 8324
= 1 8162
= 8162 1
* 281 6570
= 8325 1
* 142 3123
= 8327 1862
refl 11302
law 11304
subst 11303 3123 8324 8362 11305
* 5493 479
* 3031 1
* 479 6913
= 11308 11309
* 2016 1
* 281 59
= 11311 11312
all 11313
spec 86 142 3468
spec 11314 281 11315
spec 11310 479 11316
* 281 142
* 11318 479
= 8343 8400
spec 8360 142 8361
refl 11319
law 11322
subst 11320 11318 5493 11321 11323
= 1 8343
* 2586 1
* 629 1862
= 11326 11327
spec 6932 142 6933
spec 11328 479 11329
subst 11325 11319 11300 11330 11323
subst 11301 11319 11307 11324 11331
subst 11301 11307 11302 11317 11332
subst 11301 11302 11297 11306 11333
= 8162 6913
= 2018 8400
spec 66 479 3468
spec 11336 142 11337
refl 11107
law 11339
subst 11335 5415 6570 11338 11340
subst 11299 11300 11297 11334 11341
subst 11298 11107 11297 11342 11340
* 8324 142
= 8368 1
* 479 5493
= 8370 1
* 6570 281
* 8324 1
* 479 2018
= 11349 11350
spec 11314 479 11315
spec 11351 281 11352
* 5415 281
= 8378 7016
refl 11354
law 11356
subst 11355 5415 6570 11338 11357
= 1 8378
* 3123 1
* 281 1862
= 11360 11361
spec 8339 142 8340
spec 11362 281 11363
subst 11359 11354 11346 11364 11357
subst 11347 11354 11348 11358 11365
subst 11347 11348 11297 11353 11366
* 479 11318
= 8392 2018
refl 11368
law 11370
subst 11369 11318 5493 11321 11371
spec 8375 142 8376
subst 11345 11368 11346 11372 11373
subst 11345 11346 11297 11367 11374
= 8319 5531
refl 11295
law 11377
subst 11376 3123 8324 8362 11378
subst 11296 11344 11297 11375 11379
subst 11296 11297 11107 11343 11380
subst 4989 11295 11107 11381 3468
mp 10976 11294 11382
= 1779 17
imp 11384 89
all 11385
imp 11386 89
= 1862 163
imp 11388 89
all 11389
imp 11390 89
imp 9943 11391
= 2018 17
imp 11393 89
all 11394
imp 11395 89
= 2018 69
imp 11397 89
all 11398
imp 11399 89
imp 11396 11400
all 11401
spec 379 127 3468
spec 11402 5 11403
spec 11392 1 11404
= 4563 3379
imp 11406 89
all 11407
imp 11408 89
+ 3384 281
= 17 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11409 11415
imp 11416 89
imp 11417 89
imp 3376 11418
imp 11419 89
imp 11420 89
imp 261 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
= 4662 3804
imp 11430 89
all 11431
imp 11432 89
+ 3809 629
= 17 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
imp 11441 89
imp 3802 11442
imp 11443 89
imp 11444 89
imp 261 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 5381 10928
imp 11453 11454
imp 7873 1306
imp 7632 11456
all 11457
* 4754 629
= 184 11459
imp 11460 89
all 11461
imp 11462 89
* 4857 800
= 59 11464
imp 11465 89
all 11466
imp 11467 89
imp 11468 291
all 11469
imp 11470 311
imp 11470 89
imp 11472 325
imp 11473 89
imp 11471 11474
imp 11475 89
imp 280 11476
imp 11463 11477
all 11478
all 11479
* 2724 479
s 11481
* 11482 5
s 11483
= 775 11484
imp 11485 89
all 11486
imp 11487 89
* 1 11484
+ 11489 127
= 17 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11488 11495
imp 11496 89
imp 11497 89
imp 11480 11498
imp 11499 89
imp 11500 89
imp 261 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 1306
imp 3100 11510
all 11511
all 11512
spec 11513 142 3468
spec 11458 127 11514
spec 11455 5 11515
mp 11429 11516 3468
mp 11147 11517 3468
mp 11387 11405 11518
subst 10928 59 64 8459 11519
subst 10928 64 17 11383 11520
mp 2366 3468 11521
intro 11522
gen 11523
mp 10896 10924 11524
intro 11525
dne 11526
mp 372 3468 11527
intro 11528
= 184 8025
imp 11530 89
all 11531
imp 11532 89
= 59 6496
imp 11534 89
all 11535
imp 11536 89
imp 11537 291
all 11538
imp 11539 311
imp 11539 89
imp 11541 325
imp 11542 89
imp 11540 11543
imp 11544 89
imp 280 11545
imp 11533 11546
all 11547
all 11548
s 6747
* 11550 5
s 11551
= 672 11552
imp 11553 89
all 11554
imp 11555 89
* 1 11552
+ 11557 142
= 17 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 11556 11563
imp 11564 89
imp 11565 89
imp 11549 11566
imp 11567 89
imp 11568 89
imp 261 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
* 800 127
s 11578
+ 11579 1
= 11580 11552
imp 11581 89
all 11582
imp 11583 89
+ 11557 11578
= 17 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11584 11590
imp 11591 89
imp 11592 89
imp 11549 11593
imp 11594 89
imp 11595 89
imp 261 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
* 833 142
s 11605
+ 11606 1
= 11607 10951
imp 11608 89
all 11609
imp 11610 89
+ 10956 11605
= 17 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11611 11617
imp 11618 89
imp 11619 89
imp 10948 11620
imp 11621 89
imp 11622 89
imp 261 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
= 775 10951
imp 11632 89
all 11633
imp 11634 89
+ 10956 127
= 17 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11635 11641
imp 11642 89
imp 11643 89
imp 10948 11644
imp 11645 89
imp 11646 89
imp 261 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
= 2016 1
imp 11655 11656
imp 11631 11657
= 672 8028
imp 11659 89
all 11660
imp 11661 89
+ 8033 142
= 17 11663
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 11662 11668
imp 11669 89
imp 11670 89
imp 8024 11671
imp 11672 89
imp 11673 89
imp 261 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11048 119
imp 11682 11683
all 11684
imp 1039 6492
all 11686
all 11687
imp 11688 1114
imp 11689 89
imp 11690 89
imp 261 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11688 1071
imp 11700 89
imp 11701 89
imp 261 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 119
imp 11699 11711
all 11712
all 11713
* 479 1805
spec 1130 11715 3468
spec 11714 11715 11716
spec 11685 1862 11717
spec 11658 5 11718
imp 11533 2582
all 11720
all 11721
imp 11722 11593
imp 11723 89
imp 11724 89
imp 261 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 10932 2738
all 11734
all 11735
imp 11736 11644
imp 11737 89
imp 11738 89
imp 261 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 11655
imp 793 5350
all 11749
all 11750
imp 11751 884
imp 11752 89
imp 11753 89
imp 261 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 793 8021
all 11763
all 11764
imp 11765 884
imp 11766 89
imp 11767 89
imp 261 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11762 11776
all 11777
= 6913 5
imp 11779 89
all 11780
imp 11781 89
imp 793 11477
all 11783
all 11784
imp 11785 884
imp 11786 89
imp 11787 89
imp 261 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 895 11796
all 11797
all 11798
imp 11782 11799
spec 3212 479 3468
spec 11800 1805 11801
mp 10892 11802 3468
spec 11778 11715 11803
spec 11748 1862 11804
* 479 2569
= 184 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 2738
all 11811
all 11812
* 127 3101
s 11814
* 11815 5
s 11816
= 3041 11817
imp 11818 89
all 11819
imp 11820 89
* 1 11817
+ 11822 3039
= 17 11823
imp 11824 89
all 11825
imp 11826 89
imp 11827 89
imp 11821 11828
imp 11829 89
imp 11830 89
imp 11813 11831
imp 11832 89
imp 11833 89
imp 261 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
= 775 11122
imp 11843 89
all 11844
imp 11845 89
+ 11127 127
= 17 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11846 11852
imp 11853 89
imp 11854 89
imp 11119 11855
imp 11856 89
imp 11857 89
imp 261 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
* 479 2725
= 184 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 5350
all 11872
all 11873
* 127 3106
s 11875
* 11876 5
s 11877
= 3041 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 3039
= 17 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
imp 11891 89
imp 11874 11892
imp 11893 89
imp 11894 89
imp 261 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
all 11903
imp 11866 11904
spec 3073 1805 3468
spec 11905 1 11906
mp 3440 11907 3468
spec 11842 479 11908
mp 11733 11805 11909
mp 11604 11719 11910
* 5415 127
= 11295 1
* 127 6570
= 1 11107
= 11107 1
* 479 3039
= 11300 1
* 127 5415
= 11302 1779
refl 11919
law 11921
subst 11920 5415 6570 11338 11922
* 3042 142
* 5493 1
* 142 2018
= 11925 11926
* 1859 1
* 479 59
= 11928 11929
all 11930
spec 86 127 3468
spec 11931 479 11932
spec 11927 142 11933
* 479 127
* 11935 142
= 11319 5531
spec 11336 127 11337
refl 11936
law 11939
subst 11937 11935 3042 11938 11940
= 1 11319
* 11318 1
* 281 1779
= 11943 11944
spec 8339 127 8340
spec 11945 142 11946
subst 11942 11936 11917 11947 11940
subst 11918 11936 11924 11941 11948
subst 11918 11924 11919 11934 11949
subst 11918 11919 11914 11923 11950
= 11107 2018
spec 10793 127 10794
refl 11715
law 11954
subst 11952 1805 3039 11953 11955
subst 11916 11917 11914 11951 11956
subst 11915 11715 11914 11957 11955
* 6570 127
= 11344 1
* 142 3042
= 11346 1
* 3039 479
* 6570 1
* 142 1862
= 11964 11965
spec 11931 142 11932
spec 11966 479 11967
* 1805 479
= 11354 8400
refl 11969
law 11971
subst 11970 1805 3039 11953 11972
= 1 11354
* 5415 1
* 479 1779
= 11975 11976
spec 11314 127 11315
spec 11977 479 11978
subst 11974 11969 11961 11979 11972
subst 11962 11969 11963 11973 11980
subst 11962 11963 11914 11968 11981
* 142 11935
= 11368 1862
refl 11983
law 11985
subst 11984 11935 3042 11938 11986
spec 11351 127 11352
subst 11960 11983 11961 11987 11988
subst 11960 11961 11914 11982 11989
= 11295 4167
refl 11912
law 11992
subst 11991 5415 6570 11338 11993
subst 11913 11959 11914 11990 11994
subst 11913 11914 11715 11958 11995
subst 10792 11912 11715 11996 3468
mp 11577 11911 11997
= 1 2016
spec 11336 1 11337
refl 1862
law 12001
subst 11999 1862 5531 12000 12002
= 1779 69
imp 12004 89
all 12005
imp 12006 89
imp 11387 12007
= 1862 17
imp 12009 89
all 12010
imp 12011 89
= 1862 69
imp 12013 89
all 12014
imp 12015 89
imp 12012 12016
all 12017
spec 379 17 3468
spec 12018 1 12019
spec 12008 479 12020
imp 11866 2245
imp 11429 12022
imp 5381 1306
imp 3829 12024
all 12025
* 4645 629
= 184 12027
imp 12028 89
all 12029
imp 12030 89
= 59 4902
imp 12032 89
all 12033
imp 12034 89
imp 12035 291
all 12036
imp 12037 311
imp 12037 89
imp 12039 325
imp 12040 89
imp 12038 12041
imp 12042 89
imp 280 12043
imp 12031 12044
all 12045
all 12046
* 1186 479
s 12048
* 12049 5
s 12050
= 775 12051
imp 12052 89
all 12053
imp 12054 89
* 1 12051
+ 12056 127
= 17 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12055 12062
imp 12063 89
imp 12064 89
imp 12047 12065
imp 12066 89
imp 12067 89
imp 261 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 1306
imp 3100 12077
all 12078
all 12079
spec 12080 127 3468
spec 12026 17 12081
spec 12023 1 12082
mp 9707 12083 3468
mp 3440 12084 3468
mp 1754 12021 12085
subst 2245 5531 1862 12003 12086
subst 2245 1862 5 11998 12087
mp 372 3468 12088
intro 12089
mp 10893 11529 12090
intro 12091
dne 12092
mp 372 3468 12093
intro 12094
gen 12095
mp 10869 10888 12096
intro 12097
dne 12098
intro 12099
intro 12100
gen 12101
gen 12102
gen 12103
subst 3243 59 17 3468 12104
intro 12105
imp 1635 3243
spec 12107 1 3468
mp 534 12108 8450
mp 3243 12106 12109
intro 12110
mp 207 12111 8467
mp 10867 3468 12112
intro 12113
gen 12114
mp 397 3468 12115
intro 12116
dne 12117
intro 12118
mp 398 12119 8481
intro 12120
mp 1489 12121 8489
intro 12122
mp 2161 12123 3468
mp 10862 3468 12124
intro 12125
gen 12126
mp 2163 5195 12127
intro 12128
dne 12129
mp 3243 3468 12130
intro 12131
imp 9707 5122
imp 3741 5124
all 12134
imp 1039 3799
all 12136
all 12137
imp 12138 1114
imp 12139 89
imp 12140 89
imp 261 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12138 1071
imp 12150 89
imp 12151 89
imp 261 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
all 12158
imp 12159 89
imp 12160 119
imp 12149 12161
all 12162
all 12163
spec 1130 17 3468
spec 12164 17 12165
spec 12135 5 12166
spec 12133 1 12167
mp 3100 12168 3468
subst 8572 3487 17 4365 3468
mp 3269 12169 12170
subst 1754 5 1 12171 9677
intro 12172
intro 12173
gen 12174
gen 12175
gen 12176
subst 3243 51 1 5007 12177
mp 3243 3468 12178
intro 12179
mp 1483 12132 12180
intro 12181
dne 12182
mp 3243 3468 12183
intro 12184
spec 3237 1 3468
* 0 17
spec 49 17 3468
subst 8572 12187 0 12188 3468
mp 3236 12186 12189
subst 1170 1 0 12190 5006
spec 102 5 3468
subst 1754 0 1 12191 12192
intro 12193
intro 12194
gen 12195
gen 12196
gen 12197
subst 3243 0 1 8622 12198
mp 3243 3468 12199
intro 12200
mp 207 12185 12201
intro 12202
dne 12203
intro 12204
mp 534 12108 8761
intro 12206
gen 12207
mp 10819 12205 12208
intro 12209
gen 12210
intro 12211
gen 12212
mp 10829 10833 12213
mp 10820 10826 12214
mp 3244 10817 12215
intro 12216
spec 8662 1 8693
spec 8661 0 12218
mp 3236 12219 3468
mp 8633 12220 8696
intro 12221
gen 12222
mp 3238 12217 12223
intro 12224
imp 903 3119
all 12226
all 12227
imp 12228 923
imp 12229 89
imp 12230 89
imp 261 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 934 12239
all 12240
imp 3209 12241
all 12242
= 59 3101
imp 12244 89
all 12245
imp 12246 89
imp 12247 291
all 12248
imp 12249 311
imp 12249 89
imp 12251 325
imp 12252 89
imp 12250 12253
imp 12254 89
imp 280 12255
imp 265 12256
all 12257
all 12258
imp 12259 1021
imp 12260 89
imp 12261 89
imp 261 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 1032 12270
all 12271
ind 3209
imp 265 3119
all 12274
all 12275
imp 12276 1021
imp 12277 89
imp 12278 89
imp 261 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 1008 334
imp 12288 89
imp 12289 89
imp 261 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 8923 1021
imp 12299 89
imp 12300 89
imp 261 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 3647
imp 8934 12310
imp 8937 8648
imp 12312 89
imp 12313 89
imp 261 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 8948 119
imp 12322 12323
all 12324
imp 1283 1114
imp 12326 89
imp 12327 89
imp 261 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 1294 119
imp 12336 12337
all 12338
all 12339
spec 1130 5 3468
spec 12340 0 12341
spec 12325 0 12342
spec 12311 1 12343
spec 345 5 3468
mp 12298 12344 12345
mp 1032 12346 3468
spec 345 69 3468
subst 12287 0 1 12347 12348
intro 12349
gen 12350
mp 12272 12273 12351
imp 1082 89
all 12353
imp 3959 89
all 12355
imp 12356 89
spec 974 17 3468
spec 12357 5 12358
imp 1136 2582
all 12360
all 12361
= 672 1142
imp 12363 89
all 12364
imp 12365 89
+ 1147 142
= 17 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 12374 89
imp 12362 12375
imp 12376 89
imp 12377 89
imp 261 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 1039 2582
all 12387
all 12388
imp 12389 1071
imp 12390 89
imp 12391 89
imp 261 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 2788 2905
imp 12401 89
imp 12402 89
imp 261 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 1139 12375
imp 12412 89
imp 12413 89
imp 261 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 483 290
imp 285 12423
all 12424
imp 12425 1168
imp 12425 89
imp 12427 1170
imp 12428 89
imp 12426 12429
imp 12430 89
imp 2916 12431
imp 1280 12432
imp 3373 3799
all 12434
all 12435
imp 12436 3730
imp 12437 89
imp 12438 89
imp 261 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
= 184 4663
imp 12448 89
all 12449
imp 12450 89
imp 12451 3799
all 12452
all 12453
s 1132
* 12455 5
s 12456
= 775 12457
imp 12458 89
all 12459
imp 12460 89
* 1 12457
+ 12462 127
= 17 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 12461 12468
imp 12469 89
imp 12470 89
imp 12454 12471
imp 12472 89
imp 12473 89
imp 261 12474
imp 12475 89
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
imp 285 290
imp 996 12483
all 12484
imp 12485 1168
imp 12485 89
imp 12487 1170
imp 12488 89
imp 12486 12489
imp 12490 89
imp 12482 12491
imp 12447 12492
all 12493
imp 1136 4658
all 12495
all 12496
imp 12497 1156
imp 12498 89
imp 12499 89
imp 261 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 871 1083
all 12509
imp 12510 1168
imp 12510 89
imp 12512 1170
imp 12513 89
imp 12511 12514
imp 12515 89
imp 12508 12516
imp 8528 12517
all 12518
all 12519
spec 1179 127 3468
spec 12520 17 12521
spec 12494 1 12522
spec 12433 5 12523
mp 1082 12524 3468
mp 12422 12525 3468
mp 1088 3468 3468
intro 12527
intro 12528
mp 1090 12526 12529
intro 12530
dne 12531
mp 1087 12532 3468
subst 1589 5 1 12533 3664
= 59 3123
imp 12535 89
all 12536
imp 12537 89
imp 12538 1083
all 12539
imp 12540 89
imp 2741 3625
imp 12542 89
imp 12543 89
imp 261 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
= 59 3412
imp 12553 89
all 12554
imp 12555 89
imp 12556 12423
all 12557
imp 12558 89
imp 12559 12411
imp 12552 12560
imp 903 5350
all 12562
all 12563
imp 12564 923
imp 12565 89
imp 12566 89
imp 261 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12251 12575
imp 11762 12576
all 12577
spec 938 1805 3468
spec 12578 17 12579
spec 12561 1 12580
mp 12400 12581 3468
= 1779 5415
imp 12583 89
all 12584
imp 12585 89
= 1862 3123
imp 12587 89
all 12588
imp 12589 89
imp 12556 1336
all 12591
imp 285 1336
all 12593
imp 12592 12594
imp 12590 12595
imp 996 1336
all 12597
imp 2318 12598
imp 11396 12599
all 12600
spec 2324 127 3468
spec 12601 1805 12602
spec 12596 17 12603
= 3039 1805
spec 12584 142 3468
= 1 5415
refl 1805
law 12608
subst 12607 1805 3039 11953 12609
mp 12605 12606 12610
intro 12611
mp 12586 12604 12612
mp 12540 12613 3468
mp 1085 3468 12614
intro 12615
mp 12541 12582 12616
subst 12411 1 5 12534 12617
mp 12386 3468 12618
intro 12619
mp 1086 3468 3468
intro 12621
intro 12622
mp 1090 12526 12623
intro 12624
dne 12625
mp 1085 12626 3468
subst 1589 5 208 12627 3664
= 941 2791
imp 12629 89
all 12630
imp 12631 89
+ 2796 413
= 17 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
imp 12640 89
imp 2788 12641
imp 12642 89
imp 12643 89
imp 261 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12558 12652
imp 12552 12653
imp 12564 954
imp 12655 89
imp 12656 89
imp 261 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12249 12665
imp 11762 12666
all 12667
spec 969 1805 3468
spec 12668 17 12669
spec 12654 1 12670
mp 12400 12671 3468
imp 285 1083
all 12673
imp 12674 1087
imp 12675 89
imp 12540 12676
imp 12676 12540
imp 12678 89
imp 12677 12679
imp 12594 89
imp 12598 12681
imp 12682 89
imp 12592 12683
imp 12683 12592
imp 12685 89
imp 12684 12686
imp 12687 89
= 59 11578
imp 12689 89
all 12690
imp 12691 89
imp 12692 1336
all 12693
imp 871 1336
all 12695
imp 12696 2542
imp 12697 89
imp 12694 12698
imp 12698 12694
imp 12700 89
imp 12699 12701
imp 12702 89
all 12703
spec 2551 142 3468
spec 12704 127 12705
spec 12688 17 12706
mp 12678 3468 3468
intro 12708
intro 12709
mp 12680 12707 12710
intro 12711
dne 12712
= 1862 142
imp 12714 89
all 12715
imp 12716 89
= 2018 479
imp 12718 89
all 12719
imp 12720 89
imp 12594 12598
imp 12721 12722
imp 8000 89
all 12724
imp 12725 89
imp 2318 12696
imp 12726 12727
all 12728
spec 2324 142 3468
spec 12729 127 12730
spec 12723 17 12731
mp 12717 12732 3468
mp 1085 12733 3468
mp 12674 3468 12734
mp 1085 12735 3468
intro 12736
mp 12676 12713 12737
mp 12540 12672 12738
subst 12411 208 5 12628 12739
mp 12386 3468 12740
intro 12741
mp 1087 12620 12742
intro 12743
dne 12744
intro 12745
imp 1253 3625
imp 12747 89
imp 12748 89
imp 261 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 12552
spec 12758 1 3468
mp 1082 12759 3468
mp 12400 12746 12760
mp 12386 3468 12761
intro 12762
gen 12763
mp 12354 12359 12764
intro 12765
dne 12766
intro 12767
gen 12768
intro 12769
gen 12770
mp 12243 12352 12771
intro 12772
gen 12773
gen 12774
mp 3213 12225 12775
intro 12776
= 6572 3415
imp 12778 89
all 12779
imp 12780 89
+ 3420 6570
= 17 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12781 12787
imp 12788 89
imp 12789 89
imp 3411 12790
imp 12791 89
imp 12792 89
imp 261 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
+ 6095 17
= 42 12802
= 8 6109
= 5 2480
imp 12804 12805
spec 40 1 3468
spec 39 6095 12807
spec 12806 17 12808
= 1919 1
+ 2480 127
= 4162 12811
= 1 183
refl 6
law 12814
subst 12813 6 142 3468 12815
subst 7396 142 6 12816 7703
= 266 1
* 5043 17
* 4337 127
= 12820 1
+ 17 6095
spec 4342 6095 4343
+ 3487 6095
+ 3573 2480
+ 1 2480
= 12825 12826
refl 12824
law 12828
subst 12827 3487 17 4365 12829
* 4337 1
+ 55 70
= 12831 12832
spec 5047 5 5048
spec 12833 17 12834
subst 12821 12824 12822 12830 12835
subst 12821 12822 12802 12823 12836
= 266 4162
= 183 1
= 25 42
spec 15 5 3468
spec 12840 51 12841
= 1 4340
= 4340 1
= 4349 208
add0 5
law 12846
refl 3531
law 12848
subst 12845 3530 5 12847 12849
addS 5 0
law 12851
subst 12844 3531 6 12850 12852
refl 3525
law 12854
subst 12843 3525 6 12853 12855
subst 12839 3525 5043 12842 12856
* 6 17
refl 12858
law 12859
subst 12838 6 5043 12857 12860
subst 12818 12819 12802 12837 12861
subst 12812 6 142 12817 12862
imp 12717 89
imp 10912 89
imp 12721 89
= 4341 11935
imp 11866 12867
imp 11429 12868
imp 12866 12869
imp 12865 12870
= 6913 281
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
= 13 2016
imp 5381 12877
imp 3829 12878
imp 12876 12879
imp 11163 12880
all 12881
= 5423 127
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
= 13 7395
imp 12076 12888
imp 3100 12889
imp 12887 12890
imp 11164 12891
all 12892
all 12893
spec 3159 142 3468
spec 12894 127 12895
spec 12882 17 12896
spec 12871 1 12897
mp 9939 12898 3468
mp 12864 12899 3468
mp 9707 12900 3468
mp 3440 12901 3468
subst 12810 161 12802 12863 12902
mp 12803 12809 12903
subst 11866 1 6095 12904 3468
mp 12801 3468 12905
intro 12906
gen 12907
mp 10869 10888 12908
intro 12909
dne 12910
intro 12911
intro 12912
intro 12913
intro 12914
gen 12915
gen 12916
gen 12917
gen 12918
mp 3193 12777 12919
intro 12920
imp 3105 880
all 12922
all 12923
s 11318
+ 12925 1
= 12926 3126
imp 12927 89
all 12928
imp 12929 89
+ 3131 11318
= 17 12931
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 12930 12936
imp 12937 89
imp 12938 89
imp 12924 12939
imp 12940 89
imp 12941 89
imp 261 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
+ 127 142
s 12951
+ 12952 1
= 12953 3126
imp 12954 89
all 12955
imp 12956 89
+ 3131 12951
= 17 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12957 12963
imp 12964 89
imp 12965 89
imp 12924 12966
imp 12967 89
imp 12968 89
imp 261 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 3408 1052
all 12978
all 12979
+ 142 479
s 12981
+ 12982 1
= 12983 3415
imp 12984 89
all 12985
imp 12986 89
+ 3420 12981
= 17 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12987 12993
imp 12994 89
imp 12995 89
imp 12980 12996
imp 12997 89
imp 12998 89
imp 261 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 12980 3429
imp 13008 89
imp 13009 89
imp 261 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
+ 5 17
= 13019 1
imp 13018 13020
imp 13007 13021
imp 11116 1199
all 13023
all 13024
imp 13025 11136
imp 13026 89
imp 13027 89
imp 261 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13025 11855
imp 13037 89
imp 13038 89
imp 261 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 119
imp 13036 13048
all 13049
spec 12164 463 12165
spec 13050 13 13051
spec 13022 163 13052
= 672 3415
imp 13054 89
all 13055
imp 13056 89
+ 3420 142
= 17 13058
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
imp 13057 13063
imp 13064 89
imp 13065 89
imp 3411 13066
imp 13067 89
imp 13068 89
imp 261 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
= 2620 3415
imp 13078 89
all 13079
imp 13080 89
+ 3420 2618
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
imp 12980 13090
imp 13091 89
imp 13092 89
imp 261 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 3636 13101
imp 13077 13102
= 2620 11122
imp 13104 89
all 13105
imp 13106 89
+ 11127 2618
= 17 13108
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 13107 13113
imp 13114 89
imp 13115 89
imp 13025 13116
imp 13117 89
imp 13118 89
imp 261 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 4212 13127
imp 11147 13128
all 13129
* 2724 629
= 184 13131
imp 13132 89
all 13133
imp 13134 89
imp 13135 5350
all 13136
all 13137
* 833 479
s 13139
* 13140 5
s 13141
= 672 13142
imp 13143 89
all 13144
imp 13145 89
* 1 13142
+ 13147 142
= 17 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
imp 13155 89
imp 13138 13156
imp 13157 89
imp 13158 89
imp 261 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13135 3799
all 13168
all 13169
= 2620 13142
imp 13171 89
all 13172
imp 13173 89
+ 13147 2618
= 17 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13174 13180
imp 13181 89
imp 13182 89
imp 13170 13183
imp 13184 89
imp 13185 89
imp 261 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 12160 13194
imp 13167 13195
all 13196
all 13197
imp 10928 89
* 4754 833
= 59 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 291
all 13205
imp 13206 311
imp 13206 89
imp 13208 325
imp 13209 89
imp 13207 13210
imp 13211 89
imp 280 13212
imp 12031 13213
all 13214
all 13215
= 672 12051
imp 13217 89
all 13218
imp 13219 89
+ 12056 142
= 17 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13220 13226
imp 13227 89
imp 13228 89
imp 13216 13229
imp 13230 89
imp 13231 89
imp 261 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 12031 1052
all 13241
all 13242
= 2620 12051
imp 13244 89
all 13245
imp 13246 89
+ 12056 2618
= 17 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 89
imp 13243 13256
imp 13257 89
imp 13258 89
imp 261 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 1082 13267
imp 13240 13268
all 13269
all 13270
all 13271
imp 13199 13272
imp 9939 13273
spec 2960 127 3468
spec 13274 17 13275
mp 3085 13276 3468
mp 3086 13277 3468
spec 13198 17 13278
spec 13130 1 13279
spec 13103 5 13280
mp 3151 13281 3468
mp 3100 13282 3468
mp 12977 13053 13283
= 5555 4057
imp 13285 89
all 13286
imp 13287 89
+ 4062 3042
= 17 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13288 13294
imp 13295 89
imp 13296 89
imp 4053 13297
imp 13298 89
imp 13299 89
imp 261 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
spec 4121 5 4122
mp 3100 13309 3468
spec 13308 127 13310
mp 12950 13284 13311
intro 13312
intro 13313
intro 13314
intro 13315
gen 13316
gen 13317
gen 13318
gen 13319
mp 3160 12921 13320
intro 13321
* 673 629
= 184 13323
imp 13324 89
all 13325
imp 13326 89
imp 13327 880
all 13328
all 13329
+ 539 1
* 499 5
s 13332
= 13331 13333
imp 13334 89
all 13335
imp 13336 89
* 1 13333
+ 13338 538
= 17 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13337 13344
imp 13345 89
imp 13346 89
imp 13330 13347
imp 13348 89
imp 13349 89
imp 261 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 3070 13358
all 13359
* 0 281
= 184 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 1005
all 13366
all 13367
s 8698
+ 13369 1
* 0 142
s 13371
* 13372 5
s 13373
= 13370 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 8698
= 17 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
imp 13387 89
imp 13368 13388
imp 13389 89
imp 13390 89
imp 261 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
ind 3070
imp 622 880
all 13401
all 13402
+ 13372 1
= 13404 3755
imp 13405 89
all 13406
imp 13407 89
+ 3760 13371
= 17 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 13408 13414
imp 13415 89
imp 13416 89
imp 13403 13417
imp 13418 89
imp 13419 89
imp 261 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
= 1 12187
refl 1967
law 13430
subst 13429 1967 0 8730 13431
= 1 1967
spec 49 1 3468
refl 48
law 13435
subst 13433 48 0 13434 13436
subst 12309 0 48 13437 12345
subst 13428 0 1967 13432 13438
mp 13399 13400 13439
* 671 479
s 13441
+ 13442 1
= 13443 3755
imp 13444 89
all 13445
imp 13446 89
+ 3760 13441
= 17 13448
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13447 13453
imp 13454 89
imp 13455 89
imp 8995 13456
imp 13457 89
imp 13458 89
imp 261 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
+ 17 4411
* 208 17
+ 127 4376
= 13470 1
+ 4411 17
* 6 127
= 1 13473
= 13473 1
* 246 17
* 5043 127
= 13477 1
spec 4342 4411 4343
+ 3487 4411
+ 3573 4376
+ 1 4376
= 13481 13482
refl 13480
law 13484
subst 13483 3487 17 4365 13485
spec 5047 1 5048
spec 5046 17 13487
subst 13478 13480 13468 13486 13488
subst 13478 13468 13472 13479 13489
= 13473 4162
refl 13469
law 13492
subst 13491 208 246 3552 13493
subst 13475 13476 13472 13490 13494
subst 13474 13469 13472 13495 13493
subst 13471 13472 13469 13496 13479
+ 800 6922
= 184 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 1052
all 13503
all 13504
+ 281 5493
s 13506
* 13507 5
s 13508
= 775 13509
imp 13510 89
all 13511
imp 13512 89
* 1 13509
+ 13514 127
= 17 13515
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 13513 13520
imp 13521 89
imp 13522 89
imp 13505 13523
imp 13524 89
imp 13525 89
imp 261 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
+ 5 64
* 208 5
= 12822 1
+ 64 5
= 1 12858
= 12858 1
* 246 5
= 12819 1
spec 12840 64 12841
+ 247 64
+ 1 6095
= 12824 13545
refl 13544
law 13547
subst 13546 247 5 8603 13548
spec 5046 5 13487
subst 13542 13544 13535 13549 13550
subst 13542 13535 13538 13543 13551
= 12858 4411
refl 13536
law 13554
subst 13553 208 246 3552 13555
subst 13540 13541 13538 13552 13556
subst 13539 13536 13538 13557 13555
subst 13537 13538 13536 13558 13543
= 184 6922
imp 13560 89
all 13561
imp 13562 89
imp 13563 1052
all 13564
all 13565
s 5493
* 13567 5
s 13568
= 775 13569
imp 13570 89
all 13571
imp 13572 89
* 1 13569
+ 13574 127
= 17 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13573 13580
imp 13581 89
imp 13582 89
imp 13566 13583
imp 13584 89
imp 13585 89
imp 261 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
= 3000 13509
imp 13595 89
all 13596
imp 13597 89
+ 13514 2998
= 17 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 89
imp 13505 13607
imp 13608 89
imp 13609 89
imp 261 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13594 13618
+ 833 281
= 184 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 1199
all 13625
all 13626
+ 281 127
s 13628
+ 13629 1
+ 629 142
s 13631
* 13632 5
s 13633
= 13630 13634
imp 13635 89
all 13636
imp 13637 89
* 1 13634
+ 13639 13628
= 17 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13638 13645
imp 13646 89
imp 13647 89
imp 13627 13648
imp 13649 89
imp 13650 89
imp 261 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 3959 13659
all 13660
imp 793 3799
all 13662
all 13663
imp 13664 884
imp 13665 89
imp 13666 89
imp 261 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
+ 1186 281
= 184 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 3799
all 13681
all 13682
+ 800 142
s 13684
* 13685 5
s 13686
= 3000 13687
imp 13688 89
all 13689
imp 13690 89
* 1 13687
+ 13692 2998
= 17 13693
imp 13694 89
all 13695
imp 13696 89
imp 13697 89
imp 13691 13698
imp 13699 89
imp 13700 89
imp 13683 13701
imp 13702 89
imp 13703 89
imp 261 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13675 13712
all 13713
all 13714
imp 3636 13715
spec 3029 17 3468
spec 13716 5 13717
mp 3100 13718 3468
spec 13661 4411 13719
spec 13619 64 13720
mp 3070 13721 3468
subst 13534 13535 13536 13559 13722
subst 13467 13468 13469 13497 13723
intro 13724
gen 13725
mp 13360 13440 13726
intro 13727
gen 13728
gen 13729
mp 3074 13322 13730
intro 13731
imp 903 1052
all 13733
all 13734
imp 13735 923
imp 13736 89
imp 13737 89
imp 261 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
+ 800 899
= 184 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 1052
all 13752
all 13753
+ 281 671
s 13755
* 13756 5
s 13757
= 3000 13758
imp 13759 89
all 13760
imp 13761 89
* 1 13758
+ 13763 2998
= 17 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13762 13769
imp 13770 89
imp 13771 89
imp 13754 13772
imp 13773 89
imp 13774 89
imp 261 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13746 13783
all 13784
imp 3026 13785
all 13786
+ 629 0
= 184 13788
imp 13789 89
all 13790
imp 13791 89
imp 13792 880
all 13793
all 13794
+ 479 0
s 13796
* 13797 5
s 13798
= 2620 13799
imp 13800 89
all 13801
imp 13802 89
* 1 13799
+ 13804 2618
= 17 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 13803 13810
imp 13811 89
imp 13812 89
imp 13795 13813
imp 13814 89
imp 13815 89
imp 261 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 12309 13824
all 13825
ind 3026
+ 800 0
= 184 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 1052
all 13833
all 13834
+ 281 0
s 13836
* 13837 5
s 13838
= 3000 13839
imp 13840 89
all 13841
imp 13842 89
* 1 13839
+ 13844 2998
= 17 13845
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13843 13850
imp 13851 89
imp 13852 89
imp 13835 13853
imp 13854 89
imp 13855 89
imp 261 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
all 13862
imp 13863 89
imp 8937 334
imp 13865 89
imp 13866 89
imp 261 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 8948 3647
imp 13875 13876
imp 265 1199
all 13878
all 13879
imp 13880 8648
imp 13881 89
imp 13882 89
imp 261 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13880 1021
imp 13892 89
imp 13893 89
imp 261 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 119
imp 13891 13903
all 13904
spec 12164 0 12165
spec 13905 0 13906
spec 13877 1 13907
mp 8934 13908 8989
mp 12309 13909 3468
+ 13797 1
= 13911 3755
imp 13912 89
all 13913
imp 13914 89
+ 3760 13796
= 17 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 13915 13921
imp 13922 89
imp 13923 89
imp 8995 13924
imp 13925 89
imp 13926 89
imp 261 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
= 1 4350
refl 4348
law 13937
subst 13936 4348 17 4354 13938
= 1 4348
refl 3530
law 13941
subst 13940 3530 5 12847 13942
subst 3636 5 3530 13943 3468
subst 13935 17 4348 13939 13944
subst 13864 0 1 13910 13945
intro 13946
gen 13947
mp 13826 13827 13948
imp 1294 89
all 13950
imp 13675 89
all 13952
imp 13953 89
spec 974 127 3468
spec 13954 5 13955
+ 833 1132
= 184 13957
imp 13958 89
all 13959
imp 13960 89
imp 13961 1199
all 13962
all 13963
+ 1204 1
+ 629 673
s 13966
* 13967 5
s 13968
= 13965 13969
imp 13970 89
all 13971
imp 13972 89
* 1 13969
+ 13974 1203
= 17 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13973 13980
imp 13981 89
imp 13982 89
imp 13964 13983
imp 13984 89
imp 13985 89
imp 261 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
+ 833 629
= 184 13995
imp 13996 89
all 13997
imp 13998 89
imp 13999 1199
all 14000
all 14001
+ 629 479
s 14003
* 14004 5
s 14005
= 13630 14006
imp 14007 89
all 14008
imp 14009 89
* 1 14006
+ 14011 13628
= 17 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
imp 14010 14017
imp 14018 89
imp 14019 89
imp 14002 14020
imp 14021 89
imp 14022 89
imp 261 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 12674 89
+ 1186 2781
= 184 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 3799
all 14038
all 14039
+ 629 127
s 14041
+ 14042 1
s 13747
* 14044 5
s 14045
= 14043 14046
imp 14047 89
all 14048
imp 14049 89
* 1 14046
+ 14051 14041
= 17 14052
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
imp 14050 14057
imp 14058 89
imp 14059 89
imp 14040 14060
imp 14061 89
imp 14062 89
imp 261 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 12674 209
imp 14032 119
imp 14073 89
imp 14072 14074
imp 1136 1199
all 14076
all 14077
imp 14078 12375
imp 14079 89
imp 14080 89
imp 261 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 1250 3799
all 14090
all 14091
imp 14092 1269
imp 14093 89
imp 14094 89
imp 261 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
imp 2785 3799
all 14104
all 14105
imp 14106 2905
imp 14107 89
imp 14108 89
imp 261 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 996 12423
all 14118
imp 14119 1168
imp 14119 89
imp 14121 1170
imp 14122 89
imp 14120 14123
imp 14124 89
imp 14117 14125
imp 14103 14126
imp 3373 4658
all 14128
all 14129
imp 14130 3730
imp 14131 89
imp 14132 89
imp 261 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 12451 4658
all 14142
all 14143
imp 14144 12471
imp 14145 89
imp 14146 89
imp 261 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 871 12483
all 14156
imp 14157 1168
imp 14157 89
imp 14159 1170
imp 14160 89
imp 14158 14161
imp 14162 89
imp 14155 14163
imp 14141 14164
all 14165
imp 1039 4767
all 14167
all 14168
imp 14169 1114
imp 14170 89
imp 14171 89
imp 261 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 1136 4767
all 14181
all 14182
imp 14183 1156
imp 14184 89
imp 14185 89
imp 261 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 1043 1083
all 14195
imp 14196 1168
imp 14196 89
imp 14198 1170
imp 14199 89
imp 14197 14200
imp 14201 89
imp 14194 14202
imp 14180 14203
all 14204
all 14205
spec 1179 142 3468
spec 14206 17 14207
spec 14166 1 14208
spec 14127 5 14209
mp 1294 14210 3468
mp 14089 14211 3468
mp 14073 3468 3468
intro 14213
intro 14214
mp 14075 14212 14215
intro 14216
dne 14217
mp 14032 14218 3468
subst 1589 5 1 14219 3664
imp 622 3799
all 14221
all 14222
+ 13632 1
= 14224 3755
imp 14225 89
all 14226
imp 14227 89
+ 3760 13631
= 17 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14228 14234
imp 14235 89
imp 14236 89
imp 14223 14237
imp 14238 89
imp 14239 89
imp 261 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
s 148
+ 142 183
= 2999 1
+ 51 1858
+ 479 413
= 1 14253
= 14253 1
+ 142 4337
+ 51 127
+ 479 14257
= 14258 1
+ 51 148
+ 51 2998
= 14261 246
+ 479 1
+ 1 479
= 14263 14264
spec 15 142 3468
spec 14265 17 14266
refl 14260
law 14268
subst 14262 148 1858 14267 14269
+ 479 246
+ 51 14263
= 14271 14272
+ 281 8
+ 281 1
+ 5 14275
= 14274 14276
all 14277
spec 34 142 3468
spec 14278 51 14279
spec 14273 17 14280
subst 14259 14260 14252 14270 14281
= 14253 14263
refl 14250
law 14284
subst 14283 183 4337 4372 14285
subst 14255 14256 14252 14282 14286
subst 14254 14250 14252 14287 14285
+ 1858 51
+ 127 479
+ 14290 51
= 14291 1
+ 51 142
+ 17 14293
+ 127 246
+ 51 128
= 14295 14296
+ 142 8
+ 5 143
= 14298 14299
all 14300
spec 34 17 3468
spec 14301 51 14302
spec 14297 142 14303
+ 142 51
+ 17 14305
+ 479 51
+ 127 14307
= 14308 128
spec 14265 51 14266
refl 14306
law 14311
subst 14309 14305 14293 14310 14312
+ 14290 1
+ 127 14263
= 14314 14315
+ 142 5
+ 14317 1
= 14318 14298
all 14319
spec 23 17 3468
spec 14320 142 14321
spec 14316 51 14322
subst 14292 14306 14294 14313 14323
subst 14292 14294 14252 14304 14324
s 1858
= 1 14291
+ 1858 0
s 14328
+ 14290 0
s 14330
= 14331 208
add0 1858
law 14333
refl 14329
law 14335
subst 14332 14328 1858 14334 14336
addS 1858 0
law 14338
subst 14292 14329 14326 14337 14339
refl 14289
law 14341
subst 14327 14289 14326 14340 14342
= 2999 208
refl 14249
law 14345
subst 14344 148 1858 14267 14346
subst 14251 14326 14289 14343 14347
subst 14251 14289 14252 14325 14348
subst 14251 14252 14250 14288 14349
+ 1186 800
s 14351
= 184 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 3799
all 14357
all 14358
s 1181
s 14360
* 14361 5
s 14362
= 775 14363
imp 14364 89
all 14365
imp 14366 89
* 1 14363
+ 14368 127
= 17 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14367 14374
imp 14375 89
imp 14376 89
imp 14359 14377
imp 14378 89
imp 14379 89
imp 261 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
refl 128
law 14389
= 59 1203
imp 14391 89
all 14392
imp 14393 89
imp 14394 290
imp 285 14395
all 14396
imp 14397 89
= 184 14351
imp 14399 89
all 14400
imp 14401 89
imp 14402 3799
all 14403
all 14404
* 14360 5
s 14406
= 775 14407
imp 14408 89
all 14409
imp 14410 89
* 1 14407
+ 14412 127
= 17 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 14411 14418
imp 14419 89
imp 14420 89
imp 14405 14421
imp 14422 89
imp 14423 89
imp 261 14424
imp 14425 89
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
= 59 14003
imp 14433 89
all 14434
imp 14435 89
imp 14436 290
imp 996 14437
all 14438
imp 14439 89
imp 14440 14388
imp 14432 14441
imp 903 4658
all 14443
all 14444
imp 14445 923
imp 14446 89
imp 14447 89
imp 261 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 875 14456
imp 5322 14457
all 14458
spec 938 142 3468
spec 14459 148 14460
spec 14442 128 14461
mp 14031 14462 3468
imp 14397 12674
imp 12674 14397
imp 14465 89
imp 14464 14466
+ 629 17
= 59 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 290
imp 996 14473
all 14474
imp 14475 12598
imp 12598 14475
imp 14477 89
imp 14476 14478
imp 14479 89
spec 2979 142 3468
spec 14480 17 14481
mp 14464 3468 3468
intro 14483
intro 14484
mp 14467 14482 14485
intro 14486
dne 14487
mp 14397 14488 3468
mp 12674 3468 14489
intro 14490
mp 14398 14463 14491
subst 14388 128 128 14390 14492
subst 14248 14249 14250 14350 14493
subst 14071 1 5 14220 14494
mp 13994 3468 14495
intro 14496
mp 14072 3468 3468
intro 14498
intro 14499
mp 14075 14212 14500
intro 14501
dne 14502
mp 12674 14503 3468
subst 1589 5 208 14504 3664
+ 629 671
s 14506
+ 14507 1
= 14508 3755
imp 14509 89
all 14510
imp 14511 89
+ 3760 14506
= 17 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14512 14518
imp 14519 89
imp 14520 89
imp 14223 14521
imp 14522 89
imp 14523 89
imp 261 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
s 128
+ 127 208
s 14317
= 14535 1
+ 51 4341
+ 142 6
= 1 14538
= 14538 1
+ 142 5043
= 14541 1
+ 51 14317
= 14543 246
+ 1 142
= 143 14545
spec 15 127 3468
spec 14546 1 14547
refl 14296
law 14549
subst 14544 128 4341 14548 14550
+ 142 246
+ 51 143
= 14552 14553
+ 479 8
+ 5 14263
= 14555 14556
all 14557
spec 34 127 3468
spec 14558 51 14559
spec 14554 1 14560
subst 14542 14296 14537 14551 14561
= 14538 143
refl 14534
law 14564
subst 14563 208 246 3552 14565
subst 14540 14295 14537 14562 14566
subst 14539 14534 14537 14567 14565
+ 4341 51
+ 5 142
+ 14570 51
= 14571 1
+ 1 14257
+ 5 246
= 14574 10303
spec 34 1 3468
spec 33 51 14576
spec 14575 127 14577
+ 1 4345
+ 5 14305
= 14580 8
spec 14546 51 14547
refl 14579
law 14583
subst 14581 4345 14257 14582 14584
+ 14570 1
= 14586 14299
spec 23 1 3468
spec 22 127 14588
spec 14587 51 14589
subst 14572 14579 14573 14585 14590
subst 14572 14573 14537 14578 14591
s 4341
= 1 14571
+ 4341 0
s 14595
+ 14570 0
s 14597
= 14598 208
add0 4341
law 14600
refl 14596
law 14602
subst 14599 14595 4341 14601 14603
addS 4341 0
law 14605
subst 14572 14596 14593 14604 14606
refl 14569
law 14608
subst 14594 14569 14593 14607 14609
= 14535 208
refl 14533
law 14612
subst 14611 128 4341 14548 14613
subst 14536 14593 14569 14610 14614
subst 14536 14569 14537 14592 14615
subst 14536 14537 14534 14568 14616
= 941 14363
imp 14618 89
all 14619
imp 14620 89
+ 14368 413
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14621 14627
imp 14628 89
imp 14629 89
imp 14359 14630
imp 14631 89
imp 14632 89
imp 261 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14439 14641
imp 14432 14642
imp 14445 954
imp 14644 89
imp 14645 89
imp 261 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 873 14654
imp 5322 14655
all 14656
spec 969 142 3468
spec 14657 148 14658
spec 14643 128 14659
mp 14031 14660 3468
mp 14465 3468 3468
intro 14662
intro 14663
mp 14467 14482 14664
intro 14665
dne 14666
mp 12674 14667 3468
mp 14397 14661 14668
subst 14388 14533 14534 14617 14669
subst 14532 14249 14250 14350 14670
subst 14071 208 5 14505 14671
mp 13994 3468 14672
intro 14673
mp 14032 14497 14674
intro 14675
dne 14676
intro 14677
imp 14092 3625
imp 14679 89
imp 14680 89
imp 261 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
= 14043 14407
imp 14690 89
all 14691
imp 14692 89
+ 14412 14041
= 17 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 14701 89
imp 14405 14702
imp 14703 89
imp 14704 89
imp 261 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14689 14713
spec 14714 1 3468
mp 1294 14715 3468
mp 14031 14678 14716
mp 13994 3468 14717
intro 14718
gen 14719
mp 13951 13956 14720
intro 14721
dne 14722
intro 14723
gen 14724
intro 14725
gen 14726
mp 13787 13949 14727
intro 14728
gen 14729
gen 14730
mp 3030 13732 14731
intro 14732
= 59 2618
imp 14734 89
all 14735
imp 14736 89
imp 14737 290
imp 608 14738
spec 14739 1 3468
mp 289 14740 3468
= 70 14317
imp 14742 89
all 14743
imp 14744 89
imp 1306 14745
imp 9716 14746
spec 2965 1 3468
spec 2964 17 14748
spec 14747 5 14749
mp 289 14750 3468
mp 398 14751 3468
mp 2970 14741 14752
intro 14753
intro 14754
gen 14755
intro 14756
mp 2974 3468 14757
spec 896 1 3468
mp 289 14759 3468
imp 14745 1306
imp 9716 14761
spec 1758 1 3468
spec 1757 17 14763
spec 14762 5 14764
mp 289 14765 3468
mp 2970 14766 3468
mp 398 14760 14767
intro 14768
intro 14769
gen 14770
intro 14771
mp 2975 14758 14772
intro 14773
gen 14774
gen 14775
mp 2980 14733 14776
intro 14777
= 1779 1232
imp 14779 89
all 14780
imp 14781 89
= 1862 2618
imp 14783 89
all 14784
imp 14785 89
* 142 8
= 14787 1232
spec 14784 8 3468
* 479 18
= 14790 1
+ 1777 1779
+ 4740 1859
= 14793 1
= 1871 143
refl 1789
law 14796
subst 14795 1779 17 3468 14797
+ 1 1859
= 14793 14799
refl 14792
law 14801
subst 14800 1777 127 3468 14802
subst 14794 1789 1232 14798 14803
* 479 25
+ 4740 1862
= 14805 14806
* 281 8
+ 2016 2018
= 14808 14809
all 14810
spec 74 142 3468
spec 14811 5 14812
spec 14807 1 14813
subst 14791 14792 1232 14804 14814
mp 14788 14789 14815
intro 14816
mp 14786 3468 14817
intro 14818
gen 14819
mp 11386 3468 14820
intro 14821
dne 14822
mp 14782 3468 14823
intro 14824
gen 14825
mp 371 3468 14826
intro 14827
dne 14828
intro 14829
intro 14830
gen 14831
gen 14832
gen 14833
mp 2966 14778 14834
intro 14835
* 833 1132
= 184 14837
imp 14838 89
all 14839
imp 14840 89
imp 14841 2582
all 14842
all 14843
* 629 673
s 14845
* 14846 5
s 14847
= 672 14848
imp 14849 89
all 14850
imp 14851 89
* 1 14848
+ 14853 142
= 17 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14852 14859
imp 14860 89
imp 14861 89
imp 14844 14862
imp 14863 89
imp 14864 89
imp 261 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14841 1052
all 14874
all 14875
= 2620 14848
imp 14877 89
all 14878
imp 14879 89
+ 14853 2618
= 17 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 14880 14886
imp 14887 89
imp 14888 89
imp 14876 14889
imp 14890 89
imp 14891 89
imp 261 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 1167 14900
imp 14873 14901
all 14902
all 14903
imp 2648 14904
all 14905
* 800 0
= 184 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 3119
all 14912
all 14913
* 281 0
s 14915
* 14916 5
s 14917
= 672 14918
imp 14919 89
all 14920
imp 14921 89
* 1 14918
+ 14923 142
= 17 14924
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14922 14929
imp 14930 89
imp 14931 89
imp 14914 14932
imp 14933 89
imp 14934 89
imp 261 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14911 880
all 14944
all 14945
= 2620 14918
imp 14947 89
all 14948
imp 14949 89
+ 14923 2618
= 17 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 14950 14956
imp 14957 89
imp 14958 89
imp 14946 14959
imp 14960 89
imp 14961 89
imp 261 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 12309 14970
imp 14943 14971
all 14972
all 14973
ind 2648
imp 12389 1114
imp 14976 89
imp 14977 89
imp 261 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
= 2620 1057
imp 14987 89
all 14988
imp 14989 89
+ 1062 2618
= 17 14991
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
imp 14990 14996
imp 14997 89
imp 14998 89
imp 1055 14999
imp 15000 89
imp 15001 89
imp 261 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 8948 15010
imp 14986 15011
all 15012
all 15013
* 5 0
* 17 0
= 1 15016
mul0 5
law 15018
refl 15015
law 15020
subst 15017 15015 0 15019 15021
= 1 18
= 13 5
imp 12276 8648
imp 15025 89
imp 15026 89
imp 261 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 265 2582
all 15036
all 15037
imp 15038 1021
imp 15039 89
imp 15040 89
imp 261 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 206
spec 1034 463 3468
spec 15050 5 15051
mp 15035 15052 3468
subst 1589 5 0 15053 3664
spec 3 1 3468
subst 15024 0 5 15054 15055
refl 8
law 15057
subst 15023 8 1 15056 15058
subst 8948 1 8 15059 3468
intro 15060
intro 15061
gen 15062
gen 15063
subst 15014 0 15015 15022 15064
mp 14974 14975 15065
= 127 208
imp 15067 89
all 15068
spec 213 17 3468
spec 5446 17 5447
mp 1705 15071 5449
mp 2556 3468 3468
intro 15073
intro 15074
mp 2561 3468 15075
intro 15076
dne 15077
mp 2556 15072 15078
mp 604 4180 15079
mp 3641 15080 4254
intro 15081
mp 2447 15070 15082
* 1186 2781
= 184 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 2738
all 15089
all 15090
* 800 899
s 15092
* 15093 5
s 15094
= 672 15095
imp 15096 89
all 15097
imp 15098 89
* 1 15095
+ 15100 142
= 17 15101
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 15099 15106
imp 15107 89
imp 15108 89
imp 15091 15109
imp 15110 89
imp 15111 89
imp 261 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
all 15118
imp 15119 89
imp 15088 1199
all 15121
all 15122
= 2620 15095
imp 15124 89
all 15125
imp 15126 89
+ 15100 2618
= 17 15128
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
imp 15127 15133
imp 15134 89
imp 15135 89
imp 15123 15136
imp 15137 89
imp 15138 89
imp 261 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
all 15145
imp 15146 89
imp 2916 15147
imp 15120 15148
all 15149
all 15150
imp 1039 5350
all 15152
all 15153
imp 15154 1114
imp 15155 89
imp 15156 89
imp 261 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 12138 14999
imp 15166 89
imp 15167 89
imp 261 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 12482 15176
imp 15165 15177
all 15178
all 15179
+ 163 208
* 127 6
+ 4411 6
* 1 183
= 15183 15184
subst 3079 127 208 3468 4481
+ 12858 6
= 15187 1
+ 1 13538
+ 51 15189
* 208 6
* 6 183
= 1 15192
= 15192 1
* 246 5043
* 5043 4337
= 15196 1
+ 1 64
+ 5043 15198
+ 5 6095
+ 4337 15200
= 15201 1
+ 5 15198
+ 51 15203
+ 17 15200
+ 51 15205
= 15206 246
= 15205 1
+ 1 13535
+ 5 12822
= 15210 8
refl 15209
law 15212
subst 15211 13535 13538 13543 15213
+ 127 8
+ 5 128
= 15215 15216
all 15217
spec 34 5 3468
spec 15218 1 15219
spec 32 64 15220
subst 15208 15209 15189 15214 15221
refl 15204
law 15223
subst 15207 15203 15189 15222 15224
+ 4337 1
+ 51 25
= 15226 15227
spec 10305 5 10306
spec 15228 15198 15229
subst 15202 15204 15190 15225 15230
* 51 5043
* 1 5043
+ 15232 15233
* 51 4337
* 5 4337
+ 15235 15236
= 15237 1
+ 5043 15233
+ 4337 15236
= 15240 15226
= 15236 1
+ 52 64
+ 9726 6095
= 15244 13545
refl 15243
law 15246
subst 15245 52 1 9779 15247
* 5 246
+ 9726 59
= 15249 15250
spec 74 1 3468
spec 73 51 15252
spec 15251 5 15253
subst 15242 15243 15198 15248 15254
refl 15239
law 15256
subst 15241 15233 15198 15255 15257
+ 1 15236
= 15237 15259
= 15235 1
+ 1415 247
+ 1415 3487
= 15263 1
+ 51 247
+ 51 3487
= 15266 246
refl 15265
law 15268
subst 15267 247 5 8603 15269
+ 1 3487
= 15263 15271
refl 15262
law 15273
subst 15272 1415 51 9077 15274
subst 15264 15265 5043 15270 15275
spec 9089 5 9095
subst 15261 15262 5043 15276 15277
refl 15234
law 15279
subst 15260 15232 5043 15278 15280
subst 15238 15239 15199 15258 15281
spec 5046 5043 13487
subst 15197 15234 15199 15282 15283
subst 15197 15199 15190 15231 15284
* 246 6
* 5043 183
= 15287 5044
refl 15286
law 15289
subst 15288 6 5043 12857 15290
= 15192 15184
refl 15191
law 15293
subst 15292 208 246 3552 15294
subst 15194 15286 15195 15291 15295
subst 15194 15195 15190 15285 15296
subst 15193 15191 15190 15297 15294
+ 13538 246
+ 12802 5043
= 15300 1
+ 51 13
+ 64 15302
+ 51 13019
+ 6095 15304
= 15305 1
+ 64 13
+ 51 15307
+ 6095 13019
+ 51 15309
= 15310 246
+ 6095 8
+ 5 6096
= 15312 15313
+ 2480 8
+ 5 6109
= 15315 15316
all 15317
spec 34 64 3468
spec 15318 1 15319
spec 15314 5 15320
refl 15308
law 15322
subst 15311 15307 15189 15321 15323
+ 6095 246
+ 51 6096
= 15325 15326
spec 15318 51 15319
spec 15327 13 15328
subst 15306 15308 15190 15324 15329
+ 64 14574
+ 17 5043
+ 6095 15332
= 15333 6096
= 15332 1
+ 51 18
= 15336 246
spec 12840 1 12841
refl 10303
law 15339
subst 15337 8 13 15338 15340
+ 17 246
= 15342 15227
spec 15218 51 15219
spec 15343 1 15344
subst 15335 10303 15302 15341 15345
refl 15331
law 15347
subst 15334 14574 15302 15346 15348
+ 12802 1
+ 6095 25
= 15350 15351
+ 2480 5
+ 15353 1
= 15354 15315
all 15355
spec 23 64 3468
spec 15356 5 15357
spec 15352 246 15358
subst 15301 15331 15303 15349 15359
subst 15301 15303 15190 15330 15360
+ 13538 208
+ 12802 6
= 15363 15350
refl 15362
law 15365
subst 15364 208 246 3552 15366
+ 1 6
= 15187 15368
+ 13536 208
refl 15370
law 15371
subst 15369 13536 13538 13557 15372
subst 15188 15362 15299 15367 15373
subst 15188 15299 15190 15361 15374
subst 15188 15190 15191 15298 15375
subst 15185 208 127 15186 15376
+ 5224 1132
= 184 15378
imp 15379 89
all 15380
imp 15381 89
imp 15382 5350
all 15383
all 15384
+ 2564 673
s 15386
* 15387 5
s 15388
= 672 15389
imp 15390 89
all 15391
imp 15392 89
* 1 15389
+ 15394 142
= 17 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 15393 15400
imp 15401 89
imp 15402 89
imp 15385 15403
imp 15404 89
imp 15405 89
imp 261 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15382 3799
all 15415
all 15416
= 2620 15389
imp 15418 89
all 15419
imp 15420 89
+ 15394 2618
= 17 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15421 15427
imp 15428 89
imp 15429 89
imp 15417 15430
imp 15431 89
imp 15432 89
imp 261 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 12482 15441
imp 15414 15442
all 15443
all 15444
imp 1814 15445
imp 5223 2738
all 15447
all 15448
= 672 5243
imp 15450 89
all 15451
imp 15452 89
+ 5248 142
= 17 15454
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 15453 15459
imp 15460 89
imp 15461 89
imp 15449 15462
imp 15463 89
imp 15464 89
imp 261 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
all 15471
imp 15472 89
imp 5223 1199
all 15474
all 15475
= 2620 5243
imp 15477 89
all 15478
imp 15479 89
+ 5248 2618
= 17 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
imp 15488 89
imp 15476 15489
imp 15490 89
imp 15491 89
imp 261 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
all 15498
imp 15499 89
imp 12757 15500
imp 15473 15501
all 15502
all 15503
= 7 281
imp 15505 89
all 15506
imp 15507 89
* 4645 800
+ 15509 1132
= 184 15510
imp 15511 89
all 15512
imp 15513 89
imp 15514 5397
all 15515
all 15516
* 1186 281
+ 15518 673
s 15519
* 15520 5
s 15521
= 672 15522
imp 15523 89
all 15524
imp 15525 89
* 1 15522
+ 15527 142
= 17 15528
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 15526 15533
imp 15534 89
imp 15535 89
imp 15517 15536
imp 15537 89
imp 15538 89
imp 261 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 2785 4658
all 15548
all 15549
imp 15550 2905
imp 15551 89
imp 15552 89
imp 261 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
imp 15514 4658
all 15562
all 15563
= 2620 15522
imp 15565 89
all 15566
imp 15567 89
+ 15527 2618
= 17 15569
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 15568 15574
imp 15575 89
imp 15576 89
imp 15564 15577
imp 15578 89
imp 15579 89
imp 261 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15561 15588
imp 15547 15589
all 15590
all 15591
imp 15508 15592
all 15593
imp 13198 15594
imp 12864 15595
imp 9939 15596
imp 11396 89
= 7 629
imp 15599 89
all 15600
imp 15601 89
+ 4902 1132
= 184 15603
imp 15604 89
all 15605
imp 15606 89
* 4857 1186
= 59 15608
imp 15609 89
all 15610
imp 15611 89
imp 15612 291
all 15613
imp 15614 311
imp 15614 89
imp 15616 325
imp 15617 89
imp 15615 15618
imp 15619 89
imp 280 15620
imp 15607 15621
all 15622
all 15623
+ 4924 673
s 15625
* 15626 5
s 15627
= 672 15628
imp 15629 89
all 15630
imp 15631 89
* 1 15628
+ 15633 142
= 17 15634
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
imp 15632 15639
imp 15640 89
imp 15641 89
imp 15624 15642
imp 15643 89
imp 15644 89
imp 261 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15607 1199
all 15654
all 15655
= 2620 15628
imp 15657 89
all 15658
imp 15659 89
+ 15633 2618
= 17 15661
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
imp 15660 15666
imp 15667 89
imp 15668 89
imp 15656 15669
imp 15670 89
imp 15671 89
imp 261 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 2916 15680
imp 15653 15681
all 15682
all 15683
imp 15602 15684
all 15685
imp 13271 15686
imp 15598 15687
imp 12865 15688
all 15689
spec 2954 127 3468
spec 15690 17 15691
spec 15597 5 15692
mp 3085 15693 3468
mp 3086 15694 3468
mp 15504 15695 3468
spec 15446 1 15696
spec 3517 127 3518
mp 3161 15698 15186
mp 1635 15697 15699
subst 15180 15181 15182 15377 15700
mp 15151 3468 15701
intro 15702
gen 15703
mp 15069 15083 15704
intro 15705
dne 15706
intro 15707
gen 15708
mp 14906 15066 15709
intro 15710
intro 15711
gen 15712
gen 15713
mp 2961 14836 15714
intro 15715
= 295 142
imp 15717 89
all 15718
imp 15719 89
+ 2854 12455
= 184 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 2738
all 15726
all 15727
+ 2863 1140
s 15729
* 15730 5
s 15731
= 672 15732
imp 15733 89
all 15734
imp 15735 89
* 1 15732
+ 15737 142
= 17 15738
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 15736 15743
imp 15744 89
imp 15745 89
imp 15728 15746
imp 15747 89
imp 15748 89
imp 261 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15725 1199
all 15758
all 15759
= 2620 15732
imp 15761 89
all 15762
imp 15763 89
+ 15737 2618
= 17 15765
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 15764 15770
imp 15771 89
imp 15772 89
imp 15760 15773
imp 15774 89
imp 15775 89
imp 261 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 2916 15784
imp 15757 15785
all 15786
all 15787
imp 15720 15788
imp 2948 15789
all 15790
+ 2564 51
= 184 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 2582
all 15797
all 15798
+ 2586 51
s 15800
* 15801 5
s 15802
= 672 15803
imp 15804 89
all 15805
imp 15806 89
* 1 15803
+ 15808 142
= 17 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 15807 15814
imp 15815 89
imp 15816 89
imp 15799 15817
imp 15818 89
imp 15819 89
imp 261 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15796 1052
all 15829
all 15830
= 2620 15803
imp 15832 89
all 15833
imp 15834 89
+ 15808 2618
= 17 15836
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 15835 15841
imp 15842 89
imp 15843 89
imp 15831 15844
imp 15845 89
imp 15846 89
imp 261 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 1167 15855
imp 15828 15856
all 15857
all 15858
imp 604 15859
ind 2948
imp 1039 2738
all 15862
all 15863
imp 15864 1114
imp 15865 89
imp 15866 89
imp 261 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
all 15873
imp 15874 89
imp 1283 14999
imp 15876 89
imp 15877 89
imp 261 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 2916 15886
imp 15875 15887
all 15888
all 15889
+ 70 51
s 163
= 15892 1
+ 51 4411
+ 163 51
= 1 15895
= 15895 1
+ 4411 51
= 4377 13482
spec 15 4411 3468
spec 15899 51 15900
= 15895 3522
refl 15891
law 15903
subst 15902 70 4411 4504 15904
subst 15897 15898 15894 15901 15905
subst 15896 15891 15894 15906 15904
s 4411
+ 4376 51
= 1 15909
= 15909 1
+ 4411 0
s 15912
+ 4376 0
s 15914
= 15915 208
add0 4411
law 15917
refl 15913
law 15919
subst 15916 15912 4411 15918 15920
addS 4411 0
law 15922
subst 15911 15913 15908 15921 15923
refl 15898
law 15925
subst 15910 15898 15908 15924 15926
= 15892 208
refl 517
law 15929
subst 15928 70 4411 4504 15930
subst 15893 15908 15898 15927 15931
subst 15893 15898 15894 15901 15932
subst 15893 15894 15891 15907 15933
imp 4591 2738
all 15935
all 15936
= 672 4612
imp 15938 89
all 15939
imp 15940 89
+ 4617 142
= 17 15942
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
imp 15941 15947
imp 15948 89
imp 15949 89
imp 15937 15950
imp 15951 89
imp 15952 89
imp 261 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 4591 1199
all 15962
all 15963
= 2620 4612
imp 15965 89
all 15966
imp 15967 89
+ 4617 2618
= 17 15969
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 15968 15974
imp 15975 89
imp 15976 89
imp 15964 15977
imp 15978 89
imp 15979 89
imp 261 15980
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 1294 15988
imp 15961 15989
all 15990
all 15991
= 184 4820
imp 15993 89
all 15994
imp 15995 89
imp 15996 2738
all 15997
all 15998
s 4610
* 16000 5
s 16001
= 672 16002
imp 16003 89
all 16004
imp 16005 89
* 1 16002
+ 16007 142
= 17 16008
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 16006 16013
imp 16014 89
imp 16015 89
imp 15999 16016
imp 16017 89
imp 16018 89
imp 261 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 14078 1156
imp 16028 89
imp 16029 89
imp 261 16030
imp 16031 89
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 15996 1199
all 16039
all 16040
= 2620 16002
imp 16042 89
all 16043
imp 16044 89
+ 16007 2618
= 17 16046
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 16045 16051
imp 16052 89
imp 16053 89
imp 16041 16054
imp 16055 89
imp 16056 89
imp 261 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16038 16065
imp 16027 16066
all 16067
all 16068
imp 15992 16069
imp 3086 16070
imp 3085 16071
imp 12012 89
imp 13135 4708
all 16074
all 16075
imp 16076 13156
imp 16077 89
imp 16078 89
imp 261 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
all 16085
imp 16086 89
imp 13135 1052
all 16088
all 16089
imp 16090 13183
imp 16091 89
imp 16092 89
imp 261 16093
imp 16094 89
imp 16095 89
all 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 1082 16101
imp 16087 16102
all 16103
all 16104
s 13131
= 184 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 4708
all 16111
all 16112
s 13140
* 16114 5
s 16115
= 672 16116
imp 16117 89
all 16118
imp 16119 89
* 1 16116
+ 16121 142
= 17 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16120 16127
imp 16128 89
imp 16129 89
imp 16113 16130
imp 16131 89
imp 16132 89
imp 261 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16110 1052
all 16142
all 16143
= 2620 16116
imp 16145 89
all 16146
imp 16147 89
+ 16121 2618
= 17 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16148 16154
imp 16155 89
imp 16156 89
imp 16144 16157
imp 16158 89
imp 16159 89
imp 261 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
imp 1167 16168
imp 16141 16169
all 16170
all 16171
imp 16105 16172
imp 16073 16173
imp 9939 16174
all 16175
spec 2720 17 3468
spec 16176 5 16177
spec 16072 1 16178
mp 2562 16179 3468
mp 2563 16180 3468
mp 2648 16181 3468
subst 15890 517 15891 15934 16182
intro 16183
mp 15860 15861 16184
s 15181
s 208
+ 163 16187
+ 161 6
s 16189
= 16190 1
+ 51 13482
+ 51 16192
+ 161 294
= 1 16194
= 16194 1
+ 4376 10300
+ 51 5043
+ 2475 16198
= 16199 1
+ 4376 246
+ 51 16201
+ 2475 5043
+ 51 16203
= 16204 246
= 16203 1
+ 51 4377
+ 2475 5
+ 51 16208
= 16209 246
+ 1 2475
= 4390 16211
spec 15 4376 3468
spec 16212 1 16213
refl 16207
law 16215
subst 16210 4377 13482 16214 16216
+ 2475 246
+ 51 4390
= 16218 16219
+ 3042 8
+ 5 6132
= 16221 16222
all 16223
spec 34 4376 3468
spec 16224 51 16225
spec 16220 1 16226
subst 16206 16207 16192 16217 16227
refl 16202
law 16229
subst 16205 16201 16192 16228 16230
spec 16220 246 16226
subst 16200 16202 16193 16231 16232
+ 4376 16187
+ 2475 294
= 16235 4390
= 294 1
+ 246 51
+ 5043 51
= 16239 1
+ 51 3522
+ 51 3525
= 16242 246
refl 16241
law 16244
subst 16243 3522 246 3524 16245
spec 10305 1 10306
spec 10304 51 16247
subst 16240 16241 10300 16246 16248
s 246
= 1 16239
+ 246 0
s 16252
+ 5043 0
s 16254
= 16255 208
add0 246
law 16257
refl 16253
law 16259
subst 16256 16252 246 16258 16260
addS 246 0
law 16262
subst 16240 16253 16250 16261 16263
refl 16238
law 16265
subst 16251 16238 16250 16264 16266
= 294 208
refl 16187
law 16269
subst 16268 208 246 3552 16270
subst 16237 16250 16238 16267 16271
subst 16237 16238 10300 16249 16272
refl 16234
law 16274
subst 16236 16187 10300 16273 16275
+ 1 294
= 16194 16277
spec 4168 5 4169
refl 16188
law 16280
subst 16278 163 4376 16279 16281
subst 16196 16234 16197 16276 16282
subst 16196 16197 16193 16233 16283
subst 16195 16188 16193 16284 16281
+ 16192 51
+ 5 2475
+ 51 16287
+ 16288 51
= 16289 1
+ 13482 51
+ 51 16291
+ 16287 51
+ 51 16293
= 16294 246
= 16293 1
+ 51 4376
+ 1 16297
spec 14575 4376 14577
+ 1 15909
+ 2475 51
+ 5 16301
= 16302 8
spec 16212 51 16213
refl 16300
law 16305
subst 16303 15909 16297 16304 16306
+ 16287 1
+ 5 4390
= 16308 16309
spec 22 4376 14588
spec 16310 51 16311
subst 16296 16300 16298 16307 16312
subst 16296 16298 16192 16299 16313
refl 16292
law 16315
subst 16295 16291 16192 16314 16316
+ 16288 1
+ 51 16308
= 16318 16319
spec 10305 13482 10306
spec 16320 51 16321
subst 16290 16292 16193 16317 16322
s 16192
= 1 16289
+ 16192 0
s 16326
+ 16288 0
s 16328
= 16329 208
add0 16192
law 16331
refl 16327
law 16333
subst 16330 16326 16192 16332 16334
addS 16192 0
law 16336
subst 16290 16327 16324 16335 16337
refl 16286
law 16339
subst 16325 16286 16324 16338 16340
= 16190 208
= 16189 1
+ 4376 208
+ 2475 6
= 16345 4390
refl 16344
law 16347
subst 16346 208 246 3552 16348
= 16189 15368
refl 15181
law 16351
subst 16350 163 4376 16279 16352
subst 16343 16344 16201 16349 16353
subst 16343 16201 16192 16228 16354
refl 16186
law 16356
subst 16342 15181 16192 16355 16357
subst 16191 16324 16286 16341 16358
subst 16191 16286 16193 16323 16359
subst 16191 16193 16188 16285 16360
+ 11935 183
= 59 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 290
imp 483 16367
all 16368
+ 11318 413
= 59 16370
imp 16371 89
all 16372
imp 16373 89
imp 16374 290
imp 285 16375
all 16376
+ 5224 2781
= 184 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 5350
all 16383
all 16384
+ 2564 899
s 16386
* 16387 5
s 16388
= 672 16389
imp 16390 89
all 16391
imp 16392 89
* 1 16389
+ 16394 142
= 17 16395
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 16393 16400
imp 16401 89
imp 16402 89
imp 16385 16403
imp 16404 89
imp 16405 89
imp 261 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
imp 16382 3799
all 16415
all 16416
= 2620 16389
imp 16418 89
all 16419
imp 16420 89
+ 16394 2618
= 17 16422
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 16421 16427
imp 16428 89
imp 16429 89
imp 16417 16430
imp 16431 89
imp 16432 89
imp 261 16433
imp 16434 89
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 12160 16441
imp 16414 16442
all 16443
all 16444
s 16378
= 184 16446
imp 16447 89
all 16448
imp 16449 89
imp 16450 5350
all 16451
all 16452
s 16387
* 16454 5
s 16455
= 672 16456
imp 16457 89
all 16458
imp 16459 89
* 1 16456
+ 16461 142
= 17 16462
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 16460 16467
imp 16468 89
imp 16469 89
imp 16453 16470
imp 16471 89
imp 16472 89
imp 261 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16450 3799
all 16482
all 16483
= 2620 16456
imp 16485 89
all 16486
imp 16487 89
+ 16461 2618
= 17 16489
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16488 16494
imp 16495 89
imp 16496 89
imp 16484 16497
imp 16498 89
imp 16499 89
imp 261 16500
imp 16501 89
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
imp 12160 16508
imp 16481 16509
all 16510
all 16511
imp 16445 16512
imp 16377 16513
imp 1250 5397
all 16515
all 16516
imp 16517 1269
imp 16518 89
imp 16519 89
imp 261 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
all 16526
imp 16527 89
imp 1250 4658
all 16529
all 16530
imp 16531 2765
imp 16532 89
imp 16533 89
imp 261 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 8539 16542
imp 16528 16543
all 16544
all 16545
imp 2785 5397
all 16547
all 16548
imp 16549 2805
imp 16550 89
imp 16551 89
imp 261 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
imp 15550 2832
imp 16561 89
imp 16562 89
imp 261 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 8539 16571
imp 16560 16572
all 16573
all 16574
imp 16546 16575
imp 998 16576
all 16577
imp 1250 15621
all 16579
all 16580
imp 16581 1269
imp 16582 89
imp 16583 89
imp 261 16584
imp 16585 89
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
imp 16592 2777
all 16593
all 16594
imp 2785 15621
all 16596
all 16597
imp 16598 2805
imp 16599 89
imp 16600 89
imp 261 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
imp 16609 2844
all 16610
all 16611
imp 16595 16612
imp 873 16613
all 16614
all 16615
spec 2852 127 3468
spec 16616 17 16617
spec 16578 15181 16618
spec 16514 6 16619
= 1862 16362
imp 16621 89
all 16622
imp 16623 89
+ 296 1
= 16625 183
imp 16626 89
all 16627
imp 16628 89
spec 196 6 3468
= 14263 183
imp 16631 89
all 16632
imp 16633 89
= 16625 479
imp 16635 89
all 16636
imp 16637 89
= 941 281
imp 16639 89
all 16640
imp 16641 89
= 14275 5
imp 16643 89
all 16644
imp 16645 89
= 941 5
imp 16647 89
all 16648
imp 16649 89
imp 16646 16650
imp 16642 16651
+ 907 1
= 16653 17
imp 16654 89
all 16655
imp 16656 89
= 16653 5
imp 16658 89
all 16659
imp 16660 89
imp 123 16661
imp 16657 16662
all 16663
spec 140 294 3468
spec 16664 142 16665
spec 16652 6 16666
mp 16638 16667 3468
= 6 0
imp 16669 89
= 1862 183
imp 16671 89
all 16672
imp 16673 89
= 2018 5
imp 16675 89
all 16676
imp 16677 89
imp 207 16646
imp 16678 16679
spec 1309 142 3468
spec 16680 6 16681
= 1862 11935
imp 16683 89
all 16684
imp 16685 89
= 2018 11318
imp 16687 89
all 16688
imp 16689 89
+ 11318 5
= 2018 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 16678
imp 16690 16696
= 6913 18
imp 16698 89
all 16699
imp 16700 89
imp 16701 11782
imp 12726 16702
all 16703
spec 1758 142 3468
spec 16704 161 16705
spec 16697 6 16706
= 161 161
spec 16684 17 3468
refl 161
law 16710
mp 16708 16709 16711
intro 16712
mp 16686 16707 16713
mp 16624 16714 3468
mp 16674 16682 16715
nz 5
law 16717
mp 16670 16716 16718
mp 16634 16668 16719
mp 16629 16630 16720
intro 16721
mp 9936 3468 3468
intro 16723
intro 16724
mp 9938 3468 16725
intro 16726
dne 16727
spec 9935 1 16728
mp 483 16729 3468
mp 1483 16730 3468
subst 16374 1 142 16731 3468
mp 16624 16722 16732
intro 16733
dne 16734
intro 16735
intro 16736
gen 16737
mp 16369 16620 16738
= 7 294
imp 16740 89
all 16741
imp 16742 89
= 184 296
imp 16744 89
all 16745
imp 16746 89
= 16625 5
imp 16748 89
all 16749
imp 16750 89
imp 16751 201
imp 16747 16752
spec 3510 16187 3512
spec 16753 127 16754
spec 190 1 3468
spec 189 208 16756
mp 117 16757 7096
mp 16743 16755 16758
mp 15720 16759 3468
mp 1635 3468 16760
mp 2947 16739 16761
subst 15180 16186 16188 16361 16762
intro 16763
intro 16764
gen 16765
mp 15791 16185 16766
intro 16767
intro 16768
intro 16769
gen 16770
gen 16771
gen 16772
mp 2955 15716 16773
intro 16774
imp 3373 5350
all 16776
all 16777
imp 16778 4201
imp 16779 89
imp 16780 89
imp 261 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
spec 5414 127 5416
+ 479 142
s 16793
+ 16794 1
= 16795 12457
imp 16796 89
all 16797
imp 16798 89
+ 12462 16793
= 17 16800
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16799 16805
imp 16806 89
imp 16807 89
imp 12454 16808
imp 16809 89
imp 16810 89
imp 261 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
= 12953 3379
imp 16820 89
all 16821
imp 16822 89
+ 3384 12951
= 17 16824
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
imp 16823 16829
imp 16830 89
imp 16831 89
imp 12436 16832
imp 16833 89
imp 16834 89
imp 261 16835
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
= 184 4771
imp 16844 89
all 16845
imp 16846 89
imp 16847 4658
all 16848
all 16849
s 2781
* 16851 5
s 16852
= 775 16853
imp 16854 89
all 16855
imp 16856 89
* 1 16853
+ 16858 127
= 17 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16857 16864
imp 16865 89
imp 16866 89
imp 16850 16867
imp 16868 89
imp 16869 89
imp 261 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
= 13019 42
imp 12247 12483
all 16880
imp 16881 89
= 17 208
imp 16881 16883
imp 16882 1821
imp 16885 89
imp 16884 16886
imp 12451 5350
all 16888
all 16889
= 3377 12457
imp 16891 89
all 16892
imp 16893 89
+ 12462 479
= 17 16895
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16894 16900
imp 16901 89
imp 16902 89
imp 16890 16903
imp 16904 89
imp 16905 89
imp 261 16906
imp 16907 89
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
all 16912
imp 16913 89
imp 3786 5397
all 16915
all 16916
imp 16917 3818
imp 16918 89
imp 16919 89
imp 261 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16847 5397
all 16929
all 16930
imp 16931 16867
imp 16932 89
imp 16933 89
imp 261 16934
imp 16935 89
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 996 290
imp 3110 16943
all 16944
imp 16945 1168
imp 16945 89
imp 16947 1170
imp 16948 89
imp 16946 16949
imp 16950 89
imp 16942 16951
imp 16928 16952
imp 4644 5551
all 16954
all 16955
imp 16956 7621
imp 16957 89
imp 16958 89
imp 261 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
= 184 4874
imp 16968 89
all 16969
imp 16970 89
imp 16971 5551
all 16972
all 16973
s 4663
* 16975 5
s 16976
= 775 16977
imp 16978 89
all 16979
imp 16980 89
* 1 16977
+ 16982 127
= 17 16983
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
imp 16981 16988
imp 16989 89
imp 16990 89
imp 16974 16991
imp 16992 89
imp 16993 89
imp 261 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
imp 871 290
imp 2573 17003
all 17004
imp 17005 1168
imp 17005 89
imp 17007 1170
imp 17008 89
imp 17006 17009
imp 17010 89
imp 17002 17011
imp 16967 17012
all 17013
imp 1039 5627
all 17015
all 17016
imp 17017 1114
imp 17018 89
imp 17019 89
imp 261 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 17025 89
all 17026
imp 17027 89
imp 1136 5627
all 17029
all 17030
imp 17031 1156
imp 17032 89
imp 17033 89
imp 261 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 2729 1083
all 17043
imp 17044 1168
imp 17044 89
imp 17046 1170
imp 17047 89
imp 17045 17048
imp 17049 89
imp 17042 17050
imp 17028 17051
all 17052
all 17053
spec 1179 3123 3468
spec 17054 142 17055
spec 17014 1 17056
spec 16953 17 17057
mp 16789 17058 3468
mp 16914 17059 3468
mp 16885 3468 3468
intro 17061
intro 17062
mp 16887 17060 17063
intro 17064
dne 17065
= 2018 3412
imp 17067 89
all 17068
imp 17069 89
= 6913 3101
imp 17071 89
all 17072
imp 17073 89
imp 3110 1336
all 17075
imp 17076 12696
imp 17074 17077
= 5423 17
imp 17079 89
all 17080
imp 17081 89
imp 1043 1336
all 17083
imp 2318 17084
imp 17082 17085
all 17086
spec 2324 479 3468
spec 17087 3123 17088
spec 17078 142 17089
= 8324 3123
spec 17068 281 3468
= 1 3412
refl 3123
law 17094
subst 17093 3123 8324 8362 17095
mp 17091 17092 17096
intro 17097
mp 17070 17090 17098
mp 16881 17099 3468
mp 12485 3468 17100
intro 17101
mp 16882 17066 17102
subst 1663 17 1 17103 4236
refl 13
law 17105
subst 16879 1 17 17104 17106
imp 3786 4658
all 17108
all 17109
imp 17110 4446
imp 17111 89
imp 17112 89
imp 261 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 871 16943
all 17122
imp 17123 89
imp 17124 16878
imp 17121 17125
imp 793 4767
all 17127
all 17128
imp 17129 884
imp 17130 89
imp 17131 89
imp 261 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
imp 903 4767
all 17141
all 17142
imp 17143 923
imp 17144 89
imp 17145 89
imp 261 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 1047 17154
imp 17140 17155
all 17156
spec 938 479 3468
spec 17157 142 17158
spec 17126 13 17159
mp 16843 17160 3468
mp 12487 17161 3468
subst 16878 13 18 17107 17162
mp 16819 3468 17163
intro 17164
s 13
s 13019
= 17167 42
mp 16884 3468 3468
intro 17169
intro 17170
mp 16887 17060 17171
intro 17172
dne 17173
imp 14157 12487
imp 17175 89
imp 16881 17176
imp 17176 16881
imp 17178 89
imp 17177 17179
imp 12696 89
imp 17084 17181
imp 17182 89
imp 17076 17183
imp 17183 17076
imp 17185 89
imp 17184 17186
imp 17187 89
= 59 7040
imp 17189 89
all 17190
imp 17191 89
imp 17192 1336
all 17193
imp 1190 1336
all 17195
imp 17196 2542
imp 17197 89
imp 17194 17198
imp 17198 17194
imp 17200 89
imp 17199 17201
imp 17202 89
all 17203
spec 2551 281 3468
spec 17204 479 17205
spec 17188 142 17206
mp 17178 3468 3468
intro 17208
intro 17209
mp 17180 17207 17210
intro 17211
dne 17212
mp 14157 3468 3468
mp 12485 17214 3468
intro 17215
mp 17176 17213 17216
mp 16881 17174 17217
subst 1663 17 208 17218 4236
= 17167 1
+ 208 5
+ 6 17
= 1 17222
= 17222 1
+ 246 5
spec 10304 5 16247
= 17222 42
refl 17221
law 17228
subst 17227 208 246 3552 17229
subst 17224 17225 15302 17226 17230
subst 17223 17221 15302 17231 17229
+ 13 51
+ 13019 51
= 17234 1
+ 1 5043
spec 14575 5 14577
+ 1 3525
+ 5 4340
= 17239 8
refl 17238
law 17241
subst 17240 3525 5043 12842 17242
+ 13019 1
= 17244 31
spec 22 5 14588
spec 17245 51 17246
subst 17235 17238 17236 17243 17247
subst 17235 17236 15302 17237 17248
= 1 17234
+ 13 0
s 17251
+ 13019 0
s 17253
= 17254 208
add0 13
law 17256
refl 17252
law 17258
subst 17255 17251 13 17257 17259
addS 13 0
law 17261
subst 17235 17252 17166 17260 17262
refl 17233
law 17264
subst 17250 17233 17166 17263 17265
subst 17220 17233 15302 17249 17266
subst 17220 15302 17221 17232 17267
subst 17168 208 17 17219 17268
= 941 16853
imp 17270 89
all 17271
imp 17272 89
+ 16858 413
= 17 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17273 17279
imp 17280 89
imp 17281 89
imp 16850 17282
imp 17283 89
imp 17284 89
imp 261 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17123 17293
imp 17121 17294
imp 17143 954
imp 17296 89
imp 17297 89
imp 261 17298
imp 17299 89
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 1045 17306
imp 17140 17307
all 17308
spec 969 479 3468
spec 17309 142 17310
spec 17295 13 17311
mp 16843 17312 3468
mp 12485 17313 3468
subst 16878 17166 18 17269 17314
mp 16819 3468 17315
intro 17316
mp 12487 17165 17317
intro 17318
dne 17319
intro 17320
imp 14130 4201
imp 17322 89
imp 17323 89
imp 261 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
= 2620 3804
imp 17333 89
all 17334
imp 17335 89
+ 3809 2618
= 17 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 17336 17342
imp 17343 89
imp 17344 89
imp 17110 17345
imp 17346 89
imp 17347 89
imp 261 17348
imp 17349 89
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17332 17356
imp 16928 17357
imp 3786 4767
all 17359
all 17360
imp 17361 4446
imp 17362 89
imp 17363 89
imp 261 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 4644 4767
all 17373
all 17374
= 2620 4665
imp 17376 89
all 17377
imp 17378 89
+ 4670 2618
= 17 17380
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
imp 17379 17385
imp 17386 89
imp 17387 89
imp 17375 17388
imp 17389 89
imp 17390 89
imp 261 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 17372 17399
imp 16967 17400
all 17401
spec 17402 1 3468
spec 17358 5 17403
mp 16789 17404 3468
mp 14103 17405 3468
mp 16843 17321 17406
mp 16819 3468 17407
intro 17408
gen 17409
mp 16791 16792 17410
intro 17411
dne 17412
intro 17413
intro 17414
gen 17415
gen 17416
intro 17417
intro 17418
gen 17419
gen 17420
gen 17421
gen 17422
mp 2853 16775 17423
intro 17424
imp 15449 5257
imp 17426 89
imp 17427 89
imp 261 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 11762 89
all 17439
imp 17440 89
spec 974 1805 3468
spec 17441 161 17442
s 2854
= 184 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 1199
all 17449
all 17450
s 5241
* 17452 5
s 17453
= 16795 17454
imp 17455 89
all 17456
imp 17457 89
* 1 17454
+ 17459 16793
= 17 17460
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 17458 17465
imp 17466 89
imp 17467 89
imp 17451 17468
imp 17469 89
imp 17470 89
imp 261 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 12436 4201
imp 17480 89
imp 17481 89
imp 261 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
all 17491
spec 5325 127 5326
s 5224
= 184 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 3799
all 17499
all 17500
+ 281 479
s 17502
+ 17503 1
s 2649
* 17505 5
s 17506
= 17504 17507
imp 17508 89
all 17509
imp 17510 89
* 1 17507
+ 17512 17502
= 17 17513
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
imp 17511 17518
imp 17519 89
imp 17520 89
imp 17501 17521
imp 17522 89
imp 17523 89
imp 261 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
= 184 5224
imp 17533 89
all 17534
imp 17535 89
imp 17536 3799
all 17537
all 17538
* 2649 5
s 17540
= 2620 17541
imp 17542 89
all 17543
imp 17544 89
* 1 17541
+ 17546 2618
= 17 17547
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 17545 17552
imp 17553 89
imp 17554 89
imp 17539 17555
imp 17556 89
imp 17557 89
imp 261 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
* 4645 1186
s 17567
= 184 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 4658
all 17573
all 17574
s 17444
* 17576 5
s 17577
= 775 17578
imp 17579 89
all 17580
imp 17581 89
* 1 17578
+ 17583 127
= 17 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17582 17589
imp 17590 89
imp 17591 89
imp 17575 17592
imp 17593 89
imp 17594 89
imp 261 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
= 18 4341
= 59 2863
imp 17605 89
all 17606
imp 17607 89
imp 17608 290
imp 12247 17609
all 17610
imp 17611 89
= 127 6
imp 17611 17613
imp 17612 1820
imp 17615 89
imp 17614 17616
imp 17498 5350
all 17618
all 17619
= 4563 17507
imp 17621 89
all 17622
imp 17623 89
+ 17512 281
= 17 17625
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 17624 17630
imp 17631 89
imp 17632 89
imp 17620 17633
imp 17634 89
imp 17635 89
imp 261 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
all 17642
imp 17643 89
imp 17536 5350
all 17645
all 17646
= 672 17541
imp 17648 89
all 17649
imp 17650 89
+ 17546 142
= 17 17652
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 17651 17657
imp 17658 89
imp 17659 89
imp 17647 17660
imp 17661 89
imp 17662 89
imp 261 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
all 17669
imp 17670 89
= 184 17567
imp 17672 89
all 17673
imp 17674 89
imp 17675 5397
all 17676
all 17677
* 17444 5
s 17679
= 3377 17680
imp 17681 89
all 17682
imp 17683 89
* 1 17680
+ 17685 479
= 17 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17684 17691
imp 17692 89
imp 17693 89
imp 17678 17694
imp 17695 89
imp 17696 89
imp 261 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17572 5397
all 17706
all 17707
imp 17708 17592
imp 17709 89
imp 17710 89
imp 261 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
= 59 2564
imp 17720 89
all 17721
imp 17722 89
imp 17723 290
imp 3110 17724
all 17725
imp 17726 12813
imp 17726 89
imp 17728 1589
imp 17729 89
imp 17727 17730
imp 17731 89
imp 17719 17732
imp 17705 17733
* 4754 2724
= 184 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 5551
all 17740
all 17741
* 17494 5
s 17743
= 672 17744
imp 17745 89
all 17746
imp 17747 89
* 1 17744
+ 17749 142
= 17 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17748 17755
imp 17756 89
imp 17757 89
imp 17742 17758
imp 17759 89
imp 17760 89
imp 261 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
s 17735
= 184 17770
imp 17771 89
all 17772
imp 17773 89
imp 17774 5551
all 17775
all 17776
s 17494
* 17778 5
s 17779
= 775 17780
imp 17781 89
all 17782
imp 17783 89
* 1 17780
+ 17785 127
= 17 17786
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 17784 17791
imp 17792 89
imp 17793 89
imp 17777 17794
imp 17795 89
imp 17796 89
imp 261 17797
imp 17798 89
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 9949 290
imp 2573 17806
all 17807
imp 17808 1168
imp 17808 89
imp 17810 1170
imp 17811 89
imp 17809 17812
imp 17813 89
imp 17805 17814
imp 17769 17815
all 17816
spec 17054 11318 17055
spec 17817 5 17818
spec 17734 127 17819
mp 17671 17820 3468
mp 17644 17821 3468
mp 17615 3468 3468
intro 17823
intro 17824
mp 17617 17822 17825
intro 17826
dne 17827
= 6913 2586
imp 17829 89
all 17830
imp 17831 89
= 281 51
= 51 281
spec 9538 281 9539
mp 11156 3468 3468
intro 17836
intro 17837
mp 11162 3468 17838
intro 17839
dne 17840
mp 11156 17835 17841
subst 11157 281 51 3468 11291
mp 17834 17842 17843
intro 17844
= 6913 629
imp 17846 89
all 17847
imp 17848 89
imp 871 17609
= 6913 3412
imp 17851 89
all 17852
imp 17853 89
= 5423 3101
imp 17855 89
all 17856
imp 17857 89
imp 17076 17084
imp 17858 17859
= 5476 17
imp 17861 89
all 17862
imp 17863 89
imp 2318 17196
imp 17864 17865
all 17866
spec 2324 281 3468
spec 17867 3123 17868
spec 17860 11318 17869
= 3123 3123
spec 17852 479 3468
mp 17871 17872 17095
intro 17873
mp 17854 17870 17874
mp 17611 17875 3468
spec 17850 281 17876
spec 92 281 3468
mp 17849 17877 17878
mp 17832 17879 3468
mp 17833 17845 17880
intro 17881
= 11318 11318
spec 17830 142 3468
refl 11318
law 17885
mp 17883 17884 17886
intro 17887
mp 17832 17882 17888
intro 17889
mp 17612 17828 17890
subst 3079 127 5 17891 4481
= 18 25
imp 12485 16883
imp 12487 1821
imp 17895 89
imp 17894 17896
imp 12454 16903
imp 17898 89
imp 17899 89
imp 261 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 17110 3818
imp 17909 89
imp 17910 89
imp 261 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17123 1168
imp 17124 1170
imp 17921 89
imp 17920 17922
imp 17923 89
imp 16878 17924
imp 17919 17925
imp 17375 7621
imp 17927 89
imp 17928 89
imp 261 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 16971 4767
all 17938
all 17939
imp 17940 16991
imp 17941 89
imp 17942 89
imp 261 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 1043 17003
all 17952
imp 17953 1168
imp 17953 89
imp 17955 1170
imp 17956 89
imp 17954 17957
imp 17958 89
imp 17951 17959
imp 17937 17960
all 17961
imp 1039 4870
all 17963
all 17964
imp 17965 1114
imp 17966 89
imp 17967 89
imp 261 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 1136 4870
all 17977
all 17978
imp 17979 1156
imp 17980 89
imp 17981 89
imp 261 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 1190 1083
all 17991
imp 17992 1168
imp 17992 89
imp 17994 1170
imp 17995 89
imp 17993 17996
imp 17997 89
imp 17990 17998
imp 17976 17999
all 18000
all 18001
spec 1179 479 3468
spec 18002 142 18003
spec 17962 1 18004
spec 17926 17 18005
mp 17490 18006 3468
mp 17908 18007 3468
mp 17895 3468 3468
intro 18009
intro 18010
mp 17897 18008 18011
intro 18012
dne 18013
mp 12487 18014 3468
subst 1663 17 1 18015 4236
subst 17893 1 17 18016 15058
subst 17604 5 127 17892 18017
imp 996 17609
all 18019
imp 18020 89
imp 17675 4658
all 18022
all 18023
= 775 17680
imp 18025 89
all 18026
imp 18027 89
+ 17685 127
= 17 18029
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 18028 18034
imp 18035 89
imp 18036 89
imp 18024 18037
imp 18038 89
imp 18039 89
imp 261 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 871 17724
all 18049
imp 18050 89
imp 18051 17603
imp 18048 18052
spec 17157 11318 17158
spec 18053 8 18054
mp 17566 18055 3468
imp 285 16943
all 18057
imp 398 16943
all 18059
imp 12598 18060
spec 2329 142 3468
spec 18061 479 18062
imp 17608 16943
all 18064
= 1862 2586
imp 18066 89
all 18067
imp 18068 89
= 2018 2863
imp 18070 89
all 18071
imp 18072 89
imp 17723 1336
all 18074
imp 18075 12598
imp 18073 18076
spec 12729 11318 12730
spec 18077 479 18078
= 5493 11318
spec 18067 281 3468
= 1 2586
subst 18082 11318 5493 11321 17886
mp 18080 18081 18083
intro 18084
mp 18069 18079 18085
imp 398 17003
all 18087
imp 12696 18088
spec 2329 479 3468
spec 18089 11318 18090
mp 18020 18091 3468
mp 18065 18086 18092
mp 18058 18063 18093
mp 12485 3468 18094
intro 18095
mp 18021 18056 18096
subst 17603 8 1232 18018 18097
mp 17532 3468 18098
intro 18099
s 18
= 18101 4341
= 18101 25
mp 17894 3468 3468
intro 18104
intro 18105
mp 17897 18008 18106
intro 18107
dne 18108
mp 12485 18109 3468
subst 1663 17 208 18110 4236
= 18101 1
+ 5 208
+ 17 6
= 1 18114
= 18114 1
= 18114 25
refl 18113
law 18118
subst 18117 208 246 3552 18119
subst 18116 14574 15302 15346 18120
subst 18115 18113 15302 18121 18119
= 18101 208
refl 9
law 18124
subst 18123 8 13 15338 18125
subst 18112 17166 17233 17266 18126
subst 18112 17233 15302 17249 18127
subst 18112 15302 18113 18122 18128
subst 18103 208 17 18111 18129
subst 18102 5 127 17892 18130
= 941 17578
imp 18132 89
all 18133
imp 18134 89
+ 17583 413
= 17 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18135 18141
imp 18142 89
imp 18143 89
imp 17575 18144
imp 18145 89
imp 18146 89
imp 261 18147
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
imp 18050 18155
imp 18048 18156
spec 17309 11318 17310
spec 18157 8 18158
mp 17566 18159 3468
imp 398 17724
all 18161
imp 18075 18162
spec 2329 11318 3468
spec 18163 479 18164
imp 18058 89
imp 17123 18166
imp 18167 89
imp 18065 18168
imp 18168 18065
imp 18170 89
imp 18169 18171
imp 12598 89
imp 17084 18173
imp 18174 89
imp 18075 18175
imp 18175 18075
imp 18177 89
imp 18176 18178
imp 18179 89
spec 17204 142 17205
spec 18180 479 18181
mp 18170 3468 3468
intro 18183
intro 18184
mp 18172 18182 18185
intro 18186
dne 18187
mp 5454 3468 3468
intro 18189
intro 18190
mp 5456 3468 18191
intro 18192
dne 18193
spec 5453 1 18194
mp 871 18195 3468
mp 1483 18196 3468
subst 871 1 629 18197 3468
mp 5427 3468 18198
intro 18199
dne 18200
intro 18201
intro 18202
gen 18203
mp 17123 3468 18204
spec 18089 142 18090
mp 12485 18206 3468
mp 18058 18205 18207
intro 18208
mp 18168 18188 18209
mp 18065 18165 18210
mp 18020 18160 18211
subst 17603 9 1232 18131 18212
mp 17532 3468 18213
intro 18214
mp 12487 18100 18215
intro 18216
dne 18217
intro 18218
= 3000 17680
imp 18220 89
all 18221
imp 18222 89
+ 17685 2998
= 17 18224
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 18223 18229
imp 18230 89
imp 18231 89
imp 18024 18232
imp 18233 89
imp 18234 89
imp 261 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 17121 18243
imp 17705 18244
= 775 4665
imp 18246 89
all 18247
imp 18248 89
+ 4670 127
= 17 18250
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
imp 18249 18255
imp 18256 89
imp 18257 89
imp 17375 18258
imp 18259 89
imp 18260 89
imp 261 18261
imp 18262 89
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 17739 4767
all 18270
all 18271
= 2620 17744
imp 18273 89
all 18274
imp 18275 89
+ 17749 2618
= 17 18277
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
imp 18276 18282
imp 18283 89
imp 18284 89
imp 18272 18285
imp 18286 89
imp 18287 89
imp 261 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18269 18296
imp 17769 18297
all 18298
spec 18299 5 3468
spec 18245 1 18300
mp 17671 18301 3468
mp 17490 18302 3468
mp 17566 18219 18303
mp 17532 3468 18304
intro 18305
gen 18306
mp 17492 17493 18307
intro 18308
dne 18309
mp 17479 3468 18310
intro 18311
gen 18312
mp 17438 17443 18313
intro 18314
dne 18315
intro 18316
intro 18317
gen 18318
gen 18319
intro 18320
intro 18321
intro 18322
gen 18323
gen 18324
gen 18325
mp 2721 17425 18326
intro 18327
= 368 463
imp 18329 89
all 18330
imp 18331 89
= 1779 1805
imp 18333 89
all 18334
imp 18335 89
= 59 5415
imp 18337 89
all 18338
imp 18339 89
imp 18340 1336
all 18341
imp 483 1336
all 18343
imp 18342 18344
imp 18336 18345
imp 2318 12594
imp 12012 18347
all 18348
spec 2324 17 3468
spec 18349 69 18350
spec 18346 1 18351
= 69 69
spec 18330 5 3468
refl 69
law 18355
mp 18353 18354 18356
intro 18357
mp 18332 18352 18358
mp 2541 18359 3468
mp 2320 3468 18360
= 70 463
imp 18362 89
all 18363
imp 18364 89
= 368 1805
imp 18366 89
all 18367
imp 18368 89
imp 18342 2320
imp 18369 18370
imp 2318 18344
imp 11387 18372
all 18373
spec 2324 5 3468
spec 18374 69 18375
spec 18371 1 18376
= 6095 69
spec 18363 17 3468
= 1 463
spec 4502 5 4503
subst 18380 69 6095 18381 18356
mp 18378 18379 18382
intro 18383
mp 18365 18377 18384
mp 2541 18385 3468
mp 2318 18361 18386
intro 18387
intro 18388
mp 2545 3468 18389
imp 2539 289
imp 289 2539
imp 18392 89
imp 18391 18393
imp 398 12423
all 18395
imp 398 12483
all 18397
imp 18340 608
imp 608 18340
imp 18400 89
imp 18399 18401
imp 18402 89
imp 18398 18403
* 281 17
= 59 18405
imp 18406 89
all 18407
imp 18408 89
imp 18409 398
imp 398 18409
imp 18411 89
imp 18410 18412
imp 18413 89
imp 18060 18414
all 18415
spec 2534 127 3468
spec 18416 17 18417
spec 18404 1 18418
imp 289 12423
all 18420
imp 2320 2318
imp 2075 18422
spec 2324 1 3468
spec 2323 5 18424
spec 18423 127 18425
mp 398 18426 3468
imp 12594 18398
spec 2329 127 3468
spec 18428 5 18429
mp 2723 18430 3468
mp 18421 18427 18431
mp 18396 18419 18432
mp 18391 3468 3468
intro 18434
intro 18435
mp 18394 18433 18436
intro 18437
dne 18438
mp 2539 18439 3468
mp 289 14759 18440
mp 398 18441 3468
intro 18442
intro 18443
gen 18444
intro 18445
mp 2318 3468 3468
intro 18447
intro 18448
mp 2543 3468 18449
intro 18450
dne 18451
mp 2318 18446 18452
intro 18453
mp 2320 3468 3468
intro 18455
intro 18456
mp 2543 3468 18457
intro 18458
dne 18459
mp 2320 18454 18460
intro 18461
mp 2544 18462 3468
intro 18463
mp 2546 18390 18464
intro 18465
gen 18466
gen 18467
gen 18468
mp 2552 18328 18469
intro 18470
imp 2484 398
imp 398 2484
imp 18473 89
imp 18472 18474
= 59 3039
imp 18476 89
all 18477
imp 18478 89
imp 18479 289
imp 289 18479
imp 18481 89
imp 18480 18482
imp 18483 89
imp 18396 18484
= 59 161
imp 18486 89
all 18487
imp 18488 89
imp 18489 608
imp 608 18489
imp 18491 89
imp 18490 18492
imp 18493 89
imp 2327 18494
all 18495
spec 2523 5 3468
spec 18496 17 18497
spec 18485 1 18498
mp 2526 18499 3468
mp 18472 3468 3468
intro 18501
intro 18502
mp 18475 18500 18503
intro 18504
dne 18505
subst 1306 69 6095 18381 3468
mp 2484 18506 18507
intro 18508
mp 2527 3468 18509
= 70 163
imp 18511 89
all 18512
imp 18513 89
imp 2075 18514
spec 379 1 3468
spec 378 5 18516
spec 18515 17 18517
mp 398 18518 3468
subst 1306 6095 69 18382 18519
intro 18520
mp 2528 18510 18521
intro 18522
intro 18523
gen 18524
gen 18525
gen 18526
mp 2535 18471 18527
intro 18528
* 17 51
spec 53 17 3468
= 59 163
imp 18532 89
all 18533
imp 18534 89
imp 289 1324
imp 398 18536
all 18537
imp 18538 89
imp 2499 18539
imp 18540 89
imp 18541 89
imp 97 18542
imp 18543 89
= 55 127
imp 18545 89
all 18546
imp 18547 89
imp 608 1324
imp 289 18549
all 18550
imp 18551 89
imp 18548 18552
imp 18553 89
imp 18554 89
imp 2499 18555
imp 18556 89
= 59 5079
imp 18558 89
all 18559
imp 18560 89
imp 2539 18561
imp 18489 18562
imp 18557 18563
= 55 142
imp 18565 89
all 18566
imp 18567 89
imp 483 1324
imp 608 18569
all 18570
imp 18571 89
imp 18568 18572
imp 18573 89
imp 18574 89
imp 18548 18575
imp 18576 89
= 59 18530
imp 18578 89
all 18579
imp 18580 89
imp 2479 18581
imp 2484 18582
imp 18577 18583
all 18584
imp 285 608
imp 483 18586
all 18587
imp 18588 89
imp 2456 18589
imp 18590 89
imp 18591 89
imp 2460 18592
imp 18593 89
imp 2474 2484
imp 2479 18595
imp 18594 18596
all 18597
all 18598
spec 2491 1 3468
spec 2490 5 18600
spec 18599 51 18601
spec 18585 17 18602
spec 18564 1 18603
spec 2510 1 3468
spec 2509 5 18605
mp 2327 18606 3468
mp 18544 18604 18607
spec 18533 17 3468
mp 4496 18609 4507
intro 18610
mp 18535 18608 18611
mp 2515 18612 3468
subst 1306 18530 17 18531 18613
intro 18614
mp 2516 3468 18615
= 70 1777
imp 18617 89
all 18618
imp 18619 89
imp 9716 18620
spec 378 17 18516
spec 18621 5 18622
mp 289 18623 3468
intro 18624
mp 2517 18616 18625
intro 18626
intro 18627
gen 18628
gen 18629
gen 18630
mp 2524 18529 18631
intro 18632
spec 97 5 3468
mp 2499 3468 18634
spec 97 1 3468
mp 97 3468 18636
spec 2494 1 3468
spec 2493 51 18638
mp 398 14760 3468
mp 290 18639 18640
intro 18641
intro 18642
gen 18643
mp 2502 18637 18644
intro 18645
mp 2505 18635 18646
intro 18647
intro 18648
gen 18649
gen 18650
mp 2511 18633 18651
intro 18652
subst 1754 5 1 3468 9677
intro 18654
gen 18655
gen 18656
mp 2495 18653 18657
intro 18658
= 59 4054
imp 18660 89
all 18661
imp 18662 89
= 59 3042
imp 18664 89
all 18665
imp 18666 89
* 142 629
= 59 18668
imp 18669 89
all 18670
imp 18671 89
= 59 5493
imp 18673 89
all 18674
imp 18675 89
imp 18676 398
imp 18672 18677
all 18678
imp 18679 89
imp 18667 18680
imp 18681 89
imp 18682 89
imp 18663 18683
imp 18684 89
imp 18685 89
all 18686
= 59 4046
imp 18688 89
all 18689
imp 18690 89
imp 18691 2341
all 18692
imp 18693 89
imp 398 18694
imp 18695 89
imp 18696 89
imp 18672 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
spec 2436 4165 3468
spec 18702 4376 18703
= 70 3039
imp 18705 89
all 18706
imp 18707 89
= 368 3042
imp 18709 89
all 18710
imp 18711 89
= 368 4054
imp 18713 89
all 18714
imp 18715 89
mp 18682 3468 3468
intro 18717
intro 18718
mp 18684 3468 18719
intro 18720
dne 18721
mp 18679 3468 3468
intro 18723
intro 18724
mp 18681 18722 18725
intro 18726
dne 18727
spec 18678 17 18728
= 2470 2470
spec 18714 479 3468
refl 2470
law 18732
mp 18730 18731 18733
intro 18734
mp 18716 18729 18735
= 2475 2475
spec 18710 142 3468
refl 2475
law 18739
mp 18737 18738 18740
intro 18741
mp 18712 18736 18742
= 368 6570
imp 18744 89
all 18745
imp 18746 89
= 70 6570
imp 18748 89
all 18749
imp 18750 89
imp 1754 2245
imp 2366 18752
imp 1306 10928
imp 12012 18754
all 18755
spec 2158 17 3468
spec 18756 5 18757
spec 18753 3039 18758
= 368 5493
imp 18760 89
all 18761
imp 18762 89
= 368 18668
imp 18764 89
all 18765
imp 18766 89
= 59 3031
imp 18768 89
all 18769
imp 18770 89
imp 18771 289
imp 18691 18772
= 70 5493
imp 18774 89
all 18775
imp 18776 89
all 18773
imp 18778 89
imp 18777 18779
= 70 18668
imp 18781 89
all 18782
imp 18783 89
imp 18780 89
imp 18785 89
imp 18784 18786
mp 18785 3468 3468
intro 18788
intro 18789
mp 18787 3468 18790
intro 18791
dne 18792
mp 18778 3468 3468
intro 18794
intro 18795
mp 18780 18793 18796
intro 18797
dne 18798
spec 18773 17 18799
mp 18767 18800 3468
mp 18763 18801 3468
mp 372 18759 18802
= 59 8324
imp 18804 89
all 18805
imp 18806 89
* 4740 1
= 18808 1859
imp 18809 89
all 18810
imp 18811 89
imp 1306 18812
* 18405 1
= 18814 2016
imp 18815 89
all 18816
imp 18817 89
imp 1306 18818
all 18819
spec 2445 127 3468
spec 18820 1 18821
spec 18813 142 18822
imp 996 285
imp 871 18824
= 1862 281
imp 18826 89
all 18827
imp 18828 89
all 18825
imp 18830 89
imp 18829 18831
= 1862 629
imp 18833 89
all 18834
imp 18835 89
imp 18832 89
imp 18837 89
imp 18836 18838
mp 18837 3468 3468
intro 18840
intro 18841
mp 18839 3468 18842
intro 18843
dne 18844
mp 18830 3468 3468
intro 18846
intro 18847
mp 18832 18845 18848
intro 18849
dne 18850
spec 18825 1 18851
* 1777 1
= 18853 18668
imp 18854 89
all 18855
imp 18856 89
imp 2396 89
imp 1984 89
imp 18812 1306
imp 18859 18860
imp 18818 1306
imp 10898 18862
all 18863
spec 2451 127 3468
spec 18864 1 18865
spec 18861 281 18866
mp 18858 18867 3468
subst 4147 368 5 3468 4172
mp 18784 3468 3468
intro 18870
intro 18871
mp 18787 3468 18872
intro 18873
dne 18874
subst 18691 5 368 18869 18875
mp 18857 18868 18876
mp 996 18852 18877
= 18853 5493
imp 18879 89
all 18880
imp 18881 89
spec 18861 479 18866
mp 18858 18883 3468
mp 18777 3468 3468
intro 18885
intro 18886
mp 18780 18793 18887
intro 18888
dne 18889
subst 18771 5 368 18869 18890
mp 18882 18884 18891
mp 285 18878 18892
mp 483 18823 18893
subst 18807 368 5 3468 18894
mp 18751 18803 18895
mp 18747 3468 18896
intro 18897
gen 18898
mp 1753 18743 18899
intro 18900
dne 18901
mp 18708 3468 18902
intro 18903
gen 18904
mp 18687 18704 18905
intro 18906
dne 18907
mp 2484 3468 18908
intro 18909
= 1 2480
= 4162 0
subst 1589 5 0 3468 3664
subst 18912 0 5 18913 12188
refl 6095
law 18915
subst 18911 6095 0 18914 18916
spec 102 1 3468
subst 1306 0 6095 18917 18918
mp 2484 3468 18919
intro 18920
mp 1532 18910 18921
intro 18922
dne 18923
intro 18924
intro 18925
intro 18926
gen 18927
gen 18928
gen 18929
gen 18930
gen 18931
mp 2492 18659 18932
intro 18933
spec 370 1 3468
= 142 208
imp 18936 89
all 18937
spec 213 127 3468
mp 18858 18939 3468
= 163 17
* 163 208
= 18942 235
* 161 208
* 127 208
= 18944 18945
= 161 127
imp 18946 18947
* 11935 208
= 18949 236
= 11935 5
imp 18950 18951
all 18952
spec 244 163 3468
spec 18953 17 18954
spec 18948 1 18955
* 161 1
= 18957 368
* 161 479
= 18959 1
* 1805 5
* 5415 17
= 18962 1
spec 10793 17 10794
subst 18963 161 2475 18964 3468
* 5 3039
= 1 18962
* 3039 5
* 6570 17
= 18969 1
* 127 4165
* 142 2470
= 18972 1
* 4376 142
* 2475 1
* 17 1779
= 18975 18976
spec 7729 127 7730
spec 18977 142 18978
* 163 142
= 18959 5531
refl 18980
law 18982
subst 18981 163 4376 16279 18983
= 1 18959
* 142 70
= 18957 18986
spec 11931 5 11932
spec 18987 142 18988
subst 18985 18980 18971 18989 18983
subst 18973 18980 18974 18984 18990
subst 18973 18974 18966 18979 18991
* 127 1777
* 142 4740
= 18994 1779
spec 10793 5 10794
refl 18993
law 18997
subst 18995 1777 4165 18996 18998
spec 11966 5 11967
subst 18970 18993 18971 18999 19000
subst 18970 18971 18966 18992 19001
= 18962 4411
refl 18961
law 19004
subst 19003 1805 3039 11953 19005
subst 18963 18968 18966 19002 19006
subst 18967 18961 18966 19007 19005
subst 18960 18974 18966 18979 18984
subst 18960 18966 18961 19008 19009
subst 18960 18961 2475 18965 19010
subst 18958 142 208 3468 19011
mp 18943 18956 19012
mp 18941 3468 19013
intro 19014
gen 19015
mp 18938 18940 19016
intro 19017
dne 19018
mp 1303 18935 19019
intro 19020
mp 372 3468 19021
intro 19022
gen 19023
mp 2441 3468 19024
intro 19025
dne 19026
intro 19027
intro 19028
gen 19029
gen 19030
gen 19031
mp 2452 18934 19032
intro 19033
* 1805 1
= 19035 161
imp 19036 89
all 19037
imp 19038 89
spec 19037 1 3468
= 18961 1
* 127 70
* 142 163
= 19043 1779
refl 19042
law 19045
subst 19044 70 5 3468 19046
* 1 2480
= 1 19043
= 19043 1
* 127 4411
* 142 4376
= 19052 1
* 1 463
* 5 1805
= 19055 59
spec 4168 17 4169
refl 19054
law 19058
subst 19056 463 2480 19057 19059
* 4162 17
* 4165 1
* 5 1779
= 19062 19063
spec 85 127 6089
spec 19064 17 19065
* 368 17
* 1777 127
= 19068 4162
refl 19067
law 19070
subst 19069 368 4162 4170 19071
= 1 19068
* 142 59
= 18853 19074
spec 11931 1 11932
spec 19075 17 19076
subst 19073 19067 19051 19077 19071
subst 19053 19067 19061 19072 19078
subst 19053 19061 19054 19066 19079
subst 19053 19054 19048 19060 19080
subst 19044 70 4411 4504 19046
subst 19050 19051 19048 19081 19082
subst 19049 19042 19048 19083 19046
* 2480 1
= 18968 1
* 17 4162
= 18971 1
* 4411 127
spec 6088 127 6090
* 70 127
= 18980 4167
refl 19091
law 19093
subst 19092 70 4411 4504 19094
= 1 18980
all 19075
spec 86 17 3468
spec 19097 1 19098
spec 7728 127 19099
subst 19096 19091 19087 19100 19094
subst 19088 19091 19089 19095 19101
subst 19088 19089 19048 19090 19102
* 17 368
= 18993 368
refl 19104
law 19106
subst 19105 368 4162 4170 19107
* 3039 1
* 127 1779
= 19109 19110
spec 19097 127 19098
spec 19111 1 19112
subst 19086 19104 19087 19108 19113
subst 19086 19087 19048 19103 19114
= 18961 64
refl 2438
law 19117
subst 19116 463 2480 19057 19118
subst 19041 19085 19048 19115 19119
subst 19041 19048 19042 19084 19120
subst 19041 19042 163 19047 19121
mp 2439 19040 19122
intro 19123
mp 19039 3468 19124
intro 19125
gen 19126
mp 1305 3468 19127
intro 19128
dne 19129
intro 19130
gen 19131
gen 19132
gen 19133
mp 2446 19034 19134
intro 19135
imp 483 2341
all 19137
imp 19138 89
imp 398 19139
imp 19140 89
imp 19141 89
imp 608 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 4418 19147
= 25 142
imp 19149 89
all 19150
imp 19151 89
imp 19152 2431
all 19153
spec 2434 5 3468
spec 19154 5 19155
spec 19148 1 19156
spec 107 5 3468
mp 6140 19157 19158
gen 19159
gen 19160
mp 2437 19136 19161
intro 19162
= 25 413
imp 19164 89
all 19165
imp 19166 89
imp 19167 2431
all 19168
all 19169
imp 2434 19170
all 19171
= 25 0
imp 19173 89
all 19174
imp 19175 89
imp 19176 2431
all 19177
all 19178
ind 2434
imp 289 2331
all 19181
imp 19182 89
imp 92 19183
imp 19184 89
imp 19185 89
imp 398 19186
imp 19187 89
spec 2429 1 3468
imp 289 289
imp 398 19190
all 19191
imp 19192 89
imp 9670 19193
imp 19194 89
imp 19195 89
imp 1306 19196
imp 19197 89
spec 1745 5 3468
mp 19176 19199 3468
subst 1589 5 0 19200 3664
spec 2339 1 3468
subst 19198 0 5 19201 19202
mp 19188 19189 19203
intro 19204
intro 19205
gen 19206
gen 19207
mp 19179 19180 19208
imp 1630 1170
= 1665 17
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 534 19215
imp 19216 89
imp 604 19217
imp 19218 89
imp 19210 19219
imp 19220 89
imp 19221 89
all 19222
spec 1698 1 3468
spec 1697 5 19224
imp 2422 89
all 19226
imp 19227 89
imp 2389 89
all 19229
= 25 479
imp 19231 89
all 19232
imp 19233 89
imp 19234 2431
= 25 281
imp 19236 89
all 19237
imp 19238 89
imp 19239 2431
all 19240
spec 19241 1 3468
spec 19235 17 19242
= 7 671
imp 19244 89
all 19245
imp 19246 89
spec 382 1 3468
spec 381 127 19248
= 128 671
imp 19250 89
all 19251
imp 19252 89
imp 745 201
imp 2402 19254
spec 3510 17 3512
spec 19255 413 19256
mp 19218 3468 3468
intro 19258
intro 19259
mp 19220 3468 19260
intro 19261
dne 19262
mp 1630 3468 3671
intro 19264
mp 3642 3654 19265
mp 604 19263 19266
mp 534 3468 3468
intro 19268
intro 19269
mp 19216 19267 19270
intro 19271
dne 19272
mp 534 19257 19273
mp 19253 19274 3468
mp 19247 19249 19275
mp 478 19243 19276
imp 285 2373
all 19278
imp 19279 89
imp 608 19280
imp 19281 89
imp 19282 89
imp 483 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
spec 19286 1 3468
= 17 127
imp 1984 19290
+ 1862 127
= 19292 142
imp 19293 89
all 19294
imp 19295 89
imp 19296 89
imp 1804 19297
imp 19298 89
imp 1990 19299
imp 19300 89
imp 19291 19301
imp 19302 89
imp 285 398
imp 608 19304
all 19305
imp 19306 89
imp 483 19307
imp 19308 89
imp 19309 89
imp 289 19310
imp 19311 89
imp 19312 19285
imp 19303 19313
= 5 142
imp 10897 19315
+ 2018 17
= 19317 479
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 793 19322
imp 19323 89
imp 4433 19324
imp 19325 89
imp 19316 19326
imp 19327 89
imp 996 398
imp 289 19329
all 19330
imp 19331 89
imp 285 19332
imp 19333 89
imp 19334 89
imp 398 19335
imp 19336 89
imp 996 19304
all 19338
imp 19339 89
imp 483 19340
imp 19341 89
imp 19342 89
imp 285 19343
imp 19344 89
imp 19337 19345
imp 19328 19346
all 19347
= 281 0
imp 19349 2397
= 246 629
imp 19351 89
all 19352
imp 19353 89
+ 6913 17
= 19355 127
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 1039 19360
imp 19361 89
imp 19354 19362
imp 19363 89
imp 19350 19364
imp 19365 89
imp 871 398
imp 289 19367
all 19368
imp 19369 89
imp 996 19370
imp 19371 89
imp 19372 89
imp 398 19373
imp 19374 89
imp 871 2350
all 19376
imp 19377 89
imp 289 19378
imp 19379 89
imp 19380 89
imp 996 19381
imp 19382 89
imp 19375 19383
imp 19366 19384
all 19385
all 19386
spec 2427 127 3468
spec 19387 17 19388
spec 19348 5 19389
spec 19314 1 19390
mp 2414 19391 3468
mp 2389 19392 3468
mp 2422 19289 19393
intro 19394
mp 19288 3468 19395
intro 19396
gen 19397
mp 19230 19277 19398
intro 19399
dne 19400
mp 19228 3468 19401
intro 19402
gen 19403
mp 19223 19225 19404
intro 19405
dne 19406
mp 2431 3468 19407
intro 19408
subst 19198 0 5 18913 19202
mp 19188 19189 19410
intro 19411
mp 2431 3468 19412
intro 19413
mp 1532 19409 19414
intro 19415
dne 19416
intro 19417
gen 19418
gen 19419
intro 19420
gen 19421
mp 19172 19209 19422
mp 2435 19163 19423
intro 19424
imp 483 19304
all 19426
imp 19427 89
imp 483 19428
imp 19429 89
imp 19430 89
imp 608 19431
imp 19432 89
imp 19433 19285
imp 285 2341
all 19435
imp 19436 89
imp 398 19437
imp 19438 89
imp 19439 89
imp 483 19440
imp 19441 89
imp 289 19304
all 19443
imp 19444 89
imp 483 19445
imp 19446 89
imp 19447 89
imp 398 19448
imp 19449 89
imp 19442 19450
all 19451
spec 2361 17 3468
spec 19452 127 19453
spec 19434 1 19454
+ 142 1862
= 1935 19456
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
+ 142 2016
+ 479 2018
= 19464 19465
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19312 19433
imp 19472 19473
+ 479 7395
+ 127 6913
= 19475 19476
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 483 19329
all 19484
imp 19485 89
imp 285 19486
imp 19487 89
imp 19488 89
imp 608 19489
imp 19490 89
imp 19491 19337
imp 19483 19492
all 19493
+ 142 6928
+ 127 5423
= 19495 19496
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 608 19367
all 19504
imp 19505 89
imp 996 19506
imp 19507 89
imp 19508 89
imp 289 19509
imp 19510 89
imp 19511 19375
imp 19503 19512
all 19513
all 19514
spec 2394 127 3468
spec 19515 5 19516
spec 19494 17 19517
spec 19474 1 19518
imp 1984 1663
= 2004 142
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
imp 1814 19525
imp 19526 89
imp 1990 19527
imp 19528 89
imp 19520 19529
imp 19530 89
+ 17 2016
= 19532 19465
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
all 19537
imp 19538 89
imp 19531 19539
imp 1531 3079
= 1683 479
imp 19542 89
all 19543
imp 19544 89
imp 19545 89
imp 494 19546
imp 19547 89
imp 355 19548
imp 19549 89
imp 19541 19550
imp 19551 89
+ 281 368
= 1765 19553
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19552 19560
all 19561
spec 1856 17 3468
spec 19562 127 19563
spec 19540 5 19564
mp 2414 19565 3468
mp 19463 19519 19566
mp 2389 19567 3468
mp 2381 19455 19568
intro 19569
intro 19570
gen 19571
gen 19572
gen 19573
gen 19574
mp 2428 19425 19575
intro 19576
+ 127 69
+ 0 70
= 19578 19579
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
spec 1775 1 3468
spec 1774 5 19587
= 2085 19579
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
+ 142 70
= 19578 19596
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
+ 142 163
+ 479 368
= 19604 19605
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
+ 479 163
= 19613 1957
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
= 19604 1957
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19620 19627
imp 19612 19628
+ 479 1777
= 19630 1789
imp 19631 89
all 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
= 19630 1780
imp 19638 89
all 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 1787 19644
imp 19637 19645
all 19646
spec 1955 1 3468
spec 1954 5 19648
spec 19647 17 19649
spec 19629 0 19650
= 1765 19605
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19620 19658
spec 1799 1 3468
spec 1798 17 19660
spec 19659 5 19661
= 70 479
imp 19663 89
all 19664
imp 19665 89
+ 17 2018
= 2017 19667
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 19674 19620
imp 19666 19675
= 368 281
imp 19677 89
all 19678
imp 19679 89
+ 127 7395
+ 17 6913
= 19681 19682
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
all 19687
imp 19688 89
imp 19689 1787
imp 19680 19690
all 19691
spec 2371 1 3468
spec 2370 127 19693
spec 19692 17 19694
spec 19676 5 19695
mp 2378 3468 3468
intro 19697
intro 19698
mp 2380 3468 19699
intro 19700
dne 19701
mp 608 3468 3468
intro 19703
intro 19704
mp 2377 19702 19705
intro 19706
dne 19707
mp 608 19696 19708
mp 1879 19709 3468
mp 2093 19662 19710
mp 19603 19651 19711
spec 1891 1 3468
spec 1890 17 19713
mp 2380 3468 10144
intro 19715
dne 19716
mp 289 19714 19717
mp 19595 19712 19718
mp 19586 19588 19719
mp 398 3468 19720
mp 608 3468 19708
imp 285 289
imp 483 19723
all 19724
imp 19725 89
imp 19666 19726
imp 19727 89
imp 19728 89
imp 9716 19729
mp 19728 3468 3468
intro 19731
intro 19732
mp 19730 3468 19733
intro 19734
dne 19735
mp 19725 3468 3468
intro 19737
intro 19738
mp 19727 19736 19739
intro 19740
dne 19741
spec 19724 1 19742
+ 479 69
= 19744 19579
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
spec 1774 127 19587
= 19744 19596
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
+ 281 163
= 19760 19605
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
= 19760 1957
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19620 19774
imp 19767 19775
+ 629 1777
= 19777 1789
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
= 19777 1780
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 1787 19791
imp 19784 19792
all 19793
spec 1954 127 19648
spec 19794 17 19795
spec 19776 0 19796
+ 479 70
= 2085 19798
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
all 19803
imp 19804 89
spec 19659 127 19661
= 70 281
imp 19807 89
all 19808
imp 19809 89
= 19475 19682
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 19620
imp 19810 19818
= 368 629
imp 19820 89
all 19821
imp 19822 89
+ 127 6928
+ 17 5423
= 19824 19825
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
imp 19832 1787
imp 19823 19833
all 19834
spec 2370 142 19693
spec 19835 17 19836
spec 19819 127 19837
mp 483 19838 3468
+ 281 7395
= 19840 19682
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
+ 17 7395
+ 281 6913
= 19848 19849
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
all 19854
imp 19855 89
imp 19847 19856
+ 17 6928
= 19858 19496
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
imp 19832 19865
all 19866
spec 1799 142 3468
spec 19867 127 19868
spec 19857 17 19869
mp 2026 19870 3468
mp 19472 19839 19871
mp 19805 19806 19872
mp 19759 19797 19873
mp 289 19714 3468
mp 19595 19874 19875
mp 19751 19752 19876
mp 608 19743 19877
mp 483 19878 3468
intro 19879
intro 19880
gen 19881
mp 2383 19722 19882
intro 19883
mp 2386 19721 19884
intro 19885
intro 19886
intro 19887
gen 19888
gen 19889
gen 19890
gen 19891
mp 2395 19577 19892
intro 19893
+ 127 2018
= 19464 19895
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
+ 142 6913
= 19475 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
+ 281 6928
+ 479 5423
= 19911 19912
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
* 629 463
+ 479 19920
= 19921 19903
imp 19922 89
all 19923
imp 19924 89
spec 19917 69 3468
* 281 69
+ 142 19927
* 281 70
+ 127 19929
= 19928 19930
spec 19923 70 3468
= 19921 1
* 18405 5
+ 142 19934
* 7711 17
+ 479 19936
= 19937 1
+ 479 18405
= 19939 1
= 19464 1
+ 127 18814
* 7711 5
+ 142 19943
= 19944 1
* 17 281
* 1 19946
+ 19947 127
* 629 163
+ 142 19949
= 1 19950
= 19950 1
+ 127 19947
spec 14546 19947 14547
= 19950 143
= 19949 1
* 281 4411
= 7385 1
* 1 18405
= 7712 59
spec 8360 17 8361
refl 19959
law 19962
subst 19960 18405 19946 19961 19963
* 8400 17
* 7720 1
* 5 6913
= 19966 19967
spec 85 281 6089
spec 19968 17 19969
* 2018 17
= 7733 4162
spec 8360 1 8361
refl 19971
law 19974
subst 19972 2018 8400 19973 19975
= 1 7733
spec 6932 1 6933
spec 8338 17 19978
subst 19977 19971 19957 19979 19975
subst 19958 19971 19965 19976 19980
subst 19958 19965 19959 19970 19981
subst 19958 19959 19947 19964 19982
= 19949 6913
refl 19929
law 19985
subst 19984 70 4411 4504 19986
subst 19956 19957 19947 19983 19987
refl 19930
law 19989
subst 19955 19929 19947 19988 19990
subst 19952 19953 19948 19954 19991
subst 19951 19930 19948 19992 19990
= 19944 143
= 19943 1
* 19946 1
* 4091 5
= 19997 1
* 17 8400
* 127 7720
= 20000 1
* 4411 281
spec 6088 281 6090
* 70 281
* 163 629
= 20005 7016
refl 20004
law 20007
subst 20006 70 4411 4504 20008
= 1 20005
spec 7728 281 19099
subst 20010 20004 19999 20011 20008
subst 20001 20004 20002 20009 20012
subst 20001 20002 19947 20003 20013
* 17 2018
* 127 7395
= 20016 368
refl 20015
law 20018
subst 20017 2018 8400 19973 20019
* 4091 1
* 127 6913
= 20021 20022
spec 19097 281 19098
spec 20023 1 20024
subst 19998 20015 19999 20020 20025
subst 19998 19999 19947 20014 20026
= 19943 64
refl 18814
law 20029
subst 20028 18405 19946 19961 20030
subst 19995 19996 19947 20027 20031
refl 19942
law 20033
subst 19994 18814 19947 20032 20034
subst 19945 19953 19948 19954 20035
subst 19945 19948 19930 19993 20036
+ 142 64
= 19464 20038
= 1 7711
refl 18405
law 20041
subst 20040 18405 479 3468 20042
refl 1872
law 20044
subst 20039 479 18405 20043 20045
subst 19941 19942 19930 20037 20046
subst 19940 1872 19930 20047 3468
+ 479 4411
= 19937 20049
refl 19935
law 20051
subst 20050 18405 479 3468 20052
subst 19938 1871 19930 20048 20053
* 5 19946
+ 20055 142
= 1 19937
+ 142 20055
spec 14265 20055 14266
= 19937 14263
= 19936 1
* 19946 5
* 4091 17
= 20063 1
* 5 281
* 17 20065
* 17 629
* 127 20067
= 20068 1
* 6095 281
= 19085 19104
spec 7729 17 7730
spec 20071 281 20072
* 69 281
* 463 629
= 20075 7016
refl 20074
law 20077
subst 20076 69 6095 18381 20078
= 1 20075
= 2438 19042
spec 19097 5 19098
spec 20081 281 20082
subst 20080 20074 20066 20083 20078
subst 20069 20074 20070 20079 20084
subst 20069 20070 20055 20073 20085
* 17 2016
* 629 17
* 127 20088
= 20089 368
spec 8360 5 8361
refl 20087
law 20092
subst 20090 2016 20065 20091 20093
spec 20023 5 20024
subst 20064 20087 20066 20094 20095
subst 20064 20066 20055 20086 20096
= 19936 4411
refl 19934
law 20099
subst 20098 18405 19946 19961 20100
subst 20061 20062 20055 20097 20101
subst 20060 19934 20055 20102 20052
subst 19938 20058 20056 20059 20103
subst 20057 19935 20056 20104 20052
= 19921 14263
= 19920 1
* 281 6095
* 629 2480
= 20109 1
* 5 18405
* 17 7711
= 20112 70
refl 20111
law 20114
subst 20113 18405 19946 19961 20115
* 20065 17
* 20067 1
* 17 6913
= 20118 20119
spec 7729 281 7730
spec 20120 17 20121
* 2016 17
* 20088 127
= 20124 4162
refl 20123
law 20126
subst 20125 2016 20065 20091 20127
= 1 20124
* 20088 1
* 629 70
= 20130 20131
spec 6932 5 6933
spec 20132 17 20133
subst 20129 20123 20108 20134 20127
subst 20110 20123 20117 20128 20135
subst 20110 20117 20111 20122 20136
subst 20110 20111 20055 20116 20137
= 19920 6913
refl 19927
law 20140
subst 20139 69 6095 18381 20141
subst 20107 20108 20055 20138 20142
refl 19928
law 20144
subst 20106 19927 20055 20143 20145
subst 19933 20058 20056 20059 20146
subst 19933 20056 19935 20105 20147
subst 19933 19935 19930 20054 20148
mp 19931 19932 20149
intro 20150
mp 19925 19926 20151
intro 20152
mp 19919 3468 20153
intro 20154
gen 20155
mp 1875 3468 20156
intro 20157
dne 20158
mp 19910 3468 20159
intro 20160
gen 20161
mp 1878 3468 20162
intro 20163
dne 20164
mp 19902 3468 20165
intro 20166
gen 20167
mp 2365 3468 20168
intro 20169
dne 20170
intro 20171
intro 20172
gen 20173
gen 20174
gen 20175
gen 20176
mp 2372 19894 20177
intro 20178
mp 2346 3468 3468
intro 20180
intro 20181
mp 2348 3468 20182
intro 20183
dne 20184
mp 2345 20185 8478
intro 20186
dne 20187
mp 398 3468 20188
mp 2348 3468 10144
intro 20190
dne 20191
mp 289 3468 20192
imp 608 289
imp 483 20194
all 20195
imp 20196 89
imp 2075 20197
imp 20198 89
imp 20199 89
imp 9716 20200
mp 20199 3468 3468
intro 20202
intro 20203
mp 20201 3468 20204
intro 20205
dne 20206
mp 20196 3468 3468
intro 20208
intro 20209
mp 20198 20207 20210
intro 20211
dne 20212
spec 20195 1 20213
mp 608 20214 3468
mp 289 20215 3468
intro 20216
intro 20217
gen 20218
mp 2352 20193 20219
intro 20220
mp 2355 20189 20221
intro 20222
intro 20223
gen 20224
gen 20225
gen 20226
mp 2362 20179 20227
intro 20228
mp 102 3468 18918
mp 92 3468 9059
intro 9573
gen 20232
mp 2333 20231 20233
intro 20234
mp 2336 20230 20235
intro 20236
gen 20237
mp 2340 20229 20238
intro 20239
intro 18640
intro 20241
gen 20242
intro 20243
gen 20244
gen 20245
mp 2330 20240 20246
intro 20247
imp 10928 1306
imp 19666 20249
spec 2158 1 3468
spec 2157 127 20251
spec 20250 17 20252
mp 608 20253 3468
mp 2366 20254 3468
mp 289 14759 20255
mp 398 20256 3468
intro 20257
intro 20258
gen 20259
intro 20260
intro 20261
gen 20262
gen 20263
gen 20264
mp 2325 20248 20265
intro 20266
= 3478 69
imp 20268 89
all 20269
imp 20270 89
spec 3499 59 3513
mp 3486 20272 3554
= 1616 69
imp 20274 89
all 20275
imp 20276 89
= 3493 463
imp 20278 89
all 20279
imp 20280 89
imp 3444 3497
imp 20281 20282
spec 3586 59 3587
spec 20283 59 20284
= 3493 1777
imp 20286 89
all 20287
imp 20288 89
imp 123 20289
imp 355 20290
imp 3078 20291
all 20292
spec 3606 5 3607
spec 20293 1 20294
spec 3604 1 20295
mp 1499 20296 10116
mp 206 3468 4258
intro 20298
mp 3648 4159 20299
mp 359 20297 20300
mp 107 20301 3678
mp 20271 20285 20302
= 59 59
imp 8501 3444
spec 125 59 3468
spec 20305 59 20306
mp 20304 20307 8461
mp 20277 20303 20308
mp 20271 20273 20309
intro 20310
intro 20311
gen 20312
gen 20313
mp 2316 20267 20314
intro 20315
spec 2168 1 3468
mp 2148 20317 3468
subst 398 5 1361 3468 3468
mp 1735 20318 20319
intro 20320
intro 20321
intro 20322
gen 20323
gen 20324
mp 2308 20316 20325
intro 20326
all 9132
imp 20328 89
spec 2287 1 3468
spec 2286 51 20330
mp 2149 3468 3468
intro 20332
intro 20333
mp 2152 9192 20334
intro 20335
dne 20336
imp 9536 89
mp 1486 3468 3468
intro 20339
intro 20340
mp 1488 3468 20341
intro 20342
dne 20343
spec 1485 1361 20344
mp 1731 9654 3468
mp 1735 20345 20346
mp 1604 3468 3468
intro 20348
intro 20349
mp 1614 3468 20350
intro 20351
dne 20352
mp 1604 9540 20353
mp 9537 20354 9542
intro 20355
mp 20338 20347 20356
subst 1609 1361 1 20357 9069
mp 1609 3468 20358
intro 20359
mp 2121 20337 20360
mp 2148 20331 20361
mp 20329 20362 9155
intro 20363
intro 20364
gen 20365
mp 2302 20327 20366
intro 20367
imp 490 89
mp 2208 3468 3468
intro 20370
intro 20371
mp 2210 3468 20372
intro 20373
dne 20374
imp 402 394
spec 221 5 3468
spec 20376 17 20377
mp 20369 20378 3468
mp 132 20375 20379
subst 1170 1 0 20380 5006
subst 1731 0 1 20381 9608
mp 1731 3468 20382
intro 20383
= 128 142
imp 20385 89
all 20386
imp 20387 89
imp 20388 487
imp 147 206
imp 20390 89
imp 20389 20391
imp 20392 89
imp 20393 1731
= 127 2144
imp 20395 89
all 20396
imp 20397 89
imp 20398 2173
imp 2173 20398
imp 20400 89
imp 20399 20401
imp 20402 89
all 20394
imp 20404 20403
imp 20403 20404
imp 20406 89
imp 20405 20407
imp 19234 475
= 14263 17
imp 20410 89
all 20411
imp 20412 89
imp 20413 206
imp 20414 89
imp 20409 20415
imp 20416 89
imp 20417 1731
all 20418
= 142 2144
imp 20420 89
all 20421
imp 20422 89
imp 20423 2148
imp 2148 20423
imp 20425 89
imp 20424 20426
imp 20427 89
imp 20419 20428
imp 20428 20419
imp 20430 89
imp 20429 20431
imp 20432 89
imp 478 20433
spec 2283 17 3468
spec 20434 5 20435
mp 490 20436 3468
mp 20406 3468 3468
intro 20438
intro 20439
mp 20408 20437 20440
intro 20441
dne 20442
mp 20399 3468 9573
mp 20400 20444 9573
intro 20445
mp 20403 20443 20446
spec 20394 1 20447
mp 2211 20448 3468
mp 1731 3468 20449
intro 20450
mp 20369 20384 20451
intro 20452
dne 20453
intro 20454
gen 20455
intro 20456
intro 20457
gen 20458
gen 20459
mp 2288 20368 20460
intro 20461
imp 2229 89
imp 20463 2173
imp 2173 20463
imp 20465 89
imp 20464 20466
spec 2153 5 3468
mp 20465 3468 3468
intro 20469
intro 20470
mp 20467 20468 20471
intro 20472
dne 20473
mp 2173 20474 3468
imp 19152 391
= 143 17
imp 20477 89
all 20478
imp 20479 89
imp 20480 206
imp 20481 89
imp 20476 20482
imp 20483 89
imp 20484 1731
all 20485
imp 4030 1731
imp 1731 4030
imp 20488 89
imp 20487 20489
imp 20490 89
imp 20486 20491
imp 20491 20486
imp 20493 89
imp 20492 20494
imp 20495 89
imp 394 20496
spec 2264 5 3468
spec 20497 1 20498
mp 219 20499 3468
mp 2258 3468 3468
intro 20501
intro 20502
mp 2261 20500 20503
intro 20504
dne 20505
mp 2257 20506 3468
mp 2231 3468 3468
intro 20508
intro 20509
mp 2233 20507 20510
intro 20511
dne 20512
mp 1731 20513 3468
mp 2229 20475 20514
intro 20515
mp 2121 20337 20516
intro 20517
mp 2272 3468 20518
mp 20464 3468 3468
intro 20520
intro 20521
mp 20467 20468 20522
intro 20523
dne 20524
mp 2148 9198 3468
mp 2230 3468 3468
intro 20527
intro 20528
mp 2233 20507 20529
intro 20530
dne 20531
mp 2229 20532 3468
mp 1731 20526 20533
intro 20534
mp 20463 20525 20535
intro 20536
mp 2273 20519 20537
intro 20538
intro 20539
mp 2277 3468 20540
mp 2259 3468 3468
intro 20542
intro 20543
mp 2261 20500 20544
intro 20545
dne 20546
spec 2270 1 3468
mp 2266 3468 3468
intro 20549
intro 20550
mp 2269 20548 20551
intro 20552
dne 20553
mp 2229 20475 3468
intro 20555
mp 2273 3468 3468
intro 20557
intro 20558
mp 2275 3468 20559
intro 20560
dne 20561
mp 2148 20562 3468
mp 2173 20556 20563
intro 20564
mp 2195 20554 20565
intro 20566
mp 2230 3468 20567
imp 2173 89
imp 20569 2229
imp 2229 20569
imp 20571 89
imp 20570 20572
spec 2270 5 3468
mp 20570 3468 3468
intro 20575
intro 20576
mp 20573 20574 20577
intro 20578
dne 20579
mp 1731 20526 3468
intro 20581
mp 2272 3468 3468
intro 20583
intro 20584
mp 2275 3468 20585
intro 20586
dne 20587
mp 2173 20588 3468
mp 2148 20582 20589
intro 20590
mp 20569 20580 20591
intro 20592
mp 2231 20568 20593
intro 20594
mp 2234 20547 20595
intro 20596
mp 2278 20541 20597
intro 20598
intro 20599
gen 20600
gen 20601
mp 2284 20462 20602
intro 20603
mp 2121 20337 3468
mp 2148 3468 20605
intro 20606
dne 20607
intro 20608
mp 2266 3468 20609
intro 20582
mp 2267 20610 20611
intro 20612
gen 20613
mp 2271 20604 20614
intro 20615
imp 20484 89
all 20617
imp 20618 89
spec 2215 5 3468
spec 20619 1 20620
imp 4030 2229
imp 2229 4030
imp 20623 89
imp 20622 20624
imp 20625 89
+ 142 1362
+ 127 1710
= 20627 20628
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
all 20633
imp 20634 89
imp 20635 20626
imp 20626 20635
imp 20637 89
imp 20636 20638
+ 479 1362
= 20640 2218
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
= 142 1727
imp 20648 89
all 20649
imp 20650 89
imp 20651 1731
imp 1731 20651
imp 20653 89
imp 20652 20654
imp 20655 89
imp 20647 20656
imp 20656 20647
imp 20658 89
imp 20657 20659
imp 20660 89
spec 2240 17 3468
spec 20661 5 20662
mp 20636 3468 3468
intro 20664
intro 20665
mp 20639 20663 20666
intro 20667
dne 20668
+ 142 1710
= 2217 20670
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
= 20627 2218
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
+ 17 1362
= 20685 20670
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 20684 20692
= 20685 20628
imp 20694 89
all 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
imp 2225 20700
all 20701
spec 1799 1361 3468
spec 20702 5 20703
spec 20693 17 20704
imp 20677 1735
imp 1735 20677
imp 20707 89
imp 20706 20708
+ 479 1710
= 20627 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
all 20715
imp 20716 89
imp 20717 1735
imp 1735 20717
imp 20719 89
imp 20718 20720
imp 20721 89
imp 487 20722
= 20640 20628
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
imp 20730 1735
imp 1735 20730
imp 20732 89
imp 20731 20733
imp 20734 89
imp 133 20735
all 20736
imp 20635 1735
imp 1735 20635
imp 20739 89
imp 20738 20740
imp 20741 89
imp 120 20742
all 20743
all 20744
spec 2254 1361 3468
spec 20745 5 20746
spec 20737 17 20747
spec 20723 1 20748
mp 2207 3468 3468
intro 20750
intro 20751
mp 2210 3468 20752
intro 20753
dne 20754
mp 490 20755 3468
mp 216 20749 20756
mp 20707 3468 3468
intro 20758
intro 20759
mp 20709 20757 20760
intro 20761
dne 20762
spec 20394 1 3468
mp 2211 20764 3468
mp 1731 9654 20765
mp 1735 20763 20766
mp 20677 20705 20767
mp 20635 20669 20768
mp 20626 3468 20769
intro 20770
gen 20771
mp 2213 20621 20772
intro 20773
dne 20774
intro 20775
mp 2258 3468 20776
mp 20706 3468 3468
intro 20778
intro 20779
mp 20709 20757 20780
intro 20781
dne 20782
= 20685 20710
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 20647 20790
spec 20702 17 20703
spec 20791 5 20792
mp 20637 3468 3468
intro 20794
intro 20795
mp 20639 20663 20796
intro 20797
dne 20798
mp 20626 20799 3468
mp 20635 20793 20800
mp 20677 20783 20801
mp 1735 10177 20802
intro 20803
gen 20804
intro 20805
mp 2259 20777 20806
intro 20807
intro 20808
gen 20809
gen 20810
mp 2265 20616 20811
intro 20812
+ 148 1862
= 1871 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 2245
imp 2245 20821
imp 20823 89
imp 20822 20824
+ 479 17
+ 20826 2018
= 2017 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
imp 20834 10928
imp 10928 20834
imp 20836 89
imp 20835 20837
imp 20838 89
+ 1232 6913
= 19681 20840
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 20847 16678
imp 16678 20847
imp 20849 89
imp 20848 20850
imp 20851 89
all 20852
spec 1907 127 3468
spec 20853 17 20854
spec 20839 1 20855
mp 20822 3468 3468
intro 20857
intro 20858
mp 20825 20856 20859
intro 20860
dne 20861
= 1 150
refl 25
law 20864
subst 20863 25 5 3468 20865
subst 19674 5 25 20866 3468
mp 20821 20862 20867
intro 20868
mp 2246 3468 20869
mp 20823 3468 3468
intro 20871
intro 20872
mp 20825 20856 20873
intro 20874
dne 20875
mp 2245 20876 3468
subst 19674 25 5 3468 20877
intro 20878
mp 2247 20870 20879
intro 20880
intro 20881
gen 20882
gen 20883
gen 20884
gen 20885
mp 2255 20813 20886
intro 20887
+ 0 1710
= 20685 20889
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 1735
spec 1775 1361 3468
spec 20897 1 20898
= 2217 20889
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 20684 2225
imp 20677 20907
imp 2225 20684
imp 20635 20909
all 20910
all 20911
spec 1955 1361 3468
spec 20912 1 20913
spec 20911 5 20914
spec 20908 0 20915
spec 20693 1 20704
mp 2225 20917 3468
mp 20700 20916 20918
imp 1735 20896
spec 1891 1361 3468
spec 20920 5 20921
imp 2229 9641
imp 9641 2229
imp 20924 89
imp 20923 20925
spec 1740 5 3468
mp 20923 3468 3468
intro 20928
intro 20929
mp 20926 20927 20930
intro 20931
dne 20932
mp 2229 20933 3468
mp 9641 20922 20934
mp 20906 20919 20935
mp 20896 20899 20936
mp 1735 10177 20937
intro 20938
mp 2230 3468 20939
mp 20924 3468 3468
intro 20941
intro 20942
mp 20926 20927 20943
intro 20944
dne 20945
spec 20897 5 20898
imp 2225 20647
imp 20730 20948
all 20949
spec 20912 5 20913
spec 20950 1 20951
spec 20910 0 20952
spec 20702 1 20703
spec 20701 5 20954
mp 20700 20955 20918
mp 2225 20953 20956
spec 20920 1 20921
mp 1735 20958 20346
mp 20896 20957 20959
mp 20906 20947 20960
mp 9641 20946 20961
intro 20962
mp 2231 20940 20963
intro 20964
intro 20965
mp 2235 3468 20966
+ 51 1362
= 20968 2218
imp 20969 89
all 20970
imp 20971 89
imp 20972 89
all 20973
imp 20974 89
+ 51 1710
= 2217 20976
imp 20977 89
all 20978
imp 20979 89
imp 20980 89
all 20981
imp 20982 89
= 20627 20976
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20975 20684
imp 20990 20991
spec 20950 51 20951
spec 20992 1 20993
imp 1700 1589
= 1711 127
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 1709 21000
imp 21001 89
imp 1705 21002
imp 21003 89
imp 20995 21004
imp 21005 89
imp 21006 89
all 21007
imp 2105 89
all 21009
imp 21010 89
spec 1698 5 3468
spec 21011 1361 21012
imp 1700 1663
= 1711 142
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 1709 21019
imp 21020 89
imp 1705 21021
imp 21022 89
imp 21014 21023
imp 21024 89
imp 21025 290
imp 4030 89
all 21026
imp 21027 21028
imp 21028 21027
imp 21030 89
imp 21029 21031
spec 2128 17 3468
mp 21029 3468 3468
intro 21034
intro 21035
mp 21032 21033 21036
intro 21037
dne 21038
mp 21027 21039 3468
spec 21026 1 21040
mp 21006 21041 3468
spec 20701 17 20954
imp 21025 20790
spec 19562 1361 19563
spec 21044 1 21045
mp 21006 21046 3468
mp 20692 21043 21047
subst 20647 1 51 21042 21048
mp 20990 3468 21049
intro 21050
gen 21051
mp 21008 21013 21052
intro 21053
dne 21054
mp 20983 20994 21055
= 20685 20976
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
spec 20701 51 20954
imp 1722 89
all 21065
spec 1697 1361 19224
imp 21006 290
all 21068
imp 20463 21069
imp 21069 20463
imp 21071 89
imp 21070 21072
spec 2128 5 3468
mp 21070 3468 3468
intro 21075
intro 21076
mp 21073 21074 21077
intro 21078
dne 21079
mp 20623 3468 3468
intro 21081
intro 21082
mp 20625 3468 21083
intro 21084
dne 21085
mp 2229 21086 3468
mp 4030 3468 21087
intro 21088
mp 20463 21080 21089
spec 21068 1 21090
mp 1722 21091 3468
imp 21006 20692
imp 2105 19658
all 21094
spec 1856 5 3468
spec 21095 1361 21096
spec 21093 1 21097
mp 1722 21098 3468
mp 20700 20955 21099
subst 20684 1 51 21092 21100
mp 20983 3468 21101
intro 21102
gen 21103
mp 21066 21067 21104
intro 21105
dne 21106
mp 21063 21064 21107
mp 20975 21056 21108
mp 2225 3468 21109
intro 21110
+ 0 1362
= 21112 2218
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
all 21117
imp 21118 89
= 20627 20889
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 21119 20684
imp 21126 21127
spec 20950 0 20951
spec 21128 1 21129
mp 20906 21130 20935
spec 20701 0 20954
mp 2233 3468 20529
intro 21133
dne 21134
mp 2229 21135 3468
mp 1731 9654 21136
mp 1735 20958 21137
mp 20896 21132 21138
mp 21119 21131 21139
mp 2225 3468 21140
intro 21141
mp 20463 21111 21142
intro 21143
dne 21144
intro 21145
mp 2236 20967 21146
intro 21147
gen 21148
gen 21149
mp 2241 20888 21150
intro 21151
spec 20376 1 20377
mp 215 21153 3468
imp 20393 89
all 21155
imp 21156 89
spec 21155 1 3468
mp 2207 3468 9573
mp 132 3468 3468
intro 21160
dne 21161
intro 21162
mp 2208 21159 21163
intro 21164
mp 2211 21158 21165
intro 21166
mp 21157 3468 21167
intro 21168
gen 21169
mp 218 21154 21170
intro 21171
dne 21172
mp 2214 3468 21173
intro 21174
= 3528 5
imp 219 21176
= 0 0
imp 123 21178
imp 21179 89
imp 21177 21180
imp 21181 89
spec 2212 0 3468
= 3530 1
spec 228 5 9042
mp 219 21185 3468
mp 123 21186 3468
subst 21184 1 5 21187 3534
intro 21188
mp 21177 3468 21189
intro 3670
mp 21179 21190 21191
intro 21192
mp 21182 21183 21193
intro 21194
mp 2214 3468 21195
intro 21196
mp 215 21175 21197
intro 21198
dne 21199
gen 21200
gen 21201
mp 2216 21152 21202
intro 21203
= 1478 2182
imp 21205 89
all 21206
imp 21207 89
imp 2187 1482
imp 21208 21209
imp 123 1482
imp 1499 21211
all 21212
spec 140 1361 3468
spec 21213 2182 21214
spec 21210 1 21215
= 1478 6
imp 21217 89
all 21218
imp 21219 89
imp 359 21220
spec 190 51 3468
spec 21221 1361 21222
mp 1705 21223 5449
mp 21208 21216 21224
mp 2187 21225 3468
mp 1482 10601 21226
mp 9222 21227 5007
intro 21228
mp 1483 5194 21229
imp 9624 89
spec 9623 1 3468
spec 2176 1 3468
spec 2175 5 21233
mp 9641 3468 20934
intro 21235
mp 20463 20525 21236
mp 2173 21234 21237
mp 398 21238 3468
mp 2148 8476 21239
intro 21240
mp 2197 8484 21241
intro 21242
mp 2200 21232 21243
intro 21244
intro 21245
mp 398 21246 8481
intro 21247
mp 1489 21248 8489
intro 21249
mp 2161 21250 3468
mp 21231 3468 21251
intro 21252
gen 21253
mp 2163 21230 21254
intro 21255
dne 21256
mp 2203 3468 21257
intro 21258
= 1361 5
= 1361 1
imp 21261 89
imp 2187 21262
spec 204 1361 3468
spec 21263 5 21264
mp 9207 21265 3468
= 1 1362
subst 9549 51 1 5007 10456
subst 21267 1710 1361 21268 3686
subst 21261 1710 5 3468 21269
mp 21260 21266 21270
intro 21271
mp 1483 5194 21272
imp 608 2195
imp 21274 89
imp 21275 89
imp 1489 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
spec 21279 1 3468
imp 1754 1306
imp 2075 21283
spec 2157 5 20251
spec 21284 17 21285
mp 398 21286 3468
* 5 1361
= 21288 17
spec 2073 1361 3468
* 17 1361
= 21291 1
+ 5 5
= 1 3561
= 3561 1
* 5020 5
* 5020 17
= 21297 1
+ 247 247
+ 3487 3487
= 21300 1
+ 5 247
+ 17 3487
= 21303 25
refl 21302
law 21305
subst 21304 247 5 8603 21306
= 21300 15271
refl 21299
law 21309
subst 21308 247 5 8603 21310
subst 21301 21302 21293 21307 21311
spec 5042 5 5049
subst 21298 21299 21293 21312 21313
= 3561 4411
refl 1362
law 21316
subst 21315 1361 5020 5068 21317
subst 21295 21296 21293 21314 21318
subst 21294 1362 21293 21319 21317
* 5 5020
* 17 5020
= 21322 1
+ 9726 9726
+ 18530 18530
= 21325 1
+ 5 9726
+ 17 18530
= 21328 25
refl 21327
law 21330
subst 21329 9726 5 9727 21331
+ 1 18530
= 21325 21333
refl 21324
law 21335
subst 21334 9726 5 9727 21336
subst 21326 21327 21293 21332 21337
* 17 246
+ 18530 70
= 21339 21340
* 127 8
+ 163 368
= 21342 21343
all 21344
spec 74 5 3468
spec 21345 51 21346
spec 21341 51 21347
subst 21323 21324 21293 21338 21348
= 21291 70
refl 21288
law 21351
subst 21350 1361 5020 5068 21352
subst 21292 21321 21293 21349 21353
subst 21292 21293 1362 21320 21354
subst 21292 1362 17 3468 21355
mp 21289 21290 21356
intro 21357
mp 2075 21287 21358
mp 289 3468 21359
spec 2180 1 3468
mp 1489 21361 3468
= 2189 127
imp 21363 89
all 21364
imp 21365 89
= 2189 142
imp 21367 89
all 21368
imp 21369 89
spec 21368 1 3468
* 2188 5
= 21372 1
* 1361 59
* 1361 69
= 21375 1
= 21375 1710
refl 21374
law 21378
subst 21377 59 17 3468 21379
subst 21376 3561 127 3468 21380
= 1 21375
* 1361 64
= 21383 21372
subst 1589 5 1361 3468 3664
* 1361 1362
= 21386 1
+ 1 1727
+ 1 21388
= 1 21372
* 10291 1
* 10291 5
= 21392 1
* 10290 1
+ 55 21394
* 10290 5
+ 247 21396
= 21397 1
+ 1 21394
+ 5 21396
= 21400 8
= 21396 1
+ 55 5040
+ 247 21296
= 21404 1
+ 1 5040
+ 5 21296
= 21407 8
= 21296 1
= 21299 1
+ 1 55
= 21302 8
refl 21411
law 21413
subst 21412 55 1 3545 21414
+ 1 247
= 21299 21416
refl 5041
law 21418
subst 21417 55 1 3545 21419
subst 21410 21411 1727 21415 21420
spec 5042 1 5049
subst 21409 5041 1727 21421 21422
refl 21406
law 21424
subst 21408 5040 1727 21423 21425
+ 1 21296
= 21404 21427
refl 21403
law 21429
subst 21428 55 1 3545 21430
subst 21405 21406 21388 21426 21431
= 21394 21403
spec 5047 5020 5048
spec 21433 1 21434
subst 21402 21403 21388 21432 21435
refl 21399
law 21437
subst 21401 21394 21388 21436 21438
+ 1 21396
= 21397 21440
refl 21395
law 21442
subst 21441 55 1 3545 21443
subst 21398 21399 21389 21439 21444
= 21391 21395
spec 5047 10290 5048
spec 21446 1 21447
subst 21393 21395 21389 21445 21448
= 21372 64
refl 2189
law 21451
subst 21450 2188 10291 10363 21452
subst 21373 21391 21389 21449 21453
subst 21390 2189 21389 21454 21452
* 5020 1727
* 5020 21293
= 21457 1
+ 1727 1727
+ 21293 1
+ 5 8
= 21460 21461
spec 22 1 14588
spec 21462 1727 21463
* 51 1727
+ 21465 21465
* 51 21293
+ 21467 21467
= 21468 1
+ 1727 21465
+ 21293 21467
= 21471 21460
= 21467 1
spec 9093 1 9094
spec 9092 1 21474
subst 21473 5041 1727 21421 21475
refl 21470
law 21477
subst 21472 21465 1727 21476 21478
+ 1 21467
= 21468 21480
refl 21466
law 21482
subst 21481 21465 1727 21476 21483
subst 21469 21470 21459 21479 21484
spec 5042 1727 5049
subst 21458 21466 21459 21485 21486
subst 21458 21459 21389 21464 21487
* 5020 1710
* 5020 1362
= 21490 5040
= 1362 64
subst 21492 1361 5020 5068 3686
subst 3457 5040 1727 21423 21493
refl 21489
law 21495
subst 21491 1710 1727 21494 21496
* 1 1362
= 21386 21498
* 1361 1710
refl 21500
law 21501
subst 21499 1361 5020 5068 21502
subst 21387 21489 21456 21497 21503
subst 21387 21456 21389 21488 21504
subst 21387 21389 2189 21455 21505
subst 21384 1361 5 21385 21506
subst 21382 21374 2189 21507 21379
subst 21373 21374 127 21381 21508
mp 21363 21371 21509
intro 21510
mp 21370 3468 21511
intro 21512
gen 21513
mp 397 3468 21514
intro 21515
dne 21516
mp 21366 3468 21517
intro 21518
mp 2178 21362 21519
mp 2148 21360 21520
intro 21521
mp 9619 8484 21522
intro 21523
mp 9622 21282 21524
intro 21525
intro 21526
mp 398 21527 8481
intro 21528
mp 1489 21529 8489
intro 21530
mp 2161 21531 3468
mp 21281 3468 21532
intro 21533
gen 21534
mp 2163 21273 21535
intro 21536
dne 21537
mp 21231 3468 21538
intro 21539
gen 21540
mp 1734 3468 21541
intro 21542
dne 21543
mp 2203 3468 21544
intro 21545
mp 2167 21259 21546
intro 21547
dne 21548
intro 21549
intro 21550
gen 21551
mp 2206 21204 21552
intro 21553
intro 20361
intro 21555
gen 21556
mp 2181 21554 21557
intro 21558
imp 1754 1735
imp 3993 21560
spec 9644 5 9645
spec 21561 1 21562
mp 9641 21563 20934
mp 1306 21564 3468
mp 1735 20318 21565
intro 21566
mp 20463 20525 21567
intro 21568
intro 21569
gen 21570
gen 21571
mp 2177 21559 21572
intro 21573
mp 1735 10177 3468
mp 1731 20526 21575
intro 21576
intro 21577
gen 21578
mp 2169 21574 21579
intro 21580
imp 494 2165
all 21582
all 21583
imp 5163 2165
spec 21583 208 3468
spec 21585 1 21586
mp 5159 21587 5167
gen 21588
intro 21589
all 21585
imp 21583 21591
all 21592
imp 5177 2165
all 21594
ind 21583
mp 21595 21596 5192
spec 1547 1 3468
mp 359 9227 20300
mp 9223 21599 9265
mp 1482 21598 21600
mp 1490 21601 3468
imp 1489 1585
imp 21603 89
imp 21604 89
all 21605
imp 21606 89
imp 534 2165
spec 21608 1 3468
mp 494 21609 3468
mp 1482 10601 3468
mp 9222 21611 5007
intro 21612
mp 1483 21610 21613
imp 608 89
imp 1489 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
spec 21618 1 3468
mp 2075 21287 3468
mp 289 8484 21622
intro 21623
mp 21604 21621 21624
intro 21625
intro 21626
mp 398 21627 8481
intro 21628
mp 1489 21629 8489
intro 21630
mp 2161 21631 3468
mp 21620 3468 21632
intro 21633
gen 21634
mp 2163 21614 21635
intro 21636
dne 21637
intro 21638
mp 494 3468 3468
intro 21640
intro 21641
mp 1538 3468 21642
intro 21643
dne 21644
mp 494 21639 21645
intro 21646
mp 1538 3468 10604
intro 21648
dne 21649
mp 1482 21647 21650
intro 21651
mp 1539 3468 3468
intro 21653
intro 21654
mp 1541 3468 21655
intro 21656
dne 21657
mp 1539 21652 21658
intro 21659
mp 1541 3468 8478
intro 21661
dne 21662
mp 398 21660 21663
intro 21664
mp 1542 21665 3468
mp 21607 3468 21666
intro 21667
gen 21668
mp 1544 21602 21669
intro 21670
dne 21671
mp 2164 3468 21672
intro 21673
imp 92 89
imp 1489 21675
imp 21676 89
spec 2162 1 3468
mp 92 8484 9059
intro 21679
mp 21677 21678 21680
intro 21681
mp 2164 3468 21682
intro 21683
mp 1490 21674 21684
intro 21685
dne 21686
mp 2164 3468 21687
intro 21688
imp 1615 2167
imp 21690 89
spec 2162 1361 3468
mp 1615 3468 3468
subst 1735 0 1 8622 9556
mp 1735 21693 21694
intro 21695
mp 21691 21692 21696
intro 21697
mp 2164 3468 21698
intro 21699
mp 207 21689 21700
intro 21701
dne 21702
intro 21703
intro 21704
imp 1635 2165
spec 21706 1 3468
mp 534 21707 8761
intro 21708
gen 21709
mp 21583 21705 21710
intro 21711
gen 21712
intro 21713
gen 21714
mp 21593 21597 21715
mp 21584 21590 21716
mp 2166 21581 21717
intro 21718
= 19074 17
spec 9941 59 3468
* 479 69
= 21722 1
* 4740 5
= 21724 1
= 21724 64
refl 18853
law 21727
subst 21726 1777 127 3468 21728
subst 21725 368 17 3468 21729
= 1 21724
* 479 70
= 18808 21732
spec 11314 5 11315
spec 21733 1 21734
subst 21731 18853 19074 21735 21728
subst 21723 18853 17 21730 21736
mp 21720 21721 21737
intro 21738
mp 9943 3468 21739
intro 21740
gen 21741
mp 371 3468 21742
intro 21743
dne 21744
mp 11387 3468 21745
intro 21746
gen 21747
mp 371 3468 21748
intro 21749
dne 21750
intro 21751
intro 21752
gen 21753
gen 21754
gen 21755
mp 2159 21719 21756
intro 21757
imp 1700 206
= 3556 17
imp 21760 89
imp 1709 21761
imp 21762 89
imp 21763 89
all 21764
imp 21765 89
imp 1705 21766
imp 21767 89
imp 21759 21768
imp 21769 89
imp 21770 89
all 21771
spec 1661 1 3468
spec 1660 1361 21773
= 17 2130
spec 20396 5 3468
+ 3561 51
= 1 21777
= 21777 1
imp 1700 1531
= 3566 127
imp 21781 89
imp 1709 21782
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 1705 21787
imp 21788 89
imp 21780 21789
imp 21790 89
imp 1700 1630
+ 3691 1
= 21793 142
imp 21794 89
imp 1709 21795
imp 21796 89
imp 21797 89
all 21798
imp 21799 89
imp 1705 21800
imp 21801 89
imp 21792 21802
imp 21803 89
imp 21025 21781
imp 21804 21805
= 3566 479
imp 21807 89
imp 1709 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
imp 1705 21813
imp 21814 89
imp 21780 21815
imp 21816 89
imp 1700 3079
= 1711 479
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
imp 1709 21823
imp 21824 89
imp 1705 21825
imp 21826 89
imp 21818 21827
imp 21828 89
= 3556 142
imp 21829 21830
imp 21817 21831
all 21832
= 1636 281
imp 21834 89
imp 1635 21835
imp 21836 89
imp 21837 89
all 21838
imp 21839 89
imp 604 21840
imp 21841 89
imp 1631 21842
imp 21843 89
imp 1630 7396
= 1665 281
imp 21846 89
all 21847
imp 21848 89
imp 21849 89
imp 534 21850
imp 21851 89
imp 604 21852
imp 21853 89
imp 21845 21854
imp 21855 89
= 1616 479
imp 21856 21857
imp 21844 21858
all 21859
all 21860
spec 1844 17 3468
spec 21861 1361 21862
spec 21833 5 21863
spec 21806 1 21864
mp 21791 21865 3468
mp 21006 21866 3468
= 21777 3566
subst 1170 1 51 21042 5006
refl 2130
law 21870
subst 21868 51 1 21869 21871
subst 21779 3556 17 21867 21872
subst 21778 2130 17 21873 21871
mp 21775 21776 21874
intro 21875
mp 20398 3468 21876
intro 21877
gen 21878
mp 21008 21013 21879
intro 21880
dne 21881
mp 2173 3468 21882
intro 21883
gen 21884
mp 21772 21774 21885
intro 21886
dne 21887
intro 21888
mp 2149 3468 21889
subst 1589 5 2144 3468 3664
spec 2142 1 3468
subst 2121 2144 5 21891 21892
mp 20463 3468 21893
intro 21894
gen 21895
mp 2147 3468 21896
intro 21897
dne 21898
intro 21899
mp 2150 21890 21900
intro 21901
gen 21902
mp 2154 21758 21903
intro 21904
spec 2136 1 3468
imp 2141 2135
imp 2135 2141
imp 21908 89
imp 21907 21909
spec 1740 2144 3468
mp 21907 3468 3468
intro 21912
intro 21913
mp 21910 21911 21914
intro 21915
dne 21916
mp 2141 21917 3468
mp 2135 21906 21918
intro 21919
gen 21920
mp 2143 21905 21921
intro 21922
= 1710 21777
imp 21924 89
spec 2133 5 3468
spec 21925 1 21926
mp 2131 21927 3468
mp 89 3468 21928
intro 21929
gen 21930
mp 2133 3468 21931
intro 21932
dne 21933
intro 21934
gen 21935
mp 2137 21923 21936
intro 21937
imp 219 89
s 21777
+ 21940 1
= 21941 21777
imp 21942 89
all 21943
imp 21944 89
spec 196 2130 3468
+ 21777 1
= 21947 21777
imp 21948 89
all 21949
imp 21950 89
+ 3691 51
s 21952
+ 21953 1
= 21954 21952
imp 21955 89
all 21956
imp 21957 89
+ 21952 1
= 21959 5
imp 21960 89
all 21961
imp 21962 89
= 21954 5
imp 21964 89
all 21965
imp 21966 89
imp 21963 21967
imp 21958 21968
+ 3751 51
s 21970
+ 21971 1
= 21972 17
imp 21973 89
all 21974
imp 21975 89
= 21972 5
imp 21977 89
all 21978
imp 21979 89
imp 123 21980
imp 21976 21981
all 21982
s 2130
spec 140 21984 3468
spec 21983 2130 21985
spec 21969 2130 21986
* 1361 183
+ 21988 1
= 21989 21777
imp 21990 89
all 21991
imp 21992 89
= 21941 21988
imp 21994 89
all 21995
imp 21996 89
* 1361 413
= 21954 21998
imp 21999 89
all 22000
imp 22001 89
+ 21998 1
= 22003 5
imp 22004 89
all 22005
imp 22006 89
imp 22007 21967
imp 22002 22008
* 1361 6
spec 21983 22010 21985
spec 22009 2130 22011
= 21984 22010
= 21940 1
imp 22014 21967
spec 125 21984 3468
spec 22015 22010 22016
+ 51 21293
+ 51 22018
= 1 21988
= 21988 1
* 5020 5043
* 5020 4337
= 22023 1
+ 5043 5043
+ 4337 4337
= 22026 1
+ 5 5043
+ 51 22028
+ 17 4337
+ 51 22030
= 22031 246
spec 15343 5 15344
refl 22029
law 22034
subst 22032 22028 22018 22033 22035
spec 15228 5043 15229
subst 22027 22029 22019 22036 22037
+ 15232 15232
+ 15235 15235
= 22040 1
+ 5043 15232
+ 4337 15235
= 22043 15226
refl 22042
law 22045
subst 22044 15232 5043 15278 22046
+ 1 15235
= 22040 22048
refl 22039
law 22050
subst 22049 15232 5043 15278 22051
subst 22041 22042 22025 22047 22052
spec 5042 5043 5049
subst 22024 22039 22025 22053 22054
subst 22024 22025 22019 22038 22055
* 5020 6
* 5020 183
= 22058 5040
refl 22057
law 22060
subst 22059 6 5043 12857 22061
= 21988 15184
refl 22010
law 22064
subst 22063 1361 5020 5068 22065
subst 22021 22057 22022 22062 22066
subst 22021 22022 22019 22056 22067
subst 22020 22010 22019 22068 22065
+ 22018 51
+ 17 17
+ 51 22071
+ 22072 51
= 22073 1
+ 21293 51
+ 51 22075
+ 22071 51
+ 51 22077
= 22078 246
= 22077 1
+ 5 3525
+ 17 4340
= 22082 25
refl 22081
law 22084
subst 22083 3525 5043 12842 22085
+ 22071 1
+ 17 25
= 22087 22088
= 174 15215
all 22090
spec 23 5 3468
spec 22091 5 22092
spec 22089 51 22093
subst 22080 22081 22028 22086 22094
subst 22080 22028 22018 22033 22095
refl 22076
law 22097
subst 22079 22075 22018 22096 22098
+ 22072 1
+ 51 22087
= 22100 22101
spec 10305 21293 10306
spec 22102 51 22103
subst 22074 22076 22019 22099 22104
s 22018
= 1 22073
+ 22018 0
s 22108
+ 22072 0
s 22110
= 22111 208
add0 22018
law 22113
refl 22109
law 22115
subst 22112 22108 22018 22114 22116
addS 22018 0
law 22118
subst 22074 22109 22106 22117 22119
refl 22070
law 22121
subst 22107 22070 22106 22120 22122
= 21940 208
= 21777 3522
subst 22125 1362 21293 21319 21871
subst 21779 22075 22018 22096 22126
refl 21984
law 22128
subst 22124 2130 22018 22127 22129
subst 22014 22106 22070 22123 22130
subst 22014 22070 22019 22105 22131
subst 22014 22019 22010 22069 22132
mp 22013 22017 22133
mp 21997 22012 22134
= 3556 21777
imp 22136 89
all 22137
imp 22138 89
= 21989 1362
imp 22140 89
all 22141
imp 22142 89
= 22003 3561
imp 22144 89
all 22145
imp 22146 89
imp 3570 22007
imp 22147 22148
* 1361 671
+ 22150 1
= 22151 17
imp 22152 89
all 22153
imp 22154 89
= 22151 5
imp 22156 89
all 22157
imp 22158 89
imp 123 22159
imp 22155 22160
all 22161
spec 140 22010 3468
spec 22162 1710 22163
spec 22149 2130 22164
= 22003 1362
imp 22166 89
all 22167
imp 22168 89
imp 3507 22169
imp 1604 22170
= 3566 1362
imp 22172 89
all 22173
imp 22174 89
imp 123 22175
imp 1604 22176
all 22177
= 3566 163
imp 22179 89
all 22180
imp 22181 89
imp 123 22182
imp 2556 22183
all 22184
all 22185
spec 172 1361 3468
spec 22186 1361 22187
spec 22178 6 22188
spec 22171 1 22189
mp 1604 22190 3611
spec 669 1 3468
spec 668 5 22192
mp 21939 22193 3468
mp 201 22191 22194
mp 22143 22165 22195
spec 3682 2130 3683
mp 2131 22197 3468
mp 22139 22196 22198
mp 21993 22135 22199
mp 21945 21987 22200
spec 107 2130 3468
mp 21951 22201 22202
mp 21945 21946 22203
mp 89 3468 22204
intro 22205
s 3561
+ 22207 1
= 22208 3561
imp 22209 89
all 22210
imp 22211 89
spec 196 1362 3468
= 3566 3561
imp 22214 89
all 22215
imp 22216 89
= 3693 3691
imp 22218 89
all 22219
imp 22220 89
= 21793 5
imp 22222 89
all 22223
imp 22224 89
= 3693 5
imp 22226 89
all 22227
imp 22228 89
imp 22225 22229
imp 22221 22230
= 3753 17
imp 22232 89
all 22233
imp 22234 89
= 3753 5
imp 22236 89
all 22237
imp 22238 89
imp 123 22239
imp 22235 22240
all 22241
spec 140 1363 3468
spec 22242 1362 22243
spec 22231 1362 22244
= 3556 3561
imp 22246 89
all 22247
imp 22248 89
= 22208 1362
imp 22250 89
all 22251
imp 22252 89
= 3693 3561
imp 22254 89
all 22255
imp 22256 89
imp 3570 22229
imp 22257 22258
spec 22242 1710 22243
spec 22259 1362 22260
= 1363 1710
= 22207 1
imp 22263 22229
spec 125 1363 3468
spec 22264 1710 22265
subst 21267 1710 2130 3468 3686
subst 21778 2130 22018 22127 21871
s 21293
= 1 22077
+ 21293 0
s 22271
+ 22071 0
s 22273
= 22274 208
add0 21293
law 22276
refl 22272
law 22278
subst 22275 22271 21293 22277 22279
addS 21293 0
law 22281
subst 22080 22272 22269 22280 22282
refl 22075
law 22284
subst 22270 22075 22269 22283 22285
= 22207 208
refl 1363
law 22288
subst 22287 1362 21293 21319 22289
subst 22263 22269 22075 22286 22290
subst 22263 22075 22018 22096 22291
subst 22263 22018 2130 22268 22292
subst 22263 2130 1710 22267 22293
mp 22262 22266 22294
mp 22253 22261 22295
spec 22178 1 22188
spec 22177 5 22297
mp 1604 22298 3611
mp 219 22299 3468
mp 22249 22296 22300
mp 22212 22245 22301
spec 107 1362 3468
mp 22217 22302 22303
mp 22212 22213 22304
mp 89 3468 22305
intro 22306
mp 21939 22206 22307
intro 22308
dne 22309
intro 22310
gen 22311
gen 22312
mp 2134 21938 22313
intro 22314
imp 21006 1723
spec 1725 5 3468
spec 22316 1 22317
mp 1722 22318 3468
imp 206 9641
imp 9641 206
imp 22321 89
imp 22320 22322
imp 206 3993
imp 3993 206
imp 22325 89
imp 22324 22326
imp 22327 89
imp 21006 22328
imp 206 9716
imp 9716 206
imp 22331 89
imp 22330 22332
imp 22333 89
imp 2105 22334
all 22335
spec 2083 5 3468
spec 22336 1361 22337
spec 22329 1 22338
mp 1722 22339 3468
mp 22320 3468 3468
intro 22341
intro 22342
mp 22323 22340 22343
intro 22344
dne 22345
mp 206 22346 3468
mp 9641 20946 22347
mp 2229 3468 22348
intro 22349
mp 207 22319 22350
intro 22351
gen 22352
intro 22353
mp 2124 3468 22354
= 0 51
= 246 51
imp 22357 89
all 22358
imp 22359 89
spec 4178 51 4179
spec 350 0 3468
mp 22360 22361 22362
spec 21068 1 3468
mp 1722 22364 3468
imp 21006 206
all 22366
imp 2229 22367
imp 22367 2229
imp 22369 89
imp 22368 22370
spec 2119 5 3468
mp 22368 3468 3468
intro 22373
intro 22374
mp 22371 22372 22375
intro 22376
dne 22377
mp 2229 22378 3468
spec 22366 1 22379
mp 1722 22380 3468
subst 1170 1 0 22381 5006
subst 3647 1 51 22365 22382
mp 22356 22363 22383
mp 89 3468 22384
intro 22385
gen 22386
mp 21066 21067 22387
intro 22388
dne 22389
intro 22390
intro 22391
mp 2125 22355 22392
intro 22393
gen 22394
mp 2129 22315 22395
intro 22396
imp 1694 206
all 22398
imp 359 22399
imp 19586 22400
spec 2111 1 3468
spec 2110 0 22402
spec 22401 1361 22403
mp 20896 22404 20959
= 5020 1361
spec 1703 51 3468
mp 22406 22407 9070
intro 22408
mp 1705 22405 22409
intro 22410
mp 2115 3468 22411
spec 22366 1 3468
mp 1722 22413 3468
subst 20684 1 0 22414 21100
mp 20906 3468 22415
intro 22416
gen 22417
mp 21066 21067 22418
intro 22419
dne 22420
mp 20896 20899 22421
mp 1735 10177 22422
intro 22423
mp 2116 22412 22424
intro 22425
gen 22426
mp 2120 22397 22427
intro 22428
imp 1635 119
imp 2402 22430
imp 1943 22431
all 22432
spec 1933 5 3468
spec 22433 1 22434
spec 1931 17 22435
= 19613 1846
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
+ 281 1779
= 1778 22444
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
+ 281 1777
= 22452 1780
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
all 22457
imp 22458 89
imp 22459 1787
imp 22451 22460
+ 127 2016
= 22462 19667
imp 22463 89
all 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
= 19464 19667
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22469 22476
imp 19902 22477
all 22478
all 22479
spec 1955 5 3468
spec 22480 1 22481
spec 1953 127 22482
spec 22461 17 22483
imp 1630 3079
= 1665 479
imp 22486 89
all 22487
imp 22488 89
imp 22489 89
imp 534 22490
imp 22491 89
imp 604 22492
imp 22493 89
imp 22485 22494
imp 22495 89
= 1788 22444
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22496 22503
imp 1531 7396
= 1683 281
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
imp 494 22510
imp 22511 89
imp 355 22512
imp 22513 89
imp 22505 22514
imp 22515 89
+ 629 368
= 1765 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22516 22524
all 22525
spec 1856 127 3468
spec 22526 5 22527
spec 22504 1 22528
mp 2105 22529 3468
mp 19658 22484 22530
mp 22443 22531 3468
mp 1853 22436 22532
mp 2102 3468 3468
intro 22534
intro 22535
mp 2104 3468 22536
intro 22537
dne 22538
= 246 413
imp 22540 89
all 22541
imp 22542 89
= 246 671
imp 22544 89
all 22545
imp 22546 89
imp 4292 359
imp 22547 22548
spec 4185 183 4186
spec 22549 5 22550
imp 112 350
spec 190 0 3468
spec 22552 17 22553
mp 3646 22554 3653
mp 22543 22551 22555
mp 3503 22556 3468
mp 355 22539 22557
mp 2100 22558 21642
intro 22559
dne 22560
mp 494 22533 22561
mp 3503 22562 3468
intro 22563
gen 22564
intro 22565
intro 22566
gen 22567
gen 22568
gen 22569
mp 2112 22429 22570
intro 22571
= 19604 1766
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
all 22577
imp 22578 89
+ 0 1779
= 1788 22580
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 22587 1754
spec 1775 5 3468
spec 22588 17 22589
+ 17 1859
= 22591 1872
imp 22592 89
all 22593
imp 22594 89
imp 22595 89
all 22596
imp 22597 89
imp 1943 22598
all 22599
spec 1799 5 3468
spec 22600 1 22601
spec 1797 17 22602
+ 479 1779
= 1788 22604
imp 22605 89
all 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 1676 22611
spec 19562 5 19563
spec 22612 1 22613
mp 1694 22614 3468
mp 1853 22603 22615
subst 19644 1 0 3468 22616
mp 22579 22590 22617
intro 22618
mp 2076 3468 22619
imp 1630 206
= 1665 0
imp 22622 89
all 22623
imp 22624 89
imp 22625 89
imp 534 22626
imp 22627 89
imp 604 22628
imp 22629 89
imp 22621 22630
imp 22631 89
imp 22632 89
all 22633
imp 2068 89
all 22635
imp 22636 89
spec 1698 0 3468
spec 22637 5 22638
imp 2396 206
+ 1779 5
= 22641 0
imp 22642 89
all 22643
imp 22644 89
imp 22645 89
imp 1635 22646
imp 22647 89
imp 474 22648
imp 22649 89
imp 22640 22650
imp 22651 89
imp 22652 206
spec 2070 17 3468
spec 22653 1 22654
mp 22632 22655 3468
= 19630 22580
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 119
imp 119 22663
imp 22665 89
imp 22664 22666
= 17 142
imp 2396 22668
= 775 142
imp 22670 89
all 22671
imp 22672 89
+ 1779 127
= 22674 479
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 22673 22679
imp 22680 89
imp 474 22681
imp 22682 89
imp 22669 22683
imp 22684 89
+ 281 1859
+ 0 1862
= 22686 22687
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
imp 22694 1821
imp 1821 22694
imp 22696 89
imp 22695 22697
imp 22698 89
imp 22652 22699
imp 22685 22700
= 5 479
imp 1984 22702
= 1991 281
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
imp 622 22708
imp 22709 89
imp 1990 22710
imp 22711 89
imp 22703 22712
imp 22713 89
imp 1984 206
= 2004 0
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
imp 1814 22720
imp 22721 89
imp 1990 22722
imp 22723 89
imp 22715 22724
imp 22725 89
+ 629 2016
+ 0 2018
= 22727 22728
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
all 22733
imp 22734 89
imp 22735 119
imp 119 22735
imp 22737 89
imp 22736 22738
imp 22739 89
imp 22726 22740
imp 22714 22741
all 22742
= 5 281
imp 10897 22744
= 19317 629
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
imp 793 22750
imp 22751 89
imp 4433 22752
imp 22753 89
imp 22745 22754
imp 22755 89
imp 10897 1589
+ 2018 5
= 22758 127
imp 22759 89
all 22760
imp 22761 89
imp 22762 89
imp 15508 22763
imp 22764 89
imp 4433 22765
imp 22766 89
imp 22757 22767
imp 22768 89
+ 800 7395
= 22770 19903
imp 22771 89
all 22772
imp 22773 89
imp 22774 89
all 22775
imp 22776 89
imp 22777 119
imp 119 22777
imp 22779 89
imp 22778 22780
imp 22781 89
imp 22769 22782
imp 22756 22783
all 22784
all 22785
imp 19349 1985
= 19355 142
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
imp 1039 22792
imp 22793 89
imp 19354 22794
imp 22795 89
imp 22787 22796
imp 22797 89
imp 19349 1589
+ 6913 5
= 22800 127
imp 22801 89
all 22802
imp 22803 89
imp 22804 89
imp 15602 22805
imp 22806 89
imp 19354 22807
imp 22808 89
imp 22799 22809
imp 22810 89
+ 479 6928
+ 142 5423
= 22812 22813
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 119
imp 119 22820
imp 22822 89
imp 22821 22823
imp 22824 89
imp 22811 22825
imp 22798 22826
all 22827
all 22828
all 22829
spec 2037 17 3468
spec 22830 127 22831
spec 22786 0 22832
spec 22743 5 22833
spec 22701 1 22834
mp 2051 22835 3468
mp 22632 22836 3468
mp 22664 3468 3468
intro 22838
intro 22839
mp 22667 22837 22840
intro 22841
dne 22842
= 22591 22687
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 2245 22850
spec 1891 17 3468
spec 22851 127 22852
mp 2460 22853 3468
mp 22663 22843 22854
subst 1821 1 0 22656 22855
mp 1531 3468 22856
intro 22857
gen 22858
mp 22634 22639 22859
intro 22860
dne 22861
intro 22862
mp 2077 22620 22863
intro 22864
intro 22865
gen 22866
gen 22867
gen 22868
mp 2084 22572 22869
intro 22870
imp 1531 21178
+ 70 0
= 22873 0
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 355 22878
imp 22879 89
imp 355 22880
imp 22881 89
imp 22872 22882
imp 22883 89
= 2040 0
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
imp 850 22889
imp 22890 89
imp 604 22891
imp 22892 89
imp 1631 22893
imp 22894 89
imp 22632 119
imp 22895 22896
imp 2396 1531
= 2403 0
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
imp 2402 22903
imp 22904 89
imp 474 22905
imp 22906 89
imp 22898 22907
imp 22908 89
imp 22652 119
imp 22909 22910
all 22911
all 22897
all 22913
spec 2056 0 3468
spec 22914 5 22915
spec 22912 1 22916
spec 22897 0 22917
mp 2068 22918 3468
mp 22872 3468 21191
mp 355 3468 3468
+ 15015 0
= 22922 0
spec 22875 0 3468
+ 15016 0
= 22925 1
= 22925 3528
refl 22922
law 22928
subst 22927 15015 0 15019 22929
subst 22926 9598 0 9603 22930
mp 22923 22924 22931
intro 22932
mp 22877 22921 22933
intro 22934
intro 22935
mp 22881 22920 22936
intro 22937
mp 22884 22919 22938
intro 22939
gen 22940
gen 22941
mp 2071 22871 22942
intro 22943
imp 22673 2042
imp 22945 89
= 2403 479
imp 22947 89
all 22948
imp 22949 89
imp 22950 89
imp 2402 22951
imp 22952 89
imp 1804 22948
imp 22954 89
imp 4226 89
imp 119 22956
= 672 479
imp 22958 89
all 22959
imp 22960 89
+ 1777 127
= 22962 479
imp 22963 89
imp 22961 22964
imp 22965 89
= 3377 281
imp 22967 89
all 22968
imp 22969 89
+ 4740 142
= 22971 281
imp 22972 89
imp 22970 22973
imp 22974 89
+ 1859 1
= 22976 281
imp 22977 89
imp 15508 22978
imp 22979 89
imp 4227 89
imp 37 22981
imp 22982 89
imp 22980 22983
imp 22975 22984
= 4563 629
imp 22986 89
all 22987
imp 22988 89
* 281 127
+ 22990 479
= 22991 629
imp 22992 89
imp 22989 22993
imp 22994 89
+ 2016 1
= 22996 629
imp 22997 89
imp 15602 22998
imp 22999 89
imp 4472 89
imp 1820 23001
imp 23002 89
imp 23000 23003
imp 22995 23004
all 23005
= 775 800
imp 23007 89
all 23008
imp 23009 89
+ 4534 17
= 23011 800
imp 23012 89
imp 23010 23013
imp 23014 89
= 7 800
imp 23016 89
all 23017
imp 23018 89
+ 7395 1
= 23020 800
imp 23021 89
imp 23019 23022
imp 23023 89
= 142 5
imp 23025 1822
imp 23026 89
imp 23024 23027
imp 23015 23028
all 23029
all 23030
= 775 833
imp 23032 89
all 23033
imp 23034 89
+ 11578 17
= 23036 833
imp 23037 89
imp 23035 23038
imp 23039 89
= 7760 833
imp 23041 89
imp 7086 23042
imp 23043 89
imp 23044 1824
imp 23040 23045
all 23046
all 23047
all 23048
= 1806 1186
imp 23050 89
imp 1804 23051
imp 23052 89
= 1815 1186
imp 23054 89
imp 1814 23055
imp 23056 89
imp 23057 1824
imp 23053 23058
all 23059
all 23060
all 23061
all 23062
spec 1831 479 3468
spec 23063 142 23064
spec 23049 5 23065
spec 23031 127 23066
spec 23006 1 23067
spec 22985 17 23068
mp 22966 23069 3468
mp 22955 23070 3468
mp 4226 3468 3468
intro 23072
intro 23073
mp 22957 23071 23074
intro 23075
dne 23076
intro 23077
mp 1804 3468 3468
mp 22947 23079 3468
intro 23080
mp 22955 23078 23081
mp 4226 3468 23082
intro 23083
gen 23084
mp 22949 3468 23085
intro 23086
dne 23087
intro 23088
mp 22950 3468 3468
intro 23090
intro 23091
mp 22952 3468 23092
intro 23093
dne 23094
mp 22950 23089 23095
intro 23096
mp 2402 3468 3468
intro 23098
intro 23099
mp 22952 3468 23100
intro 23101
dne 23102
mp 2402 23097 23103
intro 23104
imp 2396 19315
imp 474 22953
imp 23107 89
imp 23106 23108
mp 23107 3468 3468
intro 23110
intro 23111
mp 23109 3468 23112
intro 23113
dne 23114
mp 2396 3468 4241
intro 23116
mp 4218 4225 23117
mp 474 23115 23118
mp 22953 23105 23119
intro 23120
mp 22673 3468 3468
mp 2041 23122 3468
intro 23123
mp 22946 23121 23124
mp 37 3468 23125
intro 23126
gen 23127
mp 2043 3468 23128
intro 23129
dne 23130
intro 23131
mp 2044 3468 3468
intro 23133
intro 23134
mp 2046 3468 23135
intro 23136
dne 23137
mp 2044 23132 23138
intro 23139
mp 850 3468 3468
intro 23141
intro 23142
mp 2046 3468 23143
intro 23144
dne 23145
mp 850 23140 23146
intro 23147
mp 2048 3468 3468
intro 23149
intro 23150
mp 2050 3468 23151
intro 23152
dne 23153
mp 604 23154 19266
mp 2047 23148 23155
mp 119 3468 23156
intro 23157
mp 1664 3468 3468
intro 23159
intro 23160
mp 1675 3468 23161
intro 23162
dne 23163
mp 1630 23164 3468
subst 1170 1 127 23165 5006
mp 2039 3468 3468
intro 23167
intro 23168
mp 2050 3468 23169
intro 23170
dne 23171
mp 1630 23172 3468
subst 1821 127 1 23166 23173
mp 119 3468 23174
intro 23175
mp 2447 23158 23176
intro 23177
dne 23178
intro 23179
intro 23180
gen 23181
gen 23182
gen 23183
gen 23184
mp 2057 22944 23185
intro 23186
+ 142 7395
= 23188 19682
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
= 775 281
imp 23196 89
all 23197
imp 23198 89
imp 15508 1821
imp 23199 23200
imp 23195 23201
imp 15602 119
imp 1039 23203
imp 19832 23204
all 23205
spec 1933 142 3468
spec 23206 5 23207
spec 23202 1 23208
= 22462 19465
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
= 23188 19849
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 19847 23195
imp 23223 23224
= 22812 19496
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
= 22812 19825
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 19832 23239
imp 23232 23240
all 23241
+ 142 6992
+ 127 5476
= 23243 23244
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
+ 127 6992
+ 17 5476
= 23252 23253
imp 23254 89
all 23255
imp 23256 89
imp 23257 89
all 23258
imp 23259 89
= 23243 23253
imp 23261 89
all 23262
imp 23263 89
imp 23264 89
all 23265
imp 23266 89
imp 23260 23267
imp 23251 23268
all 23269
all 23270
spec 1955 142 3468
spec 23271 5 23272
spec 23242 127 23273
spec 23225 1 23274
imp 10897 3079
= 22758 479
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
imp 15508 23281
imp 23282 89
imp 4433 23283
imp 23284 89
imp 23276 23285
imp 23286 89
imp 23287 19856
spec 22526 142 22527
spec 23288 5 23289
mp 2002 23290 3468
mp 23216 23275 23291
+ 479 6913
= 19840 23293
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
imp 19817 19847
imp 23300 23301
+ 629 6928
= 23303 19496
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
= 23303 19825
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
all 23315
imp 23316 89
imp 19832 23317
imp 23310 23318
all 23319
spec 23271 127 23272
spec 23320 17 23321
spec 23302 1 23322
mp 2026 23323 3468
= 19532 2019
imp 23325 89
all 23326
imp 23327 89
imp 23328 89
all 23329
imp 23330 89
= 19848 19476
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 19689 23338
spec 19867 1 19868
spec 23339 17 23340
imp 10897 1663
= 22758 142
imp 23343 89
all 23344
imp 23345 89
imp 23346 89
imp 15508 23347
imp 23348 89
imp 4433 23349
imp 23350 89
imp 23342 23351
imp 23352 89
= 19848 23293
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 23353 23360
spec 19562 142 19563
spec 23361 1 23362
mp 2015 23363 3468
mp 23331 23341 23364
mp 22476 23324 23365
mp 19674 23292 23366
mp 22469 23209 23367
mp 1999 3468 3468
intro 23369
intro 23370
mp 2001 3468 23371
intro 23372
dne 23373
mp 1984 3468 4486
intro 23375
mp 4463 4470 23376
mp 1990 23374 23377
mp 622 3468 3468
intro 23379
intro 23380
mp 1997 23378 23381
intro 23382
dne 23383
mp 622 23368 23384
mp 2012 3468 3468
intro 23386
intro 23387
mp 2014 3468 23388
intro 23389
dne 23390
mp 1990 23391 23377
mp 1814 3468 3468
intro 23393
intro 23394
mp 2010 23392 23395
intro 23396
dne 23397
mp 1814 23385 23398
mp 119 3468 23399
intro 23400
mp 2003 3468 3468
intro 23402
intro 23403
mp 2014 3468 23404
intro 23405
dne 23406
mp 1984 23407 3468
subst 1170 1 17 23408 5006
+ 479 1967
+ 142 48
= 23410 23411
imp 23412 89
all 23413
imp 23414 89
imp 23415 89
all 23416
imp 23417 89
imp 23418 4226
imp 4226 23418
imp 23420 89
imp 23419 23421
+ 281 1967
= 23423 1969
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 23430 4227
imp 4227 23430
imp 23432 89
imp 23431 23433
imp 23434 89
spec 1982 127 3468
spec 23435 17 23436
mp 23419 3468 3468
intro 23438
intro 23439
mp 23422 23437 23440
intro 23441
dne 23442
+ 281 69
= 23444 19798
imp 23445 89
all 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
subst 23451 142 0 3468 3468
mp 23418 23443 23452
subst 4227 17 1 23409 23453
mp 1986 3468 3468
intro 23455
intro 23456
mp 2001 3468 23457
intro 23458
dne 23459
mp 1984 23460 3468
subst 1821 127 1 23454 23461
mp 119 3468 23462
intro 23463
mp 18859 23401 23464
intro 23465
dne 23466
intro 23467
mp 2027 3468 23468
= 22462 2019
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
all 23474
imp 23475 89
= 2017 19895
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
= 19840 19903
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23195 19847
imp 23490 23491
spec 23320 5 23321
spec 23492 17 23493
= 19848 19903
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 23195 23501
spec 19867 5 19868
spec 23502 127 23503
mp 23216 23504 23291
mp 23483 23494 23505
subst 1589 5 1 3468 3664
subst 23360 1 5 23507 23364
mp 23476 23506 23508
intro 23509
mp 2028 23469 23510
intro 23511
intro 23512
intro 23513
gen 23514
gen 23515
gen 23516
gen 23517
gen 23518
mp 2038 23187 23519
intro 23520
+ 142 12187
= 23522 1
= 1968 1
= 1968 128
refl 1969
law 23526
subst 23525 48 0 13434 23527
subst 23524 4348 17 4354 23528
subst 23523 1969 17 23529 3468
= 1 23522
add0 127
law 23532
= 23522 143
refl 1968
law 23535
subst 23534 1967 0 8730 23536
subst 23523 4350 127 23533 23537
subst 23531 1968 127 23538 23536
subst 4227 1968 17 23530 23539
mp 4226 3468 23540
intro 23541
gen 23542
mp 1972 3468 23543
intro 23544
dne 23545
mp 37 3468 23546
intro 23547
gen 23548
mp 1975 3468 23549
intro 23550
dne 23551
intro 23552
mp 1977 3468 23553
+ 142 1967
= 23555 1969
imp 23556 89
all 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
+ 17 1967
= 23563 1969
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
spec 1965 0 3468
spec 23570 5 23571
subst 23562 5 1 3468 23572
intro 23573
mp 1978 23554 23574
intro 23575
gen 23576
gen 23577
mp 1983 23521 23578
intro 23579
+ 5 15016
+ 5 70
= 23581 23582
imp 23583 89
all 23584
imp 23585 89
spec 1962 0 3468
+ 1 15015
= 23588 23588
spec 23584 0 3468
refl 23588
law 23591
mp 23589 23590 23592
intro 23593
mp 23586 23587 23594
intro 23595
gen 23596
gen 23597
mp 1966 23580 23598
intro 23599
= 23303 19912
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
+ 800 6992
+ 281 5476
= 23608 23609
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
* 800 148
+ 629 23617
= 23618 19912
imp 23619 89
all 23620
imp 23621 89
spec 23614 150 3468
* 629 150
+ 281 23624
* 629 25
+ 142 23626
= 23625 23627
spec 23620 25 3468
= 23618 1
+ 281 7711
+ 23631 7395
+ 629 7713
+ 23633 7705
= 23634 1
+ 479 20088
+ 23636 7395
+ 281 11578
+ 23638 7705
= 23639 1
+ 19475 20088
+ 281 7705
+ 23642 11578
= 23643 1
+ 19903 20088
+ 22812 11578
= 23646 1
+ 20067 142
+ 7016 23648
* 800 150
+ 479 23650
= 1 23651
= 23651 1
+ 7016 20067
+ 142 23654
* 5 800
* 127 800
+ 23656 23657
+ 479 23658
= 23659 1
+ 142 20067
+ 7016 23661
+ 479 23657
+ 23656 23663
+ 23656 1
= 23664 23665
spec 14265 20067 14266
refl 23662
law 23668
subst 23666 23661 23648 23667 23669
+ 479 23665
+ 23656 14263
= 23671 23672
spec 14278 7016 14279
spec 23673 20067 23674
subst 23660 23662 23649 23670 23675
= 23651 14263
= 23650 1
* 629 42
* 800 1919
= 23680 1
+ 6913 20088
+ 6928 11578
= 23683 1
+ 7016 20088
+ 23656 11578
= 23686 23665
spec 6961 17 6962
refl 23685
law 23689
subst 23687 20088 20067 23688 23690
+ 1 11578
= 23683 23692
spec 6961 1 6962
refl 23682
law 23695
subst 23693 6913 7016 23694 23696
subst 23684 23685 23654 23691 23697
* 800 8
+ 6928 5423
= 23699 23700
* 833 8
+ 6992 5476
= 23702 23703
all 23704
spec 74 629 3468
spec 23705 1 23706
spec 23701 17 23707
subst 23681 23682 23654 23698 23708
= 23650 5423
spec 4342 1 4343
refl 23626
law 23712
subst 23710 25 42 23711 23713
subst 23678 23679 23654 23709 23714
refl 23627
law 23716
subst 23677 23626 23654 23715 23717
subst 23653 23655 23649 23676 23718
subst 23652 23627 23649 23719 23717
+ 7016 142
+ 23721 20067
+ 23656 479
+ 23723 23657
= 23724 1
+ 23723 1
= 23726 23672
* 17 833
+ 23728 5
+ 23729 1
+ 23728 8
= 23730 23731
all 23732
spec 23 7016 3468
spec 23733 142 23734
spec 23727 20067 23735
subst 23725 23662 23649 23670 23736
+ 23721 20088
+ 23723 11578
= 23739 23726
refl 23738
law 23741
subst 23740 20088 20067 23688 23742
= 23646 23692
= 22812 1
+ 142 7016
spec 14265 7016 14266
= 22812 14263
refl 19903
law 23749
subst 23748 6913 7016 23694 23750
subst 23745 23746 23721 23747 23751
refl 23645
law 23753
subst 23744 19903 23721 23752 23754
subst 23647 23738 23722 23743 23755
subst 23647 23722 23649 23737 23756
subst 23647 23649 23627 23720 23757
= 23643 23692
refl 23641
law 23760
subst 23759 19475 19903 3468 23761
subst 23644 23645 23627 23758 23762
+ 20067 479
+ 7720 23764
= 1 23643
+ 7720 479
+ 23767 20067
+ 7722 281
+ 23769 23657
= 23770 1
+ 479 20067
+ 7720 23772
+ 281 23657
+ 7722 23774
+ 7722 1
= 23775 23776
+ 1 281
= 14275 23778
spec 15 479 3468
spec 23779 20067 23780
refl 23773
law 23782
subst 23777 23772 23764 23781 23783
+ 23769 1
+ 7722 14275
= 23785 23786
* 127 833
+ 23788 5
+ 23789 1
+ 23788 8
= 23790 23791
all 23792
spec 23 7720 3468
spec 23793 479 23794
spec 23787 20067 23795
subst 23771 23773 23765 23784 23796
+ 23767 20088
+ 23769 11578
= 23799 23785
refl 23798
law 23801
subst 23800 20088 20067 23688 23802
= 23642 1
+ 479 7720
spec 23779 7720 23780
= 23642 14275
refl 19475
law 23808
subst 23807 7395 7720 7735 23809
subst 23804 23805 23767 23806 23810
subst 23759 19475 23767 23811 23761
subst 23644 23798 23768 23803 23812
subst 23644 23768 23765 23797 23813
subst 23766 23641 23765 23814 23761
+ 23764 7720
+ 23657 281
+ 23817 7722
= 23818 1
+ 20067 23767
+ 23657 23776
+ 23657 1
+ 7722 23822
= 23821 23823
* 142 833
+ 23825 8
+ 23825 1
+ 5 23827
= 23826 23828
all 23829
spec 34 20067 3468
spec 23830 7720 23831
spec 23824 479 23832
+ 20067 23805
+ 281 7722
+ 23657 23835
= 23836 23822
refl 23834
law 23838
subst 23837 23805 23767 23806 23839
+ 23817 1
+ 23657 14275
= 23841 23842
+ 23825 5
+ 23844 1
= 23845 23826
all 23846
spec 23 20067 3468
spec 23847 479 23848
spec 23843 7720 23849
subst 23819 23834 23820 23840 23850
subst 23819 23820 23765 23833 23851
+ 23764 7395
+ 23817 7705
= 23854 23841
refl 23853
law 23856
subst 23855 7395 7720 7735 23857
+ 1 7705
= 23639 23859
= 23638 1
= 23638 14275
refl 23636
law 23863
subst 23862 20088 20067 23688 23864
subst 23861 23772 23764 23781 23865
refl 23637
law 23867
subst 23860 23636 23764 23866 23868
subst 23640 23853 23816 23858 23869
subst 23640 23816 23765 23852 23870
subst 23640 23765 23641 23815 23871
subst 23640 23641 23627 23763 23872
= 23634 23859
refl 23632
law 23875
subst 23874 23631 23636 3468 23876
subst 23635 23637 23627 23873 23877
+ 4091 281
+ 7720 23879
= 1 23634
+ 23879 7720
+ 10681 629
+ 23883 7722
= 23884 1
+ 7720 281
+ 4091 23886
+ 10681 23776
+ 10681 1
+ 7722 23889
= 23888 23890
+ 4083 8
+ 4083 1
+ 5 23893
= 23892 23894
all 23895
spec 34 4091 3468
spec 23896 7720 23897
spec 23891 281 23898
+ 281 7720
+ 4091 23900
+ 629 7722
+ 10681 23902
= 23903 23889
+ 629 1
+ 1 629
= 23905 23906
spec 15 281 3468
spec 23907 7720 23908
refl 23901
law 23910
subst 23904 23900 23886 23909 23911
+ 23883 1
+ 10681 23905
= 23913 23914
+ 4083 5
+ 23916 1
= 23917 23892
all 23918
spec 23 4091 3468
spec 23919 281 23920
spec 23915 7720 23921
subst 23885 23901 23887 23912 23922
subst 23885 23887 23880 23899 23923
+ 23879 7395
+ 23883 7705
= 23926 23913
refl 23925
law 23928
subst 23927 7395 7720 7735 23929
= 23633 1
+ 281 4091
spec 23907 4091 23908
= 23633 23905
refl 23631
law 23935
subst 23934 7711 4091 7716 23936
subst 23931 23932 23879 23933 23937
subst 23874 23631 23879 23938 23876
subst 23635 23925 23882 23930 23939
subst 23635 23882 23880 23924 23940
subst 23881 23632 23880 23941 23876
+ 7720 4091
+ 281 23943
+ 7722 10681
+ 629 23945
= 23946 1
+ 7720 23932
+ 629 10681
+ 7722 23949
= 23950 23776
refl 23948
law 23952
subst 23951 23932 23879 23933 23953
+ 629 23776
+ 7722 23905
= 23955 23956
+ 800 8
+ 5 7795
= 23958 23959
all 23960
spec 34 281 3468
spec 23961 7720 23962
spec 23957 4091 23963
subst 23947 23948 23880 23954 23964
= 23618 23905
= 23617 1
* 629 1919
* 800 1858
= 23969 1
+ 7395 7711
+ 7705 7713
= 23972 1
+ 7720 7711
+ 7722 7713
= 23975 23776
refl 23974
law 23977
subst 23976 7711 4091 7716 23978
+ 1 7713
= 23972 23980
refl 23971
law 23982
subst 23981 7395 7720 7735 23983
subst 23973 23974 23943 23979 23984
* 800 25
+ 7705 5423
= 23986 23987
spec 23705 5 23706
spec 23988 127 23989
subst 23970 23971 23943 23985 23990
= 23617 5423
spec 14546 5 14547
refl 23624
law 23994
subst 23992 150 1919 23993 23995
subst 23967 23968 23943 23991 23996
refl 23625
law 23998
subst 23966 23624 23943 23997 23999
subst 23630 23944 23880 23965 24000
subst 23630 23880 23632 23942 24001
subst 23630 23632 23627 23878 24002
mp 23628 23629 24003
intro 24004
mp 23622 23623 24005
intro 24006
mp 23616 3468 24007
intro 24008
gen 24009
mp 19906 3468 24010
intro 24011
dne 24012
mp 23607 3468 24013
intro 24014
gen 24015
mp 19909 3468 24016
intro 24017
dne 24018
mp 23490 3468 24019
intro 24020
gen 24021
mp 1875 3468 24022
intro 24023
dne 24024
mp 23483 3468 24025
intro 24026
gen 24027
mp 1878 3468 24028
intro 24029
dne 24030
intro 24031
intro 24032
gen 24033
gen 24034
gen 24035
gen 24036
mp 1956 23600 24037
intro 24038
imp 394 1821
imp 136 24040
spec 229 5 3468
spec 24041 1 24042
= 775 14570
imp 24044 89
all 24045
imp 24046 89
imp 24047 136
imp 1950 24048
+ 5 479
= 184 24050
imp 24051 89
all 24052
imp 24053 89
imp 24054 123
imp 22469 24055
all 24056
spec 1927 17 3468
spec 24057 5 24058
spec 24049 1 24059
mp 1787 24060 3468
= 128 1919
imp 24062 89
all 24063
imp 24064 89
imp 745 3507
imp 22673 24066
= 672 17
imp 24068 89
all 24069
imp 24070 89
imp 123 4292
imp 24071 24072
all 24073
spec 140 6 3468
spec 24074 17 24075
spec 24067 42 24076
mp 850 24077 3468
spec 24063 1 3468
mp 12840 24079 23711
intro 24080
mp 24065 24078 24081
mp 1923 24061 24082
mp 123 24043 24083
= 7 1861
imp 24085 89
all 24086
imp 24087 89
= 184 14570
imp 24089 89
all 24090
imp 24091 89
imp 24092 123
imp 1943 24093
spec 24057 1 24058
spec 24094 5 24095
= 22591 19456
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
imp 1950 24103
= 19532 19895
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
all 24109
imp 24110 89
imp 22469 24111
all 24112
spec 1799 17 3468
spec 24113 5 24114
spec 24104 1 24115
mp 1787 24116 3468
mp 1796 24096 24117
= 128 1861
imp 24119 89
all 24120
imp 24121 89
spec 19255 13019 19256
mp 534 24123 3468
= 18 13019
spec 24120 5 3468
spec 4342 5 4343
mp 24125 24126 24127
intro 24128
mp 24122 24124 24129
mp 24088 24118 24130
mp 219 24084 24131
intro 24132
intro 24133
intro 24134
gen 24135
gen 24136
gen 24137
mp 1934 24039 24138
intro 24139
= 184 17
imp 24141 89
all 24142
imp 24143 89
spec 196 5 3468
+ 1919 1
= 24146 17
imp 24147 89
all 24148
imp 24149 89
= 775 1858
imp 24151 89
all 24152
imp 24153 89
+ 1858 1
= 24155 5
imp 24156 89
all 24157
imp 24158 89
imp 24159 3507
imp 24154 24160
spec 24074 42 24075
spec 24161 5 24162
mp 1923 24163 3468
imp 201 24159
imp 1943 24165
+ 17 479
+ 24167 1
= 24168 5
imp 24169 89
all 24170
imp 24171 89
imp 201 24172
imp 22469 24173
all 24174
spec 1917 17 3468
spec 24175 1 24176
spec 24166 5 24177
mp 1796 24178 24117
imp 402 534
spec 669 5 3468
spec 24180 1 24181
mp 215 24182 3468
mp 494 24179 24183
mp 24150 24164 24184
mp 24144 24145 24185
intro 24186
dne 24187
intro 24188
intro 24189
gen 24190
gen 24191
gen 24192
mp 1928 24140 24193
intro 24194
= 128 413
imp 24196 89
all 24197
imp 24198 89
imp 3507 136
imp 24199 24200
imp 123 745
imp 20480 24202
all 24203
spec 140 5 3468
spec 24204 6 24205
spec 24201 1 24206
spec 117 5 3468
mp 7090 24207 24208
mp 201 24209 3468
+ 12951 1
= 24211 17
imp 24212 89
all 24213
imp 24214 89
= 174 17
imp 24216 89
all 24217
imp 24218 89
= 24211 150
imp 24220 89
all 24221
imp 24222 89
+ 12981 1
= 24224 148
imp 24225 89
all 24226
imp 24227 89
= 149 5
imp 24229 89
all 24230
imp 24231 89
= 24224 5
imp 24233 89
all 24234
imp 24235 89
imp 24232 24236
imp 24228 24237
+ 479 281
+ 24239 1
= 24240 17
imp 24241 89
all 24242
imp 24243 89
= 24240 5
imp 24245 89
all 24246
imp 24247 89
imp 123 24248
imp 24244 24249
all 24250
spec 140 1861 3468
spec 24251 25 24252
spec 24238 5 24253
= 143 142
imp 24255 89
all 24256
imp 24257 89
= 14263 5
imp 24259 89
all 24260
imp 24261 89
= 24224 14317
imp 24263 89
all 24264
imp 24265 89
imp 24262 24266
imp 24258 24267
= 14263 479
imp 24269 89
all 24270
imp 24271 89
+ 20826 1
= 24273 586
imp 24274 89
all 24275
imp 24276 89
imp 123 24277
imp 24272 24278
all 24279
= 14275 127
imp 24281 89
all 24282
imp 24283 89
+ 281 17
+ 24285 1
= 24286 150
imp 24287 89
all 24288
imp 24289 89
imp 123 24290
imp 24284 24291
all 24292
all 24293
spec 159 17 3468
spec 24294 17 24295
spec 24280 127 24296
spec 24268 1 24297
mp 4418 24298 4493
imp 207 24262
imp 10928 24300
spec 1309 127 3468
spec 24301 1 24302
mp 2245 24303 20868
mp 207 24304 3468
mp 745 24299 24305
mp 24223 24254 24306
= 150 1
imp 24308 24232
spec 125 25 3468
spec 24309 5 24310
mp 120 24311 3468
mp 24219 24307 24312
intro 24313
imp 4292 3833
spec 204 17 3468
spec 24315 5 24316
mp 3503 24317 3468
= 4350 1
= 4350 128
subst 24320 0 1 8622 13938
subst 24319 25 5 3468 24321
subst 3655 4348 5 24322 13939
mp 37 24318 24323
intro 24324
mp 207 24314 24325
mp 24215 3468 24326
intro 24327
gen 24328
mp 122 24210 24329
intro 24330
dne 24331
intro 24332
intro 24333
gen 24334
gen 24335
gen 24336
mp 1918 24195 24337
intro 24338
imp 22850 2245
spec 1775 17 3468
spec 24340 1 24341
+ 1232 1777
+ 4350 1779
= 24343 24344
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
+ 1861 1859
+ 4348 1862
= 24352 24353
imp 24354 89
all 24355
imp 24356 89
imp 24357 89
all 24358
imp 24359 89
= 1935 22687
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 24360 24367
+ 1858 2016
+ 1861 2018
= 24369 24370
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
imp 24377 19902
all 24378
+ 1858 7395
+ 1861 6913
= 24380 24381
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
all 24386
imp 24387 89
= 23188 19476
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 24388 24395
all 24396
all 24397
spec 1883 17 3468
spec 24398 1 24399
spec 24379 0 24400
spec 24368 5 24401
+ 2618 1859
= 24403 1936
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
spec 24104 8 24115
mp 1900 24411 3468
subst 24103 8 8 15058 24412
subst 24410 5 3530 13943 24413
mp 24351 24402 24414
mp 22587 24342 24415
intro 24416
mp 1901 3468 24417
= 24343 1789
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
+ 2618 1862
= 22591 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
imp 24410 24433
spec 24113 8 24114
spec 24434 5 24435
+ 142 0
+ 24437 1862
= 22591 24438
imp 24439 89
all 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
imp 24367 24360
imp 19902 24377
all 24447
imp 24395 24388
all 24449
all 24450
spec 1888 17 3468
spec 24451 1 24452
spec 24448 0 24453
spec 24446 5 24454
spec 22851 1 22852
mp 1754 24456 3468
mp 22587 24455 24457
subst 24445 8 8 15058 24458
subst 24410 3530 5 12847 24459
mp 24425 24436 24460
intro 24461
mp 1902 24418 24462
intro 24463
gen 24464
gen 24465
gen 24466
mp 1908 24339 24467
intro 24468
= 1778 22580
imp 24470 89
all 24471
imp 24472 89
imp 24473 89
all 24474
imp 24475 89
* 127 0
+ 17 24477
= 24478 1766
imp 24479 89
all 24480
imp 24481 89
spec 24474 0 3468
= 23581 19579
spec 24480 1 3468
= 24478 1
= 163 1
+ 0 163
= 1 24488
= 24488 1
+ 0 4411
spec 3 4411 3468
= 24488 2
refl 19579
law 24494
subst 24493 70 4411 4504 24495
subst 24490 24491 4411 24492 24496
subst 24489 19579 4411 24497 24495
subst 24487 4411 19579 24498 4504
subst 4501 70 5 3468 4506
subst 1821 70 19579 24499 24500
= 24478 25
mul0 17
law 24503
refl 23581
law 24505
subst 24502 15016 0 24504 24506
subst 24486 3530 5 12847 24507
subst 24486 5 19579 24501 24508
mp 24484 24485 24509
intro 24510
mp 24482 24483 24511
intro 24512
mp 24476 3468 24513
intro 24514
gen 24515
mp 1305 3468 24516
intro 24517
dne 24518
intro 24519
gen 24520
gen 24521
mp 1892 24469 24522
intro 24523
+ 14290 2016
+ 12951 2018
= 24525 24526
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
all 24531
imp 24532 89
+ 142 281
+ 24534 7395
+ 12981 6913
= 24535 24536
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
all 24541
imp 24542 89
+ 14290 18405
= 24544 24526
imp 24545 89
all 24546
imp 24547 89
spec 24541 5 3468
spec 24546 1 3468
= 24544 1
+ 17 1871
+ 127 19939
= 24553 1
+ 17 1872
+ 127 19464
= 24556 1
+ 5531 1861
+ 12951 2016
= 1 24559
= 24559 1
+ 1861 5531
+ 12951 20065
= 24563 1
+ 5531 127
+ 17 24565
+ 20065 1
+ 127 24567
+ 20065 128
= 24568 24569
spec 14301 5531 14302
spec 24570 127 24571
+ 127 5531
+ 17 24573
+ 142 20065
+ 127 24575
= 24576 128
spec 14546 5531 14547
refl 24574
law 24579
subst 24577 24573 24565 24578 24580
+ 127 143
= 24211 24582
spec 14320 127 14321
spec 24583 5531 24584
subst 24564 24574 24566 24581 24585
subst 24564 24566 24558 24572 24586
= 24559 24211
refl 1863
law 24589
subst 24588 1862 5531 12000 24590
subst 24561 24562 24558 24587 24591
subst 24560 1863 24558 24592 24590
= 24556 128
= 19464 143
subst 24595 1862 5531 12000 20045
subst 19941 24573 24565 24578 24596
refl 24555
law 24598
subst 24594 1872 24565 24597 24599
subst 24557 24566 24558 24572 24600
subst 24557 24558 1863 24593 24601
= 24553 128
refl 24552
law 24604
subst 24603 1871 1872 3468 24605
subst 24554 24555 1863 24602 24606
* 5 479
+ 24608 1858
= 1 24553
+ 24608 142
+ 17 24611
+ 19946 1
+ 127 24613
+ 19946 128
= 24614 24615
spec 14301 24608 14302
spec 24616 142 24617
+ 142 24608
spec 14265 24608 14266
= 19939 14263
spec 11336 5 11337
refl 1871
law 24623
subst 24621 1859 24608 24622 24624
subst 19940 24619 24611 24620 24625
subst 24603 1871 24611 24626 24605
subst 24554 24612 24609 24618 24627
subst 24610 24552 24609 24628 24605
+ 1858 24608
+ 14290 19946
= 24631 1
+ 17 24619
+ 479 19946
+ 127 24634
= 24635 128
refl 24633
law 24637
subst 24636 24619 24611 24620 24638
spec 14316 24608 14322
subst 24632 24633 24612 24639 24640
subst 24632 24612 24609 24618 24641
= 24544 14314
refl 1860
law 24644
subst 24643 1859 24608 24622 24645
subst 24551 24630 24609 24642 24646
subst 24551 24609 24552 24629 24647
subst 24551 24552 1863 24607 24648
mp 1864 24550 24649
intro 24650
mp 24548 24549 24651
intro 24652
mp 24543 3468 24653
intro 24654
gen 24655
mp 1875 3468 24656
intro 24657
dne 24658
mp 24533 3468 24659
intro 24660
gen 24661
mp 1878 3468 24662
intro 24663
dne 24664
intro 24665
gen 24666
gen 24667
gen 24668
gen 24669
mp 1889 24524 24670
intro 24671
= 19939 2019
imp 24673 89
all 24674
imp 24675 89
spec 23298 5 3468
spec 24674 1 3468
= 24552 24555
+ 1 19939
+ 1 19464
= 24680 24681
= 19939 19464
imp 24682 24683
+ 1 23631
= 24685 13
= 23631 5
imp 24686 24687
all 24688
spec 46 1871 3468
spec 24689 1872 24690
spec 24684 17 24691
= 1 24556
subst 24693 24555 24558 24601 24599
subst 24561 24558 24555 24694 24592
subst 24551 1863 24555 24695 3468
= 1 24544
subst 24697 1860 24609 24647 24645
subst 24554 24609 1860 24698 24628
subst 24554 1860 24555 24696 24699
mp 24679 24692 24700
mp 1873 24678 24701
intro 24702
mp 24676 24677 24703
intro 24704
mp 23300 3468 24705
intro 24706
gen 24707
mp 1866 3468 24708
intro 24709
dne 24710
mp 2026 3468 24711
intro 24712
gen 24713
mp 1869 3468 24714
intro 24715
dne 24716
intro 24717
gen 24718
gen 24719
gen 24720
gen 24721
mp 1884 24672 24722
intro 24723
= 4272 142
imp 24725 89
imp 1635 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 604 24731
imp 24732 89
imp 22621 24733
imp 24734 89
imp 24735 89
all 24736
imp 21857 89
imp 534 24738
imp 24739 89
imp 24740 89
all 24741
imp 24742 89
imp 355 24743
imp 24744 89
imp 1653 24745
imp 24746 89
imp 24747 89
all 24748
imp 24749 89
spec 1661 17 3468
spec 24750 5 24751
= 1778 22604
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
spec 24757 1 3468
+ 127 15016
= 23582 24761
spec 1848 0 3468
= 1765 1
+ 163 17
= 24765 1
+ 142 24477
= 1 24767
= 24767 1
= 24767 143
refl 24761
law 24771
subst 24770 15016 0 24504 24772
subst 24769 4350 127 23533 24773
subst 24768 24761 127 24774 24772
= 162 479
imp 24776 89
imp 1814 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
imp 474 24782
imp 24783 89
imp 22898 24784
imp 24785 89
imp 2396 3079
= 22641 479
imp 24788 89
all 24789
imp 24790 89
imp 24791 89
imp 1635 24792
imp 24793 89
imp 474 24794
imp 24795 89
imp 24787 24796
imp 24797 89
imp 24798 24725
imp 24786 24799
imp 1984 1531
= 4741 281
imp 24802 89
imp 15508 24803
imp 24804 89
imp 24805 89
all 24806
imp 24807 89
imp 1990 24808
imp 24809 89
imp 24801 24810
imp 24811 89
imp 1984 7396
= 2004 281
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
imp 1814 24818
imp 24819 89
imp 1990 24820
imp 24821 89
imp 24813 24822
imp 24823 89
imp 24824 1816
imp 24812 24825
all 24826
= 1636 629
imp 24828 89
imp 1635 24829
imp 24830 89
imp 24831 89
all 24832
imp 24833 89
imp 604 24834
imp 24835 89
imp 1631 24836
imp 24837 89
imp 1630 5533
= 1665 629
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
imp 534 24844
imp 24845 89
imp 604 24846
imp 24847 89
imp 24839 24848
imp 24849 89
= 1616 281
imp 24850 24851
imp 24838 24852
all 24853
all 24854
spec 1844 127 3468
spec 24855 17 24856
spec 24827 1 24857
spec 24800 5 24858
mp 24735 24859 3468
mp 2051 24860 3468
subst 24766 127 24761 24775 24861
+ 4411 5
= 1 24765
= 24765 42
refl 1683
law 24866
subst 24865 70 4411 4504 24867
subst 24864 1683 24863 24868 24867
+ 5 4411
spec 12840 4411 12841
= 1765 25
refl 23582
law 24873
subst 24872 70 4411 4504 24874
subst 24764 24870 24863 24871 24875
subst 24764 24863 1683 24869 24876
subst 24764 1683 24761 24862 24877
mp 24762 24763 24878
intro 24879
mp 1850 24760 24880
intro 24881
mp 24759 3468 24882
intro 24883
gen 24884
mp 24737 24752 24885
intro 24886
dne 24887
intro 24888
gen 24889
gen 24890
gen 24891
mp 1857 24724 24892
intro 24893
imp 2396 1630
= 5328 479
imp 24896 89
imp 1814 24897
imp 24898 89
imp 24899 89
all 24900
imp 24901 89
imp 474 24902
imp 24903 89
imp 24895 24904
imp 24905 89
imp 24798 1640
imp 24906 24907
imp 474 24908
imp 24824 1819
imp 24812 24910
imp 1990 24911
all 24912
imp 24851 89
imp 534 24914
imp 24915 89
imp 24850 24916
imp 24838 24917
imp 604 24918
all 24919
all 24920
spec 1838 127 3468
spec 24921 17 24922
spec 24913 5 24923
spec 24909 1 24924
mp 604 24925 19266
mp 1647 24926 3468
mp 1676 24927 3468
mp 1617 3468 3468
intro 24929
intro 24930
mp 1619 24928 24931
intro 24932
dne 24933
mp 1617 3468 24934
intro 24935
= 556 1
= 556 13
= 463 4411
subst 24939 17 0 3468 18356
subst 8502 1967 0 8730 24940
refl 1616
law 24942
subst 24938 69 0 24941 24943
subst 24937 2 1 15055 24944
subst 24937 1 127 23165 24945
mp 1617 3468 24946
intro 24947
mp 2447 24936 24948
intro 24949
dne 24950
intro 24951
intro 24952
gen 24953
gen 24954
gen 24955
gen 24956
mp 1845 24894 24957
intro 24958
mp 1644 3468 3468
intro 24960
intro 24961
mp 1646 3468 24962
intro 24963
dne 24964
mp 604 24965 3468
= 556 142
imp 24967 89
imp 2402 24968
imp 24969 89
= 5418 281
imp 24971 89
imp 15508 24972
imp 24973 89
imp 2397 89
imp 3655 24975
+ 1805 5
= 24977 479
imp 24978 89
imp 622 24979
imp 24980 89
+ 5415 17
= 24982 281
imp 24983 89
imp 23199 24984
imp 24985 89
imp 22980 23027
imp 24986 24987
= 672 629
imp 24989 89
all 24990
imp 24991 89
+ 3123 127
= 24993 629
imp 24994 89
imp 24992 24995
imp 24996 89
= 479 5
imp 24998 3833
imp 24999 89
imp 23000 25000
imp 24997 25001
all 25002
+ 3412 17
= 25004 800
imp 25005 89
imp 23010 25006
imp 25007 89
= 281 5
imp 25009 1822
imp 25010 89
imp 23024 25011
imp 25008 25012
all 25013
all 25014
spec 23049 127 23065
spec 25015 5 25016
spec 25003 1 25017
spec 24988 17 25018
mp 24981 25019 3468
mp 22955 25020 3468
mp 2397 3468 3468
intro 25022
intro 25023
mp 24976 25021 25024
intro 25025
dne 25026
subst 24974 5 17 25027 3468
intro 25028
mp 22955 25029 23081
mp 1810 3468 25030
intro 25031
gen 25032
mp 22949 3468 25033
intro 25034
dne 25035
intro 25036
mp 22950 25037 23095
intro 25038
mp 2402 25039 23103
intro 25040
mp 474 23115 3468
mp 22953 25041 25042
intro 25043
mp 1637 3468 3468
intro 25045
intro 25046
mp 1639 3468 25047
intro 25048
dne 25049
mp 1637 25044 25050
intro 25051
mp 1635 3468 3468
intro 25053
intro 25054
mp 1639 3468 25055
intro 25056
dne 25057
mp 1635 25052 25058
intro 25059
mp 1640 25060 3468
mp 24970 3468 25061
intro 25062
gen 25063
mp 1642 24966 25064
intro 25065
dne 25066
intro 25067
intro 25068
intro 25069
gen 25070
gen 25071
gen 25072
gen 25073
mp 1839 24959 25074
intro 25075
= 479 208
imp 25077 89
all 25078
spec 452 142 3468
spec 22549 142 22550
mp 22543 25081 22555
intro 23079
intro 25083
mp 1809 3468 25084
intro 25085
dne 25086
mp 1804 25082 25087
mp 1990 25080 25088
= 142 17
imp 1820 89
imp 25090 25091
imp 25092 89
= 672 6
imp 25094 89
all 25095
imp 25096 89
* 208 142
+ 25098 127
= 25099 281
imp 25100 89
imp 25097 25101
imp 25102 89
+ 13469 5
= 25104 281
imp 25105 89
imp 188 25106
imp 25107 89
= 128 479
imp 25109 89
all 25110
imp 25111 89
= 14263 127
imp 25113 89
all 25114
imp 25115 89
= 8 281
imp 25117 89
all 25118
imp 25119 89
imp 25120 4472
imp 16646 25121
spec 229 142 3468
spec 25122 17 25123
= 775 183
imp 25125 89
all 25126
imp 25127 89
+ 13473 17
= 25129 629
+ 58 142
= 25131 629
imp 25132 478
imp 25130 25133
imp 25128 25134
= 672 413
imp 25136 89
all 25137
imp 25138 89
* 183 5
+ 25140 127
= 25141 800
* 183 1
+ 25143 479
= 25144 800
imp 25145 219
imp 25142 25146
imp 25139 25147
all 25148
= 3377 671
imp 25150 89
all 25151
imp 25152 89
+ 3754 142
= 25154 833
= 697 833
imp 25156 219
imp 25155 25157
imp 25153 25158
all 25159
all 25160
= 679 1186
= 682 1186
imp 25163 219
imp 25162 25164
imp 677 25165
all 25166
all 25167
all 25168
= 679 2724
= 682 2724
imp 25171 219
imp 25170 25172
imp 677 25173
all 25174
all 25175
all 25176
all 25177
spec 691 281 3468
spec 25178 1 25179
spec 25169 5 25180
spec 25161 127 25181
spec 25149 17 25182
spec 25135 142 25183
mp 188 25184 3468
mp 25105 25185 3468
mp 25100 25186 3468
mp 25116 25124 25187
= 3377 183
imp 25189 89
all 25190
imp 25191 89
* 6 479
+ 25193 142
= 25194 629
+ 58 17
= 25196 629
imp 25197 25120
imp 25195 25198
imp 25192 25199
= 4563 413
imp 25201 89
all 25202
imp 25203 89
+ 25140 479
= 25205 800
+ 25143 127
= 25207 800
imp 25208 219
imp 25206 25209
imp 25204 25210
all 25211
= 4662 671
imp 25213 89
all 25214
imp 25215 89
+ 3754 281
= 25217 833
imp 25218 25157
imp 25216 25219
all 25220
all 25221
spec 25169 127 25180
spec 25222 5 25223
spec 25212 142 25224
spec 25200 17 25225
mp 25097 25226 3468
mp 25100 25227 3468
mp 25105 25228 3468
mp 25112 25188 25229
mp 25090 3468 25230
+ 25098 5
= 25099 25232
= 14545 42
imp 25234 25090
= 14264 13
imp 25236 24998
all 25237
spec 46 127 3468
spec 25238 5 25239
spec 25235 25098 25240
= 25194 1
= 629 1
= 25129 25196
subst 7396 142 17 25230 7703
refl 25104
law 25246
subst 25244 17 142 25245 25247
= 1 25129
subst 25249 25104 281 3468 25247
subst 25243 25104 25232 25248 25250
subst 25242 281 25232 25251 3468
mp 25233 25241 25252
mp 1820 25231 25253
intro 25254
intro 25255
mp 25105 3468 3468
intro 25257
intro 25258
mp 25107 3468 25259
intro 25260
dne 25261
mp 25105 25256 25262
intro 25263
mp 188 3468 3468
intro 25265
intro 25266
mp 25107 3468 25267
intro 25268
dne 25269
mp 188 25264 25270
intro 25271
+ 4162 17
= 25273 629
imp 25274 89
imp 3507 25275
imp 25276 89
subst 25277 479 208 3468 3468
mp 25108 25272 25278
intro 25279
mp 25100 3468 3468
intro 25281
intro 25282
mp 25102 3468 25283
intro 25284
dne 25285
mp 25100 25280 25286
intro 25287
mp 25097 3468 3468
intro 25289
intro 25290
mp 25102 3468 25291
intro 25292
dne 25293
mp 25097 25288 25294
intro 25295
+ 5531 142
= 25297 629
imp 25298 89
imp 4302 25299
imp 25300 89
subst 25301 479 208 3468 3468
mp 25103 25296 25302
mp 25093 3468 25303
intro 25304
gen 25305
mp 25079 25089 25306
intro 25307
dne 25308
intro 25309
intro 25310
gen 25311
gen 25312
gen 25313
gen 25314
gen 25315
gen 25316
mp 1832 25076 25317
intro 25318
spec 19470 1 3468
= 1780 1778
spec 19458 5 3468
+ 142 4740
= 1 25323
refl 1778
law 25325
subst 25324 1778 1780 3468 25326
mp 25321 25322 25327
intro 25328
mp 19460 25320 25329
intro 25330
mp 19472 3468 25331
intro 25332
gen 25333
mp 1783 3468 25334
intro 25335
dne 25336
mp 19463 3468 25337
intro 25338
gen 25339
mp 1786 3468 25340
intro 25341
dne 25342
intro 25343
gen 25344
gen 25345
gen 25346
mp 1800 25319 25347
intro 25348
+ 127 161
= 1779 25350
imp 25351 89
all 25352
imp 25353 89
= 1779 161
imp 25355 89
all 25356
imp 25357 89
= 1862 14317
imp 25359 89
all 25360
imp 25361 89
imp 25362 12717
imp 10928 25363
= 2018 18
imp 25365 89
all 25366
imp 25367 89
imp 25368 11396
imp 16678 25369
all 25370
spec 1763 127 3468
spec 25371 17 25372
spec 25364 163 25373
= 163 163
spec 25356 5 3468
refl 163
law 25377
mp 25375 25376 25378
intro 25379
mp 25358 25374 25380
= 368 1765
spec 25352 1 3468
= 1777 1
= 1 25350
refl 1765
law 25386
subst 25385 1765 1766 3468 25387
+ 0 1777
= 1 25389
= 25389 1
+ 0 4162
spec 3 4162 3468
= 25389 2
refl 1766
law 25395
subst 25394 368 4162 4170 25396
subst 25391 25392 4162 25393 25397
subst 25390 1766 4162 25398 25396
subst 25384 4162 1766 25399 4170
subst 25384 1766 1765 25388 25400
mp 25382 25383 25401
intro 25402
mp 25354 25381 25403
mp 2366 3468 25404
intro 25405
gen 25406
mp 1769 3468 25407
intro 25408
dne 25409
mp 372 3468 25410
intro 25411
gen 25412
mp 1772 3468 25413
intro 25414
dne 25415
intro 25416
gen 25417
gen 25418
mp 1776 25349 25419
intro 25420
= 368 13019
imp 25422 89
all 25423
imp 25424 89
= 1779 18
imp 25426 89
all 25427
imp 25428 89
imp 25429 2245
imp 11387 25430
= 1862 18
imp 25432 89
all 25433
imp 25434 89
imp 25435 10928
imp 12012 25436
all 25437
spec 1758 17 3468
spec 25438 1 25439
spec 25431 5 25440
mp 1754 25441 3468
subst 2245 8 13 15338 3468
mp 25425 25442 25443
intro 25444
intro 25445
gen 25446
gen 25447
gen 25448
mp 1764 25421 25449
intro 25450
+ 2618 1
= 25452 142
imp 25453 89
all 25454
imp 25455 89
spec 102 142 3468
subst 16678 0 17 4254 25457
intro 25458
= 128 0
imp 25460 89
all 25461
imp 25462 89
spec 1745 17 3468
= 24211 8830
imp 25465 89
all 25466
imp 25467 89
= 14318 8817
imp 25469 89
all 25470
imp 25471 89
= 143 0
imp 25473 89
all 25474
imp 25475 89
imp 25472 25476
+ 586 1
= 25478 18
imp 25479 89
all 25480
imp 25481 89
imp 25482 20413
all 25483
spec 181 17 3468
spec 25484 0 25485
spec 25477 127 25486
= 25452 8830
imp 25488 89
all 25489
imp 25490 89
= 24211 2618
imp 25492 89
all 25493
imp 25494 89
= 24224 16793
imp 25496 89
all 25497
imp 25498 89
+ 16793 1
= 25500 5
imp 25501 89
all 25502
imp 25503 89
imp 25504 24236
imp 25499 25505
spec 24251 1232 24252
spec 25506 8805 25507
= 1861 1232
= 12951 1
imp 25510 24236
spec 125 1861 3468
spec 25511 1232 25512
= 1 2618
spec 14546 17 14547
refl 1232
law 25516
subst 25514 1232 1861 25515 25517
mp 25509 25513 25518
mp 25495 25508 25519
= 143 8830
imp 25521 89
all 25522
imp 25523 89
= 25500 479
imp 25525 89
all 25526
imp 25527 89
imp 24262 25504
imp 25528 25529
+ 17502 1
= 25531 17
imp 25532 89
all 25533
imp 25534 89
= 25531 5
imp 25536 89
all 25537
imp 25538 89
imp 123 25539
imp 25535 25540
all 25541
spec 140 1232 3468
spec 25542 127 25543
spec 25530 8805 25544
mp 25456 25545 3468
= 127 8805
imp 4227 24262
spec 125 127 3468
spec 25548 8805 25549
= 1 8830
spec 3 127 3468
refl 8805
law 25553
subst 25551 8805 127 25552 25554
mp 25547 25550 25555
mp 25524 25546 25556
mp 25491 25520 25557
mp 25468 25487 25558
mp 25463 25464 25559
mp 1630 25459 25560
intro 25561
= 22976 142
imp 25563 89
all 25564
imp 25565 89
= 25452 1859
imp 25567 89
all 25568
imp 25569 89
= 25500 18405
imp 25571 89
all 25572
imp 25573 89
+ 18405 1
= 25575 5
imp 25576 89
all 25577
imp 25578 89
imp 25579 25504
imp 25574 25580
spec 25542 1779 25543
spec 25581 127 25582
= 1232 1779
= 2618 1
imp 25585 25504
spec 125 1232 3468
spec 25586 1779 25587
subst 10796 1779 1232 3468 10798
mp 25584 25588 25589
mp 25570 25583 25590
= 4741 142
imp 25592 89
all 25593
imp 25594 89
= 22976 4740
imp 25596 89
all 25597
imp 25598 89
= 25575 22990
imp 25600 89
all 25601
imp 25602 89
+ 22990 1
= 25604 5
imp 25605 89
all 25606
imp 25607 89
imp 25608 25579
imp 25603 25609
+ 7711 1
= 25611 17
imp 25612 89
all 25613
imp 25614 89
= 25611 5
imp 25616 89
all 25617
imp 25618 89
imp 123 25619
imp 25615 25620
all 25621
spec 140 1779 3468
spec 25622 1777 25623
spec 25610 127 25624
= 14275 281
imp 25626 89
all 25627
imp 25628 89
= 25575 2016
imp 25630 89
all 25631
imp 25632 89
imp 123 25633
imp 25629 25634
= 23905 629
imp 25636 89
all 25637
imp 25638 89
+ 20088 1
= 25640 7395
imp 25641 89
all 25642
imp 25643 89
imp 123 25644
imp 25639 25645
all 25646
= 7795 127
imp 25648 89
all 25649
imp 25650 89
+ 7705 1
= 25652 163
imp 25653 89
all 25654
imp 25655 89
imp 123 25656
imp 25651 25657
all 25658
all 25659
spec 172 142 3468
spec 25660 142 25661
spec 25647 1 25662
spec 25635 5 25663
spec 107 142 3468
mp 24272 25664 25665
mp 219 25666 21154
mp 25599 25625 25667
= 1777 127
= 4740 1
imp 25670 25608
spec 125 1777 3468
spec 25671 127 25672
mp 25669 25673 3468
mp 25595 25668 25674
mp 25566 25591 25675
mp 25456 25562 25676
mp 9943 3468 25677
intro 25678
= 2018 142
imp 25680 89
all 25681
imp 25682 89
spec 25681 1 3468
= 19456 2618
+ 1 2016
= 25686 14545
= 2016 142
imp 25687 25688
+ 1 20088
= 25690 13
= 20088 5
imp 25691 25692
all 25693
spec 46 1862 3468
spec 25694 127 25695
spec 25689 142 25696
= 2017 1
+ 22990 2016
= 25699 1
* 281 150
= 25701 1
= 25701 2018
refl 14805
law 25704
subst 25703 25 5 3468 25705
subst 25702 1859 2618 3468 25706
= 1 25701
* 281 128
+ 22990 2018
= 25709 25710
* 629 8
+ 7395 6913
= 25712 25713
all 25714
spec 74 479 3468
spec 25715 17 25716
spec 25711 1 25717
subst 25708 14805 14806 25718 25705
subst 25700 14805 2618 25707 25719
= 2017 25686
= 1 22990
refl 4740
law 25723
subst 25722 4740 142 3468 25724
refl 19456
law 25726
subst 25721 142 4740 25725 25727
subst 25698 14806 2618 25720 25728
mp 25685 25697 25729
mp 9940 25684 25730
intro 25731
mp 25683 3468 25732
intro 25733
gen 25734
mp 122 3468 25735
intro 25736
dne 25737
mp 9943 3468 25738
intro 25739
mp 215 25679 25740
intro 25741
dne 25742
mp 9943 3468 25743
intro 25744
gen 25745
mp 14781 3468 25746
intro 25747
dne 25748
mp 11387 3468 25749
intro 25750
gen 25751
mp 371 3468 25752
intro 25753
dne 25754
intro 25755
intro 25756
gen 25757
gen 25758
gen 25759
mp 1759 25451 25760
intro 25761
spec 228 0 9042
mp 1744 25763 3468
mp 112 25764 4158
intro 25765
gen 25766
mp 1746 25762 25767
intro 25768
spec 9639 1 3468
subst 1589 5 1727 3468 3664
subst 3457 1727 5 25771 21494
mp 1732 25770 25772
intro 25773
mp 9641 3468 25774
intro 25775
gen 25776
mp 1730 3468 25777
intro 25778
dne 25779
intro 25780
mp 1736 3468 25781
spec 2227 1 3468
subst 21267 1710 5 3468 3686
subst 1821 1710 1727 21494 25784
mp 1728 25783 25785
intro 25786
mp 2229 3468 25787
intro 25788
gen 25789
mp 1734 3468 25790
intro 25791
dne 25792
intro 25793
mp 1737 25782 25794
intro 25795
gen 25796
mp 1741 25769 25797
intro 25798
spec 381 51 19248
mp 1719 3468 3468
intro 25801
intro 25802
mp 1721 3468 25803
intro 25804
dne 25805
spec 350 51 3468
mp 1705 25806 25807
mp 1709 3468 3468
intro 25809
intro 25810
mp 1717 25808 25811
intro 25812
dne 25813
mp 1709 25800 25814
mp 3357 9043 25815
mp 359 25816 20300
intro 25817
intro 25818
gen 25819
gen 25820
mp 1726 25799 25821
intro 25822
= 1616 142
imp 25824 89
imp 534 25825
imp 25826 89
imp 25827 89
all 25828
imp 25829 89
imp 25830 89
all 25831
imp 25832 89
imp 359 25833
spec 1628 5 3468
spec 25834 1 25835
mp 359 25836 20300
imp 1676 89
all 25838
imp 25839 89
imp 24798 89
all 25841
imp 25842 89
spec 25841 1 3468
imp 1640 24798
imp 1819 24824
all 25846
imp 24916 24850
all 25848
all 25849
spec 1680 127 3468
spec 25850 17 25851
spec 25847 5 25852
spec 25845 1 25853
mp 1620 25854 3468
mp 1676 25844 25855
intro 25856
mp 25843 3468 25857
intro 25858
gen 25859
mp 1622 3468 25860
intro 25861
dne 25862
mp 25840 3468 25863
intro 25864
gen 25865
mp 1625 25837 25866
intro 25867
dne 25868
mp 1697 3468 25869
intro 25870
= 5 5
imp 206 25872
+ 59 17
= 25874 17
imp 25875 89
all 25876
imp 25877 89
imp 25878 89
imp 201 25879
imp 25880 89
imp 359 25881
imp 25882 89
imp 25873 25883
imp 25884 89
spec 1695 5 3468
intro 3664
mp 25873 3468 25887
spec 4178 1 4179
mp 359 25889 3468
mp 3647 25890 8622
intro 25891
dne 25892
intro 25893
mp 25882 25888 25894
intro 25895
mp 25885 25886 25896
intro 25897
mp 1697 3468 25898
intro 25899
mp 207 25871 25900
intro 25901
dne 25902
gen 25903
gen 25904
mp 1699 25823 25905
intro 25906
= 246 183
imp 25908 89
all 25909
imp 25910 89
imp 201 359
imp 25911 25912
spec 4185 208 4186
spec 25913 17 25914
spec 22552 1 22553
mp 112 25916 4158
mp 350 25915 25917
mp 1619 3468 19270
intro 25919
dne 25920
mp 534 25918 25921
mp 604 4180 25922
mp 3641 25923 4254
intro 25924
dne 25925
intro 25926
mp 1664 3468 25927
mp 534 3468 25921
spec 1667 5 3468
mp 1619 3468 24931
intro 25931
dne 25932
mp 1617 25930 25933
intro 25934
mp 1669 25929 25935
intro 25936
intro 25937
mp 1673 25928 25938
intro 25939
intro 25940
gen 25941
gen 25942
gen 25943
gen 25944
mp 1681 25907 25945
intro 25946
imp 24737 89
imp 1819 89
all 25949
imp 25950 89
imp 474 25951
imp 25952 89
imp 22640 25953
imp 25954 89
imp 25955 89
all 25956
imp 25957 89
spec 25956 5 3468
imp 1640 24906
imp 1819 24812
all 25961
imp 24916 24838
all 25963
all 25964
spec 1651 127 3468
spec 25965 17 25966
spec 25962 5 25967
spec 25960 1 25968
mp 1620 25969 3468
mp 1647 25959 25970
intro 25971
mp 25958 3468 25972
intro 25973
gen 25974
mp 1622 3468 25975
intro 25976
dne 25977
mp 25948 3468 25978
intro 25979
gen 25980
mp 1625 25837 25981
intro 25982
dne 25983
mp 1660 3468 25984
intro 25985
imp 206 21178
+ 15015 1
= 25988 17
imp 25989 89
imp 494 25990
imp 25991 89
imp 25992 89
all 25993
imp 25994 89
imp 359 25995
imp 25996 89
imp 25987 25997
imp 25998 89
spec 1658 0 3468
mp 25987 3468 21191
mp 25996 26001 25894
intro 26002
mp 25999 26000 26003
intro 26004
mp 1660 3468 26005
intro 26006
mp 207 25986 26007
intro 26008
dne 26009
gen 26010
gen 26011
mp 1662 25947 26012
intro 26013
mp 1631 3468 25927
spec 1641 1 3468
mp 1620 26016 3468
intro 26017
intro 26018
mp 1644 26015 26019
intro 26020
intro 26021
gen 26022
gen 26023
gen 26024
gen 26025
mp 1652 26014 26026
intro 26027
spec 452 1 3468
mp 359 26029 3468
imp 24731 89
all 26031
imp 26032 89
imp 24743 89
all 26034
imp 26035 89
subst 1589 5 208 3468 3664
+ 25143 5
= 26038 142
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
imp 5163 26043
imp 26044 89
imp 26045 89
all 26046
spec 430 1 3468
spec 429 17 26048
+ 3754 1
= 26050 479
imp 26051 89
imp 19247 26052
imp 26053 89
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
= 7 673
imp 26061 89
all 26062
imp 26063 89
+ 678 1
= 26065 281
imp 26066 89
imp 26064 26067
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
all 26073
imp 26074 89
spec 26073 1 3468
imp 696 26040
imp 26077 89
spec 26055 5 3468
mp 696 3468 3468
mp 26039 26080 3468
intro 26081
mp 26078 26079 26082
intro 26083
mp 26057 26076 26084
intro 26085
mp 26075 3468 26086
intro 26087
gen 26088
mp 26041 3468 26089
intro 26090
dne 26091
intro 26092
mp 26042 3468 3468
intro 26094
intro 26095
mp 26044 3468 26096
intro 26097
dne 26098
mp 26042 26093 26099
intro 26100
mp 5163 3468 3468
intro 26102
intro 26103
mp 26044 3468 26104
intro 26105
dne 26106
mp 5163 26101 26107
intro 26108
mp 26045 26109 3468
mp 26060 3468 26110
intro 26111
gen 26112
mp 26047 26049 26113
intro 26114
dne 26115
subst 26036 208 5 26037 26116
mp 26033 3468 26117
intro 26118
gen 26119
mp 211 26030 26120
intro 26121
dne 26122
intro 26123
gen 26124
gen 26125
mp 1629 26028 26126
intro 26127
imp 1608 89
imp 3357 26129
imp 1482 26130
all 26131
= 2183 10288
imp 26133 89
all 26134
imp 26135 89
= 2183 1429
imp 26137 89
all 26138
imp 26139 89
imp 219 26129
imp 1482 26141
all 26142
imp 26143 1615
imp 26140 26144
imp 1604 26145
spec 1599 1361 3468
spec 26146 51 26147
+ 1361 0
= 26149 1361
spec 1602 0 3468
= 26149 1
= 26149 3528
refl 26149
law 26154
subst 26153 1361 5020 5068 26155
subst 26152 10339 5020 10343 26156
subst 26152 5020 1361 9070 26157
mp 26150 26151 26158
intro 26159
mp 1604 26148 26160
+ 2182 51
= 26162 10288
spec 26134 51 3468
= 26162 1
= 1 10288
subst 26166 10288 10291 10395 10392
= 26162 3522
refl 26162
law 26169
subst 26168 2182 10290 10358 26170
subst 26165 10294 10291 10317 26171
subst 26165 10291 10288 26167 26172
mp 26163 26164 26173
intro 26174
mp 26136 26161 26175
= 1478 51
imp 26177 89
all 26178
imp 26179 89
spec 196 51 3468
spec 21213 1 21214
spec 21212 51 26182
mp 1482 26183 3468
mp 3357 26184 3468
mp 26180 26181 26185
intro 26186
intro 26187
intro 26188
gen 26189
mp 26132 26176 26190
mp 1615 26128 26191
intro 26192
= 1435 142
imp 26194 89
all 26195
imp 26196 89
= 672 1429
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
imp 26197 26202
imp 26203 89
imp 26204 123
all 26205
imp 26206 1585
imp 1482 26207
all 26208
imp 26209 89
imp 1499 26210
imp 26211 89
imp 1595 26212
imp 26212 1595
imp 26214 89
imp 26213 26215
spec 1583 5 3468
mp 26214 3468 3468
intro 26218
intro 26219
mp 26216 26217 26220
intro 26221
dne 26222
imp 394 21615
imp 1482 26224
spec 26225 1 3468
mp 1482 26226 3468
imp 3507 89
imp 26228 394
spec 1425 5 3468
spec 26229 1 26230
imp 26204 89
all 26232
spec 1474 17 3468
= 672 142
imp 26235 89
all 26236
imp 26237 89
spec 196 127 3468
* 413 413
+ 26240 1
= 26241 142
imp 26242 89
all 26243
imp 26244 89
= 672 26240
imp 26246 89
all 26247
imp 26248 89
* 671 671
= 3377 26250
imp 26251 89
all 26252
imp 26253 89
+ 26250 1
= 26255 5
imp 26256 89
all 26257
imp 26258 89
imp 26259 4302
imp 26254 26260
= 4563 17
imp 26262 89
all 26263
imp 26264 89
= 4563 5
imp 26266 89
all 26267
imp 26268 89
imp 123 26269
imp 26265 26270
all 26271
* 183 183
spec 140 413 3468
spec 26272 26273 26274
spec 26261 127 26275
mp 26249 26276 3468
= 26241 454
imp 26278 89
all 26279
imp 26280 89
= 26255 1549
imp 26282 89
all 26283
imp 26284 89
= 1550 5
imp 26286 89
all 26287
imp 26288 89
imp 26289 26259
imp 26285 26290
* 673 673
+ 26292 1
= 26293 17
imp 26294 89
all 26295
imp 26296 89
= 26293 5
imp 26298 89
all 26299
imp 26300 89
imp 123 26301
imp 26297 26302
all 26303
* 1 1
spec 140 26273 3468
spec 26304 26305 26306
spec 26291 127 26307
= 26255 69
imp 26309 89
all 26310
imp 26311 89
imp 4292 26312
imp 24071 26313
= 3377 127
imp 26315 89
all 26316
imp 26317 89
* 673 17
+ 26319 1
= 26320 163
imp 26321 89
all 26322
imp 26323 89
imp 123 26324
imp 26318 26325
all 26326
= 4563 127
imp 26328 89
all 26329
imp 26330 89
* 899 17
+ 26332 1
= 26333 163
imp 26334 89
all 26335
imp 26336 89
imp 123 26337
imp 26331 26338
all 26339
all 26340
spec 172 183 3468
spec 26341 1 26342
spec 26327 183 26343
spec 26314 1 26344
imp 136 4292
imp 979 26346
spec 4305 5 4306
spec 26347 1 26348
mp 3503 26349 3468
= 1435 479
imp 26351 89
all 26352
imp 26353 89
= 3377 1429
imp 26355 89
all 26356
imp 26357 89
imp 26358 89
imp 26354 26359
imp 26360 89
imp 26361 136
spec 26362 1 3468
mp 26204 26363 3468
mp 123 26350 26364
mp 3507 26345 26365
mp 3507 26366 26365
mp 26281 26308 26367
mp 26197 3468 3468
intro 26369
intro 26370
mp 26203 3468 26371
intro 26372
dne 26373
mp 26197 26368 26374
mp 26245 26277 26375
mp 26238 26239 26376
mp 89 3468 26377
intro 26378
gen 26379
mp 26233 26234 26380
intro 26381
dne 26382
intro 26383
mp 1423 26231 26384
mp 219 26227 26385
mp 289 26386 3468
intro 26387
intro 26388
intro 26389
gen 26390
mp 26209 10111 26391
intro 26392
mp 26212 26223 26393
intro 26394
intro 26395
intro 26396
gen 26397
gen 26398
mp 1600 26193 26399
intro 26400
mp 1482 3468 10607
imp 1565 89
all 26403
spec 1474 5 3468
imp 3507 1490
imp 2556 26406
imp 1754 26407
spec 1503 5 3468
spec 26408 17 26409
mp 2075 26410 3468
mp 1499 26411 3468
imp 201 3507
imp 25128 26413
spec 24074 208 24075
spec 26414 17 26415
imp 136 8756
spec 190 5 3468
spec 26417 1 26418
imp 26204 136
spec 26420 1 3468
mp 1565 26421 3468
mp 123 26419 26422
mp 188 26416 26423
imp 26204 1635
spec 1516 17 3468
mp 2556 26426 15078
spec 26425 1 26427
mp 1565 26428 3468
mp 534 26424 26429
mp 850 26412 26430
mp 2562 26431 3468
mp 89 3468 26432
intro 26433
gen 26434
mp 26404 26405 26435
intro 26436
dne 26437
intro 26438
intro 26439
intro 26440
gen 26441
mp 1575 26402 26442
intro 26443
intro 26444
mp 1579 3468 26445
mp 1482 21598 3468
mp 1490 26447 3468
imp 26361 123
all 26449
imp 26450 21615
imp 1482 26451
spec 26452 1 3468
mp 2556 15072 3468
mp 604 4180 26454
mp 3641 26455 4254
intro 26456
mp 2447 8466 26457
mp 206 26458 4258
intro 26459
mp 3648 4159 26460
mp 359 9227 26461
imp 3507 1822
spec 204 5 3468
spec 26463 17 26464
mp 850 26465 3468
subst 9667 51 1 5007 9727
subst 8456 59 5 26467 8461
subst 1821 59 17 3468 26468
mp 2397 26466 26469
intro 26470
mp 290 26471 9263
intro 26472
mp 9223 26462 26473
mp 1482 26453 26474
= 1550 142
imp 26476 89
all 26477
imp 26478 89
* 127 127
+ 26480 1
= 26481 479
imp 26482 89
all 26483
imp 26484 89
imp 26485 26362
= 1550 281
imp 26487 89
all 26488
imp 26489 89
= 1435 281
imp 26491 89
all 26492
imp 26493 89
= 4563 1429
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
imp 26494 26499
imp 26500 89
imp 26501 123
imp 26490 26502
all 26503
spec 1569 127 3468
spec 26504 5 26505
spec 26486 1 26506
all 1638
imp 26508 89
= 1550 463
imp 26510 89
all 26511
imp 26512 89
= 26481 1805
imp 26514 89
all 26515
imp 26516 89
= 26481 5
imp 26518 89
all 26519
imp 26520 89
imp 8506 26521
imp 26517 26522
* 142 142
+ 26524 1
= 26525 17
imp 26526 89
all 26527
imp 26528 89
= 26525 5
imp 26530 89
all 26531
imp 26532 89
imp 123 26533
imp 26529 26534
all 26535
spec 140 454 3468
spec 26536 69 26537
spec 26523 127 26538
= 26481 1777
imp 26540 89
all 26541
imp 26542 89
imp 136 26543
imp 20388 26544
= 143 479
imp 26546 89
all 26547
imp 26548 89
= 162 1859
imp 26550 89
all 26551
imp 26552 89
imp 123 26553
imp 26549 26554
all 26555
= 4741 163
imp 26557 89
all 26558
imp 26559 89
imp 123 26560
imp 25116 26561
all 26562
all 26563
spec 172 5 3468
spec 26564 17 26565
spec 26556 5 26566
spec 26545 5 26567
imp 132 89
imp 745 89
imp 26570 478
spec 221 17 3468
spec 26571 5 26572
mp 26569 26573 3468
mp 490 26568 26574
mp 6140 26575 19158
mp 26513 26539 26576
= 69 127
spec 8507 127 8508
mp 26578 26579 3468
mp 26509 26577 26580
mp 26479 26507 26581
mp 26204 26582 3468
intro 26583
gen 26584
mp 26206 26475 26585
mp 289 26586 8465
mp 89 3468 26587
intro 26588
all 26420
spec 26452 5 3468
mp 1499 26591 3468
= 26481 142
imp 26593 89
all 26594
imp 26595 89
= 26525 479
imp 26597 89
all 26598
imp 26599 89
imp 26361 745
imp 26600 26601
spec 26504 17 26505
spec 26602 1 26603
= 26481 463
imp 26605 89
all 26606
imp 26607 89
= 26525 1805
imp 26609 89
all 26610
imp 26611 89
imp 8506 26533
imp 26612 26613
* 479 479
+ 26615 1
= 26616 17
imp 26617 89
all 26618
imp 26619 89
= 26616 5
imp 26621 89
all 26622
imp 26623 89
imp 123 26624
imp 26620 26625
all 26626
spec 140 1549 3468
spec 26627 69 26628
spec 26614 127 26629
= 26525 1777
imp 26631 89
all 26632
imp 26633 89
imp 745 26634
imp 24258 26635
= 4741 1859
imp 26637 89
all 26638
imp 26639 89
imp 123 26640
imp 24272 26641
all 26642
= 25575 163
imp 26644 89
all 26645
imp 26646 89
imp 123 26647
imp 24284 26648
all 26649
all 26650
spec 172 17 3468
spec 26651 17 26652
spec 26643 17 26653
spec 26636 5 26654
mp 4418 26655 4493
mp 132 26656 3468
mp 26608 26630 26657
mp 26509 26658 26580
mp 26596 26604 26659
mp 26204 26660 3468
intro 26661
gen 26662
mp 26590 26592 26663
mp 2075 26664 3468
mp 89 3468 26665
intro 26666
mp 215 26589 26667
intro 26668
dne 26669
mp 89 3468 26670
intro 26671
gen 26672
mp 397 3468 26673
intro 26674
dne 26675
intro 26676
mp 494 26677 21645
intro 26678
mp 1482 26679 21650
intro 26680
mp 1539 26681 21658
intro 26682
mp 398 26683 21663
intro 26684
mp 1542 26685 3468
mp 89 3468 26686
intro 26687
gen 26688
mp 1544 26448 26689
intro 26690
dne 26691
intro 26692
dne 26693
intro 26694
mp 1575 3468 3468
intro 26696
intro 26697
mp 1577 3468 26698
intro 26699
dne 26700
mp 1575 26695 26701
intro 26702
mp 1577 3468 10604
intro 26704
dne 26705
mp 1482 26703 26706
intro 26707
mp 1578 26708 3468
intro 26709
mp 1580 26446 26710
intro 26711
gen 26712
mp 1584 26401 26713
intro 26714
spec 1425 1 3468
spec 1424 5 26716
+ 1429 1
= 26718 127
imp 26719 89
all 26720
imp 26721 89
= 672 26273
imp 26723 89
all 26724
imp 26725 89
+ 26273 1
= 26727 5
imp 26728 89
all 26729
imp 26730 89
imp 26731 4292
imp 26726 26732
* 208 208
spec 4305 26734 4306
spec 26733 17 26735
mp 1562 3468 3468
intro 26737
intro 26738
mp 1564 3468 26739
intro 26740
dne 26741
mp 1562 26736 26742
= 26718 1549
imp 26744 89
all 26745
imp 26746 89
= 26727 26480
imp 26748 89
all 26749
imp 26750 89
imp 26521 26731
imp 26751 26752
= 26241 17
imp 26754 89
all 26755
imp 26756 89
= 26241 5
imp 26758 89
all 26759
imp 26760 89
imp 123 26761
imp 26757 26762
all 26763
spec 140 26734 3468
spec 26764 454 26765
spec 26753 17 26766
= 26727 163
imp 26768 89
all 26769
imp 26770 89
imp 201 26771
imp 850 26772
* 413 17
+ 26774 1
= 26775 1777
imp 26776 89
all 26777
imp 26778 89
imp 123 26779
imp 22673 26780
all 26781
* 671 17
+ 26783 1
= 26784 163
imp 26785 89
all 26786
imp 26787 89
imp 123 26788
imp 979 26789
all 26790
all 26791
spec 172 208 3468
spec 26792 5 26793
spec 26782 208 26794
spec 26773 5 26795
mp 494 26796 3468
mp 494 26797 3468
mp 26747 26767 26798
mp 1554 26799 3468
mp 26722 26743 26800
mp 4270 4271 26801
intro 26802
mp 1537 26717 26803
intro 26804
intro 26805
gen 26806
gen 26807
gen 26808
mp 1570 26715 26809
intro 26810
spec 1529 1 3468
mp 1482 26812 3468
mp 1490 26813 3468
imp 534 89
imp 1482 26815
imp 26816 89
imp 26817 89
imp 289 26818
imp 26819 89
imp 26820 89
all 26821
imp 26822 89
spec 26821 1 3468
spec 1534 5 4160
mp 398 26825 3468
= 0 5
spec 4178 5 4179
mp 1499 10110 3468
mp 355 26828 26829
mp 26827 26830 18913
intro 26831
mp 1532 26826 26832
mp 206 26833 4258
intro 26834
mp 3648 4159 26835
mp 359 9227 26836
mp 9223 26837 9265
mp 1482 3468 26838
spec 225 1 3468
spec 224 5 26840
spec 1309 1 3468
spec 1308 5 26842
mp 398 26843 3468
mp 1532 26844 26832
mp 219 26841 26845
mp 1518 26846 3468
mp 494 26839 26847
intro 26848
mp 1539 8476 26849
intro 26850
mp 1542 26824 26851
intro 26852
intro 26853
mp 1518 3468 3468
intro 26855
intro 26856
mp 1520 3468 26857
intro 26858
dne 26859
mp 1518 26854 26860
intro 26861
mp 1483 3468 3468
intro 26863
intro 26864
mp 1520 3468 26865
intro 26866
dne 26867
mp 1483 26862 26868
intro 26869
mp 1521 3468 3468
intro 26871
intro 26872
mp 1523 3468 26873
intro 26874
dne 26875
mp 1521 26870 26876
intro 26877
mp 1523 3468 8478
intro 26879
dne 26880
mp 398 26878 26881
intro 26882
mp 1524 26883 3468
mp 26823 3468 26884
intro 26885
gen 26886
mp 1526 26814 26887
intro 26888
dne 26889
intro 26890
intro 26891
gen 26892
mp 1548 26811 26893
intro 26894
spec 1315 1 3468
subst 398 5 0 3468 3468
mp 1314 26896 26897
mp 206 3468 26898
intro 26899
intro 26900
intro 26901
gen 26902
gen 26903
mp 1536 26895 26904
intro 26905
imp 1589 89
imp 26907 89
imp 1483 26908
imp 26909 89
imp 26910 89
imp 289 26911
imp 26912 89
imp 26913 89
all 26914
imp 26915 89
spec 26914 1 3468
mp 1518 26863 3468
intro 26918
mp 1521 8476 26919
intro 26920
mp 1524 26917 26921
intro 26922
mp 26916 3468 26923
intro 26924
dne 26925
intro 26926
intro 26927
gen 26928
mp 1486 10602 26929
intro 26930
mp 1489 3468 26931
intro 26932
dne 26933
intro 26934
intro 26935
gen 26936
mp 1530 26906 26937
intro 26938
imp 1565 534
imp 2556 26940
spec 1513 5 3468
spec 26941 1 26942
mp 1499 26943 3468
mp 1454 26944 3468
intro 26945
gen 26946
intro 26947
gen 26948
mp 1517 26939 26949
intro 26950
= 1550 17
imp 26952 89
all 26953
imp 26954 89
= 184 1549
imp 26956 89
all 26957
imp 26958 89
= 775 26480
imp 26960 89
all 26961
imp 26962 89
imp 26521 3507
imp 26963 26964
spec 24074 454 24075
spec 26965 5 26966
spec 1509 5 3468
mp 1499 26968 3468
mp 26959 26967 26969
= 1550 454
imp 26971 89
all 26972
imp 26973 89
= 26481 1549
imp 26975 89
all 26976
imp 26977 89
imp 26289 26521
imp 26978 26979
spec 26536 26305 26537
spec 26980 5 26981
= 26481 69
imp 26983 89
all 26984
imp 26985 89
imp 136 26986
imp 132 26987
spec 26564 1 26565
spec 170 5 26989
spec 26988 1 26990
mp 123 26991 3468
mp 123 26992 3468
mp 26974 26982 26993
mp 1447 3468 3468
intro 26995
intro 26996
mp 1453 3468 26997
intro 26998
dne 26999
mp 1447 26994 27000
mp 26955 26970 27001
mp 24144 24145 27002
intro 27003
mp 215 24182 27004
intro 27005
intro 27006
gen 27007
gen 27008
mp 1514 26951 27009
intro 27010
= 3478 454
imp 27012 89
all 27013
imp 27014 89
spec 3499 26305 3513
mp 3486 27016 3554
= 3493 1549
imp 27018 89
all 27019
imp 27020 89
imp 26289 3497
imp 27021 27022
spec 3586 26305 3587
spec 27023 26305 27024
= 3493 69
imp 27026 89
all 27027
imp 27028 89
imp 123 27029
imp 355 27030
imp 1499 27031
spec 3605 1 4426
spec 27032 1 27033
mp 1482 27034 3468
spec 5446 1 5447
mp 1705 27036 5449
mp 1482 27037 3468
mp 359 27035 27038
mp 107 27039 3678
mp 27015 27025 27040
= 26305 26305
= 454 1
imp 27043 26289
spec 125 26305 3468
spec 27044 26305 27045
refl 26305
law 27047
mp 27042 27046 27048
mp 1439 27041 27049
mp 27015 27017 27050
intro 27051
gen 27052
mp 1510 27011 27053
intro 27054
imp 1822 1490
imp 9163 27056
imp 1754 27057
spec 1494 5 3468
spec 27058 1 27059
mp 1306 27060 3468
= 51 5
spec 9538 5 9539
mp 1499 27063 3468
subst 1589 5 51 3468 3664
mp 27062 27064 27065
intro 27066
mp 1477 27061 27067
spec 26463 1 26464
mp 201 27069 3468
mp 202 27068 27070
intro 27071
intro 27072
intro 27073
gen 27074
gen 27075
mp 1504 27055 27076
intro 27077
spec 1485 5 20344
mp 1306 27079 3468
mp 1477 27080 3468
mp 119 3468 27081
intro 27082
intro 27083
intro 27084
intro 27085
gen 27086
gen 27087
mp 1495 27078 27088
intro 27089
= 1435 183
imp 27091 89
all 27092
imp 27093 89
= 16625 1429
imp 27095 89
all 27096
imp 27097 89
imp 27098 89
imp 27094 27099
imp 27100 89
imp 27101 89
all 27102
imp 27103 89
imp 1474 27104
all 27105
= 1435 0
imp 27107 89
all 27108
imp 27109 89
= 246 1429
imp 27111 89
all 27112
imp 27113 89
imp 27114 89
imp 27110 27115
imp 27116 89
imp 27117 89
all 27118
imp 27119 89
ind 1474
spec 27118 0 3468
mp 1422 27122 3468
intro 27123
mp 27120 27121 27124
= 1435 671
imp 27126 89
all 27127
imp 27128 89
= 16653 1429
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
imp 27129 27134
imp 27135 89
imp 27136 89
all 27137
imp 27138 89
imp 1565 27139
spec 1470 5 3468
spec 27140 1 27141
mp 1454 27142 3468
mp 1468 3468 27143
intro 27144
gen 27145
mp 1473 3468 27146
intro 27147
dne 27148
intro 27149
gen 27150
mp 27106 27125 27151
mp 1475 27090 27152
intro 27153
= 26718 183
imp 27155 89
all 27156
imp 27157 89
* 294 294
= 16625 27159
imp 27160 89
all 27161
imp 27162 89
imp 27163 89
imp 27158 27164
imp 27165 89
spec 1466 208 3468
* 296 296
= 7 27168
imp 27169 89
all 27170
imp 27171 89
imp 27172 89
imp 26731 27173
imp 27174 89
= 8 26273
imp 27176 89
all 27177
imp 27178 89
= 1429 1
imp 27179 27180
imp 26731 27181
spec 229 26734 3468
spec 27182 6 27183
imp 16650 89
= 8 413
imp 27186 89
all 27187
imp 27188 89
imp 27185 27189
spec 1425 6 3468
spec 27190 26734 27191
mp 27099 27192 3468
mp 27158 27184 27193
mp 1451 3468 3468
intro 27195
intro 27196
mp 1453 3468 27197
intro 27198
dne 27199
mp 1451 27194 27200
spec 1442 208 3468
subst 27175 26734 6 27201 27202
mp 27166 27167 27203
intro 27204
mp 1468 3468 27205
intro 27206
spec 1466 1 3468
imp 136 26289
imp 1554 27209
= 26481 17
imp 27211 89
all 27212
imp 27213 89
imp 123 26521
imp 27214 27215
all 27216
spec 140 26305 3468
spec 27217 5 27218
spec 27210 6 27219
mp 1447 27220 27000
mp 7090 27221 24208
mp 27094 3468 27222
mp 27098 27223 3468
intro 27224
mp 27101 27208 27225
intro 27226
mp 1468 3468 27227
intro 27228
mp 27099 27207 27229
intro 27230
dne 27231
intro 27232
gen 27233
gen 27234
mp 1471 27154 27235
intro 27236
spec 107 26305 3468
mp 1439 3468 27238
spec 1433 1 3468
mp 1433 27239 27240
intro 27241
gen 27242
mp 1443 27237 27243
intro 27244
s 26305
+ 27246 1727
= 27247 26734
spec 1431 1727 3468
+ 1427 21293
= 27250 1
+ 1 26305
+ 1 27252
+ 51 27253
= 1 1429
* 246 246
* 5043 5043
= 27257 1
+ 246 27252
spec 10304 27252 16247
* 1 246
+ 9087 27261
* 5 5043
+ 15232 27263
= 27264 1
+ 246 27261
+ 5043 27263
= 27267 10302
= 27263 1
+ 52 26305
+ 9726 454
+ 1 454
= 27271 27272
refl 27270
law 27274
subst 27273 52 1 9779 27275
spec 15251 1 15253
subst 27269 27270 27252 27276 27277
refl 27266
law 27279
subst 27268 27261 27252 27278 27280
+ 1 27263
= 27264 27282
= 15232 1
= 15262 1
+ 51 55
= 15265 246
refl 27286
law 27288
subst 27287 55 1 3545 27289
= 15262 21416
refl 9088
law 27292
subst 27291 1415 51 9077 27293
subst 27285 27286 246 27290 27294
spec 9089 1 9095
subst 27284 9088 246 27295 27296
refl 27262
law 27298
subst 27283 9087 246 27297 27299
subst 27265 27266 27259 27281 27300
spec 5046 246 13487
subst 27258 27262 27259 27301 27302
subst 27258 27259 27254 27260 27303
* 246 208
* 5043 6
= 27306 5044
refl 27305
law 27308
subst 27307 208 246 3552 27309
* 1 6
= 1429 27311
refl 26734
law 27313
subst 27312 208 246 3552 27314
subst 27180 27305 27256 27310 27315
subst 27180 27256 27254 27304 27316
subst 27255 26734 27254 27317 27314
+ 51 26305
+ 27319 1727
+ 51 454
+ 27321 21293
= 27322 1
+ 26305 1727
+ 51 27324
+ 454 21293
+ 51 27326
= 27327 246
= 27326 1
+ 26305 1
+ 1 27330
+ 454 5
+ 5 27332
= 27333 8
= 1435 27272
spec 15 26305 3468
spec 27335 1 27336
refl 27331
law 27338
subst 27334 27330 27252 27337 27339
+ 454 8
+ 5 1435
= 27341 27342
+ 1549 8
+ 5 1550
= 27344 27345
all 27346
spec 34 26305 3468
spec 27347 1 27348
spec 27343 1 27349
subst 27329 27331 27253 27340 27350
refl 27325
law 27352
subst 27328 27324 27253 27351 27353
+ 27321 1
+ 51 1435
= 27355 27356
spec 10305 26305 10306
spec 27357 1727 27358
subst 27323 27325 27254 27354 27359
+ 1 21293
= 27250 27361
= 1427 1
+ 26305 51
spec 27335 51 27336
+ 454 51
= 1 27366
= 27366 1
+ 26305 0
s 27369
+ 454 0
s 27371
= 27372 208
add0 26305
law 27374
refl 27370
law 27376
subst 27373 27369 26305 27375 27377
addS 26305 0
law 27379
subst 27368 27370 27246 27378 27380
refl 27364
law 27382
subst 27367 27364 27246 27381 27383
subst 27363 27364 27319 27365 27384
refl 27247
law 27386
subst 27362 27246 27319 27385 27387
subst 27251 27320 27254 27360 27388
subst 27251 27254 26734 27318 27389
mp 27248 27249 27390
intro 27391
gen 27392
mp 1434 27245 27393
intro 27394
mp 201 3468 22194
intro 27396
dne 27397
intro 27398
gen 27399
gen 27400
mp 1426 27395 27401
intro 27402
+ 1409 0
= 27404 0
spec 1412 0 3468
= 27404 1
= 27404 3528
mul0 0
law 27409
refl 27404
law 27411
subst 27408 1409 0 27410 27412
subst 27407 9598 0 9603 27413
mp 27405 27406 27414
intro 27415
mp 1414 3468 27416
= 5055 1415
spec 1417 0 3468
= 5055 1
= 1 1415
refl 1415
law 27422
subst 27421 1415 51 9077 27423
subst 27420 51 1415 27424 5059
mp 27418 27419 27425
intro 27426
mp 1419 27417 27427
intro 27428
mp 1422 27403 27429
intro 27430
imp 3292 1005
all 27432
all 27433
imp 27434 9313
imp 27435 89
imp 27436 89
imp 261 27437
imp 27438 89
imp 27439 89
all 27440
imp 27441 89
imp 27442 89
all 27443
imp 27444 89
imp 3292 880
all 27446
all 27447
imp 27448 9313
imp 27449 89
imp 27450 89
imp 261 27451
imp 27452 89
imp 27453 89
all 27454
imp 27455 89
imp 27456 89
all 27457
imp 27458 89
imp 27459 9048
imp 2556 27460
imp 3292 1052
all 27462
all 27463
imp 27464 9337
imp 27465 89
imp 27466 89
imp 261 27467
imp 27468 89
imp 27469 89
all 27470
imp 27471 89
imp 27472 89
all 27473
imp 27474 89
imp 3636 123
imp 27475 27476
imp 3078 27477
all 27478
imp 3292 1199
all 27480
all 27481
imp 27482 9337
imp 27483 89
imp 27484 89
imp 261 27485
imp 27486 89
imp 27487 89
all 27488
imp 27489 89
imp 27490 89
all 27491
imp 27492 89
imp 27493 1295
imp 2556 27494
all 27495
all 27496
imp 12160 123
imp 14103 27498
imp 147 27499
all 27500
all 27501
all 27502
spec 1301 5 3468
spec 27503 1361 27504
spec 27497 5 27505
spec 27479 51 27506
spec 27461 1 27507
mp 1499 27508 3468
imp 289 1325
all 27510
imp 1348 1005
all 27512
all 27513
imp 27514 9403
imp 27515 89
imp 27516 89
imp 261 27517
imp 27518 89
imp 27519 89
all 27520
imp 27521 89
imp 27522 89
all 27523
imp 27524 89
imp 1348 880
all 27526
all 27527
imp 27528 1377
imp 27529 89
imp 27530 89
imp 261 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 608 1325
all 27540
imp 27448 9438
imp 27542 89
imp 27543 89
imp 261 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
imp 27549 89
all 27550
imp 27551 89
imp 27541 27552
imp 27539 27553
imp 13735 954
imp 27555 89
imp 27556 89
imp 261 27557
imp 27558 89
imp 27559 89
all 27560
imp 27561 89
imp 27562 89
all 27563
imp 27564 89
imp 2723 27565
imp 2994 27566
all 27567
spec 969 5 3468
spec 27568 51 27569
spec 27554 0 27570
imp 289 9486
all 27572
imp 27573 89
imp 608 9486
all 27575
imp 27576 89
imp 27577 27539
imp 12309 27578
imp 2723 89
imp 27580 13746
imp 2994 27581
all 27582
spec 938 5 3468
spec 27583 0 27584
spec 27579 0 27585
mp 12298 27586 12345
= 70 0
imp 27588 89
all 27589
imp 27590 89
spec 27572 5 3468
mp 9670 27592 9677
mp 27591 27593 12192
mp 1476 27067 27594
intro 27595
mp 27574 27587 27596
mp 27525 27571 27597
imp 27511 1329
imp 1329 27511
imp 27600 89
imp 27599 27601
spec 1334 5 3468
mp 27600 3468 3468
intro 27604
intro 27605
mp 27602 27603 27606
intro 27607
dne 27608
mp 1329 27609 9573
mp 27511 27598 27610
mp 27445 27509 27611
mp 1404 27612 3468
intro 27613
imp 27062 89
spec 9225 5 9226
mp 355 27616 3468
subst 290 51 5 3468 9262
mp 1476 3468 27618
intro 27619
mp 27615 27617 27620
mp 1499 27614 27621
mp 359 3468 27622
intro 27623
imp 9222 359
spec 125 51 3468
spec 27625 1 27626
subst 1170 1 51 9289 5006
mp 9222 27627 27628
mp 359 3468 27629
intro 27630
mp 1477 27624 27631
intro 27632
dne 27633
intro 27634
intro 27635
gen 27636
gen 27637
mp 1408 27431 27638
intro 27639
imp 1388 119
imp 9874 27641
all 27642
imp 1039 1357
all 27644
all 27645
imp 27646 1114
imp 27647 89
imp 27648 89
imp 261 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
all 27655
imp 27656 89
imp 27646 1071
imp 27658 89
imp 27659 89
imp 261 27660
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
imp 27668 119
imp 27657 27669
all 27670
all 27671
spec 1130 51 3468
spec 27672 51 27673
spec 27643 1 27674
spec 27642 51 27675
mp 1388 27676 3468
mp 9804 27677 10101
intro 27678
gen 27679
mp 1390 27640 27680
intro 27681
mp 1339 3468 20232
intro 10612
intro 27684
gen 27685
intro 27686
mp 1340 27683 27687
intro 27688
gen 27689
mp 1344 27682 27690
intro 27691
mp 1330 3468 20232
mp 1331 27693 27687
intro 27694
gen 27695
mp 1335 27692 27696
intro 27697
spec 1319 1 3468
spec 1318 51 27699
mp 1324 27700 3468
mp 97 27701 18636
intro 27702
gen 27703
mp 1326 27698 27704
intro 27705
imp 207 136
imp 1754 27707
spec 1309 5 3468
spec 27708 1 27709
mp 1306 27710 3468
mp 207 27711 3468
mp 123 24043 27712
mp 1532 26844 3468
mp 219 27713 27714
mp 119 3468 27715
intro 27716
subst 119 0 5 18913 3468
intro 27718
subst 289 1 0 3468 3468
mp 3659 3660 27720
mp 1531 27719 27721
subst 1170 1 5 27722 5006
mp 119 3468 27723
intro 27724
mp 207 27717 27725
intro 27726
dne 27727
mp 119 3468 27728
intro 27729
subst 1821 0 1 8622 3468
intro 27731
mp 206 27732 26898
mp 119 3468 27733
intro 27734
mp 1532 27730 27735
intro 27736
dne 27737
intro 27738
intro 27739
gen 27740
gen 27741
mp 1320 27706 27742
intro 27743
subst 13433 48 5 3468 13436
subst 1821 48 0 13434 27745
mp 1531 3468 27746
intro 27747
gen 27748
mp 1313 3468 27749
intro 27750
dne 27751
intro 27752
gen 27753
mp 1316 27744 27754
intro 27755
= 4272 17
imp 27757 89
all 27758
imp 27759 89
= 128 163
imp 27761 89
all 27762
imp 27763 89
= 143 161
imp 27765 89
all 27766
imp 27767 89
imp 4288 745
imp 27768 27769
imp 123 24262
imp 20413 27771
all 27772
spec 140 17 3468
spec 27773 70 27774
spec 27770 5 27775
= 143 1777
imp 27777 89
all 27778
imp 27779 89
imp 359 27780
spec 389 17 3468
spec 27781 1 27782
mp 359 27783 20300
mp 27764 27776 27784
imp 24487 4288
spec 125 70 3468
spec 27786 5 27787
mp 1303 27788 3468
mp 27760 27785 27789
intro 27790
= 163 368
subst 27792 1 0 3468 4506
subst 24487 15016 0 24504 27793
subst 1821 70 0 27794 24500
mp 1531 3468 27795
intro 27796
mp 207 27791 27797
mp 132 3468 27798
intro 27799
gen 27800
mp 1305 3468 27801
intro 27802
dne 27803
intro 27804
intro 27805
gen 27806
gen 27807
mp 1310 27756 27808
intro 27809
= 25 150
imp 27811 89
all 27812
imp 27813 89
imp 27814 89
imp 132 27815
+ 833 479
= 184 27817
imp 27818 89
all 27819
imp 27820 89
imp 27821 3799
all 27822
all 27823
* 14042 5
s 27825
= 672 27826
imp 27827 89
all 27828
imp 27829 89
* 1 27826
+ 27831 142
= 17 27832
imp 27833 89
all 27834
imp 27835 89
imp 27836 89
imp 27830 27837
imp 27838 89
imp 27839 89
imp 27824 27840
imp 27841 89
imp 27842 89
imp 261 27843
imp 27844 89
imp 27845 89
all 27846
imp 27847 89
imp 27848 89
all 27849
imp 27850 89
imp 13680 4658
all 27852
all 27853
= 775 13687
imp 27855 89
all 27856
imp 27857 89
+ 13692 127
= 17 27859
imp 27860 89
all 27861
imp 27862 89
imp 27863 89
imp 27858 27864
imp 27865 89
imp 27866 89
imp 27854 27867
imp 27868 89
imp 27869 89
imp 261 27870
imp 27871 89
imp 27872 89
all 27873
imp 27874 89
imp 27875 89
all 27876
imp 27877 89
= 8 148
imp 27879 89
all 27880
imp 27881 89
imp 27882 89
imp 745 27883
imp 27884 89
imp 27878 27885
+ 2724 281
= 184 27887
imp 27888 89
all 27889
imp 27890 89
imp 27891 4767
all 27892
all 27893
+ 833 142
s 27895
* 27896 5
s 27897
= 775 27898
imp 27899 89
all 27900
imp 27901 89
* 1 27898
+ 27903 127
= 17 27904
imp 27905 89
all 27906
imp 27907 89
imp 27908 89
imp 27902 27909
imp 27910 89
imp 27911 89
imp 27894 27912
imp 27913 89
imp 27914 89
imp 261 27915
imp 27916 89
imp 27917 89
all 27918
imp 27919 89
imp 27920 89
all 27921
imp 27922 89
= 8 20826
imp 27924 89
all 27925
imp 27926 89
imp 27927 89
imp 24262 27928
imp 27929 89
imp 27923 27930
all 27931
imp 12436 3393
imp 27933 89
imp 27934 89
imp 261 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 27940 89
all 27941
imp 27942 89
+ 4645 281
= 184 27944
imp 27945 89
all 27946
imp 27947 89
imp 27948 4870
all 27949
all 27950
+ 1186 142
s 27952
* 27953 5
s 27954
= 775 27955
imp 27956 89
all 27957
imp 27958 89
* 1 27955
+ 27960 127
= 17 27961
imp 27962 89
all 27963
imp 27964 89
imp 27965 89
imp 27959 27966
imp 27967 89
imp 27968 89
imp 27951 27969
imp 27970 89
imp 27971 89
imp 261 27972
imp 27973 89
imp 27974 89
all 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27980 1239
all 27981
all 27982
imp 17121 27983
imp 1185 5934
all 27985
all 27986
imp 27987 1220
imp 27988 89
imp 27989 89
imp 261 27990
imp 27991 89
imp 27992 89
all 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
imp 27998 1239
all 27999
all 28000
imp 17140 28001
all 28002
spec 1245 479 3468
spec 28003 142 28004
spec 27984 17 28005
mp 27943 28006 3468
spec 27932 1 28007
spec 27886 5 28008
imp 622 4658
all 28010
all 28011
imp 28012 10781
imp 28013 89
imp 28014 89
imp 261 28015
imp 28016 89
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
= 1 586
refl 143
law 28025
subst 28024 143 127 3468 28026
subst 28023 127 143 28027 3468
mp 27851 28009 28028
intro 21161
mp 27816 28029 28030
intro 28031
dne 28032
mp 132 3468 28033
intro 28034
gen 28035
mp 146 3468 28036
intro 28037
dne 28038
intro 28039
intro 28040
intro 28041
gen 28042
gen 28043
gen 28044
gen 28045
gen 28046
mp 1302 27810 28047
intro 28048
imp 13751 1199
all 28050
all 28051
= 775 13758
imp 28053 89
all 28054
imp 28055 89
+ 13763 127
= 17 28057
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
imp 28056 28062
imp 28063 89
imp 28064 89
imp 28052 28065
imp 28066 89
imp 28067 89
imp 261 28068
imp 28069 89
imp 28070 89
all 28071
imp 28072 89
imp 28073 89
all 28074
imp 28075 89
+ 127 183
= 8 28077
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
imp 136 28082
imp 28083 89
imp 28076 28084
all 28085
imp 1241 28086
all 28087
imp 13792 1052
all 28089
all 28090
= 775 13799
imp 28092 89
all 28093
imp 28094 89
+ 13804 127
= 17 28096
imp 28097 89
all 28098
imp 28099 89
imp 28100 89
imp 28095 28101
imp 28102 89
imp 28103 89
imp 28091 28104
imp 28105 89
imp 28106 89
imp 261 28107
imp 28108 89
imp 28109 89
all 28110
imp 28111 89
imp 28112 89
all 28113
imp 28114 89
= 8 4348
imp 28116 89
all 28117
imp 28118 89
imp 28119 89
imp 123 28120
imp 28121 89
imp 28115 28122
all 28123
ind 1241
imp 1821 136
spec 125 5 3468
spec 28126 1 28127
imp 1253 9696
imp 28129 89
imp 28130 89
imp 261 28131
imp 28132 89
imp 28133 89
all 28134
imp 28135 89
imp 28136 89
all 28137
imp 28138 89
imp 12757 1821
imp 28139 28140
imp 17490 119
imp 12447 28142
all 28143
spec 8543 17 8544
spec 28144 5 28145
spec 28141 1 28146
mp 1125 28147 3468
imp 622 1199
all 28149
all 28150
imp 28151 8561
imp 28152 89
imp 28153 89
imp 261 28154
imp 28155 89
imp 28156 89
all 28157
imp 28158 89
imp 28159 89
all 28160
imp 28161 89
subst 28162 4348 17 4354 3468
mp 1082 28148 28163
mp 119 28128 28164
mp 123 3468 28165
= 1 3530
spec 124 3530 8791
subst 1589 5 1 28164 3664
subst 119 5 3530 13943 28169
mp 28167 28168 28170
mp 28119 28166 28171
intro 28172
intro 28173
gen 28174
mp 28124 28125 28175
imp 13999 3799
all 28177
all 28178
= 775 14006
imp 28180 89
all 28181
imp 28182 89
+ 14011 127
= 17 28184
imp 28185 89
all 28186
imp 28187 89
imp 28188 89
imp 28183 28189
imp 28190 89
imp 28191 89
imp 28179 28192
imp 28193 89
imp 28194 89
imp 261 28195
imp 28196 89
imp 28197 89
all 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
all 28204
spec 5325 150 5326
+ 142 413
= 25 28207
imp 28208 89
all 28209
imp 28210 89
imp 28211 89
imp 20480 28212
imp 28213 89
= 8 2618
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
imp 745 28219
imp 28220 89
imp 996 14395
all 28222
imp 28223 89
+ 479 671
= 8 28225
imp 28226 89
all 28227
imp 28228 89
imp 28229 89
imp 24262 28230
imp 28231 89
imp 28223 209
imp 28224 119
imp 28234 89
imp 28233 28235
s 13995
= 184 28237
imp 28238 89
all 28239
imp 28240 89
imp 28241 3799
all 28242
all 28243
s 14004
* 28245 5
s 28246
= 672 28247
imp 28248 89
all 28249
imp 28250 89
* 1 28247
+ 28252 142
= 17 28253
imp 28254 89
all 28255
imp 28256 89
imp 28257 89
imp 28251 28258
imp 28259 89
imp 28260 89
imp 28244 28261
imp 28262 89
imp 28263 89
imp 261 28264
imp 28265 89
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
all 28270
imp 28271 89
imp 14402 4658
all 28273
all 28274
= 672 14407
imp 28276 89
all 28277
imp 28278 89
+ 14412 142
= 17 28280
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
imp 28279 28285
imp 28286 89
imp 28287 89
imp 28275 28288
imp 28289 89
imp 28290 89
imp 261 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 14356 4658
all 28300
all 28301
imp 28302 14377
imp 28303 89
imp 28304 89
imp 261 28305
imp 28306 89
imp 28307 89
all 28308
imp 28309 89
imp 28310 89
all 28311
imp 28312 89
imp 871 14437
all 28314
imp 28315 1168
imp 28315 89
imp 28317 1170
imp 28318 89
imp 28316 28319
imp 28320 89
imp 28313 28321
imp 28299 28322
+ 2724 833
= 184 28324
imp 28325 89
all 28326
imp 28327 89
imp 28328 4767
all 28329
all 28330
* 28237 5
s 28332
= 672 28333
imp 28334 89
all 28335
imp 28336 89
* 1 28333
+ 28338 142
= 17 28339
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
imp 28337 28344
imp 28345 89
imp 28346 89
imp 28331 28347
imp 28348 89
imp 28349 89
imp 261 28350
imp 28351 89
imp 28352 89
all 28353
imp 28354 89
imp 28355 89
all 28356
imp 28357 89
s 28324
= 184 28359
imp 28360 89
all 28361
imp 28362 89
imp 28363 4767
all 28364
all 28365
s 28237
* 28367 5
s 28368
= 775 28369
imp 28370 89
all 28371
imp 28372 89
* 1 28369
+ 28374 127
= 17 28375
imp 28376 89
all 28377
imp 28378 89
imp 28379 89
imp 28373 28380
imp 28381 89
imp 28382 89
imp 28366 28383
imp 28384 89
imp 28385 89
imp 261 28386
imp 28387 89
imp 28388 89
all 28389
imp 28390 89
imp 28391 89
all 28392
imp 28393 89
= 59 1181
imp 28395 89
all 28396
imp 28397 89
imp 28398 290
imp 1043 28399
all 28400
imp 28401 1168
imp 28401 89
imp 28403 1170
imp 28404 89
imp 28402 28405
imp 28406 89
imp 28394 28407
imp 28358 28408
all 28409
spec 18002 148 18003
spec 28410 1 28411
spec 28323 5 28412
mp 28203 28413 3468
= 1 2999
subst 28415 14249 14252 14349 14346
subst 14255 14252 14249 28416 14287
subst 28023 14250 14249 28417 3468
mp 28272 28414 28418
mp 28234 3468 3468
intro 28420
intro 28421
mp 28236 28419 28422
intro 28423
dne 28424
mp 28224 28425 3468
subst 1589 5 1 28426 3664
= 8 28207
imp 28428 89
all 28429
imp 28430 89
mp 745 3468 3468
= 25452 28207
imp 28433 89
all 28434
imp 28435 89
= 25 16793
imp 28437 89
all 28438
imp 28439 89
imp 25504 123
imp 28440 28441
spec 139 1232 7093
spec 28442 28077 28443
mp 28218 28444 3468
= 25500 586
imp 28446 89
all 28447
imp 28448 89
imp 745 28449
imp 24272 28450
+ 281 5
= 24286 28452
imp 28453 89
all 28454
imp 28455 89
imp 123 28456
imp 25629 28457
all 28458
= 23905 127
imp 28460 89
all 28461
imp 28462 89
+ 14468 1
= 28464 150
imp 28465 89
all 28466
imp 28467 89
imp 123 28468
imp 28463 28469
all 28470
all 28471
spec 159 127 3468
spec 28472 127 28473
spec 28459 17 28474
spec 28451 183 28475
spec 107 127 3468
mp 24258 28476 28477
spec 117 17 3468
mp 24199 28478 28479
mp 28436 28445 28480
mp 28431 28432 28481
intro 28482
subst 28232 1 5 28427 28483
mp 28214 3468 28484
intro 28485
mp 28233 3468 3468
intro 28487
intro 28488
mp 28236 28419 28489
intro 28490
dne 28491
mp 28223 28492 3468
subst 1589 5 208 28493 3664
= 7 28207
imp 28495 89
all 28496
imp 28497 89
= 143 6
imp 28499 89
all 28500
imp 28501 89
= 14275 17
imp 28503 89
all 28504
imp 28505 89
imp 123 16646
imp 28506 28507
all 28508
spec 140 127 3468
spec 28509 1 28510
spec 27772 208 28511
mp 745 28512 3468
mp 117 28513 7096
mp 28502 3468 28514
= 184 183
imp 28516 89
all 28517
imp 28518 89
imp 201 201
imp 28519 28520
spec 3510 208 3512
spec 28521 28077 28522
= 208 208
spec 3517 208 3518
refl 208
law 28526
mp 28524 28525 28527
mp 5159 28523 28528
= 2620 28207
imp 28530 89
all 28531
imp 28532 89
= 7 2619
imp 28534 89
all 28535
imp 28536 89
= 184 16794
imp 28538 89
all 28539
imp 28540 89
= 16795 5
imp 28542 89
all 28543
imp 28544 89
imp 28545 201
imp 28541 28546
s 1232
spec 3510 28548 3512
spec 28547 28077 28549
spec 189 1232 16756
mp 28218 28551 3468
mp 28537 28550 28552
= 28548 28077
= 2619 1
imp 28555 28545
spec 125 28548 3468
spec 28556 28077 28557
+ 51 1861
= 1 28207
= 28207 1
+ 127 4337
+ 142 14257
= 28563 1
+ 51 1232
+ 51 2618
= 28566 246
refl 28565
law 28568
subst 28567 1232 1861 25515 28569
spec 14554 17 14560
subst 28564 28565 28559 28570 28571
= 28207 143
refl 28077
law 28574
subst 28573 183 4337 4372 28575
subst 28561 28562 28559 28572 28576
subst 28560 28077 28559 28577 28575
+ 1861 51
+ 12951 51
= 28580 1
+ 17 14257
spec 14297 127 14303
+ 17 4345
+ 127 14305
= 28585 128
refl 28584
law 28587
subst 28586 4345 14257 14582 28588
spec 24583 51 24584
subst 28581 28584 28582 28589 28590
subst 28581 28582 28559 28583 28591
s 1861
= 1 28580
+ 1861 0
s 28595
+ 12951 0
s 28597
= 28598 208
add0 1861
law 28600
refl 28596
law 28602
subst 28599 28595 1861 28601 28603
addS 1861 0
law 28605
subst 28581 28596 28593 28604 28606
refl 28579
law 28608
subst 28594 28579 28593 28607 28609
= 2619 208
refl 28548
law 28612
subst 28611 1232 1861 25515 28613
subst 28555 28593 28579 28610 28614
subst 28555 28579 28559 28592 28615
subst 28555 28559 28077 28578 28616
mp 28554 28558 28617
mp 28533 28553 28618
mp 28498 28529 28619
mp 28498 28515 28620
intro 28621
subst 28232 208 5 28494 28622
mp 28214 3468 28623
intro 28624
mp 28224 28486 28625
intro 28626
dne 28627
intro 28628
mp 28218 3468 3468
intro 28630
intro 28631
mp 28220 3468 28632
intro 28633
dne 28634
mp 28218 28629 28635
intro 28636
intro 28432
intro 28638
mp 28220 3468 28639
intro 28640
dne 28641
mp 745 28637 28642
intro 28643
imp 28275 14421
imp 28645 89
imp 28646 89
imp 261 28647
imp 28648 89
imp 28649 89
all 28650
imp 28651 89
imp 28652 89
all 28653
imp 28654 89
= 8 16793
imp 28656 89
all 28657
imp 28658 89
imp 28659 89
imp 24262 28660
imp 28661 89
imp 28655 28662
spec 28663 1 3468
mp 28203 28664 3468
mp 28221 28644 28665
mp 28214 3468 28666
intro 28667
gen 28668
mp 28205 28206 28669
intro 28670
dne 28671
intro 28672
gen 28673
intro 28674
gen 28675
mp 28088 28176 28676
intro 28677
gen 28678
gen 28679
gen 28680
mp 1246 28049 28681
intro 28682
= 16653 1142
imp 28684 89
all 28685
imp 28686 89
+ 1147 671
= 17 28688
imp 28689 89
all 28690
imp 28691 89
imp 28692 89
imp 28687 28693
imp 28694 89
imp 28695 89
imp 1139 28696
imp 28697 89
imp 28698 89
imp 261 28699
imp 28700 89
imp 28701 89
all 28702
imp 28703 89
imp 28704 89
all 28705
imp 28706 89
imp 2819 2805
imp 28708 89
imp 28709 89
imp 261 28710
imp 28711 89
imp 28712 89
all 28713
imp 28714 89
imp 28715 89
all 28716
imp 28717 89
imp 2916 119
imp 28718 28719
= 672 12457
imp 28721 89
all 28722
imp 28723 89
+ 12462 142
= 17 28725
imp 28726 89
all 28727
imp 28728 89
imp 28729 89
imp 28724 28730
imp 28731 89
imp 28732 89
imp 12454 28733
imp 28734 89
imp 28735 89
imp 261 28736
imp 28737 89
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
all 28742
imp 28743 89
imp 12482 119
imp 28744 28745
all 28746
spec 8543 183 8544
spec 28747 1 28748
spec 28720 6 28749
mp 1167 28750 3468
imp 2819 12641
imp 28752 89
imp 28753 89
imp 261 28754
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
imp 28759 89
all 28760
imp 28761 89
imp 12425 28762
imp 12757 28763
imp 903 3799
all 28765
all 28766
imp 28767 954
imp 28768 89
imp 28769 89
imp 261 28770
imp 28771 89
imp 28772 89
all 28773
imp 28774 89
imp 28775 89
all 28776
imp 28777 89
imp 998 28778
imp 13675 28779
all 28780
spec 969 127 3468
spec 28781 17 28782
spec 28764 5 28783
mp 1125 28784 3468
mp 1085 28785 3468
mp 28707 28751 28786
intro 28787
mp 1169 3468 28788
spec 28720 5 28749
mp 1167 28790 3468
imp 12427 2916
imp 12757 28792
imp 28767 923
imp 28794 89
imp 28795 89
imp 261 28796
imp 28797 89
imp 28798 89
all 28799
imp 28800 89
imp 28801 89
all 28802
imp 28803 89
imp 1000 28804
imp 13675 28805
all 28806
spec 938 127 3468
spec 28807 17 28808
spec 28793 5 28809
mp 1125 28810 3468
mp 1087 28811 3468
mp 12422 28791 28812
intro 28813
mp 1171 28789 28814
intro 28815
intro 28816
intro 28817
gen 28818
gen 28819
gen 28820
gen 28821
mp 1180 28683 28822
intro 28823
imp 1167 119
imp 12422 28825
all 28826
all 28827
imp 1129 28828
all 28829
imp 8923 8648
imp 28831 89
imp 28832 89
imp 261 28833
imp 28834 89
imp 28835 89
all 28836
imp 28837 89
imp 28838 89
all 28839
imp 28840 89
imp 12309 119
imp 28841 28842
all 28843
all 28844
ind 1129
imp 8948 206
spec 1034 17 3468
spec 28847 1 28848
mp 12309 28849 3468
subst 1170 1 0 28850 5006
spec 28847 5 28848
mp 28841 28852 3468
subst 1821 0 1 28851 28853
intro 28854
intro 28855
gen 28856
gen 28857
mp 28845 28846 28858
imp 12425 16883
imp 12427 1821
imp 28861 89
imp 28860 28862
imp 28863 89
imp 28864 89
imp 12757 28865
imp 28866 89
imp 28867 89
all 28868
imp 12485 209
imp 12487 119
imp 28871 89
imp 28870 28872
imp 28873 89
imp 28874 89
imp 17490 28875
imp 28876 89
imp 28877 89
all 28878
imp 28879 89
imp 2916 28880
imp 12510 209
imp 12512 119
imp 28883 89
imp 28882 28884
imp 28885 89
imp 28886 89
imp 8539 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 28804 28892
all 28893
spec 1100 127 3468
spec 28894 17 28895
spec 28881 5 28896
mp 12422 28897 3468
imp 17897 89
imp 28899 89
imp 17490 28900
imp 28901 89
imp 28902 89
all 28903
imp 17123 209
imp 17124 119
imp 28906 89
imp 28905 28907
imp 28908 89
imp 28909 89
imp 17121 28910
imp 28911 89
imp 28912 89
all 28913
imp 28914 89
imp 12482 28915
imp 14169 1071
imp 28917 89
imp 28918 89
imp 261 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
imp 28924 89
all 28925
imp 28926 89
imp 14196 209
imp 14198 119
imp 28929 89
imp 28928 28930
imp 28931 89
imp 28932 89
imp 28927 28933
imp 28934 89
imp 28935 89
all 28936
imp 28937 89
imp 14456 28938
all 28939
spec 1100 142 3468
spec 28940 127 28941
spec 28916 5 28942
mp 28718 28943 3468
mp 17897 3468 18011
intro 28945
dne 28946
mp 12487 28947 3468
subst 1663 17 1 28948 4236
imp 17110 5208
imp 28950 89
imp 28951 89
imp 261 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
imp 17121 1821
imp 28960 28961
imp 18269 119
imp 17937 28963
all 28964
spec 28965 5 3468
spec 28962 1 28966
mp 12447 28967 3468
mp 17490 28968 3468
subst 1821 1 17 28949 28969
imp 12485 17613
imp 12487 1820
imp 28972 89
imp 28971 28973
mp 28972 3468 3468
intro 28975
intro 28976
mp 28974 3468 28977
intro 28978
dne 28979
mp 12487 28980 3468
subst 4227 5 17 28970 28981
mp 4226 3468 28982
intro 28983
mp 17897 3468 18106
intro 28985
dne 28986
mp 12485 28987 3468
subst 1663 17 208 28988 4236
= 183 208
subst 28990 5 1 28969 12815
subst 12839 208 17 28989 28991
mp 28971 3468 3468
intro 28993
intro 28994
mp 28974 3468 28995
intro 28996
dne 28997
mp 12485 28998 3468
subst 4227 6 17 28992 28999
mp 4226 3468 29000
intro 29001
mp 12487 28984 29002
intro 29003
dne 29004
intro 29005
mp 28899 3468 3468
intro 29007
intro 29008
mp 28901 3468 29009
intro 29010
dne 29011
mp 28899 29006 29012
intro 29013
mp 17490 3468 3468
intro 29015
intro 29016
mp 28901 3468 29017
intro 29018
dne 29019
mp 17490 29014 29020
intro 29021
mp 28902 29022 3468
mp 4226 3468 29023
intro 29024
gen 29025
mp 28904 28944 29026
intro 29027
dne 29028
intro 29029
mp 28864 3468 3468
intro 29031
intro 29032
mp 28866 3468 29033
intro 29034
dne 29035
mp 28864 29030 29036
intro 29037
mp 12757 3468 3468
intro 29039
intro 29040
mp 28866 3468 29041
intro 29042
dne 29043
mp 12757 29038 29044
intro 29045
mp 28867 29046 3468
mp 37 3468 29047
intro 29048
gen 29049
mp 28869 28898 29050
intro 29051
dne 29052
intro 29053
intro 29054
gen 29055
gen 29056
intro 29057
gen 29058
mp 28830 28859 29059
gen 29060
mp 1131 28824 29061
intro 29062
imp 28869 89
imp 12485 15067
imp 12487 3655
imp 29066 89
imp 29065 29067
imp 29068 89
imp 29069 89
imp 17490 29070
imp 29071 89
imp 29072 89
all 29073
imp 29074 89
s 26319
= 7 29076
imp 29077 89
all 29078
imp 29079 89
* 1 29076
+ 29081 5
= 127 29082
imp 29083 89
all 29084
imp 29085 89
imp 29086 89
imp 29080 29087
imp 29088 89
imp 29089 89
all 29090
= 479 273
imp 29092 89
all 29093
imp 29094 89
imp 29095 89
imp 271 29096
imp 29097 89
imp 29098 89
all 29099
imp 29100 89
all 29101
spec 450 5 3468
spec 29102 1 29103
spec 448 127 29104
imp 17123 18936
imp 17124 4227
imp 29107 89
imp 29106 29108
imp 29109 89
imp 29110 89
imp 17121 29111
imp 29112 89
imp 29113 89
all 29114
imp 29115 89
spec 29114 1 3468
= 142 254
imp 29118 89
all 29119
imp 29120 89
imp 29121 89
imp 252 29122
imp 29123 89
= 281 273
imp 29125 89
all 29126
imp 29127 89
imp 29128 89
imp 271 29129
imp 29130 89
= 281 304
imp 29132 89
all 29133
imp 29134 89
imp 29135 89
imp 302 29136
imp 29137 89
imp 1192 29138
= 281 318
imp 29140 89
all 29141
imp 29142 89
imp 29143 89
imp 317 29144
imp 29145 89
imp 1194 29146
imp 29147 89
imp 29139 29148
imp 29149 89
imp 29131 29150
imp 1250 29151
all 29152
all 29153
= 184 1255
imp 29155 89
all 29156
imp 29157 89
+ 1260 17
= 142 29159
imp 29160 89
all 29161
imp 29162 89
imp 29163 89
imp 29158 29164
imp 29165 89
imp 29166 89
imp 29154 29167
imp 29168 89
imp 29169 89
imp 29124 29170
imp 29171 89
imp 29172 89
all 29173
imp 29174 89
spec 17488 17 3468
= 246 3488
imp 29177 89
all 29178
imp 29179 89
* 1 3488
+ 29181 0
= 127 29182
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
imp 29180 29187
imp 29188 89
* 296 142
s 29190
= 295 29191
imp 29192 89
all 29193
imp 29194 89
* 1 29191
+ 29196 6
= 479 29197
imp 29198 89
all 29199
imp 29200 89
imp 29201 89
imp 29195 29202
imp 29203 89
imp 1045 29204
= 7 29191
imp 29206 89
all 29207
imp 29208 89
+ 29196 5
= 479 29210
imp 29211 89
all 29212
imp 29213 89
imp 29214 89
imp 29209 29215
imp 29216 89
imp 1047 29217
imp 29218 89
imp 29205 29219
imp 29220 89
imp 857 29221
imp 1039 29222
all 29223
all 29224
imp 29225 29090
imp 29226 89
imp 29227 89
imp 29189 29228
imp 29229 89
spec 29173 5 3468
mp 29189 3468 3468
= 775 2781
imp 29233 89
all 29234
imp 29235 89
= 7 499
imp 29237 89
all 29238
imp 29239 89
* 1 499
+ 29241 5
= 281 29242
imp 29243 89
all 29244
imp 29245 89
imp 29246 89
imp 29240 29247
imp 29248 89
* 940 479
s 29250
= 295 29251
imp 29252 89
all 29253
imp 29254 89
* 1 29251
+ 29256 6
= 281 29257
imp 29258 89
all 29259
imp 29260 89
imp 29261 89
imp 29255 29262
imp 29263 89
imp 17992 29264
= 7 29251
imp 29266 89
all 29267
imp 29268 89
+ 29256 5
= 281 29270
imp 29271 89
all 29272
imp 29273 89
imp 29274 89
imp 29269 29275
imp 29276 89
imp 17994 29277
imp 29278 89
imp 29265 29279
imp 29280 89
imp 29249 29281
imp 29236 29282
* 296 281
s 29284
= 295 29285
imp 29286 89
all 29287
imp 29288 89
* 1 29285
+ 29290 6
= 629 29291
imp 29292 89
all 29293
imp 29294 89
imp 29295 89
imp 29289 29296
imp 29297 89
imp 3792 29298
= 7 29285
imp 29300 89
all 29301
imp 29302 89
+ 29290 5
= 629 29304
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
imp 29303 29309
imp 29310 89
imp 3794 29311
imp 29312 89
imp 29299 29313
imp 29314 89
imp 638 29315
imp 12451 29316
all 29317
spec 29318 5 3468
spec 29283 1 29319
= 23905 1132
imp 29321 89
all 29322
imp 29323 89
= 7795 5
imp 29325 89
all 29326
imp 29327 89
imp 29328 3507
imp 23010 29329
spec 24074 281 24075
spec 29330 899 29331
mp 1039 29332 3468
spec 117 281 3468
mp 29324 29333 29334
mp 1136 29320 29335
mp 857 29336 3468
intro 29337
intro 29338
gen 29339
gen 29340
mp 29225 3468 29341
mp 29089 29342 3468
intro 29343
mp 29227 29232 29344
intro 29345
mp 29230 29231 29346
intro 29347
mp 29175 29176 29348
intro 29349
mp 17490 3468 29350
* 1140 17
s 29352
= 295 29353
imp 29354 89
all 29355
imp 29356 89
* 1 29353
+ 29358 6
= 127 29359
imp 29360 89
all 29361
imp 29362 89
imp 29363 89
imp 29357 29364
imp 29365 89
= 672 29353
imp 29367 89
all 29368
imp 29369 89
+ 29358 142
= 127 29371
imp 29372 89
all 29373
imp 29374 89
imp 29375 89
imp 29370 29376
imp 29377 89
* 2789 127
s 29379
= 3377 29380
imp 29381 89
all 29382
imp 29383 89
* 1 29380
+ 29385 479
= 142 29386
imp 29387 89
all 29388
imp 29389 89
imp 29390 89
imp 29384 29391
imp 29392 89
= 7 29380
imp 29394 89
all 29395
imp 29396 89
+ 29385 5
= 142 29398
imp 29399 89
all 29400
imp 29401 89
imp 29402 89
imp 29397 29403
imp 29404 89
imp 29405 4227
imp 29393 29406
* 12455 142
s 29408
= 184 29409
imp 29410 89
all 29411
imp 29412 89
* 1 29409
+ 29414 17
= 479 29415
imp 29416 89
all 29417
imp 29418 89
imp 29419 89
imp 29413 29420
imp 29421 89
= 7 29409
imp 29423 89
all 29424
imp 29425 89
+ 29414 5
= 479 29427
imp 29428 89
all 29429
imp 29430 89
imp 29431 89
imp 29426 29432
imp 29433 89
imp 29434 119
imp 29422 29435
all 29436
= 184 499
imp 29438 89
all 29439
imp 29440 89
+ 29241 17
= 281 29442
imp 29443 89
all 29444
imp 29445 89
imp 29446 89
imp 29441 29447
imp 29448 89
imp 29249 119
imp 29449 29450
all 29451
all 29452
= 629 573
imp 29454 89
all 29455
imp 29456 89
imp 29457 89
imp 571 29458
imp 29459 89
= 629 727
imp 29461 89
all 29462
imp 29463 89
imp 29464 89
imp 726 29465
imp 29466 89
imp 29467 119
imp 29460 29468
all 29469
all 29470
all 29471
spec 740 17 3468
spec 29472 5 29473
spec 29453 671 29474
spec 29437 127 29475
spec 29407 208 29476
mp 29378 29477 3468
imp 12485 29366
= 7 29353
imp 29480 89
all 29481
imp 29482 89
+ 29358 5
= 127 29484
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
imp 29483 29489
imp 29490 89
imp 12487 29491
imp 29492 89
imp 29479 29493
= 3377 673
imp 29495 89
all 29496
imp 29497 89
= 4563 899
imp 29499 89
all 29500
imp 29501 89
* 899 127
s 29503
= 7 29504
imp 29505 89
all 29506
imp 29507 89
* 1 29504
+ 29509 5
= 142 29510
imp 29511 89
all 29512
imp 29513 89
imp 29514 89
imp 29508 29515
imp 29516 89
= 295 29380
imp 29518 89
all 29519
imp 29520 89
+ 29385 6
= 142 29522
imp 29523 89
all 29524
imp 29525 89
imp 29526 89
imp 29521 29527
imp 29528 89
imp 17123 29529
imp 17124 29405
imp 29531 89
imp 29530 29532
imp 29533 89
imp 29517 29534
imp 29502 29535
imp 1136 29222
all 29537
spec 29538 142 3468
spec 29536 1 29539
spec 107 671 3468
mp 29498 29540 29541
mp 29089 29542 3468
mp 29479 3468 3468
intro 29544
intro 29545
mp 29494 29543 29546
intro 29547
dne 29548
mp 12485 29549 3468
mp 29366 29478 29550
intro 29551
mp 29065 3468 29552
spec 29407 1 29476
mp 29378 29554 3468
mp 29492 3468 3468
intro 29556
intro 29557
mp 29494 29543 29558
intro 29559
dne 29560
mp 12487 29561 3468
mp 29491 29555 29562
intro 29563
mp 29066 29553 29564
intro 29565
mp 29069 29351 29566
intro 29567
mp 29072 29117 29568
intro 29569
mp 29116 3468 29570
intro 29571
gen 29572
mp 29091 29105 29573
intro 29574
dne 29575
intro 29576
mp 922 3468 3468
intro 29578
intro 29579
mp 924 3468 29580
intro 29581
dne 29582
mp 922 29577 29583
intro 29584
mp 906 3468 3468
intro 29586
intro 29587
mp 924 3468 29588
intro 29589
dne 29590
mp 906 29585 29591
intro 29592
mp 925 3468 3468
intro 29594
intro 29595
mp 927 3468 29596
intro 29597
dne 29598
mp 925 29593 29599
intro 29600
mp 261 3468 3468
intro 29602
intro 29603
mp 927 3468 29604
intro 29605
dne 29606
mp 261 29601 29607
intro 29608
mp 928 29609 3468
mp 29075 3468 29610
intro 29611
gen 29612
mp 930 3468 29613
intro 29614
dne 29615
mp 29064 3468 29616
intro 29617
gen 29618
mp 933 3468 29619
intro 29620
dne 29621
intro 29622
gen 29623
gen 29624
gen 29625
mp 1101 29063 29626
intro 29627
= 672 3488
imp 29629 89
all 29630
imp 29631 89
+ 29181 142
= 127 29633
imp 29634 89
all 29635
imp 29636 89
imp 29637 89
imp 29632 29638
imp 29639 89
= 7 3488
imp 29641 89
all 29642
imp 29643 89
+ 29181 5
= 127 29645
imp 29646 89
all 29647
imp 29648 89
imp 29649 89
imp 29644 29650
imp 29651 89
imp 29652 3655
imp 29640 29653
= 184 3574
imp 29655 89
all 29656
imp 29657 89
* 1 3574
+ 29659 17
= 142 29660
imp 29661 89
all 29662
imp 29663 89
imp 29664 89
imp 29658 29665
imp 29666 89
= 7 3574
imp 29668 89
all 29669
imp 29670 89
+ 29659 5
= 142 29672
imp 29673 89
all 29674
imp 29675 89
imp 29676 89
imp 29671 29677
imp 29678 89
imp 29679 119
imp 29667 29680
all 29681
= 281 573
imp 29683 89
all 29684
imp 29685 89
imp 29686 89
imp 571 29687
imp 29688 89
= 281 727
imp 29690 89
all 29691
imp 29692 89
imp 29693 89
imp 726 29694
imp 29695 89
imp 29696 119
imp 29689 29697
all 29698
all 29699
all 29700
spec 740 5 3468
spec 29701 1 29702
spec 738 0 29703
spec 29682 17 29704
spec 29654 0 29705
mp 1020 29706 3468
mp 261 29707 3468
intro 29708
mp 1020 3468 3468
intro 29710
intro 29711
mp 1022 3468 29712
intro 29713
dne 29714
mp 1020 29709 29715
intro 29716
mp 1008 3468 3468
intro 29718
intro 29719
mp 1022 3468 29720
intro 29721
dne 29722
mp 1008 29717 29723
intro 29724
mp 1023 3468 3468
intro 29726
intro 29727
mp 1025 3468 29728
intro 29729
dne 29730
mp 1023 29725 29731
intro 29732
mp 1025 3468 29604
intro 29734
dne 29735
mp 261 29733 29736
intro 29737
mp 1026 29738 3468
mp 1630 3468 29739
intro 29740
gen 29741
mp 1028 3468 29742
intro 29743
dne 29744
mp 1531 3468 29745
intro 29746
gen 29747
mp 1031 3468 29748
intro 29749
dne 29750
intro 29751
gen 29752
gen 29753
mp 1035 29628 29754
intro 29755
= 981 26783
imp 29757 89
all 29758
imp 29759 89
s 11935
+ 29761 1
* 673 127
= 29762 29763
imp 29764 89
all 29765
imp 29766 89
+ 29763 1
= 29768 5
imp 29769 89
all 29770
imp 29771 89
= 29762 5
imp 29773 89
all 29774
imp 29775 89
imp 29772 29776
imp 29767 29777
= 12926 17
imp 29779 89
all 29780
imp 29781 89
= 12926 5
imp 29783 89
all 29784
imp 29785 89
imp 123 29786
imp 29782 29787
all 29788
spec 140 15892 3468
spec 29789 3754 29790
spec 29778 70 29791
+ 161 51
+ 29793 1
= 29794 26783
imp 29795 89
all 29796
imp 29797 89
= 981 29793
imp 29799 89
all 29800
imp 29801 89
+ 11935 51
= 29762 29803
imp 29804 89
all 29805
imp 29806 89
+ 29803 1
= 29808 5
imp 29809 89
all 29810
imp 29811 89
imp 29812 29776
imp 29807 29813
spec 29789 15895 29790
spec 29814 3754 29815
= 15892 15895
= 980 1
imp 29818 29776
spec 125 15892 3468
spec 29819 15895 29820
= 1 29793
= 29793 1
= 29793 3522
refl 15895
law 29825
subst 29824 163 4376 16279 29826
subst 29823 15909 16297 16304 29827
subst 29822 15895 16297 29828 29826
s 4376
= 1 16301
= 16301 1
+ 2475 0
s 29833
= 29834 208
add0 4376
law 29836
refl 15915
law 29838
subst 29835 15914 4376 29837 29839
addS 4376 0
law 29841
subst 29832 15915 29830 29840 29842
refl 15909
law 29844
subst 29831 15909 29830 29843 29845
= 980 208
refl 15892
law 29848
subst 29847 163 4376 16279 29849
subst 29818 29830 15909 29846 29850
subst 29818 15909 16297 16304 29851
subst 29818 16297 15895 29829 29852
mp 29817 29821 29853
mp 29802 29816 29854
+ 161 17
+ 29856 1
= 29857 26783
imp 29858 89
all 29859
imp 29860 89
= 29794 29856
imp 29862 89
all 29863
imp 29864 89
+ 11935 127
= 29808 29866
imp 29867 89
all 29868
imp 29869 89
+ 29866 1
= 29871 5
imp 29872 89
all 29873
imp 29874 89
imp 29875 29812
imp 29870 29876
+ 11318 51
+ 29878 1
= 29879 17
imp 29880 89
all 29881
imp 29882 89
= 29879 5
imp 29884 89
all 29885
imp 29886 89
imp 123 29887
imp 29883 29888
all 29889
+ 163 5
spec 140 15895 3468
spec 29890 29891 29892
spec 29877 3754 29893
= 162 161
imp 29895 89
all 29896
imp 29897 89
+ 11935 1
= 29899 11935
imp 29900 89
all 29901
imp 29902 89
+ 11935 5
= 29808 29904
imp 29905 89
all 29906
imp 29907 89
imp 359 29908
imp 29903 29909
+ 11318 1
= 29911 11318
imp 29912 89
all 29913
imp 29914 89
+ 11318 17
+ 29916 1
= 29917 16691
imp 29918 89
all 29919
imp 29920 89
imp 123 29921
imp 29915 29922
all 29923
+ 2586 1
= 29925 127
imp 29926 89
all 29927
imp 29928 89
+ 2586 17
+ 29930 1
= 29931 150
imp 29932 89
all 29933
imp 29934 89
imp 123 29935
imp 29929 29936
all 29937
all 29938
spec 159 163 3468
spec 29939 163 29940
spec 29924 51 29941
spec 29910 5 29942
spec 107 163 3468
mp 29898 29943 29944
mp 355 29945 3468
mp 29865 29894 29946
= 29891 3754
= 29856 1
imp 29949 29875
spec 125 29891 3468
spec 29950 3754 29951
+ 5 4376
= 1 26783
= 26783 1
* 14257 5
* 14293 17
= 29957 1
+ 247 163
+ 3487 161
= 29960 1
+ 5 163
+ 17 161
= 29963 25
refl 29962
law 29965
subst 29964 163 4376 16279 29966
+ 1 161
= 29960 29968
refl 29959
law 29970
subst 29969 247 5 8603 29971
subst 29961 29962 29953 29967 29972
* 14293 1
+ 55 1779
= 29974 29975
spec 5047 127 5048
spec 29976 5 29977
subst 29958 29959 29953 29973 29978
= 26783 4411
= 671 1
= 1 14305
= 14305 1
s 24437
= 29984 208
refl 4351
law 29986
subst 29985 4350 127 23533 29987
addS 127 0
law 29989
subst 29983 4351 413 29988 29990
refl 4345
law 29992
subst 29982 4345 413 29991 29993
subst 29981 4345 14257 14582 29994
refl 3754
law 29996
subst 29980 413 14257 29995 29997
subst 29955 29956 29953 29979 29998
subst 29954 3754 29953 29999 29997
+ 4376 5
spec 16212 5 16213
= 29856 42
refl 29891
law 30004
subst 30003 163 4376 16279 30005
subst 29949 30001 29953 30002 30006
subst 29949 29953 3754 30000 30007
mp 29948 29952 30008
mp 29861 29947 30009
mp 29798 29855 30010
mp 29760 29792 30011
= 3377 142
imp 30013 89
all 30014
imp 30015 89
= 29768 1777
imp 30017 89
all 30018
imp 30019 89
imp 136 30020
imp 30016 30021
= 4563 479
imp 30023 89
all 30024
imp 30025 89
= 26333 1859
imp 30027 89
all 30028
imp 30029 89
imp 123 30030
imp 30026 30031
all 30032
= 4662 127
imp 30034 89
all 30035
imp 30036 89
* 1132 17
+ 30038 1
= 30039 163
imp 30040 89
all 30041
imp 30042 89
imp 123 30043
imp 30037 30044
all 30045
all 30046
spec 172 413 3468
spec 30047 17 30048
spec 30033 5 30049
spec 30022 1 30050
mp 979 30051 3468
mp 123 30052 3468
mp 26788 30012 30053
intro 30054
intro 30055
intro 30056
gen 30057
gen 30058
gen 30059
gen 30060
mp 992 29756 30061
intro 30062
imp 934 89
all 30064
imp 30065 89
imp 973 30066
all 30067
imp 1032 89
all 30069
imp 30070 89
ind 973
spec 30069 0 3468
spec 345 1 3468
mp 345 30073 30074
intro 30075
mp 30071 30072 30076
imp 1167 89
all 30078
imp 30079 89
spec 30078 1 3468
imp 1087 1167
imp 1082 30082
imp 903 1199
all 30084
all 30085
imp 30086 923
imp 30087 89
imp 30088 89
imp 261 30089
imp 30090 89
imp 30091 89
all 30092
imp 30093 89
imp 30094 89
all 30095
imp 30096 89
imp 313 30097
imp 3959 30098
all 30099
spec 938 17 3468
spec 30100 5 30101
spec 30083 1 30102
mp 895 30103 3468
mp 898 30104 3468
mp 934 30081 30105
intro 30106
mp 30080 3468 30107
intro 30108
spec 30078 208 3468
= 941 1142
imp 30111 89
all 30112
imp 30113 89
+ 1147 413
= 17 30115
imp 30116 89
all 30117
imp 30118 89
imp 30119 89
imp 30114 30120
imp 30121 89
imp 30122 89
imp 1139 30123
imp 30124 89
imp 30125 89
imp 261 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
imp 30131 89
all 30132
imp 30133 89
imp 1085 30134
imp 1082 30135
imp 30086 954
imp 30137 89
imp 30138 89
imp 261 30139
imp 30140 89
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
imp 293 30147
imp 3959 30148
all 30149
spec 969 17 3468
spec 30150 5 30151
spec 30136 1 30152
mp 895 30153 3468
mp 897 30154 3468
mp 965 30110 30155
intro 30156
mp 30080 3468 30157
intro 30158
mp 898 30109 30159
intro 30160
dne 30161
mp 30080 3468 30162
intro 30163
gen 30164
mp 972 3468 30165
intro 30166
dne 30167
intro 30168
gen 30169
mp 30068 30077 30170
gen 30171
mp 975 30063 30172
intro 30173
+ 1140 1
= 30175 2791
imp 30176 89
all 30177
imp 30178 89
+ 2796 673
= 17 30180
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
imp 30179 30185
imp 30186 89
imp 30187 89
imp 2819 30188
imp 30189 89
imp 30190 89
imp 261 30191
imp 30192 89
imp 30193 89
all 30194
imp 30195 89
imp 30196 89
all 30197
imp 30198 89
= 7 496
imp 30200 89
all 30201
imp 30202 89
* 1 496
+ 30204 5
= 281 30205
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
imp 30203 30210
imp 30211 89
imp 30212 280
imp 2785 30213
all 30214
all 30215
imp 30216 89
imp 30187 30217
imp 30218 89
imp 30219 89
all 30220
imp 30221 89
imp 30222 89
all 30223
imp 638 280
imp 12451 30225
all 30226
all 30227
imp 30228 89
imp 12470 30229
imp 30230 89
imp 30231 89
all 30232
imp 30233 89
imp 30234 89
all 30235
imp 30236 89
= 833 802
imp 30238 89
all 30239
imp 30240 89
imp 30241 89
imp 799 30242
imp 30243 89
imp 30244 280
imp 793 30245
all 30246
all 30247
imp 30248 89
imp 789 30249
imp 30250 89
imp 30251 89
all 30252
imp 30253 89
imp 30254 89
all 30255
imp 30256 89
all 30257
all 30258
spec 825 5 3468
spec 30259 1 30260
spec 823 413 30261
spec 30237 183 30262
+ 2789 1
= 30264 12457
imp 30265 89
all 30266
imp 30267 89
+ 12462 899
= 17 30269
imp 30270 89
all 30271
imp 30272 89
imp 30273 89
imp 30268 30274
imp 30275 89
imp 30276 89
imp 12454 30277
imp 30278 89
imp 30279 89
imp 261 30280
imp 30281 89
imp 30282 89
all 30283
imp 30284 89
imp 30285 89
all 30286
imp 30287 89
+ 12455 1
= 30289 16853
imp 30290 89
all 30291
imp 30292 89
+ 16858 1132
= 17 30294
imp 30295 89
all 30296
imp 30297 89
imp 30298 89
imp 30293 30299
imp 30300 89
imp 30301 89
imp 16850 30302
imp 30303 89
imp 30304 89
imp 261 30305
imp 30306 89
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
all 30311
imp 30312 89
imp 17123 30187
= 3377 2791
imp 30315 89
all 30316
imp 30317 89
+ 2796 479
= 17 30319
imp 30320 89
all 30321
imp 30322 89
imp 30323 89
imp 30318 30324
imp 30325 89
imp 17124 30326
imp 30327 89
imp 30314 30328
imp 30329 89
= 127 254
imp 30331 89
all 30332
imp 30333 89
imp 30334 89
imp 252 30335
imp 30336 89
= 479 304
imp 30338 89
all 30339
imp 30340 89
imp 30341 89
imp 302 30342
imp 30343 89
imp 3792 30344
= 479 318
imp 30346 89
all 30347
imp 30348 89
imp 30349 89
imp 317 30350
imp 30351 89
imp 3794 30352
imp 30353 89
imp 30345 30354
imp 30355 89
imp 29098 30356
imp 12451 30357
all 30358
all 30359
= 127 30269
imp 30361 89
all 30362
imp 30363 89
imp 30364 89
imp 30268 30365
imp 30366 89
imp 30367 89
imp 30360 30368
imp 30369 89
imp 30370 89
imp 30337 30371
imp 30372 89
imp 30373 89
all 30374
imp 30375 89
spec 30311 5 3468
spec 30374 1 3468
= 246 3574
imp 30379 89
all 30380
imp 30381 89
+ 29659 0
= 142 30383
imp 30384 89
all 30385
imp 30386 89
imp 30387 89
imp 30382 30388
imp 30389 89
= 246 899
imp 30391 89
all 30392
imp 30393 89
= 246 1132
imp 30395 89
all 30396
imp 30397 89
= 7 4318
imp 30399 89
all 30400
imp 30401 89
* 1 4318
+ 30403 5
= 479 30404
imp 30405 89
all 30406
imp 30407 89
imp 30408 89
imp 30402 30409
imp 30410 89
imp 30411 29652
imp 30398 30412
spec 30215 0 3468
spec 30413 0 30414
spec 350 479 3468
mp 30394 30415 30416
mp 30390 30417 3468
mp 261 3468 30418
= 5 629
imp 30420 89
* 296 479
s 30422
= 295 30423
imp 30424 89
all 30425
imp 30426 89
* 1 30423
+ 30428 6
= 281 30429
imp 30430 89
all 30431
imp 30432 89
imp 30433 89
imp 30427 30434
imp 30435 89
= 16625 2781
imp 30437 89
all 30438
imp 30439 89
= 941 4663
imp 30441 89
all 30442
imp 30443 89
* 940 281
s 30445
= 7 30446
imp 30447 89
all 30448
imp 30449 89
* 1 30446
+ 30451 5
= 629 30452
imp 30453 89
all 30454
imp 30455 89
imp 30456 89
imp 30450 30457
imp 30458 89
* 940 142
s 30460
= 7 30461
imp 30462 89
all 30463
imp 30464 89
* 1 30461
+ 30466 5
= 479 30467
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 30465 30472
imp 30473 89
imp 30459 30474
imp 30444 30475
imp 809 30212
imp 16847 30477
all 30478
spec 30479 6 3468
spec 30476 208 30480
= 941 6
imp 30482 89
all 30483
imp 30484 89
imp 3507 30485
spec 190 6 3468
spec 30486 629 30487
mp 1250 30488 3468
mp 30440 30481 30489
imp 1192 30436
= 7 30423
imp 30492 89
all 30493
imp 30494 89
+ 30428 5
= 281 30496
imp 30497 89
all 30498
imp 30499 89
imp 30500 89
imp 30495 30501
imp 30502 89
imp 1194 30503
imp 30504 89
imp 30491 30505
* 413 281
s 30507
= 7 30508
imp 30509 89
all 30510
imp 30511 89
* 1 30508
+ 30513 5
= 629 30514
imp 30515 89
all 30516
imp 30517 89
imp 30518 89
imp 30512 30519
imp 30520 89
imp 3790 1083
all 30522
= 295 30446
imp 30524 89
all 30525
imp 30526 89
+ 30451 6
= 629 30528
imp 30529 89
all 30530
imp 30531 89
imp 30532 89
imp 30527 30533
imp 30534 89
imp 30523 30535
imp 30523 89
imp 30537 30459
imp 30538 89
imp 30536 30539
imp 30540 89
imp 30521 30541
imp 23035 30542
* 296 629
s 30544
= 295 30545
imp 30546 89
all 30547
imp 30548 89
* 1 30545
+ 30550 6
= 800 30551
imp 30552 89
all 30553
imp 30554 89
imp 30555 89
imp 30549 30556
imp 30557 89
imp 4651 30558
= 7 30545
imp 30560 89
all 30561
imp 30562 89
+ 30550 5
= 800 30564
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 30563 30569
imp 30570 89
imp 4653 30571
imp 30572 89
imp 30559 30573
imp 30574 89
imp 809 30575
imp 3786 30576
all 30577
spec 30578 5 3468
spec 30543 1 30579
mp 1250 30580 3468
all 30479
imp 16971 843
all 30583
all 30584
= 775 4663
imp 30586 89
all 30587
imp 30588 89
imp 734 30521
imp 30589 30590
imp 30585 30591
= 184 5938
imp 30593 89
all 30594
imp 30595 89
* 183 833
s 30597
= 7 30598
imp 30599 89
all 30600
imp 30601 89
* 1 30598
+ 30603 5
= 1186 30604
imp 30605 89
all 30606
imp 30607 89
imp 30608 89
imp 30602 30609
imp 30610 89
imp 30611 809
imp 30596 30612
all 30613
all 30614
imp 30212 809
imp 16847 30616
imp 30615 30617
all 30618
* 183 1186
s 30620
= 7 30621
imp 30622 89
all 30623
imp 30624 89
* 1 30621
+ 30626 5
= 2724 30627
imp 30628 89
all 30629
imp 30630 89
imp 30631 89
imp 30625 30632
imp 30633 89
imp 30634 842
imp 622 30635
all 30636
all 30637
imp 638 842
imp 850 30639
imp 30638 30640
all 30641
all 30642
* 183 2724
s 30644
= 7 30645
imp 30646 89
all 30647
imp 30648 89
* 1 30645
+ 30650 5
= 4645 30651
imp 30652 89
all 30653
imp 30654 89
imp 30655 89
imp 30649 30656
imp 30657 89
= 1186 631
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
imp 628 30663
imp 30664 89
imp 30658 30665
imp 622 30666
all 30667
all 30668
= 800 753
imp 30670 89
all 30671
imp 30672 89
imp 30673 89
imp 751 30674
imp 30675 89
imp 30676 30611
imp 850 30677
imp 30669 30678
all 30679
all 30680
all 30681
* 183 4645
s 30683
= 7 30684
imp 30685 89
all 30686
imp 30687 89
* 1 30684
+ 30689 5
= 4754 30690
imp 30691 89
all 30692
imp 30693 89
imp 30694 89
imp 30688 30695
imp 30696 89
imp 30697 638
imp 622 30698
all 30699
all 30700
imp 857 30634
imp 850 30702
imp 30701 30703
all 30704
all 30705
all 30706
all 30707
= 4857 835
imp 30709 89
all 30710
imp 30711 89
imp 30712 89
imp 832 30713
imp 30714 89
imp 30715 638
imp 622 30716
all 30717
all 30718
= 4645 631
imp 30720 89
all 30721
imp 30722 89
imp 30723 89
imp 628 30724
imp 30725 89
imp 857 30726
imp 850 30727
imp 30719 30728
all 30729
all 30730
all 30731
all 30732
all 30733
spec 866 479 3468
spec 30734 142 30735
spec 30708 127 30736
spec 30682 17 30737
spec 30643 1132 30738
spec 30619 5 30739
spec 30592 1 30740
mp 30582 30741 3468
mp 2785 30742 3468
mp 280 30743 3468
mp 30212 30581 30744
mp 30491 3468 3468
intro 30746
intro 30747
mp 30506 30745 30748
intro 30749
dne 30750
mp 1192 30751 3468
mp 30436 30490 30752
intro 30753
mp 1193 3468 30754
spec 30476 1 30480
mp 30440 30756 30489
mp 30504 3468 3468
intro 30758
intro 30759
mp 30506 30745 30760
intro 30761
dne 30762
mp 1194 30763 3468
mp 30503 30757 30764
intro 30765
mp 1195 30755 30766
intro 30767
intro 30768
= 25 800
imp 30770 89
all 30771
imp 30772 89
imp 1822 3507
imp 136 30774
spec 225 5 3468
spec 30775 629 30776
spec 8757 629 8758
mp 2785 30778 3468
mp 30773 30777 30779
mp 30421 30780 3468
mp 1250 30769 30781
mp 1198 3468 30782
intro 30783
imp 3790 1336
all 30785
* 294 142
s 30787
= 16625 30788
imp 30789 89
all 30790
imp 30791 89
* 1 30788
+ 30793 183
= 479 30794
imp 30795 89
all 30796
imp 30797 89
imp 30798 89
imp 30792 30799
imp 30800 89
imp 30786 30801
imp 30786 89
= 184 30788
imp 30804 89
all 30805
imp 30806 89
+ 30793 17
= 479 30808
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
imp 30807 30813
imp 30814 89
imp 30803 30815
imp 30816 89
imp 30802 30817
imp 30818 89
subst 1589 5 629 3468 3664
imp 1190 290
imp 3790 30821
all 30822
* 16975 142
s 30824
= 295 30825
imp 30826 89
all 30827
imp 30828 89
* 1 30825
+ 30830 6
= 479 30831
imp 30832 89
all 30833
imp 30834 89
imp 30835 89
imp 30829 30836
imp 30837 89
imp 30823 30838
imp 30823 89
= 7 30825
imp 30841 89
all 30842
imp 30843 89
+ 30830 5
= 479 30845
imp 30846 89
all 30847
imp 30848 89
imp 30849 89
imp 30844 30850
imp 30851 89
imp 30840 30852
imp 30853 89
imp 30839 30854
imp 30855 89
* 2781 127
s 30857
= 7 30858
imp 30859 89
all 30860
imp 30861 89
* 1 30858
+ 30863 5
= 142 30864
imp 30865 89
all 30866
imp 30867 89
imp 30868 89
imp 30862 30869
imp 30870 89
= 4662 30858
imp 30872 89
all 30873
imp 30874 89
+ 30863 629
= 142 30876
imp 30877 89
all 30878
imp 30879 89
imp 30880 89
imp 30875 30881
imp 30882 89
* 4663 142
s 30884
= 5584 30885
imp 30886 89
all 30887
imp 30888 89
* 1 30885
+ 30890 800
= 479 30891
imp 30892 89
all 30893
imp 30894 89
imp 30895 89
imp 30889 30896
imp 30897 89
= 7 30885
imp 30899 89
all 30900
imp 30901 89
+ 30890 5
= 479 30903
imp 30904 89
all 30905
imp 30906 89
imp 30907 89
imp 30902 30908
imp 30909 89
imp 30910 25243
imp 30898 30911
* 4771 479
s 30913
= 184 30914
imp 30915 89
all 30916
imp 30917 89
* 1 30914
+ 30919 17
= 281 30920
imp 30921 89
all 30922
imp 30923 89
imp 30924 89
imp 30918 30925
imp 30926 89
= 7 30914
imp 30928 89
all 30929
imp 30930 89
+ 30919 5
= 281 30932
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
imp 30931 30937
imp 30938 89
imp 30939 119
imp 30927 30940
all 30941
= 184 30508
imp 30943 89
all 30944
imp 30945 89
+ 30513 17
= 629 30947
imp 30948 89
all 30949
imp 30950 89
imp 30951 89
imp 30946 30952
imp 30953 89
imp 30521 119
imp 30954 30955
all 30956
all 30957
= 800 573
imp 30959 89
all 30960
imp 30961 89
imp 30962 89
imp 571 30963
imp 30964 89
= 800 727
imp 30966 89
all 30967
imp 30968 89
imp 30969 89
imp 726 30970
imp 30971 89
imp 30972 119
imp 30965 30973
all 30974
all 30975
all 30976
spec 740 127 3468
spec 30977 17 30978
spec 30958 629 30979
spec 30942 281 30980
spec 30912 1 30981
* 2781 479
s 30983
= 4662 30984
imp 30985 89
all 30986
imp 30987 89
* 1 30984
+ 30989 629
= 281 30990
imp 30991 89
all 30992
imp 30993 89
imp 30994 89
imp 30988 30995
imp 30996 89
= 5584 2781
imp 30998 89
all 30999
imp 31000 89
= 5631 4663
imp 31002 89
all 31003
imp 31004 89
* 4663 281
s 31006
= 7 31007
imp 31008 89
all 31009
imp 31010 89
* 1 31007
+ 31012 5
= 629 31013
imp 31014 89
all 31015
imp 31016 89
imp 31017 89
imp 31011 31018
imp 31019 89
imp 31020 30910
imp 31005 31021
spec 30479 629 3468
spec 31022 281 31023
spec 107 1132 3468
mp 31001 31024 31025
mp 30997 31026 3468
mp 30883 30982 31027
= 184 536
imp 31029 89
all 31030
imp 31031 89
* 1 536
+ 31033 17
= 479 31034
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
imp 31032 31039
imp 31040 89
subst 31041 5 629 3468 3468
mp 30871 31028 31042
subst 30856 281 1 31043 3468
subst 30819 629 5 30820 31044
mp 1198 3468 31045
intro 31046
mp 30421 30784 31047
intro 31048
dne 31049
intro 31050
intro 31051
gen 31052
gen 31053
mp 2819 3468 31054
mp 30187 31055 3468
intro 31056
mp 30190 30419 31057
intro 31058
mp 30193 30378 31059
intro 31060
mp 30376 30377 31061
intro 31062
intro 31063
mp 30314 3468 9573
mp 17123 3468 3468
intro 31066
dne 31067
intro 31068
mp 30327 31065 31069
intro 31070
mp 30330 31064 31071
intro 31072
mp 30216 3468 3468
intro 31074
intro 31075
mp 30218 3468 31076
intro 31077
dne 31078
mp 30216 31073 31079
intro 31080
mp 30187 3468 3468
intro 31082
intro 31083
mp 30218 3468 31084
intro 31085
dne 31086
mp 30187 31081 31087
intro 31088
mp 30219 31089 3468
mp 30313 3468 31090
intro 31091
gen 31092
mp 30221 3468 31093
intro 31094
dne 31095
mp 30288 3468 31096
intro 31097
gen 31098
mp 30224 30263 31099
intro 31100
dne 31101
intro 31102
mp 789 3468 3468
intro 31104
intro 31105
mp 885 3468 31106
intro 31107
dne 31108
mp 789 31103 31109
intro 31110
mp 883 3468 3468
intro 31112
intro 31113
mp 885 3468 31114
intro 31115
dne 31116
mp 883 31111 31117
intro 31118
mp 886 3468 3468
intro 31120
intro 31121
mp 888 3468 31122
intro 31123
dne 31124
mp 886 31119 31125
intro 31126
mp 888 3468 29604
intro 31128
dne 31129
mp 261 31127 31130
intro 31131
mp 889 31132 3468
mp 30199 3468 31133
intro 31134
gen 31135
mp 891 3468 31136
intro 31137
dne 31138
mp 28707 3468 31139
intro 31140
gen 31141
mp 894 3468 31142
intro 31143
dne 31144
intro 31145
intro 31146
gen 31147
gen 31148
gen 31149
mp 970 30174 31150
intro 31151
imp 30326 89
imp 2819 31153
imp 31154 89
imp 31155 89
imp 261 31156
imp 31157 89
imp 31158 89
all 31159
imp 31160 89
imp 31161 89
all 31162
imp 31163 89
imp 30326 30217
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
imp 31169 89
all 31170
spec 30237 17 30262
= 4563 12457
imp 31173 89
all 31174
imp 31175 89
+ 12462 281
= 17 31177
imp 31178 89
all 31179
imp 31180 89
imp 31181 89
imp 31176 31182
imp 31183 89
imp 31184 89
imp 12454 31185
imp 31186 89
imp 31187 89
imp 261 31188
imp 31189 89
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
= 4662 16853
imp 31197 89
all 31198
imp 31199 89
+ 16858 629
= 17 31201
imp 31202 89
all 31203
imp 31204 89
imp 31205 89
imp 31200 31206
imp 31207 89
imp 31208 89
imp 16850 31209
imp 31210 89
imp 31211 89
imp 261 31212
imp 31213 89
imp 31214 89
all 31215
imp 31216 89
imp 31217 89
all 31218
imp 31219 89
= 127 31177
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
imp 31176 31225
imp 31226 89
imp 31227 89
imp 30360 31228
imp 31229 89
imp 31230 89
imp 30337 31231
imp 31232 89
imp 31233 89
all 31234
imp 31235 89
spec 31218 5 3468
spec 31234 1 3468
mp 30326 31055 3468
intro 31239
mp 31155 30419 31240
intro 31241
mp 31158 31238 31242
intro 31243
mp 31236 31237 31244
intro 31245
intro 31246
mp 30314 3468 31069
mp 30327 31248 9573
intro 31249
mp 30330 31247 31250
intro 31251
mp 31165 3468 31076
intro 31253
dne 31254
mp 30216 31252 31255
intro 31256
mp 30326 3468 3468
intro 31258
intro 31259
mp 31165 3468 31260
intro 31261
dne 31262
mp 30326 31257 31263
intro 31264
mp 31166 31265 3468
mp 31220 3468 31266
intro 31267
gen 31268
mp 31168 3468 31269
intro 31270
dne 31271
mp 31196 3468 31272
intro 31273
gen 31274
mp 31171 31172 31275
intro 31276
dne 31277
intro 31278
mp 789 31279 31109
intro 31280
mp 883 31281 31117
intro 31282
mp 886 31283 31125
intro 31284
mp 261 31285 31130
intro 31286
mp 889 31287 3468
mp 31164 3468 31288
intro 31289
gen 31290
mp 891 3468 31291
intro 31292
dne 31293
mp 12422 3468 31294
intro 31295
gen 31296
mp 894 3468 31297
intro 31298
dne 31299
intro 31300
intro 31301
gen 31302
gen 31303
gen 31304
mp 939 31152 31305
intro 31306
* 413 629
s 31308
= 7 31309
imp 31310 89
all 31311
imp 31312 89
* 1 31309
+ 31314 5
= 800 31315
imp 31316 89
all 31317
imp 31318 89
imp 31319 89
imp 31313 31320
imp 31321 89
imp 31322 89
all 31323
imp 842 89
all 31325
imp 31326 89
= 1186 273
imp 31328 89
all 31329
imp 31330 89
imp 31331 89
imp 271 31332
imp 31333 89
imp 31334 89
all 31335
imp 31336 89
all 31337
spec 450 281 3468
spec 31338 479 31339
spec 31327 5 31340
= 184 31309
imp 31342 89
all 31343
imp 31344 89
+ 31314 17
= 800 31346
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
imp 31345 31351
imp 31352 89
* 671 800
s 31354
= 7 31355
imp 31356 89
all 31357
imp 31358 89
* 1 31355
+ 31360 5
= 833 31361
imp 31362 89
all 31363
imp 31364 89
imp 31365 89
imp 31359 31366
imp 31367 89
* 671 281
s 31369
= 184 31370
imp 31371 89
all 31372
imp 31373 89
* 1 31370
+ 31375 17
= 629 31376
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
imp 31374 31381
imp 31382 89
= 7 31370
imp 31384 89
all 31385
imp 31386 89
+ 31375 5
= 629 31388
imp 31389 89
all 31390
imp 31391 89
imp 31392 89
imp 31387 31393
imp 31394 89
imp 31395 119
imp 31383 31396
s 13323
= 184 31398
imp 31399 89
all 31400
imp 31401 89
* 1 31398
+ 31403 17
= 800 31404
imp 31405 89
all 31406
imp 31407 89
imp 31408 89
imp 31402 31409
imp 31410 89
= 7 31398
imp 31412 89
all 31413
imp 31414 89
+ 31403 5
= 800 31416
imp 31417 89
all 31418
imp 31419 89
imp 31420 89
imp 31415 31421
imp 31422 89
imp 31423 119
imp 31411 31424
all 31425
* 413 800
s 31427
= 184 31428
imp 31429 89
all 31430
imp 31431 89
* 1 31428
+ 31433 17
= 833 31434
imp 31435 89
all 31436
imp 31437 89
imp 31438 89
imp 31432 31439
imp 31440 89
= 7 31428
imp 31442 89
all 31443
imp 31444 89
+ 31433 5
= 833 31446
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
imp 31445 31451
imp 31452 89
imp 31453 119
imp 31441 31454
all 31455
all 31456
= 1186 573
imp 31458 89
all 31459
imp 31460 89
imp 31461 89
imp 571 31462
imp 31463 89
= 1186 727
imp 31465 89
all 31466
imp 31467 89
imp 31468 89
imp 726 31469
imp 31470 89
imp 31471 119
imp 31464 31472
all 31473
all 31474
all 31475
spec 740 479 3468
spec 31476 142 31477
spec 31457 17 31478
spec 31426 1 31479
spec 31397 5 31480
imp 31368 31395
imp 22961 31482
imp 793 30612
all 31484
spec 31485 17 3468
spec 31483 1 31486
mp 22673 31487 3468
mp 31322 31488 3468
mp 29249 31481 31489
mp 29449 31490 3468
subst 31368 1 5 31491 3468
mp 31353 3468 31492
intro 31493
gen 31494
mp 31324 31341 31495
intro 31496
dne 31497
intro 31498
intro 31499
intro 31500
gen 31501
gen 31502
gen 31503
gen 31504
gen 31505
gen 31506
gen 31507
mp 867 31307 31508
intro 31509
imp 478 398
imp 359 31511
all 31512
= 24273 5
imp 31514 89
all 31515
imp 31516 89
imp 31517 89
imp 31513 31518
imp 31519 89
imp 31520 89
imp 359 31521
imp 31522 89
imp 31523 89
all 31524
+ 13628 1
= 31526 5
imp 31527 89
all 31528
imp 31529 89
imp 31530 89
imp 401 31531
imp 31532 89
imp 31533 89
imp 359 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
spec 411 128 3468
spec 31539 5 31540
imp 842 280
imp 1039 31542
all 31543
all 31544
imp 31545 89
imp 1113 31546
imp 31547 89
imp 31548 89
all 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
imp 809 760
imp 793 31555
all 31556
all 31557
imp 31558 89
all 31559
= 8 479
imp 31561 89
all 31562
imp 31563 89
imp 31564 398
imp 359 31565
all 31566
imp 842 760
imp 1039 31568
all 31569
all 31570
imp 31571 89
all 31572
imp 31573 89
imp 16646 31574
imp 31567 31575
imp 359 31576
= 23905 5
imp 31578 89
all 31579
imp 31580 89
imp 30611 760
imp 622 31582
all 31583
all 31584
imp 31585 89
all 31586
imp 31587 89
imp 31581 31588
imp 401 31589
imp 359 31590
all 31591
= 2724 631
imp 31593 89
all 31594
imp 31595 89
imp 31596 89
imp 628 31597
imp 31598 89
imp 31599 760
imp 622 31600
all 31601
all 31602
imp 31603 89
all 31604
imp 31605 89
imp 29328 31606
imp 401 31607
imp 359 31608
all 31609
all 31610
spec 773 142 3468
spec 31611 127 31612
spec 31592 17 31613
spec 31577 1 31614
mp 359 31615 3468
mp 31513 31616 3468
= 14263 20826
imp 31618 89
all 31619
imp 31620 89
= 14275 13628
imp 31622 89
all 31623
imp 31624 89
imp 31530 16646
imp 31625 31626
= 23905 17
imp 31628 89
all 31629
imp 31630 89
imp 123 31581
imp 31631 31632
all 31633
spec 140 142 3468
spec 31634 14317 31635
spec 31627 1 31636
= 14317 14317
spec 31619 5 3468
refl 14317
law 31640
mp 31638 31639 31641
intro 31642
mp 31621 31637 31643
mp 31517 31644 3468
mp 24262 31617 31645
imp 30611 280
imp 1250 31647
all 31648
all 31649
imp 31650 89
imp 9695 31651
imp 31652 89
imp 31653 89
all 31654
imp 31655 89
imp 31656 89
all 31657
imp 31658 89
s 29763
= 672 31660
imp 31661 89
all 31662
imp 31663 89
* 1 31660
+ 31665 142
= 5 31666
imp 31667 89
all 31668
imp 31669 89
imp 31670 89
imp 31664 31671
imp 31672 89
= 142 30205
imp 31674 89
all 31675
imp 31676 89
imp 31677 89
imp 30203 31678
imp 31679 89
= 127 30205
imp 31681 89
all 31682
imp 31683 89
imp 31684 89
imp 30203 31685
imp 31686 89
imp 31680 31687
imp 1039 31688
all 31689
all 31690
imp 31691 89
imp 31673 31692
imp 31693 89
imp 31694 89
all 31695
imp 31564 289
imp 359 31697
all 31698
imp 25120 608
imp 359 31700
all 31701
* 899 142
s 31703
= 184 31704
imp 31705 89
all 31706
imp 31707 89
* 1 31704
+ 31709 17
= 5 31710
imp 31711 89
all 31712
imp 31713 89
imp 31714 89
imp 31708 31715
imp 31716 89
= 479 631
imp 31718 89
all 31719
imp 31720 89
imp 31721 89
imp 628 31722
imp 31723 89
imp 31724 645
imp 1250 31725
all 31726
all 31727
imp 31728 89
imp 31717 31729
imp 31730 89
imp 31731 89
all 31732
imp 31733 89
imp 394 31734
imp 31702 31735
imp 604 31736
imp 394 483
imp 359 31738
all 31739
= 5 29442
imp 31741 89
all 31742
imp 31743 89
imp 31744 89
imp 29441 31745
imp 31746 89
= 281 802
imp 31748 89
all 31749
imp 31750 89
imp 31751 89
imp 799 31752
imp 31753 89
= 127 802
imp 31755 89
all 31756
imp 31757 89
imp 31758 89
imp 799 31759
imp 31760 89
imp 31754 31761
imp 622 31762
all 31763
all 31764
imp 31765 89
imp 31747 31766
imp 31767 89
imp 31768 89
all 31769
imp 31770 89
imp 478 31771
imp 31740 31772
imp 474 31773
all 31774
spec 661 1 3468
spec 660 5 31776
spec 31775 127 31777
spec 31737 17 31778
mp 355 31779 3468
mp 31699 31780 3468
= 31526 17
imp 31782 89
all 31783
imp 31784 89
= 128 13628
imp 31786 89
all 31787
imp 31788 89
= 143 13631
imp 31790 89
all 31791
imp 31792 89
+ 13631 1
= 31794 5
imp 31795 89
all 31796
imp 31797 89
imp 31798 745
imp 31793 31799
spec 27773 20826 27774
spec 31800 5 31801
= 24167 20826
spec 31787 479 3468
spec 4342 479 4343
mp 31803 31804 31805
intro 31806
mp 31789 31802 31807
mp 31785 31808 3468
mp 132 31781 31809
imp 30634 280
imp 3373 31811
all 31812
all 31813
imp 31814 89
imp 11417 31815
imp 31816 89
imp 31817 89
all 31818
imp 31819 89
imp 31820 89
all 31821
imp 31822 89
spec 31821 1 3468
imp 842 31687
imp 1039 31825
all 31826
all 31827
imp 31828 89
imp 31673 31829
imp 31830 89
spec 31654 17 3468
mp 31673 3468 3468
= 479 30514
imp 31834 89
all 31835
imp 31836 89
imp 31837 89
imp 30512 31838
imp 31839 89
= 142 30514
imp 31841 89
all 31842
imp 31843 89
imp 31844 89
imp 30512 31845
imp 31846 89
imp 31840 31847
imp 23010 31848
= 479 802
imp 31850 89
all 31851
imp 31852 89
imp 31853 89
imp 799 31854
imp 31855 89
imp 31754 31856
imp 3373 31857
all 31858
spec 31859 5 3468
spec 31849 1 31860
mp 1039 31861 3468
* 413 833
s 31863
= 7 31864
imp 31865 89
all 31866
imp 31867 89
* 1 31864
+ 31869 5
= 1186 31870
imp 31871 89
all 31872
imp 31873 89
imp 31874 89
imp 31868 31875
imp 31876 89
imp 31877 31840
imp 23010 31878
imp 30634 31754
imp 3373 31880
all 31881
spec 31882 5 3468
spec 31879 1 31883
mp 1039 31884 3468
mp 842 31885 3468
mp 31680 31862 31886
intro 31887
intro 31888
gen 31889
gen 31890
mp 31828 31833 31891
intro 31892
mp 31831 31832 31893
intro 31894
mp 31656 31824 31895
intro 31896
intro 31897
mp 31691 3468 3468
intro 31899
intro 31900
mp 31693 3468 31901
intro 31902
dne 31903
mp 31691 31898 31904
intro 31905
intro 31833
intro 31907
mp 31693 3468 31908
intro 31909
dne 31910
mp 31673 31906 31911
intro 31912
mp 31694 31913 3468
mp 31823 3468 31914
intro 31915
gen 31916
mp 31696 31810 31917
intro 31918
dne 31919
mp 31659 3468 31920
intro 31921
gen 31922
mp 31560 31646 31923
intro 31924
dne 31925
intro 31926
mp 31517 3468 3468
intro 31928
intro 31929
mp 31519 3468 31930
intro 31931
dne 31932
mp 31517 31927 31933
intro 31934
mp 31513 3468 3468
intro 31936
intro 31937
mp 31519 3468 31938
intro 31939
dne 31940
mp 31513 31935 31941
intro 31942
mp 31520 3468 3468
intro 31944
intro 31945
mp 31522 3468 31946
intro 31947
dne 31948
mp 31520 31943 31949
intro 31950
mp 359 3468 3468
intro 31952
intro 31953
mp 31522 3468 31954
intro 31955
dne 31956
mp 359 31951 31957
intro 31958
mp 31523 31959 3468
mp 31554 3468 31960
intro 31961
gen 31962
mp 31525 31541 31963
intro 31964
dne 31965
gen 31966
gen 31967
gen 31968
gen 31969
mp 826 31510 31970
intro 31971
imp 809 31687
imp 2402 31973
all 31974
all 31975
imp 31976 89
all 31977
imp 31978 89
imp 394 31979
all 31980
spec 31980 5 3468
mp 6140 31982 19158
intro 31983
= 184 671
imp 31985 89
all 31986
imp 31987 89
imp 31988 31973
all 31989
all 31990
imp 31991 89
all 31992
imp 31993 89
imp 534 31994
imp 31980 31995
all 31996
= 2 17
imp 31998 89
all 31999
imp 32000 89
imp 265 761
all 32002
all 32003
imp 32004 89
all 32005
imp 32006 89
imp 32001 32007
ind 31980
= 0 273
imp 32010 89
all 32011
imp 32012 89
imp 32013 89
imp 271 32014
imp 32015 89
imp 30212 32016
imp 265 32017
all 32018
all 32019
spec 32005 0 3468
= 775 0
imp 32022 89
all 32023
imp 32024 89
imp 112 3507
imp 32025 32026
spec 24074 0 24075
spec 32027 5 32028
mp 265 32029 3468
spec 112 5 3468
mp 32001 32030 32031
mp 24144 24145 32032
intro 32033
dne 32034
intro 32035
intro 32036
gen 32037
gen 32038
mp 32020 32021 32039
intro 32040
intro 32041
mp 32008 32009 32042
mp 394 3468 3468
= 184 673
imp 32045 89
all 32046
imp 32047 89
imp 842 645
imp 32048 32049
all 32050
all 32051
imp 32052 89
all 32053
imp 32054 89
imp 30521 89
all 32056
imp 809 89
all 32058
imp 32059 89
= 833 273
imp 32061 89
all 32062
imp 32063 89
imp 32064 89
imp 271 32065
imp 32066 89
imp 32067 89
all 32068
imp 32069 89
all 32070
spec 450 479 3468
spec 32071 142 32072
spec 32060 5 32073
imp 30611 31761
imp 903 32075
all 32076
all 32077
imp 32078 89
all 32079
imp 32080 89
= 184 13442
imp 32082 89
all 32083
imp 32084 89
* 1 13442
+ 32086 17
= 5 32087
imp 32088 89
all 32089
imp 32090 89
imp 32091 89
imp 32085 32092
imp 32093 89
imp 31856 31761
imp 793 32095
all 32096
all 32097
imp 32098 89
imp 32094 32099
imp 32100 89
imp 32101 89
all 32102
imp 31564 285
imp 359 32104
all 32105
* 673 281
s 32107
= 184 32108
imp 32109 89
all 32110
imp 32111 89
* 1 32108
+ 32113 17
= 5 32114
imp 32115 89
all 32116
imp 32117 89
imp 32118 89
imp 32112 32119
imp 32120 89
= 281 835
imp 32122 89
all 32123
imp 32124 89
imp 32125 89
imp 832 32126
imp 32127 89
= 127 835
imp 32129 89
all 32130
imp 32131 89
imp 32132 89
imp 832 32133
imp 32134 89
imp 32128 32135
imp 1039 32136
all 32137
all 32138
imp 32139 89
imp 32121 32140
imp 32141 89
imp 32142 89
all 32143
imp 32144 89
imp 31564 32145
imp 32106 32146
imp 1990 32147
imp 394 996
imp 359 32149
all 32150
= 5 31346
imp 32152 89
all 32153
imp 32154 89
imp 32155 89
imp 31345 32156
imp 32157 89
= 629 30604
imp 32159 89
all 32160
imp 32161 89
imp 32162 89
imp 30602 32163
imp 32164 89
= 127 30604
imp 32166 89
all 32167
imp 32168 89
imp 32169 89
imp 30602 32170
imp 32171 89
imp 32165 32172
imp 622 32173
all 32174
all 32175
imp 32176 89
imp 32158 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
imp 25120 32182
imp 32151 32183
imp 4433 32184
all 32185
= 800 631
imp 32187 89
all 32188
imp 32189 89
imp 32190 89
imp 628 32191
imp 32192 89
imp 32193 645
imp 622 32194
all 32195
all 32196
imp 32197 89
imp 618 32198
imp 32199 89
imp 32200 89
all 32201
imp 32202 89
imp 394 32203
imp 611 32204
imp 604 32205
all 32206
all 32207
spec 661 5 3468
spec 32208 127 32209
spec 32186 17 32210
spec 32148 1 32211
mp 474 32212 3468
= 8 629
imp 32214 89
all 32215
imp 32216 89
imp 32217 285
imp 359 32218
spec 32219 1 3468
mp 359 32220 3468
= 143 281
imp 32222 89
all 32223
imp 32224 89
imp 24262 123
imp 19234 32226
spec 139 127 7093
spec 32227 479 32228
mp 478 32229 3468
mp 32225 32230 3468
mp 25120 32221 32231
intro 32232
intro 32233
gen 32234
mp 486 32213 32235
= 23905 142
imp 32237 89
all 32238
imp 32239 89
imp 29328 123
imp 30773 32241
spec 139 281 7093
spec 32242 127 32243
* 671 629
s 32245
= 7 32246
imp 32247 89
all 32248
imp 32249 89
* 1 32246
+ 32251 5
= 800 32252
imp 32253 89
all 32254
imp 32255 89
imp 32256 89
imp 32250 32257
imp 32258 89
= 8 800
imp 32260 89
all 32261
imp 32262 89
imp 32259 32263
imp 842 7057
all 32265
= 8 1186
imp 32267 89
all 32268
imp 32269 89
imp 31334 32270
all 32271
all 32272
spec 666 281 3468
spec 32273 479 32274
spec 32266 17 32275
spec 32264 1 32276
mp 30521 32277 3468
mp 32217 32244 32278
mp 32240 32279 3468
mp 478 32236 32280
imp 30634 32135
imp 1136 32282
all 32283
all 32284
imp 32285 89
all 32286
imp 32287 89
spec 32286 1 3468
imp 22702 89
= 775 629
imp 32291 89
all 32292
imp 32293 89
= 281 31446
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
imp 31445 32299
imp 32300 89
= 142 31446
imp 32302 89
all 32303
imp 32304 89
imp 32305 89
imp 31445 32306
imp 32307 89
imp 32301 32308
imp 32294 32309
= 479 30604
imp 32311 89
all 32312
imp 32313 89
imp 32314 89
imp 30602 32315
imp 32316 89
imp 32165 32317
imp 1250 32318
all 32319
spec 32320 5 3468
spec 32310 1 32321
mp 793 32322 3468
* 413 1186
s 32324
= 7 32325
imp 32326 89
all 32327
imp 32328 89
* 1 32325
+ 32330 5
= 2724 32331
imp 32332 89
all 32333
imp 32334 89
imp 32335 89
imp 32329 32336
imp 32337 89
imp 32338 32301
imp 32294 32339
imp 30658 32165
imp 1250 32341
all 32342
spec 32343 5 3468
spec 32340 1 32344
mp 793 32345 3468
mp 30611 32346 3468
mp 31856 32323 32347
intro 32348
spec 30775 479 30776
spec 8757 479 8758
mp 903 32351 3468
mp 19239 32350 32352
mp 32290 32353 3468
mp 793 32349 32354
mp 31761 3468 32355
intro 32356
* 6 800
s 32358
= 184 32359
imp 32360 89
all 32361
imp 32362 89
* 1 32359
+ 32364 17
= 142 32365
imp 32366 89
all 32367
imp 32368 89
imp 32369 89
imp 32363 32370
imp 32371 89
subst 1589 5 479 3468 3664
* 899 833
s 32374
= 7 32375
imp 32376 89
all 32377
imp 32378 89
* 1 32375
+ 32380 5
= 1186 32381
imp 32382 89
all 32383
imp 32384 89
imp 32385 89
imp 32379 32386
imp 32387 89
* 1132 800
s 32389
= 7 32390
imp 32391 89
all 32392
imp 32393 89
* 1 32390
+ 32395 5
= 142 32396
imp 32397 89
all 32398
imp 32399 89
imp 32400 89
imp 32394 32401
imp 32402 89
= 672 32375
imp 32404 89
all 32405
imp 32406 89
+ 32380 142
= 1186 32408
imp 32409 89
all 32410
imp 32411 89
imp 32412 89
imp 32407 32413
imp 32414 89
* 1132 1186
s 32416
= 3377 32417
imp 32418 89
all 32419
imp 32420 89
* 1 32417
+ 32422 479
= 2724 32423
imp 32424 89
all 32425
imp 32426 89
imp 32427 89
imp 32421 32428
imp 32429 89
= 7 32417
imp 32431 89
all 32432
imp 32433 89
+ 32422 5
= 2724 32435
imp 32436 89
all 32437
imp 32438 89
imp 32439 89
imp 32434 32440
imp 32441 89
imp 32442 4227
imp 32430 32443
* 2781 2724
s 32445
= 184 32446
imp 32447 89
all 32448
imp 32449 89
* 1 32446
+ 32451 17
= 4645 32452
imp 32453 89
all 32454
imp 32455 89
imp 32456 89
imp 32450 32457
imp 32458 89
= 7 32446
imp 32460 89
all 32461
imp 32462 89
+ 32451 5
= 4645 32464
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
imp 32463 32469
imp 32470 89
imp 32471 119
imp 32459 32472
all 32473
* 413 4645
s 32475
= 184 32476
imp 32477 89
all 32478
imp 32479 89
* 1 32476
+ 32481 17
= 4754 32482
imp 32483 89
all 32484
imp 32485 89
imp 32486 89
imp 32480 32487
imp 32488 89
= 7 32476
imp 32490 89
all 32491
imp 32492 89
+ 32481 5
= 4754 32494
imp 32495 89
all 32496
imp 32497 89
imp 32498 89
imp 32493 32499
imp 32500 89
imp 32501 119
imp 32489 32502
all 32503
all 32504
= 4857 573
imp 32506 89
all 32507
imp 32508 89
imp 32509 89
imp 571 32510
imp 32511 89
= 4857 727
imp 32513 89
all 32514
imp 32515 89
imp 32516 89
imp 726 32517
imp 32518 89
imp 32519 119
imp 32512 32520
all 32521
all 32522
all 32523
spec 740 833 3468
spec 32524 800 32525
spec 32505 479 32526
spec 32474 127 32527
spec 32444 1 32528
mp 32415 32529 3468
mp 32388 32530 3468
subst 32403 127 1 32531 3468
intro 32532
* 6 1186
s 32534
= 184 32535
imp 32536 89
all 32537
imp 32538 89
* 1 32535
+ 32540 17
= 2724 32541
imp 32542 89
all 32543
imp 32544 89
imp 32545 89
imp 32539 32546
imp 32547 89
subst 5533 479 5 32373 6084
subst 32548 5 479 32549 3468
mp 32388 32533 32550
subst 32372 479 5 32373 32551
mp 31761 3468 32552
intro 32553
mp 32290 32357 32554
intro 32555
dne 32556
intro 32557
intro 32558
gen 32559
gen 32560
mp 32078 32289 32561
intro 32562
intro 32563
mp 32098 3468 3468
intro 32565
intro 32566
mp 32100 3468 32567
intro 32568
dne 32569
mp 32098 32564 32570
intro 32571
mp 32094 3468 3468
intro 32573
intro 32574
mp 32100 3468 32575
intro 32576
dne 32577
mp 32094 32572 32578
intro 32579
mp 32101 32580 3468
mp 32288 3468 32581
intro 32582
gen 32583
mp 32103 32281 32584
intro 32585
dne 32586
mp 32081 3468 32587
intro 32588
gen 32589
mp 32057 32074 32590
intro 32591
dne 32592
mp 32055 3468 32593
intro 32594
gen 32595
mp 31978 32044 32596
intro 32597
dne 32598
intro 32599
spec 7092 17 7094
mp 117 32601 7096
mp 534 32602 3468
mp 394 32600 32603
intro 32604
intro 32605
gen 32606
mp 31997 32043 32607
mp 31981 31984 32608
intro 32609
intro 32610
intro 32611
gen 32612
gen 32613
gen 32614
gen 32615
mp 774 31972 32616
intro 32617
+ 581 5
= 32619 479
imp 32620 89
all 32621
imp 32622 89
imp 32623 89
imp 726 32624
imp 32625 89
+ 581 17
= 32627 479
imp 32628 89
all 32629
imp 32630 89
imp 32631 89
imp 571 32632
imp 32633 89
= 775 13442
imp 32635 89
all 32636
imp 32637 89
* 13442 1
+ 32639 127
= 32640 281
imp 32641 89
all 32642
imp 32643 89
imp 32644 89
imp 32638 32645
imp 32646 89
= 7 13442
imp 32648 89
all 32649
imp 32650 89
+ 32639 5
= 32652 281
imp 32653 89
all 32654
imp 32655 89
imp 32656 89
imp 32651 32657
imp 32658 89
imp 32659 1821
imp 32647 32660
* 32108 1
+ 32662 17
= 32663 629
imp 32664 89
all 32665
imp 32666 89
imp 32667 89
imp 32112 32668
imp 32669 89
= 7 32108
imp 32671 89
all 32672
imp 32673 89
+ 32662 5
= 32675 629
imp 32676 89
all 32677
imp 32678 89
imp 32679 89
imp 32674 32680
imp 32681 89
imp 32682 119
imp 32670 32683
all 32684
= 697 800
imp 32686 89
all 32687
imp 32688 89
imp 32689 89
imp 696 32690
imp 32691 89
= 419 800
imp 32693 89
all 32694
imp 32695 89
imp 32696 89
imp 417 32697
imp 32698 89
imp 32699 119
imp 32692 32700
all 32701
all 32702
spec 716 142 3468
spec 32703 266 32704
spec 32685 5 32705
spec 32661 1 32706
+ 32086 5
= 281 32708
imp 32709 89
all 32710
imp 32711 89
imp 32712 89
imp 32651 32713
imp 32714 89
imp 32715 32659
* 624 1
+ 32717 5
= 32718 629
imp 32719 89
all 32720
imp 32721 89
imp 32722 89
imp 628 32723
imp 32724 89
imp 638 32725
all 32726
= 800 273
imp 32728 89
all 32729
imp 32730 89
imp 32731 89
imp 271 32732
imp 32733 89
= 433 800
imp 32735 89
all 32736
imp 32737 89
imp 32738 89
imp 271 32739
imp 32740 89
imp 32734 32741
all 32742
all 32743
spec 721 142 3468
spec 32744 127 32745
spec 32727 17 32746
spec 32716 5 32747
mp 580 32748 3468
mp 32634 32707 32749
spec 32716 1 32747
mp 734 32751 3468
mp 32626 32750 32752
intro 32753
intro 32754
gen 32755
gen 32756
gen 32757
gen 32758
gen 32759
mp 741 32618 32760
intro 32761
mp 271 3468 3468
intro 32763
intro 32764
mp 279 3468 32765
intro 32766
dne 32767
mp 271 3468 32768
mp 277 3468 3468
intro 32770
intro 32771
mp 279 3468 32772
intro 32773
dne 32774
spec 32629 1 3468
* 539 5
+ 32777 17
= 32778 1
subst 7396 142 273 3468 7703
= 32778 42
= 581 572
spec 66 267 3468
spec 32782 1 32783
refl 433
law 32785
subst 32781 432 272 32784 32786
subst 32779 273 142 32780 32787
mp 434 32776 32788
intro 32789
mp 32631 3468 32790
intro 32791
gen 32792
mp 276 32775 32793
intro 32794
dne 32795
mp 437 32769 32796
intro 32797
intro 32798
gen 32799
gen 32800
gen 32801
gen 32802
mp 722 32762 32803
intro 32804
imp 683 89
all 32806
+ 678 17
= 679 32808
= 14545 4341
imp 32810 4471
spec 25238 17 25239
spec 32811 678 32812
+ 26319 142
= 32814 1
* 673 1
+ 32816 127
+ 26319 127
= 32817 32818
= 775 673
imp 32820 89
all 32821
imp 32822 89
= 672 899
imp 32824 89
all 32825
imp 32826 89
+ 1056 127
= 32828 281
+ 32816 142
= 32830 281
imp 32831 219
imp 32829 32832
imp 32827 32833
= 3377 1132
imp 32835 89
all 32836
imp 32837 89
+ 1254 142
= 32839 629
* 899 1
+ 32841 479
= 32842 629
imp 32843 219
imp 32840 32844
imp 32838 32845
all 32846
= 4563 2781
imp 32848 89
all 32849
imp 32850 89
+ 3378 479
= 32852 800
* 1132 1
+ 32854 17
= 32855 800
imp 32856 219
imp 32853 32857
imp 32851 32858
all 32859
all 32860
= 672 4663
imp 32862 89
all 32863
imp 32864 89
+ 3803 127
= 32866 833
* 2781 1
+ 32868 17
= 32869 833
imp 32870 219
imp 32867 32871
imp 32865 32872
all 32873
all 32874
all 32875
all 25169
spec 691 479 3468
spec 32877 142 32878
spec 32876 17 32879
spec 32861 127 32880
spec 32847 1 32881
spec 32834 5 32882
mp 32823 32883 3468
mp 683 32884 3468
mp 680 32885 3468
mp 123 24043 32886
= 3377 899
imp 32888 89
all 32889
imp 32890 89
= 32814 281
= 32817 281
imp 32893 394
imp 32892 32894
imp 32891 32895
= 4563 1132
imp 32897 89
all 32898
imp 32899 89
+ 1254 479
= 32901 629
+ 32841 142
= 32903 629
imp 32904 219
imp 32902 32905
imp 32900 32906
all 32907
= 4662 2781
imp 32909 89
all 32910
imp 32911 89
+ 3378 281
= 32913 800
imp 32914 32857
imp 32912 32915
all 32916
all 32917
spec 32876 127 32879
spec 32918 17 32919
spec 32908 5 32920
spec 32896 1 32921
mp 677 32922 3468
mp 680 32923 3468
mp 683 32924 3468
mp 219 32887 32925
subst 1589 5 1 32926 3664
subst 1170 1 5 32927 5006
refl 32808
law 32929
subst 32819 5 1 32928 32930
= 1 32828
refl 682
law 32933
subst 32932 682 479 3468 32934
subst 5684 682 32808 32931 32935
subst 32815 479 32808 32936 3468
mp 32809 32813 32937
mp 4226 3468 32938
intro 32939
gen 32940
mp 32807 3468 32941
intro 32942
dne 32943
mp 37 3468 32944
intro 32945
gen 32946
mp 700 3468 32947
intro 32948
dne 32949
intro 32950
mp 708 3468 3468
intro 32952
intro 32953
mp 710 3468 32954
intro 32955
dne 32956
mp 708 32951 32957
intro 32958
mp 417 3468 3468
intro 32960
intro 32961
mp 710 3468 32962
intro 32963
dne 32964
mp 417 32959 32965
intro 32966
mp 711 32967 3468
intro 32968
mp 701 3468 3468
intro 32970
intro 32971
mp 703 3468 32972
intro 32973
dne 32974
mp 701 32969 32975
intro 32976
intro 26080
intro 32978
mp 703 3468 32979
intro 32980
dne 32981
mp 696 32977 32982
intro 32983
mp 704 32984 3468
intro 32985
intro 32986
gen 32987
gen 32988
gen 32989
gen 32990
mp 717 32805 32991
intro 32992
s 32814
+ 32994 1
= 32995 32814
imp 32996 89
all 32997
imp 32998 89
spec 196 679 3468
+ 32828 1
= 33001 32814
imp 33002 89
all 33003
imp 33004 89
= 32995 32828
imp 33006 89
all 33007
imp 33008 89
+ 29503 479
s 33010
+ 33011 1
+ 26332 142
= 33012 33013
imp 33014 89
all 33015
imp 33016 89
+ 33013 1
= 33018 5
imp 33019 89
all 33020
imp 33021 89
= 33012 5
imp 33023 89
all 33024
imp 33025 89
imp 33022 33026
imp 33017 33027
* 1132 142
+ 33029 281
s 33030
+ 33031 1
= 33032 17
imp 33033 89
all 33034
imp 33035 89
= 33032 5
imp 33037 89
all 33038
imp 33039 89
imp 123 33040
imp 33036 33041
all 33042
s 679
spec 140 33044 3468
spec 33043 682 33045
spec 33028 679 33046
+ 26319 673
+ 33048 1
= 33049 32828
imp 33050 89
all 33051
imp 33052 89
= 32995 33048
imp 33054 89
all 33055
imp 33056 89
+ 29503 899
= 33012 33058
imp 33059 89
all 33060
imp 33061 89
+ 33058 1
= 33063 5
imp 33064 89
all 33065
imp 33066 89
imp 33067 33026
imp 33062 33068
+ 678 671
spec 33043 33070 33045
spec 33069 682 33071
+ 26319 671
+ 33073 1
= 33074 33048
imp 33075 89
all 33076
imp 33077 89
= 32995 33073
imp 33079 89
all 33080
imp 33081 89
+ 29503 673
= 33012 33083
imp 33084 89
all 33085
imp 33086 89
+ 33083 1
= 33088 5
imp 33089 89
all 33090
imp 33091 89
imp 33092 33026
imp 33087 33093
+ 678 413
spec 33043 33095 33045
spec 33094 33070 33096
= 33044 33095
= 32994 1
imp 33099 33026
spec 125 33044 3468
spec 33100 33095 33101
= 1 33073
addS 678 127
law 33104
refl 33095
law 33106
subst 33103 33095 33044 33105 33107
mp 33098 33102 33108
mp 33082 33097 33109
= 26320 26319
imp 33111 89
all 33112
imp 33113 89
+ 29503 1
= 33115 29503
imp 33116 89
all 33117
imp 33118 89
+ 29503 5
= 33088 33120
imp 33121 89
all 33122
imp 33123 89
imp 4302 33124
imp 33119 33125
+ 33029 1
= 33127 33029
imp 33128 89
all 33129
imp 33130 89
+ 33029 17
+ 33132 1
+ 33029 5
= 33133 33134
imp 33135 89
all 33136
imp 33137 89
imp 123 33138
imp 33131 33139
all 33140
+ 30983 1
= 33142 127
imp 33143 89
all 33144
imp 33145 89
+ 30983 17
+ 33147 1
= 33148 150
imp 33149 89
all 33150
imp 33151 89
imp 123 33152
imp 33146 33153
all 33154
all 33155
spec 159 678 3468
spec 33156 678 33157
spec 33141 413 33158
spec 33126 671 33159
spec 107 678 3468
mp 33114 33160 33161
mp 677 33162 3468
mp 33078 33110 33163
mp 33057 33072 33164
+ 1056 1
= 33166 32828
imp 33167 89
all 33168
imp 33169 89
= 33049 1056
imp 33171 89
all 33172
imp 33173 89
= 33063 26332
imp 33175 89
all 33176
imp 33177 89
= 26333 5
imp 33179 89
all 33180
imp 33181 89
imp 33182 33067
imp 33178 33183
+ 33029 1132
+ 33185 1
= 33186 17
imp 33187 89
all 33188
imp 33189 89
= 33186 5
imp 33191 89
all 33192
imp 33193 89
imp 123 33194
imp 33190 33195
all 33196
spec 140 33070 3468
spec 33197 681 33198
spec 33184 682 33199
* 673 183
+ 33201 1
= 33202 1056
imp 33203 89
all 33204
imp 33205 89
= 33049 33201
imp 33207 89
all 33208
imp 33209 89
* 899 413
= 33063 33211
imp 33212 89
all 33213
imp 33214 89
+ 33211 1
= 33216 5
imp 33217 89
all 33218
imp 33219 89
imp 33220 33067
imp 33215 33221
* 671 6
spec 33197 33223 33198
spec 33222 681 33224
= 33070 33223
= 33048 1
imp 33227 33067
spec 125 33070 3468
spec 33228 33223 33229
= 1 33201
mulS 671 5
law 33232
refl 33223
law 33234
subst 33231 33223 33070 33233 33235
mp 33226 33230 33236
mp 33210 33225 33237
= 33216 1254
imp 33239 89
all 33240
imp 33241 89
imp 3507 33242
imp 29502 33243
= 4662 1132
imp 33245 89
all 33246
imp 33247 89
= 30039 3378
imp 33249 89
all 33250
imp 33251 89
imp 123 33252
imp 33248 33253
all 33254
= 5584 127
imp 33256 89
all 33257
imp 33258 89
* 2781 17
+ 33260 1
= 33261 163
imp 33262 89
all 33263
imp 33264 89
imp 123 33265
imp 33259 33266
all 33267
all 33268
spec 172 671 3468
spec 33269 671 33270
spec 33255 6 33271
spec 33244 1 33272
mp 29498 33273 29541
mp 201 33274 3468
mp 33206 33238 33275
mp 33174 33200 33276
= 682 682
spec 33168 17 3468
mp 33278 33279 32934
intro 33280
mp 33170 33277 33281
mp 33053 33165 33282
mp 33009 33047 33283
= 682 679
= 32828 1
imp 33286 33022
spec 125 682 3468
spec 33287 679 33288
= 1 32814
refl 679
law 33291
subst 33290 679 479 3468 33292
subst 33286 479 679 33293 3468
mp 33285 33289 33294
mp 33005 33284 33295
mp 32999 33000 33296
intro 33297
mp 201 33298 22194
intro 33299
dne 33300
intro 33301
intro 33302
intro 33303
gen 33304
gen 33305
gen 33306
gen 33307
gen 33308
gen 33309
mp 692 32993 33310
intro 33311
mp 219 26841 21154
subst 1170 1 5 3468 5006
mp 119 28128 33314
mp 123 3468 33315
intro 33316
mp 1518 33313 33317
intro 33318
gen 33319
gen 33320
mp 670 33312 33321
intro 33322
+ 5 272
= 33324 142
spec 19232 272 3468
* 5 539
+ 17 33327
= 33328 1
spec 12840 272 12841
subst 33329 273 142 32780 33330
mp 33325 33326 33331
intro 33332
mp 19234 3468 33333
intro 33334
gen 33335
mp 276 32775 33336
intro 33337
dne 33338
intro 33339
gen 33340
gen 33341
gen 33342
gen 33343
mp 667 33323 33344
intro 33345
s 25193
* 33347 1
* 13442 17
s 33349
= 33348 33350
imp 33351 89
all 33352
imp 33353 89
imp 1635 33354
all 33355
imp 33356 89
all 33357
imp 219 483
imp 359 33359
all 33360
* 6 281
s 33362
* 33363 1
* 30508 17
s 33365
= 33364 33366
imp 33367 89
all 33368
imp 33369 89
imp 534 33370
all 33371
imp 33372 89
all 33373
imp 33374 89
imp 33361 33375
imp 474 33376
spec 553 17 3468
spec 33377 5 33378
mp 604 33379 3468
mp 611 33380 3468
+ 32086 127
= 5 33382
imp 33383 89
all 33384
imp 33385 89
imp 33386 89
imp 32638 33387
imp 33388 89
imp 809 31761
imp 793 33390
all 33391
all 33392
imp 33393 89
imp 33389 33394
imp 33395 89
imp 33396 89
all 33397
imp 33398 89
s 32777
* 538 479
+ 33401 17
* 33400 33402
+ 479 33403
= 33404 573
imp 33405 89
all 33406
imp 33407 89
imp 33408 89
imp 571 33409
imp 33410 89
* 32108 127
s 33412
* 32107 629
+ 33414 142
* 33413 33415
+ 629 33416
= 33417 631
imp 33418 89
all 33419
imp 33420 89
imp 33421 89
imp 628 33422
imp 33423 89
imp 638 33424
imp 622 33425
all 33426
all 33427
imp 33428 89
imp 33411 33429
imp 33430 89
s 432
* 266 142
+ 33433 5
* 33432 33434
+ 142 33435
spec 33397 33436 3468
= 25 538
imp 33438 89
all 33439
imp 33440 89
spec 26417 266 26418
= 143 538
imp 33443 89
all 33444
imp 33445 89
imp 24262 136
imp 25112 33447
spec 24204 127 24205
spec 33448 266 33449
mp 19152 33450 3468
+ 4317 1
= 33452 538
imp 33453 89
all 33454
imp 33455 89
= 143 4317
imp 33457 89
all 33458
imp 33459 89
= 14263 4397
imp 33461 89
all 33462
imp 33463 89
+ 4397 1
= 33465 5
imp 33466 89
all 33467
imp 33468 89
imp 33469 24262
imp 33464 33470
spec 28509 3573 28510
spec 33471 266 33472
= 127 3573
spec 25548 3573 25549
= 1 4317
refl 3573
law 33477
subst 33476 3573 127 5030 33478
mp 33474 33475 33479
mp 33460 33473 33480
= 33465 678
imp 33482 89
all 33483
imp 33484 89
imp 24262 33485
imp 22547 33486
= 246 673
imp 33488 89
all 33489
imp 33490 89
+ 3487 1
= 33492 1056
imp 33493 89
all 33494
imp 33495 89
imp 123 33496
imp 33491 33497
all 33498
= 33492 163
imp 33500 89
all 33501
imp 33502 89
imp 123 33503
imp 604 33504
all 33505
all 33506
spec 172 51 3468
spec 33507 183 33508
spec 33499 127 33509
spec 33487 127 33510
spec 350 17 3468
mp 22543 33511 33512
mp 24258 33513 28477
mp 33456 33481 33514
mp 33446 33451 33515
mp 33441 33442 33516
mp 571 3468 33517
* 1 33434
+ 33519 142
* 33520 267
+ 33521 5
= 33436 33522
spec 33406 33520 3468
s 581
* 33525 33402
+ 479 33526
* 1 33402
+ 33528 479
* 33529 539
+ 33530 17
= 33527 33531
s 32639
* 13441 281
+ 33534 5
* 33533 33535
+ 281 33536
* 1 33535
+ 33538 281
* 33539 13442
+ 33540 5
= 33537 33541
all 33542
s 32662
* 32107 17
+ 33545 5
* 33544 33546
+ 17 33547
* 1 33546
+ 33549 17
* 33550 32108
+ 33551 5
= 33548 33552
all 33553
all 33554
spec 566 266 3468
spec 33555 142 33556
spec 33543 5 33557
spec 33532 1 33558
mp 33523 33524 33559
intro 33560
mp 33408 33518 33561
intro 33562
mp 33411 3468 33563
= 32717 33416
imp 33565 89
all 33566
imp 33567 89
* 31309 1
= 33569 5
imp 33570 89
all 33571
imp 33572 89
+ 800 5
= 33574 31346
imp 33575 89
all 33576
imp 33577 89
imp 33578 89
imp 31345 33579
imp 33580 89
imp 33573 33581
imp 31353 33582
+ 33534 127
* 33350 33584
= 184 31355
imp 33586 89
all 33587
imp 33588 89
+ 31360 17
= 833 33590
imp 33591 89
all 33592
imp 33593 89
imp 33594 89
imp 33589 33595
imp 33596 89
* 31355 1
= 33598 5
imp 33599 89
all 33600
imp 33601 89
+ 833 5
= 33603 33590
imp 33604 89
all 33605
imp 33606 89
imp 33607 89
imp 33589 33608
imp 33609 89
imp 33602 33610
imp 33597 33611
all 33612
= 184 31864
imp 33614 89
all 33615
imp 33616 89
+ 31869 17
= 1186 33618
imp 33619 89
all 33620
imp 33621 89
imp 33622 89
imp 33617 33623
imp 33624 89
* 31864 1
= 33626 5
imp 33627 89
all 33628
imp 33629 89
+ 1186 5
= 33631 33618
imp 33632 89
all 33633
imp 33634 89
imp 33635 89
imp 33617 33636
imp 33637 89
imp 33630 33638
imp 33625 33639
all 33640
all 33641
= 2724 573
imp 33643 89
all 33644
imp 33645 89
imp 33646 89
imp 571 33647
imp 33648 89
+ 2724 5
= 33650 573
imp 33651 89
all 33652
imp 33653 89
imp 33654 89
imp 571 33655
imp 33656 89
imp 585 33657
imp 33649 33658
all 33659
all 33660
all 33661
spec 599 281 3468
spec 33662 479 33663
spec 33642 5 33664
spec 33613 1 33665
spec 33583 33585 33666
mp 638 33667 3468
= 32717 33413
imp 33669 89
all 33670
imp 33671 89
* 899 629
s 33673
* 33674 142
s 33675
= 33569 33676
imp 33677 89
all 33678
imp 33679 89
* 33676 5
= 33569 33681
imp 33682 89
all 33683
imp 33684 89
imp 33680 33685
= 33598 17
imp 33687 89
all 33688
imp 33689 89
= 33598 69
imp 33691 89
all 33692
imp 33693 89
imp 33690 33694
all 33695
spec 379 33347 3468
spec 33696 33350 33697
spec 33686 33584 33698
* 6 629
s 33700
* 33701 1
= 33702 33676
imp 33703 89
all 33704
imp 33705 89
imp 15508 33706
spec 33707 5 3468
mp 622 33708 3468
mp 33672 33699 33709
mp 33568 33668 33710
intro 33711
intro 33712
gen 33713
gen 33714
mp 33428 33564 33715
intro 33716
mp 33431 33437 33717
intro 33718
mp 33399 3468 33719
intro 33720
gen 33721
mp 33358 33381 33722
intro 33723
dne 33724
intro 33725
intro 33726
intro 33727
gen 33728
gen 33729
gen 33730
gen 33731
mp 662 33346 33732
intro 33733
mp 571 3468 3468
intro 33735
intro 33736
mp 579 3468 33737
intro 33738
dne 33739
mp 571 3468 33740
mp 577 3468 3468
intro 33742
intro 33743
mp 579 3468 33744
intro 33745
dne 33746
= 24285 33382
imp 33748 89
all 33749
imp 33750 89
= 32639 17
imp 33752 89
all 33753
+ 32113 142
= 14041 33755
imp 33756 89
all 33757
imp 33758 89
* 8 13442
+ 33760 127
= 24285 33761
spec 33757 8 3468
* 18 32108
+ 33764 142
= 4341 33765
* 5 13442
+ 33767 127
subst 11157 281 33768 3468 11291
* 17 32108
+ 33770 142
+ 33771 1
= 33772 33765
* 32108 5
= 1 33774
refl 32639
law 33776
subst 33775 32639 17 3468 33777
subst 1663 17 32639 33778 4236
+ 33771 33774
= 33780 1
* 1 6570
* 5 6570
+ 24608 127
+ 33783 33784
+ 5 33785
+ 5531 33786
+ 33782 33787
+ 1 33788
= 1 33765
= 33765 1
+ 33783 24608
+ 5 33792
+ 5531 33793
+ 33782 33794
+ 1 33795
+ 33796 127
* 5 8324
* 17 8324
+ 33799 19946
+ 17 33800
+ 20065 33801
+ 33798 33802
+ 5 33803
+ 33804 142
= 33805 1
+ 33795 127
+ 1 33807
+ 33803 142
+ 5 33809
= 33810 8
= 33809 1
+ 33794 127
+ 33782 33813
+ 33802 142
+ 33798 33815
+ 33798 1
= 33816 33817
= 33815 1
+ 33793 127
+ 5531 33820
+ 33801 142
+ 20065 33822
= 33823 24567
= 33822 1
+ 33792 127
+ 5 33826
+ 33800 142
+ 17 33828
= 33829 25
+ 33800 1
+ 33799 24613
= 33831 33832
* 127 6907
+ 33834 5
+ 33835 1
+ 33834 8
= 33836 33837
all 33838
spec 23 33783 3468
spec 33839 24608 33840
spec 33833 127 33841
refl 33827
law 33843
subst 33830 33826 33785 33842 33844
+ 33801 1
+ 17 33831
= 33846 33847
spec 22091 33792 22092
spec 33848 127 33849
subst 33825 33827 33786 33845 33850
refl 33821
law 33852
subst 33824 33820 33786 33851 33853
+ 33802 1
+ 20065 33846
= 33855 33856
+ 20067 5
+ 33858 1
+ 20067 8
= 33859 33860
all 33861
spec 23 5531 3468
spec 33862 33793 33863
spec 33857 127 33864
subst 33819 33821 33787 33854 33865
refl 33814
law 33867
subst 33818 33813 33787 33866 33868
+ 33803 1
+ 33798 33855
= 33870 33871
* 17 6907
+ 33873 5
+ 33874 1
+ 33873 8
= 33875 33876
all 33877
spec 23 33782 3468
spec 33878 33794 33879
spec 33872 127 33880
subst 33812 33814 33788 33869 33881
refl 33808
law 33883
subst 33811 33807 33788 33882 33884
+ 33804 1
+ 5 33870
= 33886 33887
spec 22 33795 14588
spec 33888 127 33889
subst 33806 33808 33789 33885 33890
= 33765 14545
= 33764 1
+ 6570 479
+ 51 33894
* 13 33895
+ 8324 281
+ 51 33897
* 13019 33898
= 33899 1
+ 33782 5531
+ 1 33901
+ 33902 33793
+ 33798 20065
+ 5 33904
+ 33905 33801
= 33906 1
+ 33901 33793
+ 1 33908
+ 33904 33801
+ 5 33910
= 33911 8
+ 33904 1
+ 33798 24567
= 33913 33914
spec 33878 5531 33879
spec 33915 33793 33916
refl 33909
law 33918
subst 33912 33908 33795 33917 33919
+ 33905 1
+ 5 33913
= 33921 33922
spec 22 33901 14588
spec 33923 33793 33924
subst 33907 33909 33796 33920 33925
* 1 33895
* 5 33895
+ 33927 33928
* 5 33898
* 17 33898
+ 33930 33931
= 33932 1
+ 33902 33928
+ 33905 33931
= 33935 33921
= 33931 1
* 5 33894
+ 9726 33938
* 17 33897
+ 18530 33940
= 33941 1
+ 5 33938
+ 17 33940
= 33944 25
+ 8324 1
* 17 33946
+ 33799 70
= 33947 33948
spec 21345 6570 21346
spec 33949 479 33950
refl 33943
law 33952
subst 33945 33938 33792 33951 33953
+ 1 33940
= 33941 33955
refl 33939
law 33957
subst 33956 9726 5 9727 33958
subst 33942 33943 33793 33954 33959
spec 21341 33894 21347
subst 33937 33939 33793 33960 33961
refl 33934
law 33963
subst 33936 33928 33793 33962 33964
+ 1 33931
= 33932 33966
= 33930 1
* 1 33894
+ 52 33969
* 5 33897
+ 9726 33971
= 33972 1
+ 1 33969
+ 5 33971
= 33975 8
* 5 33946
+ 33798 59
= 33977 33978
spec 73 6570 15252
spec 33979 479 33980
refl 33974
law 33982
subst 33976 33969 33901 33981 33983
+ 1 33971
= 33972 33985
refl 33970
law 33987
subst 33986 52 1 9779 33988
subst 33973 33974 33902 33984 33989
spec 15251 33894 15253
subst 33968 33970 33902 33990 33991
refl 33929
law 33993
subst 33967 33927 33902 33992 33994
subst 33933 33934 33903 33965 33995
* 13019 1
+ 59 70
= 33997 33998
spec 80 1 3468
spec 79 5 34000
spec 33999 33895 34001
subst 33900 33929 33903 33996 34002
subst 33900 33903 33796 33926 34003
* 13 13442
* 13019 32108
= 34006 33997
= 32108 1
+ 33894 51
+ 33897 51
= 34010 1
+ 51 479
+ 6570 34012
+ 8324 246
+ 51 33946
= 34014 34015
+ 6907 8
+ 6907 1
+ 5 34018
= 34017 34019
all 34020
spec 34 6570 3468
spec 34021 51 34022
spec 34016 479 34023
+ 6570 14307
+ 281 51
+ 8324 34026
= 34027 33946
spec 23779 51 23780
refl 34025
law 34030
subst 34028 14307 34012 34029 34031
+ 33897 1
+ 8324 14275
= 34033 34034
+ 6907 5
+ 34036 1
= 34037 34017
all 34038
spec 23 6570 3468
spec 34039 479 34040
spec 34035 51 34041
subst 34011 34025 34013 34032 34042
subst 34011 34013 33895 34024 34043
s 33894
= 1 34010
+ 33894 0
s 34047
+ 33897 0
s 34049
= 34050 208
add0 33894
law 34052
refl 34048
law 34054
subst 34051 34047 33894 34053 34055
addS 33894 0
law 34057
subst 34011 34048 34045 34056 34058
refl 34009
law 34060
subst 34046 34009 34045 34059 34061
= 32108 208
= 32107 1
* 14293 479
* 34012 281
= 34066 1
+ 479 6570
spec 23779 6570 23780
+ 4397 6570
* 51 281
+ 34071 8324
+ 1 8324
= 34072 34073
spec 56 479 3468
refl 34070
law 34076
subst 34074 4397 479 34075 34077
* 34012 1
+ 55 1862
= 34079 34080
spec 5047 142 5048
spec 34081 479 34082
subst 34067 34070 34068 34078 34083
subst 34067 34068 33894 34069 34084
= 32107 8400
= 673 1
= 1 14307
= 14307 1
= 13797 208
add0 142
law 34091
refl 29984
law 34093
subst 34090 24437 142 34092 34094
addS 142 0
law 34096
subst 34089 29984 671 34095 34097
refl 14305
law 34099
subst 34088 14305 671 34098 34100
subst 34087 14305 14293 14310 34101
refl 13441
law 34103
subst 34086 671 14293 34102 34104
subst 34064 34065 33894 34085 34105
refl 13442
law 34107
subst 34063 13441 33894 34106 34108
subst 34008 34045 34009 34062 34109
subst 34008 34009 33895 34044 34110
refl 34005
law 34112
subst 34007 13442 33895 34111 34113
= 33764 32113
refl 33760
law 34116
subst 34115 8 13 15338 34117
subst 33893 34005 33896 34114 34118
subst 33893 33896 33796 34004 34119
refl 33761
law 34121
subst 33892 33760 33796 34120 34122
subst 33791 33797 33789 33891 34123
subst 33790 33761 33789 34124 34122
+ 33786 33902
+ 19946 142
+ 33799 34127
+ 17 34128
+ 34129 33905
= 34130 1
+ 5531 33785
+ 33782 34132
+ 1 34133
+ 5 34134
+ 20065 34128
+ 33798 34136
+ 5 34137
+ 17 34138
= 34139 1
+ 5 34133
+ 1 34141
+ 17 34137
+ 5 34143
= 34144 8
= 34143 1
+ 5 34132
+ 33782 34147
+ 17 34136
+ 33798 34149
= 34150 33817
+ 17 24567
+ 20065 25
= 34152 34153
spec 15218 5531 15219
spec 34154 33785 34155
refl 34148
law 34157
subst 34151 34147 33787 34156 34158
+ 17 33817
+ 33798 25
= 34160 34161
spec 15218 33782 15219
spec 34162 34132 34163
subst 34146 34148 33788 34159 34164
refl 34142
law 34166
subst 34145 34141 33788 34165 34167
spec 32 34133 15220
subst 34140 34142 33789 34168 34169
+ 33785 33902
+ 5 34171
+ 34128 33905
+ 17 34173
= 34174 25
= 34173 1
+ 5531 33784
+ 33782 34177
+ 1 34178
+ 33783 34179
+ 20065 34127
+ 33798 34181
+ 5 34182
+ 33799 34183
= 34184 1
+ 33783 34178
+ 1 34186
+ 33799 34182
+ 5 34188
= 34189 8
= 34188 1
+ 33783 34177
+ 33782 34192
+ 33799 34181
+ 33798 34194
= 34195 33817
+ 33799 24567
+ 33799 1
+ 20065 34198
= 34197 34199
+ 33834 1
+ 5 34201
= 33837 34202
all 34203
spec 34 33783 3468
spec 34204 5531 34205
spec 34200 33784 34206
refl 34193
law 34208
subst 34196 34192 34132 34207 34209
+ 33799 33817
+ 33798 34198
= 34211 34212
spec 34204 33782 34205
spec 34213 34177 34214
subst 34191 34193 34133 34210 34215
refl 34187
law 34217
subst 34190 34186 34133 34216 34218
+ 33799 8
+ 5 34198
= 34220 34221
spec 34204 1 34205
spec 34222 34178 34223
subst 34185 34187 34134 34219 34224
+ 33784 33902
+ 33783 34226
+ 34127 33905
+ 33799 34228
= 34229 34198
= 34228 1
+ 33782 24565
+ 1 34232
+ 24608 34233
+ 20065 142
+ 33798 34235
+ 5 34236
+ 19946 34237
= 34238 1
+ 24608 34232
+ 1 34240
+ 19946 34236
+ 5 34242
= 34243 8
= 34242 1
+ 24608 24565
+ 33782 34246
+ 19946 34235
+ 33798 34248
= 34249 33817
+ 19946 24567
+ 20065 24613
= 34251 34252
+ 4091 8
+ 4091 1
+ 5 34255
= 34254 34256
all 34257
spec 34 24608 3468
spec 34258 5531 34259
spec 34253 127 34260
refl 34247
law 34262
subst 34250 34246 34177 34261 34263
+ 19946 33817
+ 33798 24613
= 34265 34266
spec 34258 33782 34259
spec 34267 24565 34268
subst 34245 34247 34178 34264 34269
refl 34241
law 34271
subst 34244 34240 34178 34270 34272
+ 19946 8
+ 5 24613
= 34274 34275
spec 34258 1 34259
spec 34276 34232 34277
subst 34239 34241 34179 34273 34278
+ 127 33902
+ 24608 34280
+ 142 33905
+ 19946 34282
= 34283 24613
= 34282 1
+ 127 33901
+ 1 34286
+ 142 33904
+ 5 34288
= 34289 8
= 34288 1
+ 33782 24573
+ 33798 24575
= 34293 33817
refl 34292
law 34295
subst 34294 24573 24565 24578 34296
+ 142 33817
+ 33798 143
= 34298 34299
spec 14558 33782 14559
spec 34300 5531 34301
subst 34291 34292 34232 34297 34302
refl 34287
law 34304
subst 34290 34286 34232 34303 34305
spec 14558 1 14559
spec 14300 33901 34307
subst 34285 34287 34233 34306 34308
refl 34281
law 34310
subst 34284 34280 34233 34309 34311
+ 34127 1
+ 19946 143
= 34313 34314
+ 4091 5
+ 34316 1
= 34317 34254
all 34318
spec 23 24608 3468
spec 34319 127 34320
spec 34315 33902 34321
subst 34231 34281 34234 34312 34322
subst 34231 34234 34179 34279 34323
refl 34227
law 34325
subst 34230 34226 34179 34324 34326
+ 34128 1
+ 33799 34313
= 34328 34329
spec 33839 33784 33840
spec 34330 33902 34331
subst 34176 34227 34180 34327 34332
subst 34176 34180 34134 34225 34333
refl 34172
law 34335
subst 34175 34171 34134 34334 34336
+ 34129 1
+ 17 34328
= 34338 34339
spec 22091 33785 22092
spec 34340 33902 34341
subst 34131 34172 34135 34337 34342
subst 34131 34135 33789 34170 34343
+ 33786 32639
+ 34129 33774
= 34346 34338
= 33774 1
* 33895 1
* 33898 5
= 34350 1
* 33894 1
+ 55 34352
* 33897 5
+ 247 34354
= 34355 1
+ 1 34352
+ 5 34354
= 34358 8
= 34354 1
+ 11964 1862
* 8324 5
+ 34362 2016
= 34363 1
+ 33782 1862
+ 33798 2016
= 34366 33817
refl 34365
law 34368
subst 34367 1862 5531 12000 34369
= 34363 25686
= 34362 1
* 142 5531
* 479 20065
= 34374 1
* 4167 479
* 24608 1
* 5 1862
= 34377 34378
spec 85 142 6089
spec 34379 479 34380
* 1779 479
* 1859 281
= 34383 8400
refl 34382
law 34385
subst 34384 1779 4167 10795 34386
= 1 34383
spec 11314 1 11315
spec 11930 479 34389
subst 34388 34382 34373 34390 34386
subst 34375 34382 34376 34387 34391
subst 34375 34376 33782 34381 34392
* 479 2016
= 34394 1862
refl 11965
law 34396
subst 34395 1862 5531 12000 34397
spec 11351 1 11352
subst 34372 11965 34373 34398 34399
subst 34372 34373 33782 34393 34400
refl 34361
law 34402
subst 34371 11964 33782 34401 34403
subst 34364 34365 33901 34370 34404
* 33897 1
+ 11349 2018
= 34406 34407
* 34036 1
+ 8373 59
= 34409 34410
all 34411
spec 80 6570 3468
spec 34412 479 34413
spec 34408 1 34414
subst 34360 34361 33901 34405 34415
refl 34357
law 34417
subst 34359 34352 33901 34416 34418
+ 1 34354
= 34355 34420
refl 34353
law 34422
subst 34421 55 1 3545 34423
subst 34356 34357 33902 34419 34424
* 33898 1
+ 55 34406
= 34426 34427
spec 5047 33894 5048
spec 34428 1 34429
subst 34351 34353 33902 34425 34430
= 33774 64
subst 34432 13442 33895 34111 33777
subst 34348 34349 33902 34431 34433
refl 34345
law 34435
subst 34347 32639 33902 34434 34436
+ 1 33774
= 33780 34438
= 33771 1
= 33771 14545
= 33770 1
= 33770 70
refl 33767
law 34444
subst 34443 13442 33895 34111 34445
subst 34442 33928 33793 33962 34446
refl 33768
law 34448
subst 34441 33767 33793 34447 34449
subst 34440 33820 33786 33851 34450
+ 33768 32639
refl 34452
law 34453
subst 34439 33768 33786 34451 34454
subst 33781 34345 34126 34437 34455
subst 33781 34126 33789 34344 34456
subst 33781 33789 33761 34125 34457
subst 33773 32639 17 33779 34458
subst 33766 33768 281 33769 34459
mp 33762 33763 34460
intro 34461
mp 33759 3468 34462
intro 34463
gen 34464
mp 33754 3468 34465
intro 34466
dne 34467
mp 33751 3468 34468
intro 34469
gen 34470
mp 576 33747 34471
intro 34472
dne 34473
mp 590 33741 34474
intro 34475
intro 34476
intro 34477
gen 34478
gen 34479
gen 34480
gen 34481
gen 34482
mp 600 33734 34483
intro 34484
* 776 1806
+ 127 34486
= 34487 1
* 1 4376
* 17 26480
* 1 34490
+ 17 2480
+ 5 34492
+ 34491 34493
+ 19048 34494
+ 34489 34495
+ 64 34496
* 5 1806
+ 34498 127
* 34499 671
+ 34500 17
= 1 34501
= 34501 1
+ 34491 34492
+ 19048 34504
+ 34489 34505
+ 64 34506
+ 34507 5
* 5 2475
* 127 26524
* 5 34510
+ 127 3039
+ 34511 34512
+ 18966 34513
+ 34509 34514
+ 6095 34515
+ 34516 17
= 34517 1
+ 34506 5
+ 64 34519
+ 34515 17
+ 6095 34521
= 34522 6096
= 34521 1
+ 34505 5
+ 34489 34525
+ 34514 17
+ 34509 34527
+ 34509 1
= 34528 34529
= 34527 1
+ 34504 5
+ 19048 34532
+ 34513 17
+ 18966 34534
+ 18966 1
= 34535 34536
= 34534 1
+ 34492 5
+ 34491 34539
+ 34512 17
+ 34511 34541
+ 34511 1
= 34542 34543
= 34541 1
+ 5 2480
+ 17 34546
+ 127 25
+ 17 128
= 34548 34549
spec 14301 5 14302
spec 34550 2480 34551
+ 17 15353
+ 3039 17
+ 127 34554
= 34555 128
+ 3039 1
+ 1 3039
= 34557 34558
spec 15 2480 3468
spec 34559 5 34560
refl 34553
law 34562
subst 34556 15353 34546 34561 34563
+ 34512 1
+ 127 34557
= 34565 34566
spec 14320 2480 14321
spec 34567 5 34568
subst 34545 34553 34547 34564 34569
subst 34545 34547 34493 34552 34570
refl 34540
law 34572
subst 34544 34539 34493 34571 34573
+ 34513 1
+ 34511 34565
= 34575 34576
* 142 26615
* 17 34578
+ 34579 5
+ 34580 1
+ 34579 8
= 34581 34582
all 34583
spec 23 34491 3468
spec 34584 34492 34585
spec 34577 5 34586
subst 34538 34540 34494 34574 34587
refl 34533
law 34589
subst 34537 34532 34494 34588 34590
+ 34514 1
+ 18966 34575
= 34592 34593
* 17 6570
+ 34595 5
+ 34596 1
+ 34595 8
= 34597 34598
all 34599
spec 23 19048 3468
spec 34600 34504 34601
spec 34594 5 34602
subst 34531 34533 34495 34591 34603
refl 34526
law 34605
subst 34530 34525 34495 34604 34606
+ 34515 1
+ 34509 34592
= 34608 34609
* 17 3042
+ 34611 5
+ 34612 1
+ 34611 8
= 34613 34614
all 34615
spec 23 34489 3468
spec 34616 34505 34617
spec 34610 5 34618
subst 34524 34526 34496 34607 34619
refl 34520
law 34621
subst 34523 34519 34496 34620 34622
+ 34516 1
+ 6095 34608
= 34624 34625
spec 15356 34506 15357
spec 34626 5 34627
subst 34518 34520 34497 34623 34628
= 34501 42
= 34500 1
+ 19048 17
+ 64 34632
* 34633 14257
+ 18966 127
+ 6095 34635
* 34636 14293
= 34637 1
+ 64 34489
+ 34639 34505
+ 6095 34509
+ 34641 1
+ 6095 34529
= 34642 34643
spec 15356 34489 15357
spec 34644 34505 34645
* 64 14257
* 34632 14257
+ 34647 34648
* 6095 14293
* 34635 14293
+ 34650 34651
= 34652 1
+ 34639 34648
+ 34641 34651
= 34655 34642
= 34651 1
+ 19048 34491
+ 34658 34492
+ 18966 34511
+ 34660 1
+ 18966 34543
= 34661 34662
spec 34600 34491 34601
spec 34663 34492 34664
* 19048 14257
* 17 14257
+ 34666 34667
* 18966 14293
* 127 14293
+ 34669 34670
= 34671 1
+ 34658 34667
+ 34660 34670
= 34674 34661
= 34670 1
+ 18530 2480
+ 5077 3039
= 34678 34558
refl 34677
law 34680
subst 34679 18530 17 18531 34681
* 127 246
+ 5077 368
= 34683 34684
= 14787 14792
all 34686
spec 74 17 3468
spec 34687 51 34688
spec 34685 127 34689
subst 34676 34677 34492 34682 34690
refl 34673
law 34692
subst 34675 34667 34492 34691 34693
+ 1 34670
= 34671 34695
= 34669 1
* 19048 51
* 19048 127
+ 34698 34699
* 18966 51
* 18966 142
+ 34701 34702
= 34703 1
+ 19048 34699
+ 18966 34702
= 34706 34536
= 34702 1
* 2480 127
* 1 34709
* 3039 142
* 5 34711
= 34712 59
spec 19111 127 19112
refl 34710
law 34715
subst 34713 34709 34490 34714 34716
* 18966 1
* 5 19109
= 34718 34719
spec 85 2480 6089
spec 34720 127 34721
subst 34708 34710 34491 34717 34722
refl 34705
law 34724
subst 34707 34699 34491 34723 34725
+ 1 34702
= 34703 34727
spec 53 19048 3468
refl 34700
law 34730
subst 34728 34698 19048 34729 34731
subst 34704 34705 34658 34726 34732
* 18966 246
+ 34701 34718
= 34734 34735
* 34595 8
* 34595 5
* 34595 1
+ 34738 34739
= 34737 34740
all 34741
spec 74 19048 3468
spec 34742 51 34743
spec 34736 127 34744
subst 34697 34700 34658 34733 34745
refl 34668
law 34747
subst 34696 34666 34658 34746 34748
subst 34672 34673 34659 34694 34749
* 34635 1
+ 34718 368
= 34751 34752
* 34596 1
+ 34739 59
= 34754 34755
all 34756
spec 80 19048 3468
spec 34757 17 34758
spec 34753 14257 34759
subst 34657 34668 34659 34750 34760
subst 34657 34659 34505 34665 34761
refl 34654
law 34763
subst 34656 34648 34505 34762 34764
+ 1 34651
= 34652 34766
= 34650 1
* 64 51
* 64 127
+ 34769 34770
* 6095 51
* 6095 142
+ 34772 34773
= 34774 1
+ 64 34770
+ 6095 34773
= 34777 6096
* 6095 1
* 5 70
= 34779 34780
spec 85 5 6089
spec 34781 127 34782
refl 34776
law 34784
subst 34778 34770 34489 34783 34785
+ 1 34773
= 34774 34787
spec 53 64 3468
refl 34771
law 34790
subst 34788 34769 64 34789 34791
subst 34775 34776 34639 34786 34792
* 6095 246
+ 34772 34779
= 34794 34795
* 2480 8
* 2480 5
+ 34798 19085
= 34797 34799
all 34800
spec 74 64 3468
spec 34801 51 34802
spec 34796 127 34803
subst 34768 34771 34639 34793 34804
refl 34649
law 34806
subst 34767 34647 34639 34805 34807
subst 34653 34654 34640 34765 34808
* 34636 1
+ 34779 34751
= 34810 34811
* 15353 1
+ 19085 59
= 34813 34814
all 34815
spec 80 64 3468
spec 34816 34632 34817
spec 34812 14257 34818
subst 34638 34649 34640 34809 34819
subst 34638 34640 34507 34646 34820
* 34633 413
* 34636 671
= 34823 34810
refl 34822
law 34825
subst 34824 413 14257 29995 34826
* 1 671
= 34500 34828
= 34499 1
+ 64 19048
+ 34831 17
+ 6095 18966
+ 34833 1
+ 6095 34536
= 34834 34835
spec 15356 19048 15357
spec 34836 17 34837
= 34499 4341
= 34498 1
* 1 34546
* 5 25
+ 6095 59
= 34842 34843
spec 73 5 15252
spec 34844 2480 34845
= 34498 59
= 1806 1
= 1806 42
refl 556
law 34850
subst 34849 463 2480 19057 34851
subst 34848 15353 34546 34561 34852
refl 559
law 34854
subst 34847 556 34546 34853 34855
subst 34840 34841 34831 34846 34856
refl 560
law 34858
subst 34839 559 34831 34857 34859
subst 34830 34832 34633 34838 34860
refl 561
law 34862
subst 34829 560 34633 34861 34863
subst 34631 34822 34634 34827 34864
subst 34631 34634 34507 34821 34865
refl 562
law 34867
subst 34630 561 34507 34866 34868
subst 34503 34508 34497 34629 34869
subst 34502 562 34497 34870 34868
+ 34491 34546
+ 19048 34872
+ 34489 34873
+ 64 34874
+ 17 34875
+ 17 3039
+ 34511 34877
+ 18966 34878
+ 34509 34879
+ 6095 34880
+ 127 34881
= 34882 1
+ 17 34874
+ 64 34884
+ 127 34880
+ 6095 34886
= 34887 6096
= 34886 1
+ 17 34873
+ 34489 34890
+ 127 34879
+ 34509 34892
= 34893 34529
= 34892 1
+ 17 34872
+ 19048 34896
+ 127 34878
+ 18966 34898
= 34899 34536
= 34898 1
+ 34491 34547
+ 127 34877
+ 34511 34903
= 34904 34543
refl 34902
law 34906
subst 34905 34547 34493 34552 34907
+ 127 34543
+ 34511 128
= 34909 34910
spec 14301 34491 14302
spec 34911 34546 34912
subst 34901 34902 34494 34908 34913
refl 34897
law 34915
subst 34900 34896 34494 34914 34916
+ 127 34536
+ 18966 128
= 34918 34919
spec 14301 19048 14302
spec 34920 34872 34921
subst 34895 34897 34495 34917 34922
refl 34891
law 34924
subst 34894 34890 34495 34923 34925
+ 127 34529
+ 34509 128
= 34927 34928
spec 14301 34489 14302
spec 34929 34873 34930
subst 34889 34891 34496 34926 34931
refl 34885
law 34933
subst 34888 34884 34496 34932 34934
+ 127 6096
+ 6095 128
= 34936 34937
spec 14301 64 14302
spec 34938 34874 34939
subst 34883 34885 34497 34935 34940
= 34487 128
= 34486 1
+ 1 4162
+ 51 34944
* 34945 34546
+ 5 4165
+ 51 34947
* 34948 34877
= 34949 1
+ 34489 34658
+ 64 34951
+ 34546 34952
+ 34509 34660
+ 6095 34954
+ 34877 34955
= 34956 1
+ 34491 2480
+ 19048 34958
+ 34489 34959
+ 64 34960
+ 5 34961
+ 34511 3039
+ 18966 34963
+ 34509 34964
+ 6095 34965
+ 17 34966
= 34967 1
+ 5 34960
+ 64 34969
+ 17 34965
+ 6095 34971
= 34972 6096
= 34971 1
+ 5 34959
+ 34489 34975
+ 17 34964
+ 34509 34977
= 34978 34529
= 34977 1
+ 5 34958
+ 19048 34981
+ 17 34963
+ 18966 34983
= 34984 34536
+ 17 34543
+ 34511 25
= 34986 34987
spec 15218 34491 15219
spec 34988 2480 34989
refl 34982
law 34991
subst 34985 34981 34872 34990 34992
+ 17 34536
+ 18966 25
= 34994 34995
spec 15218 19048 15219
spec 34996 34958 34997
subst 34980 34982 34873 34993 34998
refl 34976
law 35000
subst 34979 34975 34873 34999 35001
+ 17 34529
+ 34509 25
= 35003 35004
spec 15218 34489 15219
spec 35005 34959 35006
subst 34974 34976 34874 35002 35007
refl 34970
law 35009
subst 34973 34969 34874 35008 35010
+ 17 6096
= 35012 15351
spec 15218 64 15219
spec 35013 34960 35014
subst 34968 34970 34875 35011 35015
+ 2480 34952
+ 5 35017
+ 3039 34955
+ 17 35019
= 35020 25
= 35019 1
+ 2480 34951
+ 64 35023
+ 3039 34954
+ 6095 35025
= 35026 6096
= 35025 1
+ 2480 34658
+ 34489 35029
+ 3039 34660
+ 34509 35031
= 35032 34529
= 35031 1
+ 2480 34491
+ 19048 35035
+ 3039 34511
+ 18966 35037
= 35038 34536
spec 34559 34491 34560
refl 35036
law 35041
subst 35039 35035 34958 35040 35042
+ 3039 34536
+ 18966 34557
= 35044 35045
+ 6570 8
+ 6570 1
+ 5 35048
= 35047 35049
all 35050
spec 34 2480 3468
spec 35051 19048 35052
spec 35046 34491 35053
subst 35034 35036 34959 35043 35054
refl 35030
law 35056
subst 35033 35029 34959 35055 35057
+ 3039 34529
+ 34509 34557
= 35059 35060
spec 35051 34489 35052
spec 35061 34658 35062
subst 35028 35030 34960 35058 35063
refl 35024
law 35065
subst 35027 35023 34960 35064 35066
+ 3039 6096
+ 6095 34557
= 35068 35069
spec 35051 64 35052
spec 35070 34951 35071
subst 35022 35024 34961 35067 35072
refl 35018
law 35074
subst 35021 35017 34961 35073 35075
+ 34877 1
+ 17 34557
= 35077 35078
spec 22091 2480 22092
spec 35079 34952 35080
subst 34957 35018 34962 35076 35081
subst 34957 34962 34875 35016 35082
* 51 34546
* 34944 34546
+ 35084 35085
* 51 34877
* 34947 34877
+ 35087 35088
= 35089 1
+ 34546 35085
+ 34877 35088
= 35092 35077
= 35088 1
+ 34489 34491
+ 34831 35095
+ 34509 34511
+ 34833 35097
= 35098 1
+ 19048 35095
+ 64 35100
+ 18966 35097
+ 6095 35102
= 35103 6096
+ 18966 34529
+ 34509 34536
= 35105 35106
+ 34595 1
+ 5 35108
= 34598 35109
all 35110
spec 34 19048 3468
spec 35111 34489 35112
spec 35107 34491 35113
refl 35101
law 35115
subst 35104 35100 34951 35114 35116
spec 34836 35095 34837
subst 35099 35101 34952 35117 35118
* 4162 34546
+ 34841 35120
* 5 34877
* 4165 34877
+ 35122 35123
= 35124 1
+ 34831 35120
+ 34833 35123
= 35127 34834
= 35123 1
* 4162 5
* 4162 2480
+ 35130 35131
* 4165 17
* 4165 3039
+ 35133 35134
= 35135 1
+ 34489 35131
+ 34509 35134
= 35138 34529
= 35134 1
* 127 2480
* 1 35141
* 142 3039
* 5 35143
= 35144 59
= 35143 1
* 463 127
* 1805 142
= 35148 4167
refl 35147
law 35150
subst 35149 463 2480 19057 35151
= 1 35148
* 142 368
= 19035 35154
spec 11931 17 11932
spec 35155 127 35156
subst 35153 35147 35141 35157 35151
subst 35146 35147 34709 35152 35158
subst 35146 34709 34490 34714 35159
refl 35142
law 35161
subst 35145 35141 34490 35160 35162
spec 19064 2480 19065
subst 35140 35142 34491 35163 35164
refl 35137
law 35166
subst 35139 35131 34491 35165 35167
+ 1 35134
= 35135 35169
= 35133 1
* 1 163
* 5 161
= 35173 59
refl 35172
law 35175
subst 35174 163 4376 16279 35176
spec 19064 5 19065
subst 35171 35172 34489 35177 35178
refl 35132
law 35180
subst 35170 35130 34489 35179 35181
subst 35136 35137 35095 35168 35182
* 4165 25
+ 35133 19062
= 35184 35185
* 2470 8
* 2470 5
* 2470 1
+ 35188 35189
= 35187 35190
all 35191
spec 74 4162 3468
spec 35192 5 35193
spec 35186 2480 35194
subst 35129 35132 35095 35183 35195
refl 35126
law 35197
subst 35128 35120 35095 35196 35198
+ 1 35123
= 35124 35200
refl 35121
law 35202
subst 35201 34841 34831 34846 35203
subst 35125 35126 35096 35199 35204
* 34947 1
+ 59 19062
= 35206 35207
spec 79 4162 34000
spec 35208 34546 35209
subst 35094 35121 35096 35205 35210
subst 35094 35096 34952 35119 35211
refl 35091
law 35213
subst 35093 35085 34952 35212 35214
+ 1 35088
= 35089 35216
= 35087 1
* 51 2480
+ 247 35219
* 51 3039
+ 3487 35221
= 35222 1
+ 5 35219
+ 17 35221
= 35225 25
spec 56 2480 3468
refl 35224
law 35228
subst 35226 35219 2480 35227 35229
+ 1 35221
= 35222 35231
refl 35220
law 35233
subst 35232 247 5 8603 35234
subst 35223 35224 34546 35230 35235
* 51 25
+ 3487 55
= 35237 35238
spec 9093 5 9094
spec 35239 2480 35240
subst 35218 35220 34546 35236 35241
refl 35086
law 35243
subst 35217 35084 34546 35242 35244
subst 35090 35091 34953 35215 35245
* 34948 1
+ 55 35206
= 35247 35248
spec 5047 34944 5048
spec 35249 34546 35250
subst 34950 35086 34953 35246 35251
subst 34950 34953 34875 35083 35252
* 34945 556
* 34948 1806
= 35255 35247
refl 35254
law 35257
subst 35256 556 34546 34853 35258
* 1 1806
= 34486 35260
= 776 1
+ 34944 51
+ 34947 51
= 35264 1
+ 51 4162
+ 1 35266
spec 14575 4162 14577
+ 4162 51
+ 1 35269
+ 4165 51
+ 5 35271
= 35272 8
+ 4165 1
+ 1 4165
= 35274 35275
spec 15 4162 3468
spec 35276 51 35277
refl 35270
law 35279
subst 35273 35269 35266 35278 35280
+ 34947 1
+ 5 35274
= 35282 35283
spec 22 4162 14588
spec 35284 51 35285
subst 35265 35270 35267 35281 35286
subst 35265 35267 34945 35268 35287
s 34944
= 1 35264
+ 34944 0
s 35291
+ 34947 0
s 35293
= 35294 208
add0 34944
law 35296
refl 35292
law 35298
subst 35295 35291 34944 35297 35299
addS 34944 0
law 35301
subst 35265 35292 35289 35300 35302
refl 35263
law 35304
subst 35290 35263 35289 35303 35305
= 776 208
= 678 1
* 14257 1
* 14293 5
= 35310 1
+ 55 368
+ 247 1777
= 35313 1
+ 1 368
+ 5 1777
= 35316 8
refl 35315
law 35318
subst 35317 368 4162 4170 35319
+ 1 1777
= 35313 35321
refl 35312
law 35323
subst 35322 55 1 3545 35324
subst 35314 35315 34944 35320 35325
spec 29976 1 29977
subst 35311 35312 34944 35326 35327
= 678 64
refl 418
law 35330
subst 35329 413 14257 29995 35331
subst 35308 35309 34944 35328 35332
refl 555
law 35334
subst 35307 418 34944 35333 35335
subst 35262 35289 35263 35306 35336
subst 35262 35263 34945 35288 35337
refl 557
law 35339
subst 35261 555 34945 35338 35340
subst 34943 35254 34946 35259 35341
subst 34943 34946 34875 35253 35342
refl 558
law 35344
subst 34942 557 34875 35343 35345
subst 34488 34876 34497 34941 35346
subst 34488 34497 562 34871 35347
gen 35348
gen 35349
gen 35350
gen 35351
mp 567 34485 35352
intro 35353
imp 534 33354
all 35355
imp 35356 89
all 35357
imp 35358 89
imp 219 35359
all 35360
spec 35360 1 3468
mp 107 35362 3678
intro 35363
imp 417 33354
all 35365
imp 35366 89
all 35367
imp 35368 89
imp 494 35369
imp 35360 35370
all 35371
imp 5177 545
all 35373
imp 35374 89
all 35375
imp 35376 89
imp 112 35377
ind 35360
s 13473
* 35380 1
* 267 0
s 35382
= 35381 35383
imp 35384 89
all 35385
imp 35386 89
imp 5177 35387
all 35388
spec 35375 0 3468
mp 35389 35390 5192
intro 35391
intro 35392
mp 35378 35379 35393
spec 7092 5 7094
mp 117 35395 7096
mp 494 35396 3468
mp 219 3468 35397
* 32108 17
s 35399
= 33364 35400
imp 35401 89
all 35402
imp 35403 89
imp 19247 35404
all 35405
imp 35406 89
all 35407
imp 35408 89
= 13332 33533
imp 35410 89
all 35411
imp 35412 89
imp 35413 89
all 35414
* 624 5
= 35416 33544
imp 35417 89
all 35418
imp 35419 89
imp 35420 89
all 35421
imp 35422 89
imp 1635 35423
imp 24258 35424
imp 32106 35425
imp 1990 35426
imp 25120 996
imp 359 35428
all 35429
* 795 5
s 33569
= 35431 35432
imp 35433 89
all 35434
imp 35435 89
imp 35436 89
all 35437
imp 35438 89
imp 494 35439
imp 19234 35440
imp 35430 35441
imp 4433 35442
all 35443
imp 478 871
imp 359 35445
all 35446
* 828 5
* 31428 1
s 35449
= 35448 35450
imp 35451 89
all 35452
imp 35453 89
imp 35454 89
all 35455
imp 35456 89
imp 494 35457
imp 490 35458
imp 35447 35459
imp 19354 35460
all 35461
all 35462
spec 515 127 3468
spec 35463 17 35464
spec 35444 17 35465
spec 35427 5 35466
mp 474 35467 3468
mp 486 35468 3468
mp 4418 35469 4493
mp 850 35470 3468
* 33674 17
s 35472
= 33702 35473
imp 35474 89
all 35475
imp 35476 89
imp 26064 35477
all 35478
imp 35479 89
all 35480
imp 35481 89
= 7 899
imp 35483 89
all 35484
imp 35485 89
* 32359 1
* 32390 17
s 35488
= 35487 35489
imp 35490 89
all 35491
imp 35492 89
imp 35486 35493
all 35494
imp 35495 89
all 35496
imp 35497 89
* 142 35473
+ 35499 17
* 33674 35500
s 35501
= 33702 35502
imp 35503 89
all 35504
imp 35505 89
imp 26064 35506
all 35507
* 17 33533
+ 35509 1
spec 35496 35510 3468
* 828 1
= 35512 5
imp 35513 89
all 35514
imp 35515 89
s 33774
* 33413 35517
* 127 35517
+ 35519 5
* 32108 35520
s 35521
= 1 35502
* 33674 1
s 35524
* 142 35525
+ 35526 1
* 33674 35527
s 35528
* 33676 35525
= 35529 35530
* 32390 1
s 35532
* 5 35533
+ 35534 1
* 32390 35535
s 35536
* 32390 5
s 35538
* 35539 35533
= 35537 35540
all 35541
spec 526 32108 3468
spec 35542 127 35543
spec 35531 5 35544
refl 35522
law 35546
subst 35523 35522 35518 35545 35547
imp 3079 89
* 33676 35473
= 33702 35550
imp 35551 89
all 35552
imp 35553 89
* 32390 479
s 35555
= 35512 35556
imp 35557 89
all 35558
imp 35559 89
* 35556 5
= 35512 35561
imp 35562 89
all 35563
imp 35564 89
imp 35560 35565
= 33626 17
imp 35567 89
all 35568
imp 35569 89
= 33626 69
imp 35571 89
all 35572
imp 35573 89
imp 35570 35574
all 35575
* 208 281
s 35577
spec 379 35578 3468
spec 35576 33413 35579
spec 35566 35517 35580
= 35487 35556
imp 35582 89
all 35583
imp 35584 89
imp 15508 35585
spec 35586 1 3468
spec 224 142 26840
spec 381 142 19248
mp 26064 35589 3468
mp 31564 35588 35590
mp 35549 35591 3468
mp 1814 35587 35592
mp 33706 35581 35593
mp 35554 3468 35594
intro 35595
* 32390 127
s 35597
* 35556 35598
= 35487 35599
imp 35600 89
all 35601
imp 35602 89
subst 1170 1 142 3468 5006
* 899 800
s 35605
* 35606 1
= 35607 5
imp 35608 89
all 35609
imp 35610 89
* 35517 33413
= 1 35550
* 33676 1
* 1 33676
= 35614 35615
spec 66 33413 3468
spec 35616 35517 35617
refl 35518
law 35619
subst 35613 35518 35612 35618 35620
* 31398 1
= 35622 35473
imp 35623 89
all 35624
imp 35625 89
= 35607 35598
imp 35627 89
all 35628
imp 35629 89
* 35598 5
= 35607 35631
imp 35632 89
all 35633
imp 35634 89
imp 35630 35635
* 1132 833
s 35637
* 35638 1
= 35639 17
imp 35640 89
all 35641
imp 35642 89
= 35639 69
imp 35644 89
all 35645
imp 35646 89
imp 35643 35647
all 35648
spec 379 31370 3468
spec 35649 35517 35650
spec 35636 33413 35651
* 31370 17
= 35653 35517
spec 35624 17 3468
mp 35654 35655 3468
intro 35656
mp 35626 35652 35657
subst 35611 35612 35518 35621 35658
subst 35603 142 1 35604 35659
mp 35554 3468 35660
intro 35661
mp 35549 35596 35662
intro 35663
dne 35664
subst 35516 35518 35522 35548 35665
intro 35666
gen 35667
mp 35508 35511 35668
intro 35669
mp 35498 3468 35670
intro 35671
gen 35672
mp 35412 3468 35673
intro 35674
dne 35675
mp 35482 3468 35676
intro 35677
gen 35678
mp 35415 35471 35679
intro 35680
dne 35681
mp 35409 3468 35682
intro 35683
gen 35684
mp 35358 35398 35685
intro 35686
dne 35687
intro 35688
intro 35689
gen 35690
mp 35372 35394 35691
mp 35361 35364 35692
intro 35693
intro 35694
gen 35695
gen 35696
mp 554 35354 35697
intro 35698
* 17 15892
+ 35700 5
* 127 35701
s 35702
= 35703 1
* 5 1549
* 1 35705
+ 4411 6095
+ 35706 35707
+ 51 35708
s 463
* 35710 15892
= 1 35711
= 35711 1
+ 51 6095
* 35714 15894
+ 51 2480
* 35716 16297
= 35717 1
+ 35706 6095
+ 15894 35719
* 5 34490
+ 35721 2480
+ 16297 35722
= 35723 1
+ 4411 35719
+ 51 35725
+ 4376 35722
+ 51 35727
= 35728 246
+ 35721 1
+ 4376 35730
+ 35721 4377
= 35731 35732
+ 2475 8
= 35734 16309
all 35735
spec 34 4411 3468
spec 35736 35706 35737
spec 35733 6095 35738
refl 35726
law 35740
subst 35729 35725 35708 35739 35741
+ 16297 1
= 35743 16207
spec 10305 4411 10306
spec 35744 35719 35745
subst 35724 35726 35709 35742 35746
* 51 15894
* 6095 15894
+ 35748 35749
* 51 16297
* 2480 16297
+ 35751 35752
= 35753 1
+ 15894 35749
+ 16297 35752
= 35756 35743
= 35752 1
+ 6095 35706
= 6109 12826
spec 15 6095 3468
spec 35760 35706 35761
* 6095 4411
+ 34772 35763
* 2480 51
* 2480 4376
+ 35765 35766
= 35767 1
+ 6095 35763
+ 2480 35766
= 35770 6109
= 35766 1
* 1 1549
* 5 35773
* 5 26480
* 17 35775
= 35776 1
* 64 1549
spec 34781 1549 34782
* 59 1549
* 69 26480
* 1 26480
= 35781 35782
refl 35780
law 35784
subst 35783 59 64 8459 35785
= 1 35781
spec 7729 1 7730
spec 84 1549 35788
subst 35787 35780 35774 35789 35785
subst 35777 35780 35778 35786 35790
subst 35777 35778 35706 35779 35791
* 17 4411
* 5 35793
* 127 4376
* 17 35795
= 35796 70
= 35795 1
* 4411 17
spec 6088 17 6090
* 70 17
* 163 127
= 35802 4162
refl 35801
law 35804
subst 35803 70 4411 4504 35805
= 1 35802
spec 7728 17 19099
subst 35807 35801 35793 35808 35805
subst 35798 35801 35799 35806 35809
subst 35798 35799 35773 35800 35810
refl 35794
law 35812
subst 35797 35793 35773 35811 35813
spec 20071 4411 20072
subst 35772 35794 35774 35814 35815
subst 35772 35774 35706 35792 35816
refl 35769
law 35818
subst 35771 35763 35706 35817 35819
+ 1 35766
= 35767 35821
spec 53 6095 3468
refl 35764
law 35824
subst 35822 34772 6095 35823 35825
subst 35768 35769 35759 35820 35826
* 2480 246
+ 35765 19085
= 35828 35829
* 3039 8
+ 18968 19109
= 35831 35832
all 35833
spec 74 6095 3468
spec 35834 51 35835
spec 35830 4411 35836
subst 35758 35764 35759 35827 35837
subst 35758 35759 35719 35762 35838
refl 35755
law 35840
subst 35757 35749 35719 35839 35841
+ 1 35752
= 35753 35843
= 35751 1
* 51 4411
+ 1415 35846
* 51 4376
+ 1415 35848
= 35849 1
+ 51 35846
+ 51 35848
= 35852 246
spec 56 4411 3468
refl 35851
law 35855
subst 35853 35846 4411 35854 35856
+ 1 35848
= 35849 35858
refl 35847
law 35860
subst 35859 1415 51 9077 35861
subst 35850 35851 15894 35857 35862
spec 9089 4411 9095
subst 35845 35847 15894 35863 35864
refl 35750
law 35866
subst 35844 35748 15894 35865 35867
subst 35754 35755 35720 35842 35868
* 35716 1
+ 55 19085
= 35870 35871
spec 5047 6095 5048
spec 35872 15894 35873
subst 35718 35750 35720 35869 35874
subst 35718 35720 35709 35747 35875
* 35714 517
* 35716 15892
= 35878 35870
refl 35877
law 35880
subst 35879 517 15894 15933 35881
* 1 15892
= 35711 35883
= 35710 1
+ 6095 51
spec 35760 51 35761
s 6095
+ 2480 51
= 1 35889
= 35889 1
+ 6095 0
s 35892
+ 2480 0
s 35894
= 35895 208
add0 6095
law 35897
refl 35893
law 35899
subst 35896 35892 6095 35898 35900
addS 6095 0
law 35902
subst 35891 35893 35888 35901 35903
refl 35886
law 35905
subst 35890 35886 35888 35904 35906
= 35710 208
refl 522
law 35909
subst 35908 69 6095 18381 35910
subst 35885 35888 35886 35907 35911
subst 35885 35886 35714 35887 35912
refl 523
law 35914
subst 35884 522 35714 35913 35915
subst 35713 35877 35715 35882 35916
subst 35713 35715 35709 35876 35917
subst 35712 523 35709 35918 35915
+ 35708 51
+ 4376 2480
+ 35721 35921
+ 35922 51
= 35923 1
+ 51 35707
+ 35706 35925
+ 35721 246
+ 51 35730
= 35927 35928
* 17 34510
+ 35930 8
+ 35930 1
+ 5 35932
= 35931 35933
all 35934
spec 34 35706 3468
spec 35935 51 35936
spec 35929 35707 35937
+ 35707 51
+ 35706 35939
+ 35921 51
+ 35721 35941
= 35942 35730
= 35941 1
+ 4411 35714
= 16201 16207
spec 35736 51 35737
spec 35946 6095 35947
+ 4411 35886
+ 4376 35889
= 35950 4377
refl 35949
law 35952
subst 35951 35886 35714 35887 35953
+ 35921 1
+ 4376 6109
= 35955 35956
+ 16208 1
= 35958 35734
all 35959
spec 23 4411 3468
spec 35960 6095 35961
spec 35957 51 35962
subst 35944 35949 35945 35954 35963
subst 35944 35945 35925 35948 35964
refl 35940
law 35966
subst 35943 35939 35925 35965 35967
+ 35922 1
+ 35721 35955
= 35969 35970
+ 35930 5
+ 35972 1
= 35973 35931
all 35974
spec 23 35706 3468
spec 35975 35707 35976
spec 35971 51 35977
subst 35924 35940 35926 35968 35978
subst 35924 35926 35709 35938 35979
s 35708
= 1 35923
+ 35708 0
s 35983
+ 35922 0
s 35985
= 35986 208
add0 35708
law 35988
refl 35984
law 35990
subst 35987 35983 35708 35989 35991
addS 35708 0
law 35993
subst 35924 35984 35981 35992 35994
refl 35920
law 35996
subst 35982 35920 35981 35995 35997
= 35703 208
= 35702 1
* 1 6095
+ 36001 5
+ 1 36002
* 17 36003
* 5 2480
+ 36005 17
+ 5 36006
* 127 36007
= 36008 1
* 17 36002
+ 70 36010
* 127 36006
+ 163 36012
= 36013 1
+ 4411 36010
+ 4376 36012
= 36016 4377
= 36012 1
* 17 36001
+ 36019 69
* 127 36005
+ 36021 463
= 36022 1
+ 35706 69
+ 35721 463
= 36025 35730
refl 36024
law 36027
subst 36026 69 6095 18381 36028
+ 1 463
= 36022 36030
= 36021 1
* 17 6095
* 1 36033
* 5 35141
= 36035 59
= 35141 1
* 6095 17
spec 20071 17 20072
* 69 17
= 35147 4162
refl 36040
law 36042
subst 36041 69 6095 18381 36043
= 1 35147
spec 20081 17 20082
subst 36045 36040 36033 36046 36043
subst 36037 36040 36038 36044 36047
subst 36037 36038 35705 36039 36048
refl 36034
law 36050
subst 36036 36033 35705 36049 36051
* 4411 6095
spec 6088 6095 6090
* 70 6095
* 163 2480
= 36056 19048
refl 36055
law 36058
subst 36057 70 4411 4504 36059
= 1 36056
spec 7728 6095 19099
subst 36061 36055 36019 36062 36059
subst 36032 36055 36053 36060 36063
subst 36032 36053 36034 36054 36064
subst 36032 36034 35706 36052 36065
refl 36020
law 36067
subst 36031 36019 35706 36066 36068
subst 36023 36024 35719 36029 36069
+ 36005 1
* 127 36071
+ 36021 368
= 36072 36073
spec 34687 36001 34688
spec 36074 5 36075
subst 36018 36020 35719 36070 36076
refl 36015
law 36078
subst 36017 36010 35719 36077 36079
+ 1 36012
= 36013 36081
refl 36011
law 36083
subst 36082 70 4411 4504 36084
subst 36014 36015 35725 36080 36085
spec 34687 1 34688
spec 21344 36002 36087
subst 36009 36011 35725 36086 36088
subst 36009 35725 35708 35739 36089
= 35702 368
= 35701 1
+ 36002 1
+ 36006 5
= 36094 1
+ 36001 13
+ 36005 8
+ 5 36071
= 36097 36098
* 17 3039
+ 36100 8
+ 36100 1
+ 5 36102
= 36101 36103
all 36104
spec 34 36001 3468
spec 36105 1 36106
spec 36099 5 36107
+ 36001 8
+ 36005 18
= 36110 36071
refl 36109
law 36112
subst 36111 8 13 15338 36113
+ 36006 1
+ 36005 25
= 36115 36116
+ 36100 5
+ 36118 1
= 36119 36101
all 36120
spec 23 36001 3468
spec 36121 5 36122
spec 36117 1 36123
subst 36095 36109 36096 36114 36124
subst 36095 36096 36003 36108 36125
= 35701 13
= 35700 1
* 5 15894
* 17 16297
= 36130 1
+ 5 36001
spec 12840 36001 12841
* 5 4411
+ 9726 36134
* 17 4376
+ 18530 36136
= 36137 1
+ 5 36134
+ 17 36136
= 36140 25
= 36136 1
* 64 17
spec 34781 17 34782
* 59 17
* 69 127
= 36146 4162
refl 36145
law 36148
subst 36147 59 64 8459 36149
= 1 36146
spec 84 17 35788
subst 36151 36145 36134 36152 36149
subst 36142 36145 36143 36150 36153
subst 36142 36143 36001 36144 36154
refl 36139
law 36156
subst 36141 36134 36001 36155 36157
+ 1 36136
= 36137 36159
refl 36135
law 36161
subst 36160 9726 5 9727 36162
subst 36138 36139 36132 36158 36163
spec 21341 4411 21347
subst 36131 36135 36132 36164 36165
subst 36131 36132 36002 36133 36166
= 35700 70
refl 518
law 36169
subst 36168 517 15894 15933 36170
subst 36128 36129 36002 36167 36171
refl 519
law 36173
subst 36127 518 36002 36172 36174
subst 36092 36093 36003 36126 36175
refl 520
law 36177
subst 36091 519 36003 36176 36178
subst 36000 36004 35708 36090 36179
refl 521
law 36181
subst 35999 520 35708 36180 36182
subst 35704 35981 35920 35998 36183
subst 35704 35920 35709 35980 36184
subst 35704 35709 523 35919 36185
gen 36186
gen 36187
gen 36188
mp 527 35699 36189
intro 36190
* 30508 5
* 31370 1
s 36193
= 36192 36194
imp 36195 89
all 36196
imp 36197 89
imp 36198 89
all 36199
imp 36200 89
= 58 479
imp 36202 89
all 36203
spec 32105 208 3468
spec 350 1 3468
mp 350 36205 36206
spec 19255 127 19256
= 17221 17
spec 532 5 3468
+ 183 5
= 1 36211
= 36211 1
+ 4337 5
= 36214 1
spec 15228 1 15229
subst 36215 10303 15302 15341 36216
= 36211 13
refl 7
law 36219
subst 36218 6 5043 12857 36220
subst 36213 10302 15302 36217 36221
subst 36212 7 15302 36222 36220
subst 17224 15302 7 36223 17231
subst 17224 7 17 3468 36224
mp 36209 36210 36225
intro 36226
mp 534 36208 36227
mp 20388 36228 3468
mp 1635 36207 36229
* 32246 5
s 35622
= 36231 36232
imp 36233 89
all 36234
imp 36235 89
imp 36236 89
all 36237
imp 36238 89
* 30508 1
* 30507 30507
* 30507 36241
s 36242
= 36240 36243
imp 36244 89
all 36245
= 246 30507
imp 36247 89
all 36248
imp 36249 89
spec 461 495 3468
= 246 678
imp 36252 89
all 36253
imp 36254 89
imp 359 36255
imp 22547 36256
spec 366 183 3468
spec 36257 479 36258
mp 22543 36259 33512
mp 4433 36260 3468
mp 36250 36251 36261
* 673 800
s 36263
* 36264 5
s 35607
= 36265 36266
imp 36267 89
all 36268
imp 36269 89
imp 36270 89
all 36271
imp 36272 89
* 671 32245
* 26783 36274
+ 36275 5
* 32246 36276
= 36277 36232
imp 36278 89
all 36279
imp 36280 89
* 413 30507
* 3754 36282
+ 36283 1
spec 36271 36284 3468
* 30508 36284
* 31370 36283
s 36287
= 36286 36288
spec 36279 36283 3468
= 36277 1
* 30508 36283
+ 36292 36240
* 32246 36275
+ 36294 36231
= 36295 1
+ 36292 36243
* 32245 32245
* 32245 36298
s 36299
+ 36294 36300
= 36301 1
* 623 36283
s 36303
+ 36292 36304
* 31308 36275
s 36306
+ 36294 36307
= 36308 1
+ 30508 623
* 36310 36283
s 36311
+ 32246 31308
* 36313 36275
s 36314
* 1 36275
s 36316
= 36315 36317
= 1 31398
= 31398 1
+ 413 183
* 36321 281
s 36322
+ 671 413
* 36324 629
s 36325
= 36326 1
+ 30507 623
s 36328
= 1 36313
+ 32246 1
+ 32245 1
s 36332
= 36331 36333
spec 11 30507 3468
spec 36334 623 36335
refl 36310
law 36337
subst 36330 36310 36329 36336 36338
= 36326 208
* 36324 1
+ 681 418
= 36341 36342
+ 673 5
* 36344 1
+ 32816 59
= 36345 36346
all 36347
spec 80 413 3468
spec 36348 183 36349
spec 36343 281 36350
refl 36323
law 36352
subst 36340 36322 36328 36351 36353
subst 36327 36329 36310 36339 36354
s 7016
= 31398 36356
+ 413 17
s 36358
= 1 36324
addS 413 17
law 36361
refl 36321
law 36363
subst 36360 36321 36359 36362 36364
= 673 208
+ 671 127
= 1 36367
refl 36358
law 36369
subst 36368 36358 142 3468 36370
refl 671
law 36372
subst 36366 142 36358 36371 36373
subst 34087 36359 36321 36365 36374
refl 31370
law 36376
subst 36357 671 36321 36375 36377
subst 36320 36323 36310 36355 36378
subst 36319 31370 36310 36379 36377
refl 36312
law 36381
subst 36318 36310 31370 36380 36382
+ 36292 36303
s 36384
+ 36294 36306
s 36386
= 36387 208
= 1 36314
* 36313 1
* 32246 1
* 31308 1
+ 36391 36392
= 36390 36393
+ 36264 5
* 36395 1
* 36264 1
+ 36397 59
= 36396 36398
all 36399
spec 80 30508 3468
spec 36400 623 36401
spec 36394 36283 36402
refl 36311
law 36404
subst 36389 36311 36384 36403 36405
refl 36385
law 36407
subst 36388 36384 36311 36406 36408
addS 36292 36303
law 36410
subst 36309 36385 36312 36409 36411
subst 36309 36312 36288 36383 36412
+ 36294 208
= 36301 36414
= 1 36306
= 36306 1
* 183 3754
* 281 36282
* 36418 36419
* 629 36274
* 1 36421
= 36422 36299
* 413 26783
= 1 36424
= 36424 1
* 413 25140
* 671 26774
= 36428 681
refl 36427
law 36430
subst 36429 25140 281 3468 36431
+ 36005 4376
+ 6095 36433
+ 5 36434
= 1 36428
= 36428 1
* 14257 15200
* 14293 34492
= 36439 1
+ 15200 36433
+ 34492 1
+ 17 6109
= 36442 36443
spec 22091 6095 22092
spec 36444 36433 36445
* 51 15200
* 127 15200
+ 36447 36448
* 51 34492
* 142 34492
+ 36450 36451
= 36452 1
+ 15200 36448
+ 34492 36451
= 36455 36442
= 36451 1
+ 4376 36005
spec 16212 36005 16213
* 127 6095
+ 163 36460
* 142 2480
+ 161 36462
= 36463 1
+ 4376 36460
+ 2475 36462
= 36466 4390
= 36462 1
* 5 463
* 17 1805
= 36470 70
refl 36469
law 36472
subst 36471 463 2480 19057 36473
* 4376 17
spec 18977 17 18978
* 163 17
* 161 127
= 36478 4162
refl 36477
law 36480
subst 36479 163 4376 16279 36481
= 1 36478
spec 18987 17 18988
subst 36483 36477 36460 36484 36481
subst 36468 36477 36475 36482 36485
subst 36468 36475 36469 36476 36486
subst 36468 36469 36005 36474 36487
refl 36465
law 36489
subst 36467 36460 36005 36488 36490
+ 1 36462
= 36463 36492
refl 36461
law 36494
subst 36493 163 4376 16279 36495
subst 36464 36465 36458 36491 36496
* 142 25
+ 161 1779
= 36498 36499
spec 5100 5 5101
spec 36500 6095 36501
subst 36457 36461 36458 36497 36502
subst 36457 36458 36433 36459 36503
refl 36454
law 36505
subst 36456 36448 36433 36504 36506
+ 1 36451
= 36452 36508
= 36450 1
* 51 6095
+ 247 36511
+ 3487 35219
= 36513 1
+ 5 36511
+ 17 35219
= 36516 25
spec 56 6095 3468
refl 36515
law 36519
subst 36517 36511 6095 36518 36520
+ 1 35219
= 36513 36522
refl 36512
law 36524
subst 36523 247 5 8603 36525
subst 36514 36515 15200 36521 36526
spec 35239 6095 35240
subst 36510 36512 15200 36527 36528
refl 36449
law 36530
subst 36509 36447 15200 36529 36531
subst 36453 36454 36441 36507 36532
spec 29976 15200 29977
subst 36440 36449 36441 36533 36534
subst 36440 36441 36435 36446 36535
* 14257 25140
* 14293 26774
= 36538 29974
= 26774 1
* 4337 5
* 14257 17
= 36542 1
+ 247 69
+ 3487 463
= 36545 1
+ 5 69
+ 17 463
= 36548 25
refl 36547
law 36550
subst 36549 69 6095 18381 36551
= 36545 36030
refl 36544
law 36554
subst 36553 247 5 8603 36555
subst 36546 36547 15200 36552 36556
= 35309 35312
spec 5047 17 5048
spec 36558 5 36559
subst 36543 36544 15200 36557 36560
= 26774 4411
refl 25140
law 36563
subst 36562 183 4337 4372 36564
subst 36540 36541 15200 36561 36565
refl 36537
law 36567
subst 36539 25140 15200 36566 36568
* 1 26774
= 36428 36570
subst 36571 413 14257 29995 36431
subst 36437 36537 36438 36569 36572
subst 36437 36438 36435 36536 36573
subst 36436 36427 36435 36574 36431
* 4337 29953
+ 17 2475
* 14257 36577
= 36578 1
+ 6095 36005
+ 29953 36580
+ 2480 36100
+ 36577 36582
= 36583 1
+ 4376 36580
+ 5 36585
+ 2475 36582
+ 17 36587
= 36588 25
= 36587 1
+ 6095 36458
+ 2475 36100
+ 2480 36592
= 36593 6109
refl 36591
law 36595
subst 36594 36458 36433 36459 36596
+ 2475 6109
+ 2480 4390
= 36598 36599
spec 16224 6095 16225
spec 36600 36005 36601
subst 36590 36591 36434 36597 36602
refl 36586
law 36604
subst 36589 36585 36434 36603 36605
+ 36577 1
+ 17 4390
= 36607 36608
spec 22091 4376 22092
spec 36609 36580 36610
subst 36584 36586 36435 36606 36611
* 51 29953
* 17 29953
+ 36613 36614
* 51 36577
* 127 36577
+ 36616 36617
= 36618 1
+ 29953 36614
+ 36577 36617
= 36621 36607
= 36617 1
+ 69 36136
* 127 2475
+ 463 36625
= 36626 1
+ 6095 36136
+ 2480 36625
= 36629 6109
= 36625 1
* 6095 127
spec 20071 127 20072
* 463 142
= 36634 4167
refl 36146
law 36636
subst 36635 69 6095 18381 36637
= 1 36634
spec 20081 127 20082
subst 36639 36146 36136 36640 36637
subst 36631 36146 36632 36638 36641
subst 36631 36632 36005 36633 36642
refl 36628
law 36644
subst 36630 36136 36005 36643 36645
+ 1 36625
= 36626 36647
refl 36624
law 36649
subst 36648 69 6095 18381 36650
subst 36627 36628 36580 36646 36651
* 127 25
+ 463 368
= 36653 36654
spec 34687 5 34688
spec 36655 4376 36656
subst 36623 36624 36580 36652 36657
refl 36620
law 36659
subst 36622 36614 36580 36658 36660
+ 1 36617
= 36618 36662
= 36616 1
+ 247 35848
* 51 2475
+ 3487 36666
= 36667 1
+ 5 35848
+ 17 36666
= 36670 25
spec 56 4376 3468
refl 36669
law 36673
subst 36671 35848 4376 36672 36674
+ 1 36666
= 36667 36676
refl 36665
law 36678
subst 36677 247 5 8603 36679
subst 36668 36669 29953 36675 36680
spec 35239 4376 35240
subst 36664 36665 29953 36681 36682
refl 36615
law 36684
subst 36663 36613 29953 36683 36685
subst 36619 36620 36581 36661 36686
spec 36558 29953 36559
subst 36579 36615 36581 36687 36688
subst 36579 36581 36435 36612 36689
* 4337 3754
* 14257 26783
= 36692 35309
refl 36691
law 36694
subst 36693 3754 29953 29999 36695
* 1 26783
= 36424 36697
refl 36418
law 36699
subst 36698 183 4337 4372 36700
subst 36426 36691 36576 36696 36701
subst 36426 36576 36435 36690 36702
subst 36426 36435 36427 36575 36703
subst 36426 36427 30507 36432 36704
subst 36425 36418 30507 36705 36700
* 32245 1
= 36707 36299
= 1 36421
= 36421 1
* 281 413
* 36711 30507
* 629 671
* 36713 32245
* 1 32245
= 36714 36715
spec 8360 413 8361
refl 36712
law 36718
subst 36716 36711 30507 36717 36719
= 1 36714
* 36713 1
* 629 681
= 36722 36723
spec 6932 413 6933
spec 36724 30507 36725
subst 36721 36712 36419 36726 36719
subst 36710 36712 36241 36720 36727
refl 36419
law 36729
subst 36709 36419 36241 36728 36730
refl 36242
law 36732
subst 36708 36241 36419 36731 36733
subst 36423 30507 36418 36706 36734
* 26783 1
* 31308 36736
* 36424 6913
= 36737 36738
* 31354 59
* 678 5423
= 36740 36741
all 36742
* 26319 59
* 1056 70
= 36744 36745
all 36746
all 36747
spec 469 183 3468
spec 36748 281 36749
spec 36743 3754 36750
spec 36739 36282 36751
subst 36417 36420 36242 36735 36752
refl 36303
law 36754
subst 36416 36303 36242 36753 36755
refl 36297
law 36757
subst 36415 36242 36303 36756 36758
subst 36302 36305 36288 36413 36759
+ 36294 1
= 36295 36761
refl 36293
law 36763
subst 36762 36240 36243 3468 36764
subst 36296 36297 36288 36760 36765
+ 36275 1
* 32246 36767
+ 36294 36391
= 36768 36769
* 36264 8
+ 36265 36397
= 36771 36772
all 36773
spec 74 30508 3468
spec 36774 36283 36775
spec 36770 1 36776
subst 36291 36293 36288 36766 36777
mp 36289 36290 36778
intro 36779
mp 36281 36285 36780
intro 36781
mp 36273 3468 36782
intro 36783
gen 36784
mp 36246 36262 36785
intro 36786
dne 36787
mp 36239 3468 36788
intro 36789
gen 36790
mp 36204 36230 36791
intro 36792
dne 36793
mp 36201 3468 36794
intro 36795
gen 36796
mp 493 3468 36797
intro 36798
dne 36799
intro 36800
intro 36801
intro 36802
intro 36803
gen 36804
gen 36805
gen 36806
gen 36807
mp 516 36191 36808
intro 36809
* 1805 69
= 36811 1
* 127 83
* 127 69
* 142 36814
= 36815 1
* 127 34780
* 161 163
= 1 36818
spec 18987 70 18988
refl 465
law 36821
subst 36819 465 36817 36820 36822
= 36815 1779
= 36814 1
* 17 163
= 1 36826
= 36826 1
= 36826 70
refl 34780
law 36830
subst 36829 70 4411 4504 36831
subst 36828 36134 36001 36155 36832
subst 36827 34780 36001 36833 36831
* 17 64
= 36460 1
* 1 69
= 36469 59
refl 36837
law 36839
subst 36838 69 6095 18381 36840
* 4411 5
spec 6088 5 6090
* 70 5
= 36477 4411
refl 36844
law 36846
subst 36845 70 4411 4504 36847
= 1 36477
spec 7728 5 19099
subst 36849 36844 36835 36850 36847
subst 36836 36844 36842 36848 36851
subst 36836 36842 36837 36843 36852
subst 36836 36837 36001 36841 36853
= 36814 368
refl 83
law 36856
subst 36855 59 64 8459 36857
subst 36825 36835 36001 36854 36858
subst 36825 36001 34780 36834 36859
refl 36813
law 36861
subst 36824 83 34780 36860 36862
subst 36816 36817 465 36823 36863
spec 35155 59 35156
subst 36812 36813 465 36864 36865
gen 36866
gen 36867
gen 36868
gen 36869
mp 470 36810 36870
intro 36871
* 17 1549
s 36873
= 25143 36874
imp 36875 89
all 36876
imp 36877 89
s 59
* 6 36879
= 36880 456
spec 36876 36879 3468
s 64
* 208 36883
* 1 26305
s 36885
= 36884 36886
* 6 5
s 36888
* 294 36889
= 36890 1
+ 26305 36885
+ 26305 36892
+ 26305 36893
+ 1 36894
+ 1 36895
+ 1 36896
+ 51 36897
+ 51 36898
* 208 26734
s 36900
* 6 1429
s 36902
= 1 36903
= 36903 1
+ 36898 51
+ 454 455
+ 454 36907
+ 454 36908
+ 5 36909
+ 5 36910
+ 5 36911
+ 51 36912
+ 36913 51
= 36914 1
+ 36897 51
+ 51 36916
+ 36912 51
+ 51 36918
= 36919 246
= 36918 1
+ 51 36896
+ 1 36922
spec 14575 36896 14577
+ 36896 51
+ 1 36925
+ 36911 51
+ 5 36927
= 36928 8
= 36927 1
+ 51 36895
+ 1 36931
spec 14575 36895 14577
+ 36895 51
+ 1 36934
+ 36910 51
+ 5 36936
= 36937 8
= 36936 1
+ 51 36894
+ 1 36940
spec 14575 36894 14577
+ 36894 51
+ 1 36943
+ 36909 51
+ 5 36945
= 36946 8
= 36945 1
+ 51 36893
+ 26305 36949
+ 454 246
= 36951 27356
spec 27347 51 27348
spec 36952 36893 36953
+ 36893 51
+ 26305 36955
+ 36908 51
+ 454 36957
= 36958 1435
= 36957 1
+ 51 36892
+ 26305 36961
spec 36952 36892 36953
+ 36892 51
+ 26305 36964
+ 36907 51
+ 454 36966
= 36967 1435
= 36966 1
+ 51 36885
+ 26305 36970
spec 36952 36885 36953
+ 36885 51
+ 26305 36973
+ 455 51
+ 454 36975
= 36976 1435
+ 455 1
+ 1 455
= 36978 36979
spec 15 36885 3468
spec 36980 51 36981
refl 36974
law 36983
subst 36977 36973 36970 36982 36984
+ 36907 1
+ 454 36978
= 36986 36987
+ 1549 5
+ 36989 1
= 36990 27344
all 36991
spec 23 26305 3468
spec 36992 36885 36993
spec 36988 51 36994
subst 36969 36974 36971 36985 36995
subst 36969 36971 36961 36972 36996
refl 36965
law 36998
subst 36968 36964 36961 36997 36999
+ 36908 1
+ 454 36986
= 37001 37002
spec 36992 36892 36993
spec 37003 51 37004
subst 36960 36965 36962 37000 37005
subst 36960 36962 36949 36963 37006
refl 36956
law 37008
subst 36959 36955 36949 37007 37009
+ 36909 1
+ 454 37001
= 37011 37012
spec 36992 36893 36993
spec 37013 51 37014
subst 36948 36956 36950 37010 37015
subst 36948 36950 36940 36954 37016
refl 36944
law 37018
subst 36947 36943 36940 37017 37019
+ 36910 1
+ 5 37011
= 37021 37022
spec 22 36894 14588
spec 37023 51 37024
subst 36939 36944 36941 37020 37025
subst 36939 36941 36931 36942 37026
refl 36935
law 37028
subst 36938 36934 36931 37027 37029
+ 36911 1
+ 5 37021
= 37031 37032
spec 22 36895 14588
spec 37033 51 37034
subst 36930 36935 36932 37030 37035
subst 36930 36932 36922 36933 37036
refl 36926
law 37038
subst 36929 36925 36922 37037 37039
+ 36912 1
+ 5 37031
= 37041 37042
spec 22 36896 14588
spec 37043 51 37044
subst 36921 36926 36923 37040 37045
subst 36921 36923 36898 36924 37046
refl 36917
law 37048
subst 36920 36916 36898 37047 37049
+ 36913 1
+ 51 37041
= 37051 37052
spec 10305 36897 10306
spec 37053 51 37054
subst 36915 36917 36899 37050 37055
s 36898
= 1 36914
+ 36898 0
s 37059
+ 36913 0
s 37061
= 37062 208
add0 36898
law 37064
refl 37060
law 37066
subst 37063 37059 36898 37065 37067
addS 36898 0
law 37069
subst 36915 37060 37057 37068 37070
refl 36906
law 37072
subst 37058 36906 37057 37071 37073
= 36903 208
= 36902 1
* 246 27254
+ 5 454
+ 5 37078
+ 51 37079
* 5043 37080
= 37081 1
+ 1 36893
+ 27254 37083
+ 5 36908
+ 37080 37085
= 37086 1
+ 27253 37083
+ 51 37088
+ 37079 37085
+ 51 37090
= 37091 246
= 37090 1
+ 27252 37083
+ 1 37094
+ 37078 37085
+ 5 37096
= 37097 8
= 37096 1
+ 26305 37083
+ 1 37100
+ 454 37085
+ 5 37102
= 37103 8
spec 27343 36893 27349
refl 37101
law 37106
subst 37104 37100 36895 37105 37107
+ 37078 1
= 37109 27342
spec 22 26305 14588
spec 37110 37083 37111
subst 37099 37101 36896 37108 37112
refl 37095
law 37114
subst 37098 37094 36896 37113 37115
+ 37079 1
+ 5 37109
= 37117 37118
spec 22 27252 14588
spec 37119 37083 37120
subst 37093 37095 36897 37116 37121
refl 37089
law 37123
subst 37092 37088 36897 37122 37124
+ 37080 1
+ 51 37117
= 37126 37127
spec 10305 27253 10306
spec 37128 37083 37129
subst 37087 37089 36898 37125 37130
* 51 27254
* 1 27254
+ 37132 37133
* 51 37080
* 5 37080
+ 37135 37136
= 37137 1
+ 27254 37133
+ 37080 37136
= 37140 37126
= 37136 1
* 1 27253
+ 52 37143
* 5 37079
+ 9726 37145
= 37146 1
+ 1 37143
+ 5 37145
= 37149 8
= 37145 1
* 1 27252
+ 26305 37152
* 5 37078
+ 454 37154
= 37155 1435
* 5 8
+ 454 59
= 37157 37158
spec 73 1 15252
spec 37159 26305 37160
refl 37153
law 37162
subst 37156 37152 36892 37161 37163
spec 37159 27252 37160
subst 37151 37153 36893 37164 37165
refl 37148
law 37167
subst 37150 37143 36893 37166 37168
+ 1 37145
= 37146 37170
refl 37144
law 37172
subst 37171 52 1 9779 37173
subst 37147 37148 37083 37169 37174
spec 15251 27253 15253
subst 37142 37144 37083 37175 37176
refl 37139
law 37178
subst 37141 37133 37083 37177 37179
+ 1 37136
= 37137 37181
= 37135 1
* 51 27253
+ 1415 37184
* 51 37079
+ 1415 37186
= 37187 1
+ 51 37184
+ 51 37186
= 37190 246
= 37186 1
* 51 27252
+ 55 37193
* 51 37078
+ 247 37195
= 37196 1
+ 1 37193
+ 5 37195
= 37199 8
= 37195 1
* 51 26305
+ 55 37202
* 51 454
+ 247 37204
= 37205 1
+ 1 37202
+ 5 37204
= 37208 8
spec 56 26305 3468
refl 37207
law 37211
subst 37209 37202 26305 37210 37212
+ 1 37204
= 37205 37214
refl 37203
law 37216
subst 37215 55 1 3545 37217
subst 37206 37207 27252 37213 37218
spec 9092 26305 21474
subst 37201 37203 27252 37219 37220
refl 37198
law 37222
subst 37200 37193 27252 37221 37223
+ 1 37195
= 37196 37225
refl 37194
law 37227
subst 37226 55 1 3545 37228
subst 37197 37198 27253 37224 37229
spec 9092 27252 21474
subst 37192 37194 27253 37230 37231
refl 37189
law 37233
subst 37191 37184 27253 37232 37234
+ 1 37186
= 37187 37236
refl 37185
law 37238
subst 37237 1415 51 9077 37239
subst 37188 37189 27254 37235 37240
spec 9089 27253 9095
subst 37183 37185 27254 37241 37242
refl 37134
law 37244
subst 37182 37132 27254 37243 37245
subst 37138 37139 37084 37180 37246
spec 5046 27254 13487
subst 37082 37134 37084 37247 37248
subst 37082 37084 36898 37131 37249
* 246 26734
* 5043 1429
= 37252 5044
refl 37251
law 37254
subst 37253 26734 27254 27317 37255
* 1 1429
= 36902 37257
refl 36900
law 37259
subst 37258 208 246 3552 37260
subst 37076 37251 37077 37256 37261
subst 37076 37077 36898 37250 37262
refl 36901
law 37264
subst 37075 36900 36898 37263 37265
subst 36905 37057 36906 37074 37266
subst 36905 36906 36899 37056 37267
subst 36904 36901 36899 37268 37265
+ 51 27252
* 10300 37270
+ 51 37078
* 16198 37272
= 37273 1
+ 1 37083
+ 51 37275
+ 37270 37276
+ 5 37085
+ 51 37278
+ 37272 37279
= 37280 1
+ 27252 37276
+ 51 37282
+ 37078 37279
+ 51 37284
= 37285 246
= 37284 1
+ 26305 37276
+ 1 37288
+ 454 37279
+ 5 37290
= 37291 8
= 37290 1
+ 26305 37275
+ 51 37294
+ 454 37278
+ 51 37296
= 37297 246
= 37296 1
spec 27343 37083 27349
subst 37299 37101 36896 37108 37300
refl 37295
law 37302
subst 37298 37294 36896 37301 37303
spec 36952 37275 36953
subst 37293 37295 36922 37304 37305
refl 37289
law 37307
subst 37292 37288 36922 37306 37308
spec 37110 37276 37111
subst 37287 37289 36923 37309 37310
subst 37287 36923 36898 36924 37311
refl 37283
law 37313
subst 37286 37282 36898 37312 37314
+ 37272 1
+ 51 37109
= 37316 37317
spec 10305 27252 10306
spec 37318 37276 37319
subst 37281 37283 36899 37315 37320
* 51 37270
* 246 37270
+ 37322 37323
* 51 37272
* 5043 37272
+ 37325 37326
= 37327 1
+ 37270 37323
+ 37272 37326
= 37330 37316
= 37326 1
+ 1 36892
+ 37270 37333
+ 5 36907
+ 37272 37335
= 37336 1
+ 27252 37333
+ 51 37338
+ 37078 37335
+ 51 37340
= 37341 246
= 37340 1
+ 26305 37333
+ 1 37344
+ 454 37335
+ 5 37346
= 37347 8
spec 27343 36892 27349
refl 37345
law 37350
subst 37348 37344 37083 37349 37351
spec 37110 37333 37111
subst 37343 37345 37275 37352 37353
refl 37339
law 37355
subst 37342 37338 37275 37354 37356
spec 37318 37333 37319
subst 37337 37339 37276 37357 37358
* 1 37270
+ 37322 37360
* 5 37272
+ 37325 37362
= 37363 1
+ 37270 37360
+ 37272 37362
= 37366 37316
= 37362 1
+ 52 37152
+ 9726 37154
= 37370 1
+ 1 37152
+ 5 37154
= 37373 8
refl 37372
law 37375
subst 37374 37152 36892 37161 37376
+ 1 37154
= 37370 37378
refl 37369
law 37380
subst 37379 52 1 9779 37381
subst 37371 37372 37333 37377 37382
spec 15251 27252 15253
subst 37368 37369 37333 37383 37384
refl 37365
law 37386
subst 37367 37360 37333 37385 37387
+ 1 37362
= 37363 37389
= 37325 1
+ 1415 37193
+ 1415 37195
= 37393 1
+ 51 37193
+ 51 37195
= 37396 246
refl 37395
law 37398
subst 37397 37193 27252 37221 37399
= 37393 37225
refl 37392
law 37402
subst 37401 1415 51 9077 37403
subst 37394 37395 37270 37400 37404
spec 9089 27252 9095
subst 37391 37392 37270 37405 37406
refl 37361
law 37408
subst 37390 37322 37270 37407 37409
subst 37364 37365 37334 37388 37410
spec 5046 37270 13487
subst 37332 37361 37334 37411 37412
subst 37332 37334 37276 37359 37413
refl 37329
law 37415
subst 37331 37323 37276 37414 37416
+ 1 37326
= 37327 37418
refl 37324
law 37420
subst 37419 37322 37270 37407 37421
subst 37328 37329 37277 37417 37422
* 16198 1
+ 55 5044
= 37424 37425
spec 5047 246 5048
spec 37426 37270 37427
subst 37274 37324 37277 37423 37428
subst 37274 37277 36899 37321 37429
* 208 1
s 37431
* 10300 37432
* 16198 36889
= 37434 37424
= 36889 1
+ 27252 51
+ 37078 51
= 37438 1
+ 1 27319
spec 14575 26305 14577
+ 1 27364
+ 5 27366
= 37443 8
refl 37442
law 37445
subst 37444 27364 27319 27365 37446
spec 37110 51 37111
subst 37439 37442 37440 37447 37448
subst 37439 37440 37270 37441 37449
s 27252
= 1 37438
+ 27252 0
s 37453
+ 37078 0
s 37455
= 37456 208
add0 27252
law 37458
refl 37454
law 37460
subst 37457 37453 27252 37459 37461
addS 27252 0
law 37463
subst 37439 37454 37451 37462 37464
refl 37437
law 37466
subst 37452 37437 37451 37465 37467
= 36889 208
= 36888 1
* 246 1
* 5043 5
= 37472 1
+ 55 26305
+ 247 454
= 37475 27272
refl 37474
law 37477
subst 37476 55 1 3545 37478
spec 5046 1 13487
subst 37473 37474 27252 37479 37480
= 36888 64
refl 37431
law 37483
subst 37482 208 246 3552 37484
subst 37470 37471 27252 37481 37485
refl 37432
law 37487
subst 37469 37431 27252 37486 37488
subst 37436 37451 37437 37468 37489
subst 37436 37437 37270 37450 37490
refl 37433
law 37492
subst 37435 37432 37270 37491 37493
* 1 36889
= 36890 37495
* 16187 37432
refl 37497
law 37498
subst 37496 16187 10300 16273 37499
subst 36891 37433 37271 37494 37500
subst 36891 37271 36899 37430 37501
subst 36891 36899 36901 37269 37502
subst 36887 208 5 26037 37503
mp 36881 36882 37504
intro 37505
mp 36878 3468 37506
intro 37507
gen 37508
mp 211 26030 37509
intro 37510
dne 37511
intro 37512
gen 37513
mp 462 36872 37514
intro 37515
spec 213 1 3468
mp 207 37517 25892
intro 37518
gen 37519
mp 453 37516 37520
intro 37521
imp 440 89
all 37523
= 32619 17
imp 37525 89
all 37526
imp 37527 89
imp 37528 89
imp 726 37529
imp 37530 89
imp 37531 89
all 37532
imp 37533 89
spec 430 13536 3468
spec 37534 17 37535
imp 734 89
all 37537
imp 37538 89
spec 37537 1 3468
imp 32626 734
* 496 1
+ 37542 5
= 37543 281
imp 37544 89
all 37545
imp 37546 89
imp 37547 89
imp 30203 37548
imp 37549 89
imp 37550 30212
all 37551
= 433 629
imp 37553 89
all 37554
imp 37555 89
imp 37556 89
imp 271 37557
imp 37558 89
= 629 273
imp 37560 89
all 37561
imp 37562 89
imp 37563 89
imp 271 37564
imp 37565 89
imp 37559 37566
all 37567
all 37568
spec 444 127 3468
spec 37569 17 37570
spec 37552 5 37571
spec 37541 1 37572
mp 440 37573 3468
mp 280 37540 37574
intro 37575
mp 37539 3468 37576
intro 37577
gen 37578
mp 37524 37536 37579
intro 37580
dne 37581
gen 37582
gen 37583
gen 37584
mp 451 37522 37585
intro 37586
mp 439 3468 32765
intro 37588
dne 37589
mp 271 3468 37590
mp 437 3468 3468
intro 37592
intro 37593
mp 439 3468 37594
intro 37595
dne 37596
spec 575 1 3468
= 1 32778
subst 37599 433 142 3468 32786
subst 4472 433 273 32787 37600
mp 274 37598 37601
intro 37602
mp 577 3468 37603
intro 37604
gen 37605
mp 436 37597 37606
intro 37607
dne 37608
mp 277 37591 37609
intro 37610
intro 37611
gen 37612
gen 37613
gen 37614
gen 37615
mp 445 37587 37616
intro 37617
= 419 183
imp 37619 89
all 37620
imp 37621 89
imp 37622 89
imp 417 37623
imp 37624 89
imp 37625 89
all 37626
imp 37627 89
imp 429 37628
all 37629
= 26038 0
imp 37631 89
all 37632
imp 37633 89
imp 37634 89
imp 5163 37635
imp 37636 89
imp 37637 89
all 37638
imp 37639 89
ind 429
+ 58 0
= 37642 0
imp 37643 89
all 37644
imp 37645 89
imp 37646 89
imp 350 37647
imp 37648 89
spec 37638 0 3468
mp 350 3468 36206
* 208 0
+ 37652 0
= 37653 0
spec 37644 0 3468
* 6 0
+ 37656 0
= 37657 1
mul0 208
law 37659
add0 37652
law 37661
subst 37658 37652 0 37660 37662
mp 37654 37655 37663
intro 37664
mp 37646 37651 37665
intro 37666
mp 37649 37650 37667
intro 37668
mp 37640 37641 37669
+ 681 5
= 37671 413
imp 37672 89
all 37673
imp 37674 89
imp 37675 89
imp 19247 37676
imp 37677 89
imp 37678 89
all 37679
imp 37680 89
mp 423 3468 3468
intro 37682
intro 37683
mp 425 3468 37684
intro 37685
dne 37686
+ 32816 5
= 37688 671
imp 37689 89
all 37690
imp 37691 89
imp 37692 89
imp 26064 37693
imp 37694 89
imp 37695 89
all 37696
imp 37697 89
= 6 413
imp 37699 89
= 16625 671
imp 37701 89
all 37702
imp 37703 89
+ 681 183
= 37705 413
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
imp 37704 37710
imp 37711 89
spec 37696 6 3468
imp 12839 89
imp 37714 16650
imp 3507 37715
spec 225 6 3468
spec 37716 413 37717
mp 31988 37718 3468
mp 37700 37719 3468
mp 37704 3468 37720
+ 418 6
= 37722 183
spec 37707 1 3468
+ 678 183
= 37725 1
s 419
s 32808
= 37728 208
refl 37727
law 37730
subst 37729 419 17 3468 37731
addS 418 5
law 37733
subst 37726 37727 183 37732 37734
mp 37723 37724 37735
intro 37736
mp 37709 37721 37737
intro 37738
mp 37712 37713 37739
intro 37740
mp 37698 3468 37741
intro 37742
+ 681 0
= 37744 413
imp 37745 89
all 37746
imp 37747 89
imp 37748 89
imp 22547 37749
imp 37750 89
spec 37696 0 3468
spec 350 127 3468
mp 22547 3468 37753
* 413 208
+ 37755 0
= 37756 183
spec 37746 208 3468
+ 33223 0
= 37759 1
+ 418 413
= 33070 1
+ 64 1
+ 64 183
= 37763 37764
= 1 671
subst 12813 6 413 3468 12815
refl 413
law 37768
subst 37766 413 6 37767 37769
+ 58 6
refl 37771
law 37772
subst 37765 6 413 37770 37773
subst 37762 37722 183 37735 37774
mulS 413 1
law 37776
add0 37755
law 37778
subst 37760 37755 37761 37777 37779
subst 37760 37761 183 37775 37780
mp 37757 37758 37781
intro 37782
mp 37748 37754 37783
intro 37784
mp 37751 37752 37785
intro 37786
mp 37698 3468 37787
intro 37788
mp 37700 37743 37789
intro 37790
dne 37791
mp 37698 3468 37792
intro 37793
gen 37794
mp 422 37687 37795
intro 37796
dne 37797
intro 37798
mp 425 3468 32962
intro 37800
dne 37801
mp 417 37799 37802
mp 37681 3468 37803
intro 37804
gen 37805
mp 428 3468 37806
intro 37807
dne 37808
intro 37809
gen 37810
mp 37630 37670 37811
gen 37812
mp 431 37618 37813
intro 37814
imp 27189 398
imp 359 37816
all 37817
imp 37818 402
imp 37819 89
imp 37820 89
imp 359 37821
imp 37822 89
imp 37823 89
all 37824
imp 37825 89
imp 410 37826
all 37827
imp 1744 398
imp 359 37829
all 37830
imp 37831 215
imp 37832 89
imp 37833 89
imp 359 37834
imp 37835 89
imp 37836 89
all 37837
imp 37838 89
ind 410
= 59 183
imp 37841 89
all 37842
imp 37843 89
imp 1744 37844
imp 359 37845
all 37846
imp 117 89
imp 37847 37848
imp 37849 89
imp 37850 89
imp 350 37851
imp 37852 89
spec 37837 208 3468
= 246 0
imp 37855 89
all 37856
imp 37857 89
spec 196 0 3468
spec 4185 1 4186
spec 4184 0 37860
mp 359 37861 3468
mp 1744 37862 3468
mp 37858 37859 37863
intro 37864
dne 37865
intro 37866
intro 37867
gen 37868
mp 37847 3468 37869
mp 117 37870 7096
intro 37871
mp 37850 37651 37872
intro 37873
mp 37853 37854 37874
intro 37875
mp 37839 37840 37876
= 8 671
imp 37878 89
all 37879
imp 37880 89
imp 37881 398
imp 359 37882
all 37883
imp 37884 26570
imp 37885 89
imp 37886 89
imp 359 37887
imp 37888 89
imp 37889 89
all 37890
imp 37891 89
* 5 183
= 246 37893
imp 37894 89
all 37895
imp 37896 89
* 17 413
= 59 37898
imp 37899 89
all 37900
imp 37901 89
imp 27189 37902
imp 359 37903
all 37904
= 128 37893
imp 37906 89
all 37907
imp 37908 89
imp 37909 89
imp 37905 37910
imp 37911 89
imp 37912 89
imp 37897 37913
imp 37914 89
spec 37890 27311 3468
spec 366 1 3468
spec 365 6 37917
mp 359 37918 3468
spec 350 5 3468
mp 25911 37919 37920
mp 37897 3468 37921
imp 12813 89
spec 18515 183 18517
imp 478 289
imp 359 37925
spec 37926 1 3468
mp 359 37927 3468
spec 381 17 19248
spec 224 183 26840
mp 27189 37930 3468
mp 37923 37931 3468
mp 417 37929 37932
mp 394 37928 37933
mp 398 37924 37934
mp 37902 3468 37935
intro 37936
= 64 37893
spec 37900 5 3468
= 4411 37898
subst 1170 1 183 3468 5006
* 1 413
= 418 37942
spec 66 183 3468
spec 37943 5 37944
subst 37940 183 1 37941 37945
mp 37938 37939 37946
intro 37947
mp 37902 3468 37948
intro 37949
mp 37923 37937 37950
intro 37951
dne 37952
intro 37953
intro 37954
gen 37955
mp 37905 3468 37956
= 8 37893
imp 37958 89
all 37959
imp 37960 89
spec 27773 1 27774
spec 24203 27311 37962
mp 136 37963 3468
spec 389 1 3468
spec 388 6 37965
mp 25911 37966 37920
mp 37961 37964 37967
mp 37909 37957 37968
intro 37969
mp 37912 37922 37970
intro 37971
mp 37915 37916 37972
intro 37973
intro 37974
mp 136 3468 3468
intro 37976
intro 37977
mp 403 3468 37978
intro 37979
dne 37980
mp 136 37975 37981
intro 37982
mp 401 3468 3468
intro 37984
intro 37985
mp 403 3468 37986
intro 37987
dne 37988
mp 401 37983 37989
intro 37990
mp 404 3468 3468
intro 37992
intro 37993
mp 406 3468 37994
intro 37995
dne 37996
mp 404 37991 37997
intro 37998
mp 406 3468 31954
intro 38000
dne 38001
mp 359 37999 38002
intro 38003
mp 407 38004 3468
mp 37892 3468 38005
intro 38006
gen 38007
mp 409 3468 38008
intro 38009
dne 38010
intro 38011
gen 38012
mp 37828 37877 38013
gen 38014
mp 412 37815 38015
intro 38016
+ 18530 1
= 38018 69
imp 38019 89
all 38020
imp 38021 89
= 25 18530
imp 38023 89
all 38024
imp 38025 89
= 128 5077
imp 38027 89
all 38028
imp 38029 89
+ 5077 1
= 38031 5
imp 38032 89
all 38033
imp 38034 89
imp 38035 136
imp 38030 38036
spec 24204 9726 24205
spec 38037 59 38038
= 5 9726
spec 28126 9726 28127
= 1 18530
refl 9726
law 38043
subst 38042 9726 5 9727 38044
mp 38040 38041 38045
mp 38026 38039 38046
= 38031 163
imp 38048 89
all 38049
imp 38050 89
imp 359 38051
imp 4418 38052
= 162 1777
imp 38054 89
all 38055
imp 38056 89
imp 123 38057
imp 24258 38058
all 38059
spec 26564 5 26565
spec 38060 51 38061
spec 38053 1 38062
mp 6140 38063 19158
mp 359 38064 3468
mp 38022 38047 38065
intro 38066
gen 38067
gen 38068
mp 390 38017 38069
intro 38070
+ 4340 1
= 38072 3525
imp 38073 89
all 38074
imp 38075 89
= 14318 18
imp 38077 89
all 38078
imp 38079 89
imp 38080 20480
all 38081
spec 181 5 3468
spec 38082 1 38083
spec 179 51 38084
= 184 3525
imp 38086 89
all 38087
imp 38088 89
= 38072 183
imp 38090 89
all 38091
imp 38092 89
+ 4345 1
= 38094 413
imp 38095 89
all 38096
imp 38097 89
= 38094 5
imp 38099 89
all 38100
imp 38101 89
imp 3507 38102
imp 38098 38103
+ 14305 1
= 38105 17
imp 38106 89
all 38107
imp 38108 89
= 38105 5
imp 38110 89
all 38111
imp 38112 89
imp 123 38113
imp 38109 38114
all 38115
spec 140 3525 3468
spec 38116 6 38117
spec 38104 3522 38118
= 3525 6
imp 12844 38102
spec 125 3525 3468
spec 38121 6 38122
subst 12813 6 5043 12857 12815
subst 12844 5043 6 38124 12842
mp 38120 38123 38125
mp 38093 38119 38126
= 7 3525
imp 38128 89
all 38129
imp 38130 89
spec 26414 3522 26415
mp 188 38132 3468
= 208 3522
spec 3517 3522 3518
subst 3526 3522 246 3524 3542
subst 3516 246 3522 38136 3552
mp 38134 38135 38137
mp 38131 38133 38138
mp 38089 38127 38139
mp 38076 38085 38140
intro 38141
gen 38142
gen 38143
mp 383 38071 38144
intro 38145
= 1779 463
imp 38147 89
all 38148
imp 38149 89
* 127 64
= 38151 69
spec 38148 64 3468
* 142 6095
= 38154 1
* 368 5
* 1777 17
= 38157 4411
refl 38156
law 38159
subst 38158 368 17 3468 38160
= 1 38157
spec 19075 5 19076
subst 38162 38156 38151 38163 38160
subst 38155 38156 69 38161 38164
mp 38152 38153 38165
intro 38166
mp 38150 3468 38167
intro 38168
gen 38169
mp 371 3468 38170
intro 38171
dne 38172
intro 38173
gen 38174
gen 38175
gen 38176
mp 380 38146 38177
intro 38178
+ 1415 1
= 38180 69
imp 38181 89
all 38182
imp 38183 89
= 38180 5
imp 38185 89
all 38186
imp 38187 89
imp 38188 359
imp 1419 38189
spec 4185 1415 4186
spec 38190 59 38191
= 51 1415
spec 27625 1415 27626
mp 38193 38194 27424
mp 1419 38192 38195
= 38180 163
imp 38197 89
all 38198
imp 38199 89
imp 359 38200
imp 604 38201
= 33492 1777
imp 38203 89
all 38204
imp 38205 89
imp 123 38206
imp 474 38207
all 38208
spec 33507 5 33508
spec 38209 51 38210
spec 38202 1 38211
mp 355 38212 3468
mp 359 38213 3468
mp 38184 38196 38214
intro 38215
intro 38216
gen 38217
gen 38218
mp 367 38179 38219
intro 38220
gen 25917
mp 351 38221 38222
intro 38223
= 0 254
imp 38225 89
all 38226
imp 38227 89
imp 38228 89
imp 252 38229
imp 38230 89
= 0 304
imp 38232 89
all 38233
imp 38234 89
imp 38235 89
imp 302 38236
imp 38237 89
imp 2723 38238
= 0 318
imp 38240 89
all 38241
imp 38242 89
imp 38243 89
imp 317 38244
imp 38245 89
imp 27580 38246
imp 38247 89
imp 38239 38248
imp 38249 89
imp 32016 38250
imp 265 38251
all 38252
all 38253
imp 38231 89
imp 38254 38255
imp 38256 89
imp 38257 89
imp 38231 38258
imp 38259 89
imp 38260 89
all 38261
imp 38262 89
spec 343 0 3468
* 51 0
s 38265
= 246 38266
imp 38267 89
all 38268
imp 38269 89
* 1 38266
+ 38271 0
= 0 38272
imp 38273 89
all 38274
imp 38275 89
imp 38276 89
imp 38270 38277
imp 38278 89
* 183 0
s 38280
= 7 38281
imp 38282 89
all 38283
imp 38284 89
* 1 38281
+ 38286 5
= 0 38287
imp 38288 89
all 38289
imp 38290 89
imp 38291 89
imp 38285 38292
imp 38293 89
* 296 0
s 38295
= 295 38296
imp 38297 89
all 38298
imp 38299 89
* 1 38296
+ 38301 6
= 0 38302
imp 38303 89
all 38304
imp 38305 89
imp 38306 89
imp 38300 38307
imp 38308 89
imp 897 38309
= 7 38296
imp 38311 89
all 38312
imp 38313 89
+ 38301 5
= 0 38315
imp 38316 89
all 38317
imp 38318 89
imp 38319 89
imp 38314 38320
imp 38321 89
imp 898 38322
imp 38323 89
imp 38310 38324
imp 38325 89
imp 38294 38326
imp 265 38327
all 38328
all 38329
imp 38279 89
imp 38330 38331
imp 38332 89
imp 38333 89
imp 38279 38334
imp 38335 89
spec 38261 0 3468
= 5055 38266
spec 38268 0 3468
= 1 38266
= 38266 208
mul0 51
law 38342
refl 38266
law 38344
subst 38341 38265 0 38343 38345
subst 38340 38266 51 38346 38345
subst 27420 51 38266 38347 5059
mp 38338 38339 38348
intro 38349
mp 38270 3468 38350
* 0 38266
+ 38352 0
= 0 38353
spec 38274 0 3468
= 1 38353
= 38353 1
= 38353 3528
= 38352 1
* 0 51
spec 49 51 3468
= 38352 48
refl 38352
law 38363
subst 38362 38266 51 38346 38364
subst 38359 38360 0 38361 38365
refl 38353
law 38367
subst 38358 38352 0 38366 38368
subst 38357 9598 0 9603 38369
subst 38356 38353 0 38370 38368
mp 38354 38355 38371
intro 38372
mp 38276 38351 38373
intro 38374
mp 38279 3468 38375
mp 38330 3468 32039
mp 38279 38377 38375
intro 38378
mp 38333 38376 38379
intro 38380
mp 38336 38337 38381
intro 38382
mp 38263 38264 38383
intro 38384
gen 38385
mp 346 38224 38386
intro 38387
= 236 235
= 235 18945
imp 38390 19290
imp 20388 38391
= 18945 236
imp 38393 1820
imp 20480 38394
all 38395
spec 241 5 3468
spec 38396 17 38397
spec 38392 1 38398
mp 490 38399 26574
= 1 15182
refl 235
law 38402
subst 38401 235 236 3468 38403
mp 38389 38400 38404
subst 1589 5 17 38405 3664
mp 37 3468 38406
intro 38407
= 18945 235
imp 38409 4226
imp 147 38410
* 142 208
= 38412 236
imp 38413 23025
imp 20413 38414
all 38415
spec 241 17 3468
spec 38416 5 38417
spec 38411 1 38418
mp 132 38419 3468
mp 237 38420 3468
mp 37 3468 38421
intro 38422
mp 26569 38408 38423
intro 38424
dne 38425
intro 38426
gen 38427
gen 38428
gen 38429
mp 245 38388 38430
intro 38431
= 27311 0
= 142 143
= 1 24437
refl 4350
law 38436
subst 38435 4350 127 23533 38437
subst 38434 0 1 8622 38438
subst 4227 128 17 3468 38439
intro 38440
= 37763 0
= 6096 0
imp 38443 206
spec 233 64 3468
spec 38444 1 38445
+ 6095 5
= 38447 1
= 1 37893
mulS 1 5
law 38450
refl 27311
law 38452
subst 38449 27311 37763 38451 38453
subst 38448 27311 0 3468 38454
mp 38442 38446 38455
mp 206 38441 38456
intro 38457
+ 15182 27311
+ 15182 0
= 38459 38460
+ 1 37893
= 38462 3528
= 37893 0
imp 38463 38464
+ 1 37898
= 38466 13
= 37898 5
imp 38467 38468
all 38469
spec 46 27311 3468
spec 38470 0 38471
spec 38465 15182 38472
* 142 183
+ 38474 37893
= 38475 1
* 128 6
* 14317 183
= 38478 1
* 17 6
* 127 183
= 38481 1
+ 38474 0
= 1 38483
add0 15182
law 38485
refl 38460
law 38487
subst 38484 38460 15182 38486 38488
= 1 38474
refl 15182
law 38491
subst 38490 15182 38480 3468 38492
subst 38482 15182 38460 38489 38493
= 38478 15184
refl 38477
law 38496
subst 38495 128 17 3468 38497
subst 38479 38480 38460 38494 38498
+ 4376 127
+ 64 38500
+ 1 38501
= 1 38478
* 4341 5043
* 14570 4337
= 38505 1
+ 15198 38500
+ 15200 1
= 38508 15313
spec 22 64 14588
spec 38509 38500 38510
* 127 5043
+ 15233 38512
* 142 4337
+ 15236 38514
= 38515 1
+ 15198 38512
+ 15200 38514
= 38518 38508
= 38514 1
spec 14546 4376 14547
+ 5077 163
+ 5079 161
= 38523 1
+ 127 163
+ 142 161
= 38526 143
refl 38525
law 38528
subst 38527 163 4376 16279 38529
= 38523 29968
refl 38522
law 38532
subst 38531 5077 127 5008 38533
subst 38524 38525 13470 38530 38534
spec 5096 5 5102
subst 38520 38522 13470 38535 38536
subst 38520 13470 38500 38521 38537
refl 38517
law 38539
subst 38519 38512 38500 38538 38540
+ 1 38514
= 38515 38542
refl 38513
law 38544
subst 38543 15233 15198 15255 38545
subst 38516 38517 38507 38541 38546
* 14570 1
+ 59 1779
= 38548 38549
spec 79 127 34000
spec 38550 5043 38551
subst 38506 38513 38507 38547 38552
subst 38506 38507 38502 38511 38553
* 4341 6
* 14570 183
= 38556 38548
refl 38555
law 38558
subst 38557 6 5043 12857 38559
subst 38495 128 4341 14548 38497
subst 38479 38555 38504 38560 38561
subst 38479 38504 38502 38554 38562
subst 38503 38477 38502 38563 38497
+ 38500 15198
+ 2475 142
+ 38566 15200
= 38567 1
+ 64 127
+ 1 38569
+ 4376 38570
+ 6095 142
+ 5 38572
+ 2475 38573
= 38574 1
+ 4376 38569
+ 1 38576
+ 2475 38572
+ 5 38578
= 38579 8
+ 2475 6096
+ 6095 4390
= 38581 38582
spec 16224 64 16225
spec 38583 127 38584
refl 38577
law 38586
subst 38580 38576 38501 38585 38587
spec 16224 1 16225
spec 35735 38569 38589
subst 38575 38577 38502 38588 38590
+ 127 15198
+ 4376 38592
+ 142 15200
+ 2475 38594
= 38595 4390
= 38594 1
+ 127 64
+ 1 38598
+ 142 6095
+ 5 38600
= 38601 8
spec 14546 64 14547
refl 38599
law 38604
subst 38602 38598 38569 38603 38605
spec 14300 64 34307
subst 38597 38599 38570 38606 38607
refl 38593
law 38609
subst 38596 38592 38570 38608 38610
+ 38566 1
+ 2475 143
= 38612 38613
+ 3042 5
+ 38615 1
= 38616 16221
all 38617
spec 23 4376 3468
spec 38618 127 38619
spec 38614 15198 38620
subst 38568 38593 38571 38611 38621
subst 38568 38571 38502 38591 38622
+ 38500 27311
+ 38566 37893
= 38625 38612
= 37893 1
= 37893 59
subst 38628 6 5043 12857 38453
subst 38627 15233 15198 15255 38629
refl 38624
law 38631
subst 38626 27311 15198 38630 38632
= 38475 38462
= 38474 1
= 38474 1779
subst 38636 6 5043 12857 38492
subst 38635 38512 38500 38538 38637
refl 38459
law 38639
subst 38634 15182 38500 38638 38640
subst 38476 38624 38565 38633 38641
subst 38476 38565 38502 38623 38642
subst 38476 38502 38477 38564 38643
subst 38476 38477 38460 38499 38644
mp 38461 38473 38645
mp 38433 38458 38646
mp 4226 3468 38647
intro 38648
gen 38649
mp 131 3468 38650
intro 38651
dne 38652
intro 38653
intro 38654
gen 38655
gen 38656
gen 38657
mp 242 38432 38658
intro 38659
= 18113 0
= 208 0
imp 38661 38662
imp 232 38663
all 38664
= 3528 0
imp 38666 21178
ind 232
mp 38667 38668 21191
= 9 0
nz 8
law 38671
addS 5 1
law 38673
subst 18115 18113 9 38674 18119
subst 18112 18113 0 3468 38675
mp 38670 38672 38676
intro 38677
dne 38678
intro 38679
intro 38680
gen 38681
mp 38665 38669 38682
gen 38683
mp 234 38660 38684
intro 38685
spec 24074 1 24075
spec 3509 5 38687
spec 30775 1 30776
mp 123 38689 3468
mp 202 38690 3468
mp 201 38688 38691
mp 219 38692 3468
mp 24144 24145 38693
intro 38694
dne 38695
intro 38696
intro 38697
gen 38698
gen 38699
mp 230 38686 38700
intro 38701
mp 207 37517 3468
spec 977 1 3468
+ 671 5
= 38705 1
= 1 148
refl 150
law 38708
subst 38707 150 17 3468 38709
subst 1663 17 150 38710 4236
= 38705 143
+ 14257 1
+ 14293 5
= 38714 1
+ 14293 1
= 38716 14553
spec 10305 127 10306
spec 38717 1 38718
subst 38715 14296 14537 14551 38719
= 38705 13
refl 775
law 38722
subst 38721 413 14257 29995 38723
subst 38706 38713 14537 38720 38724
subst 38706 14537 14534 14568 38725
subst 38712 208 5 26037 38726
subst 38706 150 17 38711 38727
mp 3500 38704 38728
intro 38729
mp 979 3468 38730
intro 38731
gen 38732
mp 211 38703 38733
intro 38734
dne 38735
mp 3503 3468 38736
intro 38737
= 127 128
subst 38739 0 1 8622 13939
subst 3655 25 5 3468 38740
mp 37 3468 38741
intro 38742
dne 38743
mp 3503 3468 38744
intro 38745
mp 207 38738 38746
intro 38747
dne 38748
mp 3503 3468 38749
intro 38750
gen 38751
mp 122 3468 38752
intro 38753
dne 38754
intro 38755
intro 38756
gen 38757
gen 38758
mp 226 38702 38759
intro 38760
= 8 183
imp 38762 89
all 38763
imp 38764 89
imp 1423 38765
all 38766
imp 221 38767
all 38768
imp 112 89
imp 38770 1744
all 38771
ind 221
mp 112 3468 4158
intro 38774
dne 38775
intro 38776
gen 38777
mp 38772 38773 38778
spec 189 17 16756
spec 26571 1 3468
imp 745 25097
spec 190 17 3468
spec 38782 1 38783
mp 136 38784 3468
subst 4292 208 5 26037 38785
mp 3503 3468 38786
intro 38787
mp 402 38781 38788
mp 394 38780 38789
subst 37881 208 5 26037 38790
mp 19167 3468 38791
intro 38792
gen 38793
mp 211 38703 38794
intro 38795
dne 38796
mp 38765 3468 38797
intro 38798
spec 112 6 3468
subst 27189 0 1 8622 38800
mp 38765 3468 38801
intro 38802
mp 207 38799 38803
intro 38804
dne 38805
intro 38806
gen 38807
intro 38808
gen 38809
mp 38769 38779 38810
mp 222 38761 38811
intro 38812
imp 38662 89
= 6 208
imp 38815 89
all 38816
imp 38817 89
imp 38814 38818
imp 213 38819
all 38820
imp 21178 89
= 0 208
imp 38823 89
all 38824
imp 38825 89
imp 38822 38826
ind 213
mp 21178 3468 3670
intro 38829
dne 38830
intro 38831
mp 38827 38828 38832
spec 38816 1 3468
mp 28524 38834 28527
intro 38835
intro 38836
intro 38837
gen 38838
mp 38821 38833 38839
mp 214 38813 38840
intro 38841
mp 201 38688 3468
spec 124 5 8791
mp 1170 38844 23507
mp 219 38843 38845
mp 24144 24145 38846
intro 38847
intro 38848
gen 38849
gen 38850
mp 205 38842 38851
intro 38852
nz 1
law 38854
= 18113 3530
= 15368 3528
imp 38857 16669
+ 1 183
= 38859 13
= 183 5
imp 38860 38861
all 38862
spec 46 208 3468
spec 38863 0 38864
spec 38858 5 38865
subst 36213 5 3530 13943 3468
subst 18116 15302 7 36223 18121
subst 18116 7 3530 38867 38868
mp 38856 38866 38869
mp 38662 38855 38870
mp 89 3468 38871
intro 38872
gen 38873
mp 194 3468 38874
intro 38875
dne 38876
intro 38877
gen 38878
mp 197 38853 38879
intro 38880
spec 25126 1 3468
+ 413 5
= 38883 208
subst 1589 5 25 20866 3664
= 38883 1
+ 51 42
s 25
s 150
= 1 38889
= 38889 1
+ 42 51
+ 1919 51
= 38893 1
+ 1 4337
spec 14575 17 14577
+ 1 4340
+ 5 4345
= 38898 8
refl 38897
law 38900
subst 38899 4340 4337 4344 38901
= 24146 15216
spec 22 17 14588
spec 38903 51 38904
subst 38894 38897 38895 38902 38905
subst 38894 38895 38887 38896 38906
s 42
= 1 38893
+ 42 0
s 38910
+ 1919 0
s 38912
= 38913 208
add0 42
law 38915
refl 38911
law 38917
subst 38914 38910 42 38916 38918
addS 42 0
law 38920
subst 38894 38911 38908 38919 38921
refl 38892
law 38923
subst 38909 38892 38908 38922 38924
= 38889 208
refl 38888
law 38927
subst 38926 25 42 23711 38928
subst 38891 38908 38892 38925 38929
subst 38891 38892 38887 38907 38930
subst 38890 38888 38887 38931 38928
+ 14257 5
= 38933 1
+ 51 150
= 38935 246
refl 15227
law 38937
subst 38936 25 42 23711 38938
= 38713 14296
spec 10305 17 10306
spec 38940 1 38941
subst 38934 15227 38887 38939 38942
= 38883 13
refl 184
law 38945
subst 38944 183 4337 4372 38946
subst 38886 15226 38887 38943 38947
subst 38886 38887 38888 38932 38948
subst 38884 25 5 38885 38949
mp 185 38882 38950
intro 38951
mp 25128 3468 38952
intro 38953
gen 38954
mp 122 3468 38955
intro 38956
dne 38957
intro 38958
gen 38959
gen 38960
mp 191 38881 38961
intro 38962
spec 145 1 3468
+ 128 5
= 38965 18
= 14318 128
= 14317 127
imp 38967 38968
= 24273 8
= 20826 5
imp 38970 38971
all 38972
spec 40 128 3468
spec 38973 17 38974
spec 38969 5 38975
+ 14317 17
= 38977 1
+ 1 1919
+ 148 5
= 1 38980
= 38980 1
+ 1858 5
= 38983 1
+ 5 4341
spec 32 127 15220
+ 17 14317
= 38987 25
refl 15216
law 38989
subst 38988 128 4341 14548 38990
+ 17 143
= 24155 38992
spec 22091 127 22092
spec 38993 1 38994
subst 38984 15216 38985 38991 38995
subst 38984 38985 38979 38986 38996
= 38980 13
refl 174
law 38999
subst 38998 150 1919 23993 39000
subst 38982 24146 38979 38997 39001
subst 38981 174 38979 39002 39000
+ 4341 5
+ 14570 17
= 39005 1
+ 1 150
+ 5 148
= 39008 8
refl 39007
law 39010
subst 39009 150 1919 23993 39011
spec 14587 5 14589
subst 39006 39007 38979 39012 39013
= 38977 42
refl 38965
law 39016
subst 39015 128 4341 14548 39017
subst 38978 39004 38979 39014 39018
subst 38978 38979 174 39003 39019
subst 38978 174 18 3468 39020
mp 38966 38976 39021
mp 129 38964 39022
intro 39023
mp 147 3468 39024
intro 39025
gen 39026
mp 177 3468 39027
intro 39028
dne 39029
intro 39030
gen 39031
gen 39032
gen 39033
mp 182 38963 39034
intro 39035
= 29899 161
imp 39037 89
all 39038
imp 39039 89
= 29911 11935
imp 39041 89
all 39042
imp 39043 89
+ 4376 1779
+ 11935 39045
= 39046 161
spec 39042 39045 3468
+ 2475 64
+ 11318 39049
= 39050 4162
= 1 24285
refl 586
law 39053
subst 39052 586 142 3468 39054
subst 7396 142 586 39055 7703
* 24285 5
+ 2475 39057
+ 11318 39058
* 24285 1
= 39059 39060
= 1 14317
subst 39062 128 17 3468 14390
subst 1663 17 128 39063 4236
= 39059 1
+ 4376 3042
+ 5531 39066
+ 64 39067
* 586 128
* 24285 14317
= 1 39070
= 39070 1
* 24050 4341
+ 17 281
* 39074 14570
= 39075 1
+ 64 4376
+ 5531 3042
+ 39077 39078
+ 6095 2475
+ 20065 5493
+ 39080 39081
= 39082 1
+ 4376 39078
+ 64 39084
+ 2475 39081
+ 6095 39086
= 39087 6096
+ 2475 24567
+ 20065 4390
= 39089 39090
spec 16224 5531 16225
spec 39091 3042 39092
refl 39085
law 39094
subst 39088 39084 39067 39093 39095
+ 39080 1
= 39097 38582
spec 15356 4376 15357
spec 39098 39078 39099
subst 39083 39085 39068 39096 39100
* 5 4341
* 479 4341
+ 39102 39103
* 17 14570
* 281 14570
+ 39105 39106
= 39107 1
+ 39077 39103
+ 39080 39106
= 39110 39097
= 39106 1
+ 1862 11935
+ 2016 11318
= 39114 1
+ 5531 11935
+ 20065 11318
= 39117 24567
refl 39116
law 39119
subst 39118 11935 3042 11938 39120
+ 1 11318
= 39114 39122
refl 39113
law 39124
subst 39123 1862 5531 12000 39125
subst 39115 39116 39078 39121 39126
spec 25715 1 25716
spec 14810 127 39128
subst 39112 39113 39078 39127 39129
refl 39109
law 39131
subst 39111 39103 39078 39130 39132
+ 1 39106
= 39107 39134
= 39105 1
+ 59 4376
+ 69 2475
= 39138 16211
refl 39137
law 39140
subst 39139 59 64 8459 39141
spec 21345 1 21346
spec 72 127 39143
subst 39136 39137 39077 39142 39144
refl 39104
law 39146
subst 39135 39102 39077 39145 39147
subst 39108 39109 39079 39133 39148
* 39074 1
+ 70 2018
= 39150 39151
* 150 1
+ 368 59
= 39153 39154
all 39155
spec 80 5 3468
spec 39156 479 39157
spec 39152 4341 39158
subst 39076 39104 39079 39149 39159
subst 39076 39079 39068 39101 39160
* 24050 128
* 39074 14317
= 39163 39150
refl 39162
law 39165
subst 39164 128 4341 14548 39166
* 1 14317
= 39070 39168
spec 23779 5 23780
refl 39069
law 39171
subst 39169 586 24050 39170 39172
subst 39072 39162 39073 39167 39173
subst 39072 39073 39068 39161 39174
subst 39071 39069 39068 39175 39172
+ 5531 4376
+ 64 39177
+ 3042 39178
+ 20065 2475
+ 6095 39180
+ 5493 39181
= 39182 1
+ 3042 39177
+ 64 39184
+ 5493 39180
+ 6095 39186
= 39187 6096
= 39186 1
+ 3042 4376
+ 5531 39190
+ 5493 2475
+ 20065 39192
= 39193 24567
+ 1 5493
= 6141 39195
spec 15 3042 3468
spec 39196 4376 39197
refl 39191
law 39199
subst 39194 39190 39066 39198 39200
+ 5493 24567
+ 20065 6141
= 39202 39203
+ 3031 8
+ 3031 1
+ 5 39206
= 39205 39207
all 39208
spec 34 3042 3468
spec 39209 5531 39210
spec 39204 4376 39211
subst 39189 39191 39067 39201 39212
refl 39185
law 39214
subst 39188 39184 39067 39213 39215
+ 5493 6096
+ 6095 6141
= 39217 39218
spec 39209 64 39210
spec 39219 39177 39220
subst 39183 39185 39068 39216 39221
* 586 1
+ 4376 39223
+ 3042 39224
+ 5493 39058
= 39226 6141
= 39058 1
+ 64 5531
+ 4376 39229
+ 6095 20065
+ 2475 39231
= 39232 1
+ 4376 5531
+ 64 39234
+ 2475 20065
+ 6095 39236
= 39237 6096
spec 16212 5531 16213
refl 39235
law 39240
subst 39238 39234 39177 39239 39241
spec 38583 5531 38584
subst 39233 39235 39178 39242 39243
= 39058 4390
= 39057 1
* 24050 1
* 39074 5
= 39248 1
+ 59 1862
+ 69 2016
= 39251 1
+ 64 1862
+ 6095 2016
= 39254 6096
refl 39253
law 39256
subst 39255 1862 5531 12000 39257
= 39251 25686
refl 39250
law 39260
subst 39259 59 64 8459 39261
subst 39252 39253 39229 39258 39262
spec 39152 1 39158
subst 39249 39250 39229 39263 39264
= 39057 64
refl 39223
law 39267
subst 39266 586 24050 39170 39268
subst 39246 39247 39229 39265 39269
refl 39224
law 39271
subst 39245 39223 39229 39270 39272
subst 39228 39230 39178 39244 39273
refl 39225
law 39275
subst 39227 39224 39178 39274 39276
+ 1 39058
= 39059 39278
+ 11935 39224
refl 39280
law 39281
subst 39279 11935 3042 11938 39282
subst 39065 39225 39179 39277 39283
subst 39065 39179 39068 39222 39284
subst 39065 39068 39069 39176 39285
subst 39061 128 17 39064 39286
subst 39051 586 142 39056 39287
mp 39047 39048 39288
intro 39289
mp 39044 3468 39290
intro 39291
gen 39292
mp 131 3468 39293
intro 39294
dne 39295
mp 39040 3468 39296
intro 39297
gen 39298
mp 146 3468 39299
intro 39300
dne 39301
intro 39302
intro 39303
gen 39304
gen 39305
gen 39306
gen 39307
mp 173 39036 39308
intro 39309
+ 2998 1
= 39311 148
imp 39312 89
all 39313
imp 39314 89
+ 1203 1
= 39316 2998
imp 39317 89
all 39318
imp 39319 89
+ 2998 8
= 39321 148
spec 39318 8 3468
+ 1203 18
= 39324 4341
= 39324 24286
= 39324 1
+ 5 14290
+ 1 39328
+ 586 128
+ 24285 14317
= 1 39331
= 39331 1
+ 24050 4341
+ 39074 14570
= 39335 1
+ 1 14290
+ 5 39337
spec 32 14290 15220
+ 479 4341
+ 5 39340
+ 281 14570
+ 17 39342
= 39343 25
= 39342 1
+ 1 2998
+ 5 1203
= 39347 8
spec 23779 127 23780
refl 39346
law 39350
subst 39348 2998 14290 39349 39351
+ 629 8
+ 5 23905
= 39353 39354
all 39355
spec 34 479 3468
spec 39356 1 39357
spec 14277 127 39358
subst 39345 39346 39337 39352 39359
refl 39341
law 39361
subst 39344 39340 39337 39360 39362
+ 39074 1
+ 17 14275
= 39364 39365
spec 22091 479 22092
spec 39366 4341 39367
subst 39336 39341 39338 39363 39368
subst 39336 39338 39329 39339 39369
+ 24050 128
+ 39074 14317
= 39372 39364
refl 39371
law 39374
subst 39373 128 4341 14548 39375
+ 1 14317
= 39331 39377
refl 39330
law 39379
subst 39378 586 24050 39170 39380
subst 39333 39371 39334 39376 39381
subst 39333 39334 39329 39370 39382
subst 39332 39330 39329 39383 39380
+ 14290 13
+ 24534 13019
= 39386 1
+ 1 24050
+ 127 39388
+ 5 39074
+ 142 39390
= 39391 1
+ 127 24050
+ 1 39393
+ 142 39074
+ 5 39395
= 39396 8
+ 142 25
= 39398 38992
spec 14558 5 14559
spec 39399 479 39400
refl 39394
law 39402
subst 39397 39393 39328 39401 39403
spec 14300 24050 34307
subst 39392 39394 39329 39404 39405
+ 479 13
+ 127 39407
+ 281 13019
+ 142 39409
= 39410 143
= 39409 1
+ 1 586
+ 5 24285
= 39414 8
refl 39413
law 39416
subst 39415 586 24050 39170 39417
spec 14277 5 39358
subst 39412 39413 39388 39418 39419
refl 39408
law 39421
subst 39411 39407 39388 39420 39422
+ 24534 1
+ 142 14275
= 39424 39425
= 25478 14555
all 39427
spec 23 127 3468
spec 39428 479 39429
spec 39426 13 39430
subst 39387 39408 39389 39423 39431
subst 39387 39389 39329 39406 39432
+ 14290 8
+ 24534 18
= 39435 39424
refl 39434
law 39437
subst 39436 8 13 15338 39438
+ 1 18
= 39324 39440
refl 39321
law 39442
subst 39441 2998 14290 39349 39443
subst 39327 39434 39385 39439 39444
subst 39327 39385 39329 39433 39445
subst 39327 39329 39330 39384 39446
subst 39326 128 17 39064 39447
subst 39325 586 142 39056 39448
mp 39322 39323 39449
intro 39450
mp 39320 3468 39451
intro 39452
gen 39453
mp 131 3468 39454
intro 39455
dne 39456
mp 39315 3468 39457
intro 39458
gen 39459
mp 146 3468 39460
intro 39461
dne 39462
intro 39463
intro 39464
gen 39465
gen 39466
gen 39467
gen 39468
mp 160 39310 39469
intro 39470
= 14298 17
spec 25114 8 3468
+ 479 18
= 39474 1
= 39474 13
= 1 20826
subst 39477 14317 127 3468 31641
subst 3079 127 14317 39478 4481
+ 1 14570
+ 20826 5
= 1 39481
= 39481 1
+ 24167 5
= 39484 1
+ 5 14545
spec 32 142 15220
+ 17 586
= 39488 25
spec 14265 1 14266
refl 14299
law 39491
subst 39489 143 14545 39490 39492
+ 17 14263
= 24168 39494
spec 22091 142 22092
spec 39495 1 39496
subst 39485 14299 39486 39493 39497
subst 39485 39486 39480 39487 39498
= 39481 13
spec 14265 5 14266
refl 14318
law 39502
subst 39500 14317 14570 39501 39503
subst 39483 14586 39480 39499 39504
subst 39482 14318 39480 39505 39503
+ 142 13
+ 479 13019
= 39508 1
+ 5 20826
= 39510 8
refl 39377
law 39512
subst 39511 14317 14570 39501 39513
spec 14278 1 14279
spec 14557 5 39515
subst 39509 39377 39480 39514 39516
= 39474 14263
refl 14298
law 39519
subst 39518 8 13 15338 39520
subst 39475 39507 39480 39517 39521
subst 39475 39480 14318 39506 39522
subst 39476 14317 127 39479 39523
subst 39475 128 17 39064 39524
mp 39472 39473 39525
intro 39526
mp 25116 3468 39527
intro 39528
gen 39529
mp 131 3468 39530
intro 39531
dne 39532
mp 20480 3468 39533
intro 39534
gen 39535
mp 131 3468 39536
intro 39537
dne 39538
intro 39539
intro 39540
gen 39541
gen 39542
gen 39543
mp 141 39471 39544
intro 39545
spec 121 0 3468
= 4348 1
subst 39548 5 1 3468 12847
mp 21184 39547 39549
intro 39550
intro 39551
gen 39552
gen 39553
mp 126 39546 39554
intro 39555
= 3522 208
spec 115 51 3468
subst 1168 208 246 3552 28527
subst 3527 246 208 39559 3524
mp 39557 39558 39560
intro 39561
gen 39562
mp 118 39556 39563
intro 39564
spec 110 1 3468
mp 3 39566 15055
intro 39567
gen 39568
mp 113 39565 39569
intro 39570
= 3528 1
spec 105 0 3468
mp 39572 39573 3534
intro 39574
gen 39575
mp 108 39571 39576
intro 39577
= 9143 0
spec 100 0 3468
mul0 1
law 39581
mp 39579 39580 39582
intro 39583
gen 39584
mp 103 39578 39585
intro 39586
spec 95 1 3468
mp 56 39588 3545
intro 39589
gen 39590
mp 98 39587 39591
intro 39592
spec 90 51 3468
mp 53 39594 9779
intro 39595
gen 39596
mp 93 39593 39597
intro 39598
* 69 208
* 17 236
= 39600 39601
imp 84 39602
all 39603
* 59 0
* 5 9143
= 39605 39606
ind 84
* 69 0
= 39609 1
= 15016 70
= 1 15015
refl 9143
law 39613
subst 39612 9143 0 39582 39614
subst 39611 0 9143 39615 15021
subst 3647 15015 39606 39616 15022
mul0 59
law 39618
subst 39610 0 39606 39617 39619
mp 39607 39608 39620
* 463 6
= 39622 1
+ 82 69
* 463 5
+ 39625 463
= 39626 1
+ 83 69
+ 36814 463
= 39629 1
+ 59 5
* 17 39631
+ 69 17
* 127 39633
= 39634 368
= 1 38480
mulS 5 1
law 39637
refl 236
law 39639
subst 39636 236 39631 39638 39640
refl 39632
law 39642
subst 39635 39631 236 39641 39643
= 1 39634
* 127 1616
+ 36814 368
= 39646 39647
spec 34687 59 34688
spec 39648 5 39649
subst 39645 39632 39628 39650 39643
subst 39630 39632 39601 39644 39651
= 39626 36030
refl 39624
law 39654
subst 39653 82 83 3468 39655
subst 39627 39628 39601 39652 39656
mulS 69 1
law 39658
subst 39623 39624 39601 39657 39659
intro 39660
gen 39661
mp 39604 39621 39662
gen 39663
gen 39664
mp 87 39599 39665
intro 39666
* 1232 5
= 39668 1
* 1 18
* 5 1232
= 39671 1
+ 4411 64
+ 4376 6095
= 39674 1
+ 70 64
+ 163 6095
= 39677 4272
spec 66 1 3468
spec 65 5 39679
refl 39676
law 39681
subst 39678 64 59 39680 39682
= 39674 13545
spec 65 17 39679
refl 39673
law 39686
subst 39684 4411 70 39685 39687
subst 39675 39676 77 39683 39688
* 5 128
+ 4376 59
= 39690 39691
spec 73 17 15252
spec 39692 5 39693
subst 39672 39673 77 39689 39694
* 1232 1
* 1 1232
= 39696 39697
spec 66 18 3468
spec 39698 1 39699
subst 39669 39670 77 39695 39700
gen 39701
gen 39702
gen 39703
mp 81 39667 39704
intro 39705
* 17 18113
+ 69 235
= 39707 39708
imp 72 39709
all 39710
* 5 3528
+ 59 15015
= 39712 39713
ind 72
* 17 3530
= 39716 1
+ 59 0
+ 69 0
= 39719 1616
refl 39718
law 39721
subst 39720 0 15015 15022 39722
= 1 39719
add0 59
law 39725
subst 39724 39718 59 39726 39722
subst 8501 39718 39713 39723 39727
= 39716 70
refl 39712
law 39730
subst 39729 3528 1 3534 39731
subst 39717 59 39713 39728 39732
mp 39714 39715 39733
* 127 18114
= 39735 1
* 17 9
* 127 18101
= 39738 1
+ 68 17
* 127 18
+ 39741 127
= 39742 1
+ 71 17
+ 463 163
+ 39745 127
= 39746 1
+ 70 17
+ 69 39748
+ 163 127
+ 463 39750
= 39751 1636
mulS 17 1
law 39753
subst 38401 235 39748 39754 38403
refl 39749
law 39756
subst 39752 39748 235 39755 39757
+ 39745 1
+ 463 4272
= 39759 39760
+ 24977 1
+ 1805 8
= 39762 39763
all 39764
spec 23 69 3468
spec 39765 70 39766
spec 39761 17 39767
subst 39747 39749 39708 39758 39768
= 39742 4341
refl 39740
law 39771
subst 39770 68 71 3468 39772
subst 39743 39744 39708 39769 39773
mulS 17 8
law 39775
subst 39739 39740 39708 39774 39776
= 39735 368
refl 39707
law 39779
subst 39778 18113 9 38674 39780
subst 39736 39737 39708 39777 39781
intro 39782
gen 39783
mp 39711 39734 39784
gen 39785
gen 39786
mp 75 39706 39787
intro 39788
= 236 13536
imp 65 39790
all 39791
= 9143 48
ind 65
= 15015 1
subst 39795 0 48 13437 39582
mp 39793 39794 39796
= 38480 1
= 39633 1
spec 62 1 3468
spec 61 5 39800
subst 13539 13536 13538 39801 13555
= 39633 42
refl 39631
law 39804
subst 39803 59 64 3468 39805
subst 39799 13538 13536 39802 39806
subst 39798 39631 13536 39807 39638
intro 39808
gen 39809
mp 39792 39797 39810
gen 39811
mp 67 39789 39812
intro 39813
* 6 208
+ 236 208
= 39815 39816
imp 61 39817
all 39818
+ 9143 0
= 37652 39820
ind 61
= 37656 1
= 1 22922
add0 9143
law 39825
refl 39820
law 39827
subst 39824 39820 9143 39826 39828
subst 3647 9143 39820 39829 39615
subst 39823 0 39820 39830 37660
mp 39821 39822 39831
* 183 6
= 39833 1
+ 25140 183
= 39835 1
+ 60 6
+ 69 5
+ 39838 183
= 39839 1
+ 60 5
s 39841
+ 39838 17
s 39843
= 39844 1
+ 39631 1
s 39846
+ 39633 5
s 39848
= 39849 1
+ 39631 208
+ 39633 6
= 39852 15368
refl 39851
law 39854
subst 39853 39631 236 39641 39855
= 1 39852
addS 39631 1
law 39858
subst 39857 39851 39847 39859 39855
subst 39850 39851 39816 39856 39860
= 39844 208
+ 39838 1
+ 1616 5
= 39863 39864
+ 556 1
+ 1636 5
= 39866 39867
all 39868
spec 29 59 3468
spec 39869 1 39870
spec 39865 5 39871
refl 39842
law 39873
subst 39862 39841 39846 39872 39874
subst 39845 39847 39816 39861 39875
addS 60 5
law 39877
subst 39840 39842 39816 39876 39878
= 39835 38859
subst 39880 58 60 3468 37773
subst 39836 39837 39816 39879 39881
mulS 6 1
law 39883
subst 39834 37771 39816 39882 39884
intro 39885
gen 39886
mp 39819 39832 39887
gen 39888
mp 63 39814 39889
intro 39890
* 51 208
= 39892 208
imp 56 39893
all 39894
= 38265 0
ind 56
mp 39896 39897 38343
* 51 6
= 39899 1
+ 55 51
+ 247 51
= 39902 1
+ 55 0
s 39904
+ 247 0
s 39906
= 39907 1
subst 3544 55 1 3468 3547
= 39907 208
add0 55
law 39911
refl 39905
law 39913
subst 39910 39904 55 39912 39914
subst 39908 3511 208 39909 39915
addS 55 0
law 39917
subst 39903 39905 208 39916 39918
mulS 51 1
law 39920
subst 39900 39901 208 39919 39921
intro 39922
gen 39923
mp 39895 39898 39924
mp 57 39891 39925
intro 39926
= 9726 1
+ 9143 1
+ 15015 5
= 39930 1
= 39930 13
refl 39929
law 39933
subst 39932 9143 0 39582 39934
subst 39931 2 1 15055 39935
mulS 1 0
law 39937
subst 39928 39929 1 39936 39938
gen 39939
mp 54 39927 39940
intro 39941
* 0 208
= 39943 0
imp 49 39944
all 39945
= 1409 0
ind 49
mp 39947 39948 27410
* 0 6
= 39950 1
+ 48 0
+ 1967 0
= 39953 1
add0 48
law 39955
subst 39954 48 0 3468 39956
mulS 0 1
law 39958
subst 39951 39952 0 39957 39959
intro 39960
gen 39961
mp 39946 39949 39962
mp 50 39942 39963
intro 39964
= 128 25
imp 39966 4226
= 143 8
imp 39968 23025
all 39969
spec 40 17 3468
spec 39970 5 39971
spec 39967 1 39972
spec 14 5 3523
subst 12810 13 8 39974 3468
subst 24308 42 8 39975 23711
mp 36 39973 39976
intro 39977
gen 39978
gen 39979
gen 39980
mp 47 39965 39981
intro 39982
+ 17 208
= 39984 18113
imp 39985 37
imp 38 39986
all 39987
= 3530 3528
imp 39989 119
ind 38
subst 39548 3528 1 3534 3468
subst 1821 3530 1 39992 13943
intro 39993
mp 39990 39991 39994
= 38888 9
inj 25 8
law 39997
+ 127 6
= 39999 1
subst 40000 18113 9 38674 3468
= 1 39999
addS 17 1
law 40003
refl 39984
law 40005
subst 40002 39984 38888 40004 40006
subst 38891 39984 9 40001 40007
mp 39996 39998 40008
mp 36 3468 40009
intro 40010
intro 40011
gen 40012
mp 39988 39995 40013
gen 40014
gen 40015
mp 41 39983 40016
intro 40017
+ 127 18
= 40019 1
+ 1232 5
= 40021 1
= 1909 34549
spec 22091 17 22092
spec 40023 1 40024
= 40021 13
refl 19
law 40027
subst 40026 18 13019 24127 40028
subst 40022 17244 31 40025 40029
= 1 40021
+ 1232 1
= 40032 34548
spec 14320 5 14321
spec 40033 1 40034
subst 40031 19 20 40035 40028
subst 40020 19 31 40030 40036
gen 40037
gen 40038
gen 40039
mp 35 40018 40040
intro 40041
+ 17 13
+ 150 17
= 1 40044
spec 14320 1 14321
spec 22090 5 40046
refl 26
law 40048
subst 40045 26 40043 40047 40049
= 40019 128
refl 20
law 40052
subst 40051 8 13 15338 40053
subst 40020 40043 26 40050 40054
subst 40022 20 26 40055 40035
gen 40056
gen 40057
gen 40058
mp 30 40042 40059
intro 40060
+ 18 208
+ 17 18113
= 40062 40063
imp 21 40064
all 40065
+ 8 0
+ 5 3528
= 40067 40068
ind 21
+ 18 0
= 40071 1
refl 3528
law 40073
subst 28167 3528 1 3534 40074
subst 17893 1 3528 40075 15058
add0 8
law 40077
subst 40072 8 40068 40076 40078
mp 40069 40070 40079
+ 1232 6
= 40081 1
s 19
s 40021
= 40084 1
s 20
s 40019
= 40087 1
+ 17 9
+ 127 18101
= 40090 128
refl 40089
law 40092
subst 40091 9 18113 38675 40093
= 1 40090
addS 17 8
law 40096
subst 40095 40089 40086 40097 40093
subst 40088 40089 40063 40094 40098
= 40084 208
refl 40083
law 40101
subst 40100 19 20 3468 40102
subst 40085 40086 40063 40099 40103
addS 18 1
law 40105
subst 40082 40083 40063 40104 40106
intro 40107
gen 40108
mp 40066 40080 40109
gen 40110
gen 40111
mp 24 40061 40112
intro 40113
= 18113 17221
imp 14 40115
all 40116
= 3528 2
ind 14
= 1 8817
refl 2
law 40121
subst 40120 2 1 15055 40122
subst 21184 1 2 40123 3534
mp 40118 40119 40124
spec 11 1 3468
spec 10 5 40126
subst 17223 17221 17166 40127 17229
subst 18123 8 13 3468 18125
subst 18112 17166 17221 40128 40129
subst 18116 9 17221 40130 38674
intro 40131
gen 40132
mp 40117 40125 40133
gen 40134
mp 16 40114 40135
intro 40136
+ 6 208
s 18113
= 40138 40139
imp 10 40140
all 40141
+ 208 0
= 40143 3529
ind 10
+ 6 0
= 40146 1
subst 38815 1 3528 40075 28527
add0 208
law 40149
subst 40147 208 3529 40148 40150
mp 40144 40145 40151
+ 183 6
= 40153 1
s 7
s 36211
= 40156 1
s 9
s 18101
= 40159 208
refl 40158
law 40161
subst 40160 9 18113 38675 40162
= 40156 208
refl 40155
law 40165
subst 40164 7 9 3468 40166
subst 40157 40158 40139 40163 40167
addS 6 1
law 40169
subst 40154 40155 40139 40168 40170
intro 40171
gen 40172
mp 40142 40152 40173
gen 40174
mp 12 40137 40175
intro 40176
+ 0 208
= 40178 208
imp 3 40179
all 40180
= 9598 0
ind 3
mp 40182 40183 9603
+ 0 6
= 40185 1
s 2
s 8817
= 40188 208
refl 40187
law 40190
subst 40189 2 1 3468 40191
addS 0 1
law 40193
subst 40186 40187 208 40192 40194
intro 40195
gen 40196
mp 40181 40184 40197
mp 4 40177 40198"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 6
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 11
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 9
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 2
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 4
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 6
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 3
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 6
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 3
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 1
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 1
theorem result29 : part29.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part29.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 12 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 8 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 2 result18
    (link Peanis.Theory.pa target part18.rest 6 result19
    (link Peanis.Theory.pa target part19.rest 11 result20
    (link Peanis.Theory.pa target part20.rest 9 result21
    (link Peanis.Theory.pa target part21.rest 2 result22
    (link Peanis.Theory.pa target part22.rest 4 result23
    (link Peanis.Theory.pa target part23.rest 6 result24
    (link Peanis.Theory.pa target part24.rest 3 result25
    (link Peanis.Theory.pa target part25.rest 6 result26
    (link Peanis.Theory.pa target part26.rest 3 result27
    (link Peanis.Theory.pa target part27.rest 1 result28
    (link Peanis.Theory.pa target part28.rest 1 result29 bodyOk))))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n0 = (n2 + n2)) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))) → (n0 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → ((∃ n2 : Nat, (n0 = (n2 + n2))) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3))))) → (n0 = n1)))))) :=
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
